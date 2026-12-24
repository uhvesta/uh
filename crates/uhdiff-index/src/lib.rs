//! Workspace-wide symbol table and lookup maps built from per-file [`hir::File`]s.

#![expect(
    clippy::exhaustive_enums,
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

extern crate alloc;

pub mod dep;
pub mod interface_judge;

use alloc::borrow::Cow;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use core::borrow::Borrow;
use core::cell::RefCell;
use core::fmt;
use core::hash::Hash;
use core::num::NonZeroUsize;
use core::ops::Range;
use core::sync::atomic::{AtomicU64, Ordering};
use core::{iter, mem, slice, str};
use std::collections::hash_map::Entry;
use std::sync::OnceLock;
use std::thread;

use crate::dep::{DepSlice, TableTag};

use uhdiff_hir::edge::PossibleReason;
use uhdiff_hir::fx::{FxBuildHasher, FxHashMap as HashMap, FxHashSet as HashSet};
use uhdiff_hir::hir::{self, BindingSource, CallableKind, MethodSig, TypeKind, Visibility};
use uhdiff_hir::ids::{CallableId, FileId, TypeId};
use uhdiff_hir::intern::{StringInterner, SymId};
use uhdiff_hir::language::{Adapter, Subtyping};
use uhdiff_hir::parse::discover::WorkspaceMeta;
use uhdiff_hir::parse::js_modules::JsResolution;
use uhdiff_hir::parse::treesitter::{ParseError, Span};

/// Input bundle for one extracted file before global indexing.
#[derive(Debug, Clone)]
pub struct ExtractedFile {
    /// Slash-normalized relative path from the workspace root.
    pub rel_path: String,
    /// Matched language adapter identifier (e.g. `"go"`).
    pub language_id: &'static str,
    /// Whether the entire file is a test file.
    pub is_test: bool,
    /// Extracted single-file HIR.
    pub hir: hir::File,
    /// Operating-system build-constraint tags (empty when the file builds everywhere).
    pub os_tags: Vec<String>,
    /// Adapter-resolved repo-relative targets, parallel to `hir.imports`.
    pub import_resolutions: Vec<Option<String>>,
    /// Every adapter-proposed repo-relative target per import, parallel to `hir.imports`
    /// ([`Adapter::resolve_import_candidates`]).
    pub import_candidates: Vec<Vec<String>>,
    /// Per import, parallel to `hir.imports`: for a symbol-less dotted import `a.b`, the
    /// adapter's targets for its parent `a`, which bind it as the member `b` when `a.b` itself
    /// names no workspace module (see `Workspace::bind_member_imports`); empty otherwise.
    pub member_candidates: Vec<Vec<String>>,
    /// Per `mod` item, parallel to `hir.mod_decls`: the files that may hold an out-of-line
    /// module ([`Adapter::mod_file_candidates`]); empty for an inline one.
    pub mod_candidates: Vec<Vec<String>>,
    /// Adapter-declared module of the file ([`Adapter::file_module`]).
    pub module: Option<String>,
    /// The implementation files the file is a declaration stub for
    /// ([`Adapter::declaration_stub_for`]); empty for a file that is no stub.
    pub stub_for: Vec<String>,
    /// How the file's types implement interfaces ([`Adapter::subtyping`]).
    pub subtyping: Subtyping,
    /// The adapter's per-file name-resolution properties.
    pub flags: FileFlags,
}

/// Per-file name-resolution properties an adapter declares.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent per-file scoping flags, not a state machine"
)]
pub struct FileFlags {
    /// Whether a simple name in this file may name a nested type (`Inner` -> `Outer.Inner`)
    /// ([`Adapter::nested_types_match_simple_name`]).
    pub nested_simple_names: bool,
    /// Whether names declared in other files of the same directory are visible without an
    /// import ([`Adapter::bare_call_dir_fallback`]).
    pub dir_visible: bool,
    /// Whether methods may be overloaded ([`Adapter::overloading`]).
    pub overloading: bool,
    /// Whether a local may type a use written before it
    /// ([`Adapter::locals_type_uses_before_them`]).
    pub locals_type_earlier_uses: bool,
}

impl ExtractedFile {
    /// Creates a new [`ExtractedFile`].
    #[must_use]
    pub const fn new(
        rel_path: String,
        language_id: &'static str,
        is_test: bool,
        hir: hir::File,
    ) -> Self {
        Self {
            rel_path,
            language_id,
            is_test,
            hir,
            os_tags: Vec::new(),
            import_resolutions: Vec::new(),
            import_candidates: Vec::new(),
            member_candidates: Vec::new(),
            mod_candidates: Vec::new(),
            module: None,
            stub_for: Vec::new(),
            subtyping: Subtyping::Structural,
            flags: FileFlags {
                nested_simple_names: true,
                dir_visible: true,
                overloading: true,
                locals_type_earlier_uses: false,
            },
        }
    }

    /// Extracts `source` with `adapter` and records the adapter's per-file hooks
    /// ([`Adapter::file_os_tags`] and [`Adapter::resolve_import`]).
    ///
    /// # Errors
    ///
    /// Returns [`ParseError`] if the adapter fails to extract the file.
    pub fn extract(
        adapter: &dyn Adapter,
        rel_path: String,
        is_test: bool,
        source: &str,
        meta: &WorkspaceMeta,
    ) -> Result<Self, ParseError> {
        let hir = adapter.extract(source)?;
        let os_tags = adapter.file_os_tags(&rel_path, source);
        let module = adapter.file_module(&rel_path);
        let stub_for = adapter.declaration_stub_for(&rel_path);
        let import_candidates: Vec<Vec<String>> = hir
            .imports
            .iter()
            .map(|import| {
                let spec = canonical_self_label(&import.path, meta);
                adapter.resolve_import_candidates(&rel_path, spec)
            })
            .collect();
        let import_resolutions = import_candidates
            .iter()
            .map(|candidates| candidates.first().cloned())
            .collect();
        let member_candidates = hir
            .imports
            .iter()
            .map(|import| {
                member_import(import).map_or_else(Vec::new, |(parent, _member)| {
                    let spec = canonical_self_label(parent, meta);
                    adapter.resolve_import_candidates(&rel_path, spec)
                })
            })
            .collect();
        let mod_candidates = hir
            .mod_decls
            .iter()
            .map(|decl| {
                if decl.inline {
                    Vec::new()
                } else {
                    adapter.mod_file_candidates(&rel_path, &decl.name)
                }
            })
            .collect();
        Ok(Self {
            rel_path,
            language_id: adapter.id(),
            is_test,
            hir,
            os_tags,
            import_resolutions,
            import_candidates,
            member_candidates,
            mod_candidates,
            stub_for,
            module,
            subtyping: adapter.subtyping(),
            flags: FileFlags {
                nested_simple_names: adapter.nested_types_match_simple_name(),
                dir_visible: adapter.bare_call_dir_fallback(),
                overloading: adapter.overloading(),
                locals_type_earlier_uses: adapter.locals_type_uses_before_them(),
            },
        })
    }

    /// Sets the file's operating-system build-constraint tags.
    #[must_use]
    pub fn with_os_tags(mut self, os_tags: Vec<String>) -> Self {
        self.os_tags = os_tags;
        self
    }

    /// Sets the file's module ([`Adapter::file_module`]).
    #[must_use]
    pub fn with_module(mut self, module: Option<String>) -> Self {
        self.module = module;
        self
    }

    /// Sets whether simple names may name nested types
    /// ([`Adapter::nested_types_match_simple_name`]).
    #[must_use]
    pub const fn with_nested_simple_names(mut self, nested_simple_names: bool) -> Self {
        self.flags.nested_simple_names = nested_simple_names;
        self
    }

    /// Sets whether same-directory names are visible without an import
    /// ([`Adapter::bare_call_dir_fallback`]).
    #[must_use]
    pub const fn with_dir_visible(mut self, dir_visible: bool) -> Self {
        self.flags.dir_visible = dir_visible;
        self
    }

    /// Sets whether methods may be overloaded ([`Adapter::overloading`]).
    #[must_use]
    pub const fn with_overloading(mut self, overloading: bool) -> Self {
        self.flags.overloading = overloading;
        self
    }

    /// Sets whether a local may type a use written before it
    /// ([`Adapter::locals_type_uses_before_them`]).
    #[must_use]
    pub const fn with_locals_type_earlier_uses(mut self, earlier: bool) -> Self {
        self.flags.locals_type_earlier_uses = earlier;
        self
    }

    /// Sets how the file's types implement interfaces ([`Adapter::subtyping`]).
    #[must_use]
    pub const fn with_subtyping(mut self, subtyping: Subtyping) -> Self {
        self.subtyping = subtyping;
        self
    }

    /// Sets adapter-resolved import targets, parallel to `hir.imports`.
    #[must_use]
    pub fn with_import_resolutions(mut self, import_resolutions: Vec<Option<String>>) -> Self {
        self.import_resolutions = import_resolutions;
        self
    }

    /// Strips function/method call sites and local variable bindings from this file in-place,
    /// leaving a compact declaration skeleton (imports, types, callable signatures, trait impls,
    /// dispatch evidence, and file/package-level global bindings).
    pub fn strip_bodies(&mut self) {
        self.hir.calls.clear();
        self.hir.calls.shrink_to_fit();
        self.hir
            .bindings
            .retain(|binding| binding.enclosing_callable.is_none());
        self.hir.bindings.shrink_to_fit();
    }

    /// Consumes this [`ExtractedFile`] and returns its compact declaration skeleton (call sites
    /// and local bindings stripped).
    #[must_use]
    pub fn into_skeleton(mut self) -> Self {
        self.strip_bodies();
        self
    }
}

/// Rewrites a Bazel label addressed to the workspace's own repository
/// (`@<module name>//pkg:file`) to its repo-local form (`//pkg:file`).
fn canonical_self_label<'spec>(spec: &'spec str, meta: &WorkspaceMeta) -> &'spec str {
    if let Some(name) = meta.bazel_module_name.as_deref()
        && let Some(rest) = spec.strip_prefix('@')
        && let Some(local) = rest.strip_prefix(name)
        && local.starts_with("//")
    {
        return local;
    }
    spec
}

/// File metadata stored in [`Workspace`].
#[derive(Debug, Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent per-file scoping flags, not a state machine"
)]
pub struct IndexedFile {
    /// Assigned file handle.
    pub id: FileId,
    /// Slash-normalized path relative to workspace root.
    pub rel_path: String,
    /// Directory portion of `rel_path` (empty string for root-level files).
    pub dir_path: String,
    /// Language adapter identifier.
    pub language_id: &'static str,
    /// Whether this file is a test file.
    pub is_test: bool,
    /// Declared package / namespace name, if any.
    pub package: Option<String>,
    /// Extracted imports for this file.
    pub imports: Vec<hir::Import>,
    /// Operating-system build-constraint tags (empty when the file builds everywhere).
    pub os_tags: Vec<String>,
    /// Adapter-resolved repo-relative import targets, parallel to `imports`.
    pub import_resolutions: Vec<Option<String>>,
    /// Every adapter-proposed repo-relative target per import, parallel to `imports`.
    pub import_candidates: Vec<Vec<String>>,
    /// Mirrors [`ExtractedFile::member_candidates`]; emptied once [`Workspace::build`] binds them.
    pub member_candidates: Vec<Vec<String>>,
    /// Module key: the adapter's [`Adapter::file_module`], else the package, else the dir.
    pub module: String,
    /// Whether a simple name in this file may name a nested type
    /// ([`Adapter::nested_types_match_simple_name`]).
    pub nested_simple_names: bool,
    /// How the file's types implement interfaces ([`Adapter::subtyping`]).
    pub subtyping: Subtyping,
    /// Mirrors [`FileFlags::dir_visible`].
    pub dir_visible: bool,
    /// Mirrors [`FileFlags::overloading`].
    pub overloading: bool,
    /// Mirrors [`FileFlags::locals_type_earlier_uses`].
    pub locals_type_earlier_uses: bool,
    /// Mirrors [`hir::File::is_module`].
    pub is_module: bool,
    /// Mirrors [`hir::File::mod_decls`].
    pub mod_decls: Vec<hir::ModDecl>,
    /// Per `mod_decls` entry: the indexed file of an out-of-line module, when exactly one of
    /// its [`ExtractedFile::mod_candidates`] is indexed. Filled by [`Workspace::build`].
    pub mod_files: Vec<Option<FileId>>,
    /// Mirrors [`ExtractedFile::mod_candidates`]; emptied once [`Workspace::build`] binds them.
    pub mod_candidates: Vec<Vec<String>>,
    /// Local name -> index of the first non-glob import binding it ([`Workspace::find_import`]).
    pub import_by_name: HashMap<String, usize>,
    /// Mirrors [`hir::File::default_export_members`].
    pub default_export_members: Vec<hir::ExportMember>,
    /// Mirrors [`hir::File::glob_exports`].
    pub glob_exports: Option<Vec<String>>,
    /// Mirrors [`ExtractedFile::stub_for`] until [`Workspace::build`] derives
    /// [`Self::shadowed_stub`] from it.
    pub stub_for: Vec<String>,
    /// Whether this is a declaration stub ([`ExtractedFile::stub_for`]: a Python `m.pyi`, a
    /// TypeScript `m.d.ts`) of a module whose source (`m.py`, `m.ts` / `m.js`) is indexed
    /// too: the stub only describes that module, so its callables are signatures, never
    /// nodes or call targets. Derived from the file set by [`Workspace::build`].
    pub shadowed_stub: bool,
}

/// How many base or embedding levels member lookups climb: deep enough for real hierarchies
/// (e.g. `NonBlockingParser` reaches `BaseParser` seven levels up),
/// bounded so a cyclic `extends` cannot recurse forever.
const MAX_BASE_DEPTH: u8 = 16;

/// Small-set of visited [`TypeId`]s used by base-hierarchy traversals to prevent exponential
/// re-traversal of diamond/cyclic inheritance graphs without heap-allocating on the common
/// shallow path.
#[derive(Debug)]
enum VisitedTypeIds {
    /// Inline storage for up to 16 visited types.
    Small {
        /// Visited type IDs in insertion order.
        buf: [TypeId; 16],
        /// Number of initialized entries in `buf`.
        len: usize,
    },
    /// Spilled hash set when a hierarchy touches more than 16 distinct types.
    Large(HashSet<TypeId>),
}

impl VisitedTypeIds {
    /// Creates an empty visited set without heap allocation.
    const fn new() -> Self {
        Self::Small {
            buf: [TypeId(0); 16],
            len: 0,
        }
    }

    /// Returns whether `id` has already been recorded.
    fn contains(&self, id: TypeId) -> bool {
        match self {
            Self::Small { buf, len } => buf.get(..*len).is_some_and(|slice| slice.contains(&id)),
            Self::Large(set) => set.contains(&id),
        }
    }

    /// Records `id`, returning `true` if it was not previously visited.
    fn insert(&mut self, id: TypeId) -> bool {
        match self {
            Self::Small { buf, len } => {
                if buf.get(..*len).is_some_and(|slice| slice.contains(&id)) {
                    return false;
                }
                if let Some(slot) = buf.get_mut(*len) {
                    *slot = id;
                    *len = len.saturating_add(1);
                    return true;
                }
                let mut set = HashSet::with_capacity_and_hasher(32, FxBuildHasher::default());
                set.extend(buf.iter().copied());
                let inserted = set.insert(id);
                *self = Self::Large(set);
                inserted
            }
            Self::Large(set) => set.insert(id),
        }
    }
}

/// Callable metadata stored in [`Workspace`].
#[derive(Debug, Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent declaration flags, not a state machine"
)]
pub struct IndexedCallable {
    /// Assigned callable handle.
    pub id: CallableId,
    /// Declaring file handle.
    pub file_id: FileId,
    /// Short name (e.g. `"Run"`).
    pub name: String,
    /// Unique human-readable qualified name (e.g. `"cmd/main.go::main.main"`).
    pub qualified_name: String,
    /// Function, method, or constructor.
    pub kind: CallableKind,
    /// Normalized owner type name for methods/constructors.
    pub owner_type: Option<String>,
    /// Generic type parameter names (e.g. `["T"]`).
    pub type_params: Vec<String>,
    /// Parameter type expressions in declaration order.
    pub param_types: Vec<String>,
    /// Return type expressions in declaration order.
    pub return_types: Vec<String>,
    /// Whether this callable comes from a test file or inline test code.
    pub is_test: bool,
    /// Whether this callable is a computed property / accessor.
    pub is_property: bool,
    /// Whether this is a static / class-level method.
    pub is_static: bool,
    /// Whether this method takes its receiver by value (`self` / `mut self` in Rust).
    pub consumes_self: bool,
    /// Mirrors [`hir::Callable::owner_is_ref`].
    pub owner_is_ref: bool,
    /// Mirrors [`hir::Callable::is_c_exported`].
    pub is_c_exported: bool,
    /// Mirrors [`hir::Callable::c_abi_export`].
    pub c_abi_export: Option<String>,
    /// Declared access level.
    pub visibility: Visibility,
    /// Whether the last parameter is variadic.
    pub is_variadic: bool,
    /// Number of trailing parameters with defaults.
    pub optional_params: u32,
    /// External argument labels per parameter, when tracked.
    pub param_labels: Option<Vec<Option<String>>>,
    /// Whether the declaration forbids overriding.
    pub is_final: bool,
    /// Whether calls bound to it dispatch to overrides (`None` = the language default).
    pub is_virtual: Option<bool>,
    /// Whether the declaration has a body.
    pub has_body: bool,
    /// Whether it is a bodyless method declaration (interface, abstract, protocol or trait
    /// requirement): a graph node that calls reach and that dispatches to its implementations.
    pub is_declaration: bool,
    /// Mirrors [`hir::Callable::implements`].
    pub implements: Option<String>,
    /// Mirrors [`hir::Callable::returned_values`].
    pub returned_values: Vec<hir::ReturnedValue>,
    /// Mirrors [`hir::Callable::is_initializer`]: a synthetic initializer, never a call
    /// target by name.
    pub is_initializer: bool,
    /// Mirrors [`hir::Callable::superseded_at`]: a later definition rebinds the name, so
    /// name lookups skip this one.
    pub superseded_at: Option<u32>,
    /// Source span of the declaration.
    pub span: Span,
    /// Byte range of [`normalize_type_name`] of `owner_type` within it, computed once at
    /// ingest (see [`Self::owner_short`]).
    pub owner_short_range: (u32, u32),
}

/// Type metadata stored in [`Workspace`].
#[derive(Debug, Clone)]
pub struct IndexedType {
    /// Assigned type handle.
    pub id: TypeId,
    /// Declaring file handle.
    pub file_id: FileId,
    /// Declared type name.
    pub name: String,
    /// Unique qualified type name (e.g. `"model/model.go::model.User"`).
    pub qualified_name: String,
    /// Struct, class, interface, enum, or alias.
    pub kind: TypeKind,
    /// Generic type parameter names (e.g. `["T"]`).
    pub type_params: Vec<String>,
    /// Fields and embedded/super types (`name == None` for embedded types).
    pub fields: Vec<hir::Field>,
    /// Interface method names.
    pub methods: Vec<String>,
    /// Detailed interface method signatures for signature-precise satisfaction.
    pub method_sigs: Vec<MethodSig>,
    /// Alias target type, if any.
    pub alias_target: Option<String>,
    /// Whether this type was declared in a test file.
    pub is_test: bool,
    /// Source span of the type declaration.
    pub span: Span,
    /// Output-only display name ([`hir::TypeDecl::display_name`]).
    pub display_name: Option<String>,
    /// Enclosing namespace path ([`hir::TypeDecl::namespace`]).
    pub namespace: Option<String>,
}

/// Rare metadata for [`IndexedBinding`], boxed so the common case stays compact.
#[derive(Debug, Clone, Default)]
pub struct IndexedBindingExtra {
    /// Mirrors [`hir::Binding::exclusive_with`].
    pub exclusive_with: Vec<Span>,
    /// Mirrors [`hir::Binding::arm`].
    pub arm: Option<Span>,
    /// Mirrors [`hir::Binding::bounds`].
    pub bounds: Vec<String>,
}

/// Binding metadata stored in [`Workspace`].
#[derive(Debug, Clone)]
pub struct IndexedBinding {
    /// Dense index into [`Workspace::bindings`].
    pub idx: u32,
    /// Declaring file handle.
    pub file_id: FileId,
    /// Enclosing callable, or `None` for file/package globals.
    pub enclosing_callable: Option<CallableId>,
    /// Bound variable name.
    pub name: String,
    /// How this binding's type or target is determined.
    pub source: BindingSource,
    /// Lexical visibility span.
    pub scope_span: Span,
    /// Span of the binding declaration itself.
    pub span: Span,
    /// Mirrors [`hir::Binding::possible`].
    pub possible: Option<PossibleReason>,
    /// Rare binding metadata (`exclusive_with`, `bounds`), boxed when non-empty.
    pub extra: Option<Box<IndexedBindingExtra>>,
}

impl IndexedBinding {
    /// Mirrors [`hir::Binding::exclusive_with`].
    #[must_use]
    pub fn exclusive_with(&self) -> &[Span] {
        self.extra
            .as_deref()
            .map_or(&[], |extra| extra.exclusive_with.as_slice())
    }

    /// Mirrors [`hir::Binding::arm`].
    #[must_use]
    pub fn arm(&self) -> Option<Span> {
        self.extra.as_deref()?.arm
    }

    /// Mirrors [`hir::Binding::bounds`].
    #[must_use]
    pub fn bounds(&self) -> &[String] {
        self.extra
            .as_deref()
            .map_or(&[], |extra| extra.bounds.as_slice())
    }
}

/// Rare metadata for [`IndexedCall`], boxed so the common case stays compact.
#[derive(Debug, Clone, Default)]
pub struct IndexedCallExtra {
    /// Explicit generic type arguments.
    pub type_args: Vec<String>,
    /// Bare identifier arguments that may reference higher-order callback functions.
    pub callback_args: Vec<String>,
    /// Call-site argument labels, when tracked.
    pub arg_labels: Option<Vec<Option<String>>>,
    /// Call-site inferred argument types (`None` = unknown), when tracked.
    pub arg_types: Vec<Option<String>>,
    /// Mirrors [`crate::hir::CallSite::outer_receivers`].
    pub outer_receivers: Vec<String>,
    /// Mirrors [`crate::hir::CallSite::contextual_arg`].
    pub contextual_arg: Option<hir::ContextualArg>,
    /// Mirrors [`crate::hir::CallSite::via_trait`].
    pub via_trait: Option<String>,
}

/// Call site stored in [`Workspace`].
#[derive(Debug, Clone)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent call-site flags, not a state machine"
)]
pub struct IndexedCall {
    /// File containing the call.
    pub file_id: FileId,
    /// Enclosing callable, if inside a function/method.
    pub enclosing_callable: Option<CallableId>,
    /// Optional qualifier or receiver expression.
    pub qualifier: Option<String>,
    /// Callee function or method name.
    pub callee: String,
    /// Whether this is a member read without a call (`obj.prop`).
    pub is_property_access: bool,
    /// Number of call-site arguments, if known.
    pub arg_count: Option<u32>,
    /// Whether the qualifier is a `::` path (never shadowed by a local).
    pub qualifier_is_path: bool,
    /// Mirrors [`crate::hir::CallSite::non_virtual`].
    pub non_virtual: bool,
    /// Mirrors [`crate::hir::CallSite::constructs_this_class`].
    pub constructs_this_class: bool,
    /// Mirrors [`crate::hir::CallSite::function_reference`].
    pub function_reference: bool,
    /// Mirrors [`crate::hir::CallSite::runs_initializer`].
    pub runs_initializer: bool,
    /// Mirrors [`crate::hir::CallSite::receiver_is_ref`].
    pub receiver_is_ref: Option<bool>,
    /// Mirrors [`crate::hir::CallSite::is_field_call`].
    pub is_field_call: bool,
    /// Source span of the call expression.
    pub span: Span,
    /// Rare call-site metadata, boxed when any field is populated.
    pub extra: Option<Box<IndexedCallExtra>>,
}

impl IndexedCall {
    /// Whether this invokes a macro ([`crate::hir::CallSite::macro_invocation`]): its callee
    /// then ends in `!`, like every [`CallableKind::Macro`] callable's indexed name, so macros
    /// and functions never name each other.
    #[must_use]
    pub fn is_macro_invocation(&self) -> bool {
        self.callee.ends_with('!')
    }

    /// Explicit generic type arguments.
    #[must_use]
    pub fn type_args(&self) -> &[String] {
        self.extra
            .as_deref()
            .map_or(&[], |extra| extra.type_args.as_slice())
    }

    /// Bare identifier arguments that may reference higher-order callback functions.
    #[must_use]
    pub fn callback_args(&self) -> &[String] {
        self.extra
            .as_deref()
            .map_or(&[], |extra| extra.callback_args.as_slice())
    }

    /// Call-site argument labels, when tracked.
    #[must_use]
    pub fn arg_labels(&self) -> Option<&[Option<String>]> {
        self.extra.as_deref()?.arg_labels.as_deref()
    }

    /// Call-site inferred argument types (`None` = unknown), when tracked.
    #[must_use]
    pub fn arg_types(&self) -> &[Option<String>] {
        self.extra
            .as_deref()
            .map_or(&[], |extra| extra.arg_types.as_slice())
    }

    /// Mirrors [`crate::hir::CallSite::outer_receivers`].
    #[must_use]
    pub fn outer_receivers(&self) -> &[String] {
        self.extra
            .as_deref()
            .map_or(&[], |extra| extra.outer_receivers.as_slice())
    }

    /// Mirrors [`crate::hir::CallSite::contextual_arg`].
    #[must_use]
    pub fn contextual_arg(&self) -> Option<hir::ContextualArg> {
        self.extra.as_deref()?.contextual_arg
    }

    /// Mirrors [`crate::hir::CallSite::via_trait`].
    #[must_use]
    pub fn via_trait(&self) -> Option<&str> {
        self.extra.as_deref()?.via_trait.as_deref()
    }
}

/// The steps of one [`Workspace::import_module`] walk that found nothing, each with the most
/// hops it was tried with: who looks, the module looked in, and the name looked for.
type MissingSteps<'name> = HashMap<(FileId, (FileId, Option<Span>), &'name str), u8>;

/// Source of [`Workspace::lookup_memo_epoch`].
static LOOKUP_MEMO_EPOCH: AtomicU64 = AtomicU64::new(0);

/// Minimum file count before spawning worker threads for a file-parallel index pass.
const PARALLEL_MIN_FILES: usize = 64;

/// Minimum item count before spawning worker threads for an item-parallel index pass.
const PARALLEL_MIN_ITEMS: usize = 256;

/// Returns the number of worker threads to use for `item_count` items, or `1` when below
/// `min_items` or on a single-core host.
fn parallel_workers(item_count: usize, min_items: usize) -> usize {
    if item_count < min_items {
        return 1;
    }
    let avail = thread::available_parallelism().map_or(1, NonZeroUsize::get);
    let half_min = (min_items >> 1_u32).max(1);
    let max_by_items = item_count.checked_div(half_min).unwrap_or(1);
    avail.min(max_by_items).max(1)
}

/// Chunk size to split `item_count` items evenly across `workers` threads.
fn parallel_chunk_size(item_count: usize, workers: usize) -> usize {
    item_count.div_ceil(workers.max(1)).max(1)
}

/// Maps contiguous chunks of `items` in parallel using [`thread::scope`], preserving chunk
/// order and running serially when `items.len() < min_items` or on a single-core host.
fn parallel_map_chunks<T, R, F>(items: &[T], min_items: usize, work: F) -> Vec<R>
where
    T: Sync,
    R: Send,
    F: Fn(usize, &[T]) -> R + Sync,
{
    let workers = parallel_workers(items.len(), min_items);
    if workers <= 1 {
        return vec![work(0, items)];
    }
    let chunk_size = parallel_chunk_size(items.len(), workers);
    thread::scope(|scope| {
        let handles: Vec<_> = items
            .chunks(chunk_size)
            .enumerate()
            .map(|(chunk_idx, chunk)| {
                let base = chunk_idx.saturating_mul(chunk_size);
                let work_ref = &work;
                scope.spawn(move || work_ref(base, chunk))
            })
            .collect();
        handles
            .into_iter()
            .filter_map(|handle| handle.join().ok())
            .collect()
    })
}

thread_local! {
    /// Per-thread [`Workspace::lookup_type`] results keyed by `(FileId, SymId)`.
    /// Per thread so that resolver threads never contend; reset when the epoch changes.
    static LOOKUP_TYPE_MEMO: RefCell<Option<LookupTypeMemo>> = const { RefCell::new(None) };
    /// Per-thread [`Workspace::workspace_type_member`] results keyed by `(lang_family, SymId)`.
    /// Per thread so that resolver threads never contend; reset when the epoch changes.
    static TYPE_MEMBER_MEMO: RefCell<Option<TypeMemberMemo>> = const { RefCell::new(None) };
    /// The `(file, name)` lookups [`Workspace::file_inherited_member_type`] is answering on
    /// this thread: a base type it resolves on the way never re-enters the same one, and no
    /// lookup made while one is open is memoized (its answer depends on the open ones).
    static INHERITED_FALLBACKS: RefCell<Vec<(FileId, String)>> = const { RefCell::new(Vec::new()) };
    /// Per-thread [`Workspace::import_module`] results; reset when the epoch changes.
    static IMPORT_MODULE_MEMO: RefCell<ImportModuleMemo> = RefCell::new(ImportModuleMemo::default());
}

/// The module an import names, and what finding it read.
type ImportModuleEntry = (Option<(FileId, Option<Span>)>, Option<DepSlice>);

/// Per-thread [`Workspace::import_module`] memoization table: a name looked for through a
/// crate's globs asks for each of them again and again.
#[derive(Default)]
struct ImportModuleMemo {
    /// Active [`Workspace::lookup_memo_epoch`].
    epoch: u64,
    /// The answers, by the importing file and the import's index in it.
    found: HashMap<(FileId, usize), ImportModuleEntry>,
}

impl ImportModuleMemo {
    /// Resets the memo if `epoch` changed.
    fn reset_if_stale(&mut self, epoch: u64) {
        if self.epoch != epoch {
            self.epoch = epoch;
            self.found.clear();
        }
    }
}

/// Cached entry in [`TypeMemberMemo`]: resolved outer [`TypeId`] and recorded slab slice.
type TypeMemberEntry = (Option<TypeId>, Option<DepSlice>);

/// Per-thread [`Workspace::workspace_type_member`] memoization table.
struct TypeMemberMemo {
    /// Active [`Workspace::lookup_memo_epoch`].
    epoch: u64,
    /// Cached outer [`TypeId`] and recorded slab slice for `(language_family, local_sym(path))`.
    entries: HashMap<(&'static str, SymId), TypeMemberEntry>,
    /// Thread-local bump-slab interner for `path` strings.
    local_interner: StringInterner,
    /// Reusable scratch buffer for formatting dotted type paths.
    scratch: String,
}

impl TypeMemberMemo {
    /// Creates a new memo table bound to `epoch`.
    fn new(epoch: u64) -> Self {
        Self {
            epoch,
            entries: HashMap::default(),
            local_interner: StringInterner::new(),
            scratch: String::new(),
        }
    }

    /// Resets the memo if `epoch` changed.
    fn reset_if_stale(&mut self, epoch: u64) {
        if self.epoch != epoch {
            self.epoch = epoch;
            self.entries.clear();
            self.local_interner = StringInterner::new();
            self.scratch.clear();
        }
    }
}

/// Per-thread [`Workspace::lookup_type`] memoization table.
///
/// Keys already present in [`Workspace::interner`] use `by_sym` with zero string allocations;
/// external or composite keys are bump-interned once per thread in `local_interner` and stored in
/// `by_local` so repeated lookups across files avoid per-file `String` allocations.
struct LookupTypeMemo {
    /// Active [`Workspace::lookup_memo_epoch`].
    epoch: u64,
    /// Results + recorded slab slices for keys interned in [`Workspace::interner`].
    by_sym: HashMap<(FileId, SymId), (TypeLookup, Option<DepSlice>)>,
    /// Results + recorded slab slices for keys not in [`Workspace::interner`], keyed by
    /// [`Self::local_interner`].
    by_local: HashMap<(FileId, SymId), (TypeLookup, Option<DepSlice>)>,
    /// Thread-local bump-slab interner for keys absent from [`Workspace::interner`].
    local_interner: StringInterner,
}

impl LookupTypeMemo {
    /// Creates a new memo table bound to `epoch`.
    fn new(epoch: u64) -> Self {
        Self {
            epoch,
            by_sym: HashMap::default(),
            by_local: HashMap::default(),
            local_interner: StringInterner::new(),
        }
    }

    /// Resets the memo if `epoch` changed.
    fn reset_if_stale(&mut self, epoch: u64) {
        if self.epoch != epoch {
            self.epoch = epoch;
            self.by_sym.clear();
            self.by_local.clear();
            self.local_interner = StringInterner::new();
        }
    }
}

/// Summary of signature/metadata changes applied in-place to a [`Workspace`] without rebuilding
/// global symbol or type-hierarchy tables.
#[derive(Debug, Default)]
pub struct InPlaceSignatureDiff {
    /// Edited file indices (`FileId::idx()`).
    pub edited_file_indices: Vec<usize>,
    /// Type IDs whose named fields changed.
    pub changed_types: Vec<TypeId>,
    /// Callable IDs whose signature changed (return type, param types, visibility, flags, etc.).
    pub changed_callables: Vec<CallableId>,
    /// Callable IDs whose override-relevant signature changed.
    pub override_changed_callables: Vec<CallableId>,
    /// Global binding names whose `BindingSource` changed.
    pub changed_global_names: Vec<String>,
}

/// The generated-name facts beyond names and rpcs ([`hir::GeneratedName::returns`],
/// registrars, build-file module bindings).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct GeneratedExtras {
    /// `(declaring type, language, generated name's last segment, member)` -> the shape
    /// the member returns ([`hir::GENERATED_SHAPE_GRAMMAR`]).
    pub returns: HashMap<(TypeId, String, String, String), String>,
    /// `(declaring service, language, registrar's last name segment)` -> the position of
    /// the argument that is the implementation ([`hir::GeneratedRole::Registrar`]).
    pub impl_args: HashMap<(TypeId, String, String), u32>,
    /// The last name segment of every [`hir::GeneratedRole::Registrar`] and
    /// [`hir::GeneratedRole::Descriptor`]: a call site naming none registers nothing.
    pub registrar_names: HashSet<String>,
    /// Normalized import path -> the generated-module keys a build file binds it to
    /// ([`hir::GENERATED_MODULE_BINDING`]: a Bazel `go_proto_library`'s `importpath`).
    pub module_aliases: HashMap<String, Vec<String>>,
    /// Workspace type -> the proto declarations it is the checked-in generated code of
    /// (a `FooClient` interface in a committed `foo_grpc.pb.go`, a `FooStub` class in
    /// `foo_pb2_grpc.py`): the type is declared under the very name, in the very module,
    /// that the generator gives the declaration.
    pub counterparts: HashMap<TypeId, Vec<TypeId>>,
    /// Checked-in generated client stub method -> the rpcs it invokes: a method, named as
    /// the generated rpc method, of a [`Self::counterparts`] type that is a client stub or
    /// of a same-directory type implementing such an interface (Go's unexported
    /// `fooClient` struct).
    pub stub_methods: HashMap<CallableId, Vec<CallableId>>,
    /// `(service declaration, workspace type)` pairs, sorted: the type is converted or
    /// assigned to the service's generated server interface where the source says so
    /// syntactically ([`hir::ImplementsEvidence`]: Go `var _ pb.FooServer = (*T)(nil)`).
    pub server_evidence: Vec<(TypeId, TypeId)>,
    /// `(directory of a Bazel root file, repository name)` -> the workspace directory that
    /// repository's labels name ([`hir::GENERATED_REPO_BINDING`]): the root's own names for
    /// itself map to its directory, a `local_path_override` to the overriding one.
    pub repo_dirs: HashMap<(String, String), String>,
    /// `(declaring type, language, generated name's last segment)` -> the [`hir::GeneratedRole`]
    /// that generated name plays for that type.
    pub roles: HashMap<(TypeId, String, String), hir::GeneratedRole>,
    /// Normalized Go import paths of workspace-generated protobuf/gRPC packages (`go_package`
    /// full paths, Bazel `go_proto_library(importpath = ...)`, and imported workspace `.proto`
    /// package paths).
    pub generated_go_modules: HashSet<String>,
}

impl GeneratedExtras {
    /// The shape `member` of the generated name with last segment `face` returns, for the
    /// declarations `ids` seen from `language`; `None` when the generator fixes none, or
    /// when the declarations disagree.
    #[must_use]
    pub fn shape(&self, ids: &[TypeId], language: &str, face: &str, member: &str) -> Option<&str> {
        let mut found: Option<&str> = None;
        for id in ids {
            let key = (*id, language.to_owned(), face.to_owned(), member.to_owned());
            let Some(shape) = self.returns.get(&key) else {
                continue;
            };
            if found.is_some_and(|seen| seen != shape) {
                return None;
            }
            found = Some(shape);
        }
        found
    }

    /// The [`hir::GeneratedRole`] of the generated name `name` (normalized to its last face
    /// segment via [`generated_face`]) for `ids` seen from `language`, or `None` when none is
    /// recorded or the declarations disagree.
    #[must_use]
    pub fn role_of(
        &self,
        ids: &[TypeId],
        language: &str,
        name: &str,
    ) -> Option<hir::GeneratedRole> {
        let face = generated_face(name);
        let mut found: Option<hir::GeneratedRole> = None;
        for id in ids {
            let key = (*id, language.to_owned(), face.to_owned());
            let Some(&role) = self.roles.get(&key) else {
                continue;
            };
            if found.is_some_and(|seen| seen != role) {
                return None;
            }
            found = Some(role);
        }
        found
    }

    /// Whether `import_path` names a workspace-generated Go protobuf/gRPC package.
    #[must_use]
    pub fn is_generated_go_module(&self, import_path: &str) -> bool {
        let norm = normalize_generated_module(import_path);
        self.generated_go_modules.contains(&norm)
    }
}

/// Global workspace symbol table used by type propagation and call resolution.
#[derive(Debug, Default)]
#[expect(
    clippy::partial_pub_fields,
    reason = "internal precomputed package layout cache is private to Workspace"
)]
pub struct Workspace {
    /// All indexed files (indexed by `FileId::idx`).
    pub files: Vec<IndexedFile>,
    /// All indexed callables (indexed by `CallableId::idx`).
    pub callables: Vec<IndexedCallable>,
    /// All indexed type declarations (indexed by `TypeId::idx`).
    pub types: Vec<IndexedType>,
    /// All indexed variable bindings.
    pub bindings: Vec<IndexedBinding>,
    /// All indexed call sites.
    pub calls: Vec<IndexedCall>,
    /// Per-file sorted `(start_byte, call_idx)` entries (indexed by `FileId::idx`) of the calls
    /// starting at each byte offset (every link of a receiver chain `a.f(x).g()` starts at `a`).
    pub calls_by_start: Vec<Vec<(u32, usize)>>,
    /// Workspace manifest metadata (`go.mod`, etc.).
    pub meta: WorkspaceMeta,
    /// Interned symbol table backing string-keyed workspace maps.
    pub interner: StringInterner,
    /// Lookup: callable short name -> matching callable IDs.
    pub callables_by_name: HashMap<SymId, Vec<CallableId>>,
    /// [`Self::callables_by_name`] of owned callables, keyed by `(callable_name, owner_short)`.
    pub callables_by_name_owner_short: HashMap<(SymId, SymId), Vec<CallableId>>,
    /// Lookup: directory path -> callables declared in that directory.
    pub callables_by_dir: HashMap<String, Vec<CallableId>>,
    /// Lookup: `(owner_type, method_name)` -> matching callable IDs.
    pub callables_by_owner_method: HashMap<(SymId, SymId), Vec<CallableId>>,
    /// Lookup: type name -> matching type IDs.
    pub types_by_name: HashMap<SymId, Vec<TypeId>>,
    /// Lookup: interface name -> concrete struct/class names satisfying its method set.
    pub interface_impls: HashMap<String, Vec<String>>,
    /// Lookup: slash-normalized relative path -> file handle.
    pub files_by_path: HashMap<String, FileId>,
    /// Lookup: file -> types declared in it (indexed by `FileId::idx`).
    pub types_by_file: Vec<Vec<TypeId>>,
    /// Lookup: directory path -> types declared in that directory.
    pub types_by_dir: HashMap<String, Vec<TypeId>>,
    /// Lookup: file -> callables declared in it (indexed by `FileId::idx`).
    pub callables_by_file: Vec<Vec<CallableId>>,
    /// Lookup: `(owner type, method name)` -> methods attached to that exact type declaration.
    pub type_methods: HashMap<(TypeId, SymId), Vec<CallableId>>,
    /// Distinct interned method names attached to each type (indexed by `TypeId::idx`).
    pub methods_of_type: Vec<Vec<SymId>>,
    /// Lookup: interface type -> concrete types satisfying its flattened method set.
    pub interface_impl_ids: HashMap<TypeId, Vec<TypeId>>,
    /// `(interface, implementation)` pairs of [`Self::interface_impl_ids`] that hold only
    /// possibly (an open requirement set, or a generic use left unchecked), with the reason.
    pub possible_impls: HashMap<(TypeId, TypeId), PossibleReason>,
    /// Lookup: method name -> the concrete types of a structurally typed language whose method
    /// sets (promoted methods included) have it, in `TypeId` order. What an anonymous interface
    /// ([`Self::literal_interface_impls`]) is matched against.
    pub structural_method_owners: HashMap<String, Vec<TypeId>>,
    /// Lookup: `(trait, method name)` -> methods implementing that trait member on an owner
    /// that is no workspace type (`impl Offset for str`, [`IndexedCallable::implements`]).
    pub foreign_impls: HashMap<(TypeId, String), Vec<CallableId>>,
    /// Workspace traits that have an unconstrained blanket implementation
    /// (`impl<T> Trait for T {}`), applicable to any receiver when the trait is in scope.
    pub unconstrained_blanket_traits: HashSet<TypeId>,
    /// Stdlib trait short name (e.g. `"Iterator"`) -> workspace extension traits with a blanket
    /// impl over that stdlib trait (`impl<T: Iterator> IterExt for T {}`).
    pub stdlib_blanket_traits: HashMap<String, Vec<TypeId>>,
    /// Every directory that contains at least one indexed file.
    pub indexed_dirs: HashSet<String>,
    /// Lookup: last segment of a type name (`"Inner"` for `"Outer.Inner"` / `"ns::Inner"` /
    /// `"Outer$Inner"`) -> matching type IDs.
    pub types_by_short_name: HashMap<SymId, Vec<TypeId>>,
    /// Lookup: file name without extension (e.g. `"params"`) -> files with that stem.
    pub files_by_stem: HashMap<String, Vec<FileId>>,
    /// Lookup: type -> workspace types that list it as a base / embedded type (direct only).
    pub subtypes: HashMap<TypeId, Vec<TypeId>>,
    /// Source roots: directory prefixes (`""`, `"src/main/java"`) under which a file's dotted
    /// package (or the package part of a slash-keyed type name such as Java's
    /// `com/acme/cas/Blob`) is laid out as nested directories.
    pub source_roots: BTreeSet<String>,
    /// Generated names ([`hir::GeneratedName`]): `(language, normalized module, normalized
    /// name)` -> the declarations they stand for. A name with a [`hir::GeneratedRole`] other
    /// than `Type` is indexed a second time under the language key `language#role`
    /// (`go#server`), for [`Self::lookup_generated_as`].
    pub generated_types: HashMap<(String, Option<String>, String), Vec<TypeId>>,
    /// Languages that have at least one entry in [`Self::generated_types`].
    pub generated_languages: HashSet<String>,
    /// Generated rpc methods: `(declaring service type, language, generated method)` -> the
    /// rpc callables they invoke.
    pub generated_rpcs: HashMap<(TypeId, String, String), Vec<CallableId>>,
    /// What generated members return, registrars and build-file module bindings
    /// ([`GeneratedExtras`]).
    pub generated_extras: GeneratedExtras,
    /// `(interface, concrete type)` pairs with [`hir::ImplementsEvidence`]: structural
    /// dispatch from the interface to the type is certain.
    pub dispatch_evidence: HashSet<(TypeId, TypeId)>,
    /// Lookup: file/package global name -> indexes into [`Self::bindings`], in order.
    pub globals_by_name: HashMap<SymId, Vec<usize>>,
    /// Lookup: file -> binding name -> indexes into [`Self::bindings`], in order
    /// (indexed by `FileId::idx`).
    pub bindings_by_file_name: Vec<HashMap<String, Vec<usize>>>,
    /// Lookup: directory -> its files, in [`FileId`] order.
    pub files_by_dir: HashMap<String, Vec<FileId>>,
    /// [`Self::types_by_dir`] keyed again by interned short type name ([`short_type_name`]).
    pub types_by_dir_short: HashMap<String, HashMap<SymId, Vec<TypeId>>>,
    /// [`Self::types_by_file`] keyed again by interned short type name ([`short_type_name`]),
    /// indexed by `FileId::idx`.
    pub types_by_file_short: Vec<HashMap<SymId, Vec<TypeId>>>,
    /// Each type's name with `::` and `$` written as `.` (indexed by `TypeId::idx`).
    pub dotted_type_names: Vec<String>,
    /// Lazily resolved [`Self::import_target`] slice per file (indexed by `FileId::idx`),
    /// populated on first query per file so unqueried files pay zero import-resolution cost.
    pub import_target_memo: Vec<OnceLock<Box<[ImportTarget]>>>,
    /// Memoized [`Self::interface_method_set`] per [`TypeId`] (indexed by `TypeId::idx`),
    /// filled on first use once types are finalized in [`Self::build`].
    pub interface_method_sets: Vec<OnceLock<Vec<(FileId, MethodSig)>>>,
    /// Each multi-segment path `p` under a [`Self::source_roots`] root `r` such that `r/p` is
    /// in [`Self::types_by_dir`] -> those directories, in root order. `None` until
    /// [`Self::build`] has ingested all files.
    pub package_dirs_by_suffix: Option<HashMap<String, Vec<String>>>,
    /// Lookup: file of an out-of-line module -> each declaring file, with the index of the
    /// declaring item in its [`IndexedFile::mod_decls`] ([`IndexedFile::mod_files`]),
    /// indexed by `FileId::idx`.
    pub mod_parents: Vec<Vec<(FileId, usize)>>,
    /// This workspace's key into the per-thread [`Self::lookup_type`] memo, unique per
    /// built workspace. 0 (no memo) until types and imports are finalized in [`Self::build`].
    pub lookup_memo_epoch: u64,
    /// Interned callable names that belong to a workspace trait implemented for a foreign
    /// type (`Self::runs_workspace_trait_method`).
    pub workspace_trait_methods: HashSet<SymId>,
    /// Interned callable names declared on a type the workspace does not declare
    /// (`Self::extends_external_type`).
    pub external_extension_methods: HashSet<SymId>,
    /// Whether any type declaration in [`Self::types`] declares generic `type_params`.
    pub has_generic_types: bool,
    /// Distinct type-parameter names across all types and callables that declare a constraint
    /// ([`type_param_constraint`]), for O(1) miss fast-path in `type_param_bound`.
    pub constrained_type_param_names: HashSet<String>,
    /// Borrow-friendly index of [`WorkspaceMeta::package_aliases`]: alias name -> (`dir` -> target).
    pub package_aliases_by_name: HashMap<String, HashMap<String, String>>,
    /// Precomputed base/alias lookup entries per [`TypeId`] (indexed by `TypeId::idx`) for
    /// [`Self::find_type_methods`] and [`Self::find_type_field`].
    pub type_bases: Vec<Vec<TypeBaseEntry>>,
    /// Interned names of bodied non-static methods declared on any interface present in
    /// [`Self::interface_impl_ids`], for O(1) miss fast-path in [`Self::inherited_defaults`].
    pub default_method_names: HashSet<SymId>,
    /// Reverse index of [`Self::interface_impl_ids`] restricted to interfaces that declare at
    /// least one bodied non-static default method: concrete `TypeId::idx` -> interfaces it
    /// implements.
    pub impl_default_interfaces: Vec<Vec<TypeId>>,
    /// Precomputed source root and root file/target per workspace package name
    /// ([`WorkspaceMeta::packages`]), filled once in [`Self::build`] after file ingestion.
    package_layouts: Option<HashMap<String, PackageLayout>>,
    /// Per directory in [`Self::types_by_dir`]: `Some(lang)` when every type in the directory
    /// belongs to the same [`language_family`], else `None`.
    dir_single_language: HashMap<String, Option<&'static str>>,
    /// Whether `self.files[file_id.idx()]` has at least one glob import (`import.is_glob`).
    file_has_glob_imports: Vec<bool>,
    /// Whether any indexed type declaration has `'/'` in its name (fast-path guard for dotted
    /// member lookups in [`Self::workspace_type_member`]).
    has_slash_types: bool,
    /// Reverse index of Swift module imports (`import Module` -> importing [`FileId`]s in order).
    swift_module_importers: HashMap<String, Vec<FileId>>,
}

/// Core entity tables and precomputed resolution maps deserialized from the symbol-table cache
/// to reconstruct a [`Workspace`] without re-running inheritance or interface passes.
#[derive(Debug)]
pub struct CachedSymtabParts {
    /// Indexed files in [`FileId`] order.
    pub files: Vec<IndexedFile>,
    /// Indexed callables in [`CallableId`] order.
    pub callables: Vec<IndexedCallable>,
    /// Indexed types in [`TypeId`] order.
    pub types: Vec<IndexedType>,
    /// Global variable bindings (`enclosing_callable.is_none()`).
    pub bindings: Vec<IndexedBinding>,
    /// Global-binding initializer call sites (`enclosing_callable.is_none()`).
    pub calls: Vec<IndexedCall>,
    /// Workspace manifest metadata.
    pub meta: WorkspaceMeta,
    /// Interned symbol table.
    pub interner: StringInterner,
    /// Precomputed `(owner type, method name) -> callables`.
    pub type_methods: HashMap<(TypeId, SymId), Vec<CallableId>>,
    /// Precomputed distinct interned method names per type.
    pub methods_of_type: Vec<Vec<SymId>>,
    /// Precomputed `interface -> concrete implementations`.
    pub interface_impl_ids: HashMap<TypeId, Vec<TypeId>>,
    /// Precomputed `(interface, implementation) -> PossibleReason`.
    pub possible_impls: HashMap<(TypeId, TypeId), PossibleReason>,
    /// Precomputed structural method owners.
    pub structural_method_owners: HashMap<String, Vec<TypeId>>,
    /// Precomputed foreign trait implementations.
    pub foreign_impls: HashMap<(TypeId, String), Vec<CallableId>>,
    /// Precomputed unconstrained blanket traits.
    pub unconstrained_blanket_traits: HashSet<TypeId>,
    /// Precomputed stdlib-bounded blanket traits.
    pub stdlib_blanket_traits: HashMap<String, Vec<TypeId>>,
    /// Precomputed direct subtypes.
    pub subtypes: HashMap<TypeId, Vec<TypeId>>,
    /// Precomputed base/alias entries per type.
    pub type_bases: Vec<Vec<TypeBaseEntry>>,
    /// Precomputed source roots.
    pub source_roots: BTreeSet<String>,
    /// Precomputed generated type declarations.
    pub generated_types: HashMap<(String, Option<String>, String), Vec<TypeId>>,
    /// Precomputed generated languages.
    pub generated_languages: HashSet<String>,
    /// Precomputed generated RPC methods.
    pub generated_rpcs: HashMap<(TypeId, String, String), Vec<CallableId>>,
    /// Precomputed [`GeneratedExtras`].
    pub generated_extras: GeneratedExtras,
    /// Precomputed dispatch evidence pairs.
    pub dispatch_evidence: HashSet<(TypeId, TypeId)>,
    /// Precomputed out-of-line module parents per file.
    pub mod_parents: Vec<Vec<(FileId, usize)>>,
    /// Precomputed workspace trait method names.
    pub workspace_trait_methods: HashSet<SymId>,
    /// Precomputed external extension method names.
    pub external_extension_methods: HashSet<SymId>,
    /// Whether any type declares generic type parameters.
    pub has_generic_types: bool,
    /// Distinct constrained type parameter names.
    pub constrained_type_param_names: HashSet<String>,
    /// Precomputed interface default method names.
    pub default_method_names: HashSet<SymId>,
    /// Precomputed reverse index of default-method interfaces per concrete type.
    pub impl_default_interfaces: Vec<Vec<TypeId>>,
    /// Whether any type declaration contains `'/'`.
    pub has_slash_types: bool,
}

/// Precomputed global starting indices for one [`ExtractedFile`] in parallel ingestion.
#[derive(Clone, Copy)]
struct FileOffsets {
    /// Assigned [`FileId`].
    file_id: FileId,
    /// Starting index in [`Workspace::types`].
    type_start: usize,
    /// Starting index in [`Workspace::callables`].
    callable_start: usize,
    /// Starting index in [`Workspace::bindings`].
    binding_start: usize,
    /// Starting index in [`Workspace::calls`].
    call_start: usize,
}

/// Exact workspace-wide item counts computed before file ingestion.
#[derive(Clone, Copy)]
struct IngestTotals {
    /// Total types to be indexed.
    types: usize,
    /// Total callables to be indexed.
    callables: usize,
    /// Total bindings to be indexed.
    bindings: usize,
    /// Total calls to be indexed.
    calls: usize,
    /// Total [`hir::ImplementsEvidence`] entries across all files.
    evidence: usize,
    /// Total [`hir::TraitImpl`] entries across all files.
    trait_impls: usize,
}

/// Side tables collected during file ingestion for post-ingest resolution passes.
struct IngestSideTables {
    /// Implementation evidence entries collected in file order.
    evidence: Vec<(FileId, hir::ImplementsEvidence)>,
    /// Out-of-line trait impl entries collected in file order.
    trait_impls: Vec<(FileId, hir::TraitImpl)>,
    /// Unconstrained blanket trait names collected in file order.
    unconstrained_blankets: Vec<(FileId, String)>,
    /// Stdlib-bounded blanket trait entries collected in file order.
    stdlib_blankets: Vec<(FileId, String, String)>,
}

/// Output of preparing one contiguous chunk of [`ExtractedFile`]s on a worker thread.
struct PreparedChunk {
    /// Chunk-local string interner deduplicating repeated names in exact first-occurrence order.
    interner: StringInterner,
    /// Indexed file records in [`FileId`] order.
    files: Vec<IndexedFile>,
    /// Parallel to `files`: whether each file has at least one glob import.
    file_has_glob_imports: Vec<bool>,
    /// Indexed types in [`TypeId`] order.
    types: Vec<IndexedType>,
    /// Parallel to `types`: dotted type names.
    dotted_type_names: Vec<String>,
    /// Whether any indexed type in this chunk contains `'/'` in its name.
    has_slash_types: bool,
    /// Per-file type IDs, parallel to `files`.
    types_by_file: Vec<Vec<TypeId>>,
    /// `(local_type_name_sym, type_id)` pairs in [`TypeId`] order.
    type_name_entries: Vec<(SymId, TypeId)>,
    /// `(local_short_sym, type_id)` pairs in [`TypeId`] order (partitioned by `types_by_file`).
    type_short_entries: Vec<(SymId, TypeId)>,
    /// Indexed callables in [`CallableId`] order.
    callables: Vec<IndexedCallable>,
    /// Per-file callable IDs, parallel to `files`.
    callables_by_file: Vec<Vec<CallableId>>,
    /// `(local_callable_name_sym, callable_id)` pairs in [`CallableId`] order.
    callable_name_entries: Vec<(SymId, CallableId)>,
    /// `(local_owner_sym, local_callable_name_sym, callable_id)` triples in [`CallableId`] order.
    callable_owner_method_entries: Vec<(SymId, SymId, CallableId)>,
    /// `(local_callable_name_sym, local_owner_short_sym, callable_id)` triples in [`CallableId`] order.
    callable_name_owner_short_entries: Vec<(SymId, SymId, CallableId)>,
    /// Indexed bindings in global binding-index order.
    bindings: Vec<IndexedBinding>,
    /// Per-file binding name -> global binding indices, parallel to `files`.
    bindings_by_file_name: Vec<HashMap<String, Vec<usize>>>,
    /// `(local_binding_name_sym, binding_idx)` pairs for file/package globals in order.
    global_binding_entries: Vec<(SymId, usize)>,
    /// Indexed calls in global call-index order.
    calls: Vec<IndexedCall>,
    /// Per-file sorted `(start_byte, call_idx)` entries, parallel to `files`.
    calls_by_start: Vec<Vec<(u32, usize)>>,
    /// Source roots discovered in this chunk.
    source_roots: BTreeSet<String>,
    /// Collected implementation evidence entries in file order.
    evidence: Vec<(FileId, hir::ImplementsEvidence)>,
    /// Collected trait impl entries in file order.
    trait_impls: Vec<(FileId, hir::TraitImpl)>,
    /// Collected unconstrained blanket trait names in file order.
    unconstrained_blankets: Vec<(FileId, String)>,
    /// Collected stdlib blanket trait entries in file order.
    stdlib_blankets: Vec<(FileId, String, String)>,
    /// Non-empty per-file generated name lists in file order.
    generated: Vec<(FileId, Vec<hir::GeneratedName>)>,
}

/// Global directory-keyed file and callable lookup maps built in parallel during ingestion.
type DirFileMaps = (
    HashMap<String, Vec<FileId>>,
    HashSet<String>,
    HashMap<String, Vec<CallableId>>,
);

/// Global directory-type lookup maps and source roots built in parallel during ingestion.
type DirTypeMaps = (
    HashMap<String, Vec<TypeId>>,
    HashMap<String, HashMap<SymId, Vec<TypeId>>>,
    BTreeSet<String>,
);

/// Precomputed layout for one workspace package in [`WorkspaceMeta::packages`].
#[derive(Debug, Clone)]
struct PackageLayout {
    /// Directory under which package submodules live (`[lib] path` parent, `src/`, or package dir).
    src: String,
    /// Resolved crate root file (`[lib] path`, `lib.rs`, or `main.rs`), if indexed.
    root_file: Option<FileId>,
    /// Resolved crate root import target (`[lib] path`, `lib.rs`, `main.rs`, or `src` dir).
    root_target: Option<ImportTarget>,
}

/// Result of one pass of [`Workspace::bind_reexported_module_imports`]:
/// `(rebinds, remaining_worklist)`.
type ReexportedPassResult = (Vec<(usize, usize, String)>, Vec<(usize, usize)>);

/// Output of one parallel chunk in [`Workspace::compute_subtypes_and_type_bases`].
type SubtypesAndBasesChunk = (Vec<(TypeId, TypeId)>, Vec<Vec<TypeBaseEntry>>);

/// Consecutive methods sharing one resolved owner type list in [`Workspace::attach_methods_to_types`].
type MethodOwnerGroup = (Vec<TypeId>, Vec<(SymId, CallableId)>);

/// Per-file cached result of walking [`Workspace::mod_parents`] to a crate root.
#[derive(Debug, Clone, Copy)]
enum CrateRootCache {
    /// Not yet computed for this file.
    Unknown,
    /// Computed and no crate root was found via `mod_parents`.
    Missing,
    /// Computed crate root file.
    Found(FileId),
}

/// Precomputed base / alias resolution entry for [`Workspace::find_type_methods`].
#[derive(Debug, Clone)]
pub enum TypeBaseEntry {
    /// Workspace base type(s) resolved from one embedded field or `alias_target` (self excluded).
    Workspace(Vec<TypeId>),
    /// An embedded external type (`field.name.is_none()`) that may provide promoted methods.
    ExternalEmbed {
        /// Raw import path of the embedded external type.
        import_path: String,
        /// Embedded type expression as written.
        type_name: String,
    },
}

impl IndexedCallable {
    /// [`normalize_type_name`] of `owner_type` (`"Server"` for `"*pkg.Server[T]"`), without
    /// recomputing it.
    #[must_use]
    pub fn owner_short(&self) -> Option<&str> {
        let (start, end) = self.owner_short_range;
        let range = usize::try_from(start).ok()?..usize::try_from(end).ok()?;
        self.owner_type.as_deref()?.get(range)
    }

    /// Whether code in `from_file` may reference this callable: `File`-private callables only
    /// from their own file. (`Module` is checked separately by [`Self::visible_from_module`].)
    #[must_use]
    pub fn visible_from_file(&self, from_file: FileId) -> bool {
        self.visibility != Visibility::File || self.file_id == from_file
    }

    /// Like [`Self::visible_from_file`], and `Module`-internal callables only from a file of
    /// the same module.
    #[must_use]
    pub fn visible_from_module(&self, index: &Workspace, from_file: FileId) -> bool {
        match self.visibility {
            Visibility::File => self.file_id == from_file,
            Visibility::Module => {
                self.file_id == from_file
                    || index.files.get(self.file_id.idx()).map(|file| &file.module)
                        == index.files.get(from_file.idx()).map(|file| &file.module)
            }
            Visibility::Unknown | Visibility::Public => true,
        }
    }

    /// Whether a call passing `arg_count` arguments can bind to this callable's parameters.
    #[must_use]
    pub fn accepts_arg_count(&self, arg_count: u32) -> bool {
        let max = u32::try_from(self.param_types.len()).unwrap_or(u32::MAX);
        // A variadic last parameter may receive no argument at all.
        let min = max
            .saturating_sub(self.optional_params)
            .saturating_sub(u32::from(self.is_variadic));
        arg_count >= min && (self.is_variadic || arg_count <= max)
    }

    /// Whether call-site `labels` can bind to this callable's labelled parameters: they must
    /// appear in declaration order (skipped parameters are assumed defaulted). `true` when
    /// this callable carries no label data.
    #[must_use]
    pub fn accepts_arg_labels(&self, labels: &[Option<String>]) -> bool {
        let Some(params) = self.param_labels.as_deref() else {
            return true;
        };
        let mut remaining = params.iter();
        labels
            .iter()
            .all(|label| remaining.any(|param| param == label))
            && (self.is_variadic || labels.len() <= params.len())
    }
}

/// First path segments of the Go standard library's import paths (plus cgo's `"C"`). In a
/// module-less (GOPATH) tree the toolchain searches GOROOT before GOPATH, so an import whose
/// first segment is one of these is the standard library, never a workspace directory.
const GO_STD_TOP_LEVEL: &[&str] = &[
    "C",
    "archive",
    "bufio",
    "builtin",
    "bytes",
    "cmp",
    "compress",
    "container",
    "context",
    "crypto",
    "database",
    "debug",
    "embed",
    "encoding",
    "errors",
    "expvar",
    "flag",
    "fmt",
    "go",
    "hash",
    "html",
    "image",
    "index",
    "internal",
    "io",
    "iter",
    "log",
    "maps",
    "math",
    "mime",
    "net",
    "os",
    "path",
    "plugin",
    "reflect",
    "regexp",
    "runtime",
    "slices",
    "sort",
    "strconv",
    "strings",
    "structs",
    "sync",
    "syscall",
    "testing",
    "text",
    "time",
    "unicode",
    "unique",
    "unsafe",
    "weak",
];

/// Where an unqualified type name written in a file may find a declaration once the file's
/// own declarations and its explicit imports have been tried ([`Workspace::lookup_unqualified`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UnqualifiedScope {
    /// Module-scoped languages: a name is visible only if the module declares it, imports
    /// it (explicitly or through a real glob/star import), or it is a builtin/prelude name.
    /// Another file of the same directory or a workspace-unique declaration is never a
    /// candidate.
    /// - Python / Starlark: module globals, `import`/`from .. import`, `from m import *`,
    ///   builtins (`ConnectionError` is the builtin, not a workspace class of that name).
    /// - Rust: the module's own items and its `use` items (including globs and the prelude);
    ///   sibling files are other modules.
    /// - TypeScript / JavaScript: ES module scope; only declarations in non-module script
    ///   files (no `import`/`export`, e.g. ambient `.d.ts` globals) are global. A DOM/Node
    ///   global (`Response`, `Event`) is never a workspace export.
    /// - Zig: a file is a struct; names come from its own declarations and `@import`.
    Module,
    /// Package-scoped languages: the file's own package is visible without an import.
    /// - Go: the files of the directory (one package); never another package.
    /// - Java: the files declaring the same `package` (possibly in several source roots);
    ///   other packages need a single-type or on-demand import (globs), and `java.lang` is
    ///   resolved by the extractor.
    Package,
    /// Languages whose unqualified names may come from anywhere in the build unit the index
    /// cannot see precisely (C/C++ transitive `#include`s, a Swift module spanning several
    /// directories, proto packages): same directory, then a workspace-unique declaration.
    Workspace,
}

/// The [`UnqualifiedScope`] of `language`.
fn unqualified_scope(language: &str) -> UnqualifiedScope {
    match language {
        "python" | "starlark" | "rust" | "zig" | "ts" | "tsx" | "js" | "jsx" => {
            UnqualifiedScope::Module
        }
        "go" | "java" => UnqualifiedScope::Package,
        _ => UnqualifiedScope::Workspace,
    }
}

/// Languages whose modules re-export the names they import (`from ._m import A` in a
/// package `__init__`, `pub use walk::DirEntry` in a crate root): a name looked up in such
/// a module follows its own binding.
const REEXPORT_LANGUAGES: [&str; 7] = ["python", "rust", "ts", "tsx", "js", "jsx", "zig"];

/// How many re-exporting modules an imported name is followed through.
const MAX_REEXPORT_HOPS: u8 = 4;

/// Outcome of resolving a type reference in the context of one file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeLookup {
    /// One or more workspace type declarations of the same language.
    Found(Vec<TypeId>),
    /// The reference is qualified by an import that does not resolve into the workspace.
    External {
        /// Raw import path of the qualifying import (e.g. `"sync"`).
        import_path: String,
    },
    /// No (unique) workspace declaration matches.
    NotFound,
}

/// Where an import statement points.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImportTarget {
    /// A workspace directory (Go package, Python package, Starlark package).
    Dir(String),
    /// A single workspace file (Starlark `.bzl`, proto, Python module, JS module).
    File(FileId),
    /// Outside the workspace (stdlib or third-party).
    External,
}

/// Iterator over callables named `name` in a package scope (file or directory), in [`CallableId`]
/// order, returned by [`Workspace::scope_callables_named`] and [`Workspace::dir_callables_named`].
#[derive(Debug)]
pub struct ScopeCallablesNamed<'idx> {
    /// Workspace backing the lookup (`None` for an empty iterator).
    index: Option<&'idx Workspace>,
    /// Backing iteration strategy.
    kind: ScopeCallablesKind<'idx>,
}

/// Backing strategy for [`ScopeCallablesNamed`].
#[derive(Debug)]
enum ScopeCallablesKind<'idx> {
    /// Already filtered to the exact file and name.
    Exact(slice::Iter<'idx, CallableId>),
    /// Narrowed slice of [`Workspace::callables_by_name`] filtered by directory.
    ByNameInDir {
        /// Candidate callable IDs with matching name.
        iter: slice::Iter<'idx, CallableId>,
        /// Target directory path.
        dir: &'idx str,
    },
    /// Slice of [`Workspace::callables_by_dir`] filtered by name.
    ByDirWithName {
        /// Candidate callable IDs in the directory.
        iter: slice::Iter<'idx, CallableId>,
        /// Target callable name.
        name: &'idx str,
    },
}

impl ScopeCallablesNamed<'_> {
    /// Returns an empty iterator.
    fn empty() -> Self {
        Self {
            index: None,
            kind: ScopeCallablesKind::Exact([].iter()),
        }
    }
}

#[expect(
    clippy::missing_trait_methods,
    reason = "Iterator default combinators are inherited from core"
)]
impl Iterator for ScopeCallablesNamed<'_> {
    type Item = CallableId;

    fn next(&mut self) -> Option<Self::Item> {
        match &mut self.kind {
            ScopeCallablesKind::Exact(iter) => iter.next().copied(),
            ScopeCallablesKind::ByNameInDir { iter, dir } => {
                let index = self.index?;
                for &cid in iter.by_ref() {
                    if let Some(callable) = index.callables.get(cid.idx())
                        && let Some(file) = index.files.get(callable.file_id.idx())
                        && file.dir_path == *dir
                    {
                        return Some(cid);
                    }
                }
                None
            }
            ScopeCallablesKind::ByDirWithName { iter, name } => {
                let index = self.index?;
                for &cid in iter.by_ref() {
                    if let Some(callable) = index.callables.get(cid.idx())
                        && callable.name == *name
                    {
                        return Some(cid);
                    }
                }
                None
            }
        }
    }
}

/// The language whose types `language` shares.
///
/// JavaScript and JSX files see and satisfy TypeScript declarations (a `.js` class
/// implements a `.d.ts` interface), so `js`, `jsx` and `tsx` are `ts`; every other language
/// is its own family.
#[must_use]
pub fn language_family(language: &'static str) -> &'static str {
    match language {
        "tsx" | "js" | "jsx" => "ts",
        other => other,
    }
}

/// Languages where a static member belongs to the class object, not its instances, so it
/// never satisfies an instance interface member. A Python `@staticmethod` is reachable
/// through an instance, so Python is not one of them.
const STATIC_OFF_INSTANCE_LANGUAGES: &[&str] = &["ts", "tsx", "js", "jsx", "java", "cpp", "swift"];

/// Outcome of looking up a method on a set of type declarations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MethodLookup {
    /// Workspace methods (declared or promoted through embedding/aliasing).
    Found(Vec<CallableId>),
    /// Not declared in the workspace, but the type embeds an external type that may provide it.
    ExternalEmbed {
        /// Raw import path of the embedded external type (e.g. `"sync"`).
        import_path: String,
        /// Embedded type expression as written (e.g. `"sync.Mutex"`).
        type_name: String,
    },
    /// No method found.
    NotFound,
}

/// Internal accumulator for [`Workspace::find_type_methods_sym`] distinguishing confirmed
/// external embed matches (`Some(true)`), single unmodelled external fallbacks (`None`), and
/// ambiguous multiple unmodelled embeds.
enum MethodProbe {
    /// Workspace methods found.
    Found(Vec<CallableId>),
    /// Confirmed external base (`Some(true)`) or unfiltered fallback.
    ConfirmedExternal(String, String),
    /// Single unknown external base (`None`).
    UnknownExternal(String, String),
    /// Two or more unknown external bases without a confirmed match.
    AmbiguousExternal,
    /// No match.
    NotFound,
}

/// Builds the base key passed to `Adapter::external_base_member` from `(import_path, type_name)`.
fn external_base_key(import_path: &str, type_name: &str) -> String {
    let short = short_type_name(strip_type_wrappers(type_name));
    if import_path.is_empty() {
        return clean_type_path(type_name).into_owned();
    }
    if short.is_empty()
        || import_path == short
        || import_path
            .strip_suffix(short)
            .is_some_and(|prefix| prefix.ends_with(['.', '/', ':']))
    {
        return import_path.to_owned();
    }
    format!("{import_path}.{short}")
}

/// Predicate checking whether an external base type (`base`, `method_name`) declares a method.
type ExternalBaseFilter<'filter> = &'filter dyn Fn(&str, &str) -> Option<bool>;

/// Evaluates an embedded external base against `accepts_external`.
fn classify_external_probe(
    import_path: &str,
    type_name: &str,
    method_name: &str,
    accepts_external: Option<ExternalBaseFilter<'_>>,
) -> MethodProbe {
    let Some(pred) = accepts_external else {
        return MethodProbe::ConfirmedExternal(import_path.to_owned(), type_name.to_owned());
    };
    let base = external_base_key(import_path, type_name);
    match pred(&base, method_name) {
        Some(true) => MethodProbe::ConfirmedExternal(import_path.to_owned(), type_name.to_owned()),
        Some(false) => MethodProbe::NotFound,
        None => MethodProbe::UnknownExternal(import_path.to_owned(), type_name.to_owned()),
    }
}

/// Combines external embed candidates: confirmed matches win over unknown ones, and two or
/// more distinct unknown embeds become [`MethodProbe::AmbiguousExternal`].
fn merge_external_probe(slot: &mut MethodProbe, next: MethodProbe) {
    if matches!(*slot, MethodProbe::ConfirmedExternal(_, _)) {
        return;
    }
    match next {
        MethodProbe::ConfirmedExternal(_, _) => *slot = next,
        MethodProbe::UnknownExternal(_, _) => match *slot {
            MethodProbe::NotFound => *slot = next,
            MethodProbe::UnknownExternal(_, _) | MethodProbe::AmbiguousExternal => {
                *slot = MethodProbe::AmbiguousExternal;
            }
            MethodProbe::ConfirmedExternal(_, _) | MethodProbe::Found(_) => {}
        },
        MethodProbe::AmbiguousExternal => *slot = MethodProbe::AmbiguousExternal,
        MethodProbe::NotFound | MethodProbe::Found(_) => {}
    }
}

impl Workspace {
    /// Looks up callables by short name using the workspace string interner.
    #[must_use]
    pub fn callables_named(&self, name: &str) -> Option<&[CallableId]> {
        dep::record_str(TableTag::CallablesByName, name);
        let sym = self.interner.get(name)?;
        self.callables_by_name.get(&sym).map(Vec::as_slice)
    }

    /// Looks up types by exact name using the workspace string interner.
    #[must_use]
    pub fn types_named(&self, name: &str) -> Option<&[TypeId]> {
        dep::record_str(TableTag::TypesByName, name);
        let sym = self.interner.get(name)?;
        self.types_by_name.get(&sym).map(Vec::as_slice)
    }

    /// Looks up types by short name using the workspace string interner.
    #[must_use]
    pub fn types_short_named(&self, name: &str) -> Option<&[TypeId]> {
        dep::record_str(TableTag::TypesByShortName, name);
        let sym = self.interner.get(name)?;
        self.types_by_short_name.get(&sym).map(Vec::as_slice)
    }

    /// Looks up global binding indices by name using the workspace string interner.
    #[must_use]
    pub fn globals_named(&self, name: &str) -> Option<&[usize]> {
        dep::record_str(TableTag::GlobalsByName, name);
        let sym = self.interner.get(name)?;
        self.globals_by_name.get(&sym).map(Vec::as_slice)
    }

    /// Looks up callables by `(owner_type, method_name)` using the workspace string interner.
    #[must_use]
    pub fn owner_methods_named(&self, owner: &str, method: &str) -> Option<&[CallableId]> {
        dep::record_str_pair(TableTag::CallablesByOwnerMethod, owner, method);
        let owner_sym = self.interner.get(owner)?;
        let method_sym = self.interner.get(method)?;
        self.callables_by_owner_method
            .get(&(owner_sym, method_sym))
            .map(Vec::as_slice)
    }

    /// Looks up methods attached to `type_id` by method name using the workspace string interner.
    #[must_use]
    pub fn methods_of(&self, type_id: TypeId, method: &str) -> Option<&[CallableId]> {
        dep::record_u32_str(TableTag::TypeMethods, type_id.0, method);
        let sym = self.interner.get(method)?;
        self.type_methods.get(&(type_id, sym)).map(Vec::as_slice)
    }

    /// Sorted `(start_byte, call_idx)` entries in `file_id` whose `start_byte` lies in
    /// `start..=end`.
    #[must_use]
    pub fn calls_in_byte_range(&self, file_id: FileId, start: u32, end: u32) -> &[(u32, usize)] {
        let Some(entries) = self.calls_by_start.get(file_id.idx()) else {
            return &[];
        };
        let lo = entries.partition_point(|&(byte, _)| byte < start);
        let hi = entries.partition_point(|&(byte, _)| byte <= end);
        entries.get(lo..hi).unwrap_or(&[])
    }

    /// Sorted `(start_byte, call_idx)` entries in `file_id` whose `start_byte == start`.
    #[must_use]
    pub fn calls_at_start(&self, file_id: FileId, start: u32) -> &[(u32, usize)] {
        self.calls_in_byte_range(file_id, start, start)
    }

    /// Whether `name` is a method of a workspace trait the workspace implements for a type it does
    /// not declare (a blanket `impl<I: ..> Trait for I` or `impl Trait for [T]`): e.g.
    /// `src/slice/mod.rs` `dest.par_iter_mut().zip(..).for_each(..)` runs the workspace's own
    /// `IntoParallelRefMutIterator` / `ParallelIterator` methods on a slice, so a chain passing one
    /// is not an external boundary.
    #[must_use]
    pub fn runs_workspace_trait_method(&self, name: &str) -> bool {
        dep::record_str(TableTag::WorkspaceTraitMethods, name);
        self.interner
            .get(name)
            .is_some_and(|sym| self.workspace_trait_methods.contains(&sym))
    }

    /// Whether a workspace method named `callee` is declared on a type the workspace does not
    /// declare (Rust `impl Ext for Vec<u8>`, a Kotlin or Swift extension): an untyped external
    /// receiver may run it, so such a call is not an external boundary.
    #[must_use]
    pub fn extends_external_type(&self, callee: &str) -> bool {
        dep::record_str(TableTag::ExternalExtensionMethods, callee);
        self.interner
            .get(callee)
            .is_some_and(|sym| self.external_extension_methods.contains(&sym))
    }

    /// Argument count of the receiver-chain link `qualifier.callee(..)` written within
    /// `within` (a call, or the declaration of a local bound to one) in `file_id`, from the
    /// link's own call site (chain qualifiers are written with their arguments dropped).
    /// `None` when unknown or when matching links disagree.
    #[must_use]
    pub fn chain_link_arg_count(
        &self,
        file_id: FileId,
        within: Span,
        qualifier: &str,
        callee: &str,
    ) -> Option<u32> {
        let mut counts = self
            .calls_in_byte_range(file_id, within.start_byte, within.end_byte)
            .iter()
            .filter_map(|&(_, idx)| self.calls.get(idx))
            .filter(|call| {
                !call.function_reference
                    && call.callee == callee
                    && call.qualifier.as_deref().map(str::trim) == Some(qualifier)
            })
            .map(|call| call.arg_count);
        let first = counts.next()??;
        counts.all(|count| count == Some(first)).then_some(first)
    }

    /// Builds a [`Workspace`] from extracted files, filtering out test callables
    /// unless `include_tests` is `true`.
    #[must_use]
    pub fn build(extracted: Vec<ExtractedFile>, meta: WorkspaceMeta, include_tests: bool) -> Self {
        let workers = parallel_workers(extracted.len(), PARALLEL_MIN_FILES);
        let (index, side) = if workers <= 1 {
            Self::ingest_files_serial(extracted, meta, include_tests)
        } else {
            Self::ingest_files_parallel(extracted, meta, include_tests, workers)
        };
        Self::finalize_after_ingest(index, &side, include_tests)
    }

    /// Builds a [`Workspace`] from shared [`Arc<ExtractedFile>`] skeletons in parallel, reusing
    /// an optional pre-built [`StringInterner`] seed to avoid re-interning unchanged symbols and
    /// avoiding any up-front serial clone of the file list.
    #[must_use]
    pub fn build_from_skeleton_arcs(
        files: &[Arc<ExtractedFile>],
        meta: WorkspaceMeta,
        include_tests: bool,
        interner_seed: Option<StringInterner>,
    ) -> Self {
        let workers = parallel_workers(files.len(), PARALLEL_MIN_FILES);
        let (index, side) = if workers <= 1 {
            let owned: Vec<ExtractedFile> = files.iter().map(|arc| (**arc).clone()).collect();
            Self::ingest_files_serial(owned, meta, include_tests)
        } else {
            Self::ingest_skeleton_arcs_parallel(files, meta, include_tests, workers, interner_seed)
        };
        Self::finalize_after_ingest(index, &side, include_tests)
    }

    /// Builds a [`Workspace`] directly from Phase-2 [`PrePreparedBatch`]es whose files were
    /// pre-indexed and pre-interned on parse workers while their HIRs were still hot in cache.
    ///
    /// Preserves 100% deterministic `FileId`/`TypeId`/`CallableId` ordering (sorted by
    /// `rel_path`), matching [`Workspace::build`] byte-for-byte.
    #[must_use]
    pub fn build_from_prepared_batches(
        batches: Vec<PrePreparedBatch>,
        meta: WorkspaceMeta,
    ) -> Self {
        let include_tests = !meta.tests_excluded;
        let (index, side) = ingest_prepared_batches(batches, meta);
        Self::finalize_after_ingest(index, &side, include_tests)
    }

    /// Runs all post-ingestion indexing passes (package layouts, imports, trait impls,
    /// subtyping, interface satisfaction, and dispatch evidence) on `index`.
    fn finalize_after_ingest(
        mut index: Self,
        side: &IngestSideTables,
        include_tests: bool,
    ) -> Self {
        index.bind_mod_files();
        let excluded_cfg_tests = index.mark_cfg_test_modules(include_tests);
        index.hide_unnameable_callables();
        for ((dir, alias), target) in &index.meta.package_aliases {
            drop(
                index
                    .package_aliases_by_name
                    .entry(alias.clone())
                    .or_default()
                    .insert(dir.clone(), target.clone()),
            );
        }

        let (pkg_dirs, dir_langs, pkg_layouts) = if index.files.len() >= PARALLEL_MIN_FILES {
            let idx_ref = &index;
            thread::scope(|scope| {
                let h_dirs = scope.spawn(|| idx_ref.index_package_dirs());
                let h_langs = scope.spawn(|| idx_ref.index_dir_single_languages());
                let layouts = idx_ref.index_package_layouts();
                (
                    h_dirs.join().unwrap_or_default(),
                    h_langs.join().unwrap_or_default(),
                    layouts,
                )
            })
        } else {
            (
                index.index_package_dirs(),
                index.index_dir_single_languages(),
                index.index_package_layouts(),
            )
        };
        index.package_dirs_by_suffix = Some(pkg_dirs);
        index.dir_single_language = dir_langs;
        index.package_layouts = Some(pkg_layouts);
        index.swift_module_importers = index.index_swift_module_importers();
        index.bind_member_imports();
        index.bind_js_default_imports();
        index.import_target_memo = iter::repeat_with(OnceLock::new)
            .take(index.files.len())
            .collect();
        index.bind_reexported_module_imports();
        index.disambiguate_qualified_names();
        index.collect_generated_go_modules();
        let filtered_side = excluded_cfg_tests.as_ref().map(|excluded| {
            let keep = |fid: FileId| !excluded.get(fid.idx()).copied().unwrap_or(false);
            IngestSideTables {
                evidence: side
                    .evidence
                    .iter()
                    .filter(|(fid, _)| keep(*fid))
                    .cloned()
                    .collect(),
                trait_impls: side
                    .trait_impls
                    .iter()
                    .filter(|(fid, _)| keep(*fid))
                    .cloned()
                    .collect(),
                unconstrained_blankets: side
                    .unconstrained_blankets
                    .iter()
                    .filter(|(fid, _)| keep(*fid))
                    .cloned()
                    .collect(),
                stdlib_blankets: side
                    .stdlib_blankets
                    .iter()
                    .filter(|(fid, _, _)| keep(*fid))
                    .cloned()
                    .collect(),
            }
        });
        let active_side = filtered_side.as_ref().unwrap_or(side);
        // Memoize `lookup_type` during `attach_trait_impls` (which does not mutate `index`
        // until after all lookups complete), then bump the epoch so post-attachment lookups
        // see the newly attached trait fields.
        index.lookup_memo_epoch = LOOKUP_MEMO_EPOCH
            .fetch_add(1, Ordering::Relaxed)
            .saturating_add(1);
        index.attach_trait_impls(&active_side.trait_impls);
        index.resolve_unconstrained_blanket_traits(&active_side.unconstrained_blankets);
        index.resolve_stdlib_blanket_traits(&active_side.stdlib_blankets);
        index.lookup_memo_epoch = LOOKUP_MEMO_EPOCH
            .fetch_add(1, Ordering::Relaxed)
            .saturating_add(1);
        index.attach_methods_and_compute_subtypes();
        index.interface_method_sets = iter::repeat_with(OnceLock::new)
            .take(index.types.len())
            .collect();
        index.compute_interface_impls();
        let (holding, possible) = interface_judge::judge_interface_impls(&index);
        index.interface_impl_ids = holding;
        index.possible_impls = possible;
        index.precompute_inherited_defaults();
        index.resolve_dispatch_evidence(&active_side.evidence);
        index.resolve_generated_counterparts();
        index.collect_foreign_impls();
        index.has_generic_types = index.types.iter().any(|decl| !decl.type_params.is_empty());
        index.precompute_constrained_type_param_names();
        index.precompute_external_method_sets();
        index
    }

    /// Returns whether any indexed type declaration contains `'/'` in its name.
    #[must_use]
    pub const fn has_slash_types(&self) -> bool {
        self.has_slash_types
    }

    /// Returns the types declared in `file_id`, or an empty slice if out of range.
    #[must_use]
    pub fn types_in_file(&self, file_id: FileId) -> &[TypeId] {
        dep::record_u32(TableTag::TypesByFile, file_id.0);
        self.types_by_file
            .get(file_id.idx())
            .map_or(&[], Vec::as_slice)
    }

    /// Returns the Swift files that import `module_path` (in [`FileId`] order).
    #[must_use]
    pub fn swift_module_importers(&self, module_path: &str) -> &[FileId] {
        dep::record_str(TableTag::SwiftModuleImporters, module_path);
        self.swift_module_importers
            .get(module_path)
            .map_or(&[], Vec::as_slice)
    }

    /// Returns direct subtypes of `type_id`, recording a `Subtypes` dependency.
    #[must_use]
    pub fn subtypes_of(&self, type_id: TypeId) -> &[TypeId] {
        dep::record_u32(TableTag::Subtypes, type_id.0);
        self.subtypes.get(&type_id).map_or(&[], Vec::as_slice)
    }

    /// Returns concrete workspace implementers of `iface_id`, recording an `InterfaceImplIds`
    /// dependency.
    #[must_use]
    pub fn interface_impls_of(&self, iface_id: TypeId) -> &[TypeId] {
        dep::record_u32(TableTag::InterfaceImplIds, iface_id.0);
        self.interface_impl_ids
            .get(&iface_id)
            .map_or(&[], Vec::as_slice)
    }

    /// Returns precomputed base/alias entries of `type_id`, recording a `TypeBases` dependency.
    #[must_use]
    pub fn type_bases_of(&self, type_id: TypeId) -> &[TypeBaseEntry] {
        dep::record_u32(TableTag::TypeBases, type_id.0);
        self.type_bases
            .get(type_id.idx())
            .map_or(&[], Vec::as_slice)
    }

    /// Looks up a file handle by slash-normalized relative path, recording `FilesByPath`.
    #[must_use]
    pub fn file_by_path(&self, path: &str) -> Option<FileId> {
        dep::record_str(TableTag::FilesByPath, path);
        self.files_by_path.get(path).copied()
    }

    /// Returns files in `dir`, recording `FilesByDir`.
    #[must_use]
    pub fn files_in_dir(&self, dir: &str) -> &[FileId] {
        dep::record_str(TableTag::FilesByDir, dir);
        self.files_by_dir.get(dir).map_or(&[], Vec::as_slice)
    }

    /// Returns foreign trait implementations of `(trait_id, method)`, recording `ForeignImpls`.
    #[must_use]
    pub fn foreign_impls_of(&self, trait_id: TypeId, method: &str) -> &[CallableId] {
        dep::record_u32_str(TableTag::ForeignImpls, trait_id.0, method);
        self.foreign_impls
            .get(&(trait_id, method.to_owned()))
            .map_or(&[], Vec::as_slice)
    }

    /// Returns workspace extension traits with a blanket impl over stdlib `trait_name`,
    /// recording `StdlibBlanketTraits`.
    #[must_use]
    pub fn stdlib_blankets_of(&self, trait_name: &str) -> &[TypeId] {
        dep::record_str(TableTag::StdlibBlanketTraits, trait_name);
        self.stdlib_blanket_traits
            .get(trait_name)
            .map_or(&[], Vec::as_slice)
    }

    /// Returns whether `trait_id` has an unconstrained blanket impl, recording
    /// `UnconstrainedBlanketTraits`.
    #[must_use]
    pub fn has_unconstrained_blanket(&self, trait_id: TypeId) -> bool {
        dep::record_global(TableTag::UnconstrainedBlanketTraits);
        self.unconstrained_blanket_traits.contains(&trait_id)
    }

    /// Returns declaring parent `(FileId, mod_decl_idx)` entries for an out-of-line module file,
    /// recording `ModParents`.
    #[must_use]
    pub fn mod_parents_of(&self, file_id: FileId) -> &[(FileId, usize)] {
        dep::record_u32(TableTag::ModParents, file_id.0);
        self.mod_parents
            .get(file_id.idx())
            .map_or(&[], Vec::as_slice)
    }

    /// Precomputes the reverse index of Swift module imports -> importing [`FileId`]s.
    fn index_swift_module_importers(&self) -> HashMap<String, Vec<FileId>> {
        let mut map: HashMap<String, Vec<FileId>> = HashMap::default();
        for file in &self.files {
            if file.language_id != "swift" {
                continue;
            }
            for imp in &file.imports {
                let entry = map.entry(imp.path.clone()).or_default();
                if entry.last() != Some(&file.id) {
                    entry.push(file.id);
                }
            }
        }
        map
    }

    /// Builds a minimal [`Workspace`] containing only `files`, `callables`, and `types` (with
    /// `display_name`), sufficient for `with_condensed_dag` on 0-changed
    /// cached runs without allocating any symbol lookup maps.
    #[must_use]
    pub fn from_minimal_scc(
        files: Vec<IndexedFile>,
        callables: Vec<IndexedCallable>,
        types: Vec<IndexedType>,
    ) -> Self {
        Self {
            files,
            callables,
            types,
            ..Self::default()
        }
    }

    /// Reconstructs a full [`Workspace`] from cached core entity tables and precomputed
    /// resolution tables, rebuilding derived lookup maps in parallel without re-running
    /// inheritance, trait-impl, or interface-satisfaction passes.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "reconstructs all Workspace lookup maps in parallel from cached symtab parts"
    )]
    pub fn from_cached_symtab(parts: CachedSymtabParts) -> Self {
        let CachedSymtabParts {
            files,
            callables,
            types,
            bindings,
            calls,
            meta,
            interner,
            type_methods,
            methods_of_type,
            interface_impl_ids,
            possible_impls,
            structural_method_owners,
            foreign_impls,
            unconstrained_blanket_traits,
            stdlib_blanket_traits,
            subtypes,
            type_bases,
            source_roots,
            generated_types,
            generated_languages,
            generated_rpcs,
            generated_extras,
            dispatch_evidence,
            mod_parents,
            workspace_trait_methods,
            external_extension_methods,
            has_generic_types,
            constrained_type_param_names,
            default_method_names,
            impl_default_interfaces,
            has_slash_types,
        } = parts;

        let file_count = files.len();
        let type_count = types.len();
        let callable_count = callables.len();

        // Rebuild derived lookup maps in parallel across disjoint table groups.
        let (
            (files_by_path, files_by_dir, files_by_stem, indexed_dirs, file_has_glob_imports),
            (
                callables_by_file,
                callables_by_name,
                callables_by_dir,
                callables_by_owner_method,
                callables_by_name_owner_short,
            ),
            (
                types_by_file,
                types_by_file_short,
                types_by_dir,
                types_by_dir_short,
                types_by_name,
                types_by_short_name,
                dotted_type_names,
            ),
            (globals_by_name, bindings_by_file_name, calls_by_start),
        ) = thread::scope(|scope| {
            let files_ref = &files;
            let callables_ref = &callables;
            let types_ref = &types;
            let bindings_ref = &bindings;
            let calls_ref = &calls;
            let interner_ref = &interner;

            let h_files = scope.spawn(move || {
                let mut files_by_path: HashMap<String, FileId> =
                    HashMap::with_capacity_and_hasher(file_count, FxBuildHasher::default());
                let mut files_by_dir: HashMap<String, Vec<FileId>> = HashMap::default();
                let mut files_by_stem: HashMap<String, Vec<FileId>> =
                    HashMap::with_capacity_and_hasher(file_count, FxBuildHasher::default());
                let mut indexed_dirs: HashSet<String> = HashSet::default();
                let mut file_has_glob_imports: Vec<bool> = Vec::with_capacity(file_count);
                for file in files_ref {
                    let _: Option<FileId> = files_by_path.insert(file.rel_path.clone(), file.id);
                    push_str_map_val(&mut files_by_dir, file.dir_path.as_str(), file.id);
                    if !indexed_dirs.contains(file.dir_path.as_str()) {
                        let _: bool = indexed_dirs.insert(file.dir_path.clone());
                    }
                    push_str_map_val(&mut files_by_stem, file_stem(&file.rel_path), file.id);
                    file_has_glob_imports.push(file.imports.iter().any(|imp| imp.is_glob));
                }
                (
                    files_by_path,
                    files_by_dir,
                    files_by_stem,
                    indexed_dirs,
                    file_has_glob_imports,
                )
            });

            let h_callables = scope.spawn(move || {
                let mut callables_by_file: Vec<Vec<CallableId>> = vec![Vec::new(); file_count];
                let mut callables_by_name: HashMap<SymId, Vec<CallableId>> =
                    HashMap::with_capacity_and_hasher(
                        callable_count >> 1_u32,
                        FxBuildHasher::default(),
                    );
                let mut callables_by_dir: HashMap<String, Vec<CallableId>> = HashMap::default();
                let mut callables_by_owner_method: HashMap<(SymId, SymId), Vec<CallableId>> =
                    HashMap::with_capacity_and_hasher(callable_count, FxBuildHasher::default());
                let mut callables_by_name_owner_short: HashMap<(SymId, SymId), Vec<CallableId>> =
                    HashMap::with_capacity_and_hasher(callable_count, FxBuildHasher::default());
                for callable in callables_ref {
                    if let Some(slot) = callables_by_file.get_mut(callable.file_id.idx()) {
                        slot.push(callable.id);
                    }
                    if let Some(file) = files_ref.get(callable.file_id.idx()) {
                        push_str_map_val(
                            &mut callables_by_dir,
                            file.dir_path.as_str(),
                            callable.id,
                        );
                    }
                    if let Some(name_sym) = interner_ref.get(&callable.name) {
                        callables_by_name
                            .entry(name_sym)
                            .or_default()
                            .push(callable.id);
                        if let Some(owner) = callable.owner_type.as_deref()
                            && let Some(owner_sym) = interner_ref.get(owner)
                        {
                            callables_by_owner_method
                                .entry((owner_sym, name_sym))
                                .or_default()
                                .push(callable.id);
                            let short_sym = callable
                                .owner_short()
                                .and_then(|short| interner_ref.get(short))
                                .unwrap_or(owner_sym);
                            callables_by_name_owner_short
                                .entry((name_sym, short_sym))
                                .or_default()
                                .push(callable.id);
                        }
                    }
                }
                (
                    callables_by_file,
                    callables_by_name,
                    callables_by_dir,
                    callables_by_owner_method,
                    callables_by_name_owner_short,
                )
            });

            let h_types = scope.spawn(move || {
                let mut types_by_file: Vec<Vec<TypeId>> = vec![Vec::new(); file_count];
                let mut types_by_file_short: Vec<HashMap<SymId, Vec<TypeId>>> =
                    vec![HashMap::default(); file_count];
                let mut types_by_dir: HashMap<String, Vec<TypeId>> = HashMap::default();
                let mut types_by_dir_short: HashMap<String, HashMap<SymId, Vec<TypeId>>> =
                    HashMap::default();
                let mut types_by_name: HashMap<SymId, Vec<TypeId>> =
                    HashMap::with_capacity_and_hasher(type_count, FxBuildHasher::default());
                let mut types_by_short_name: HashMap<SymId, Vec<TypeId>> =
                    HashMap::with_capacity_and_hasher(type_count, FxBuildHasher::default());
                let mut dotted_type_names: Vec<String> = Vec::with_capacity(type_count);
                for decl in types_ref {
                    if let Some(slot) = types_by_file.get_mut(decl.file_id.idx()) {
                        slot.push(decl.id);
                    }
                    let short = short_type_name(&decl.name);
                    let dotted = if short.len() == decl.name.len() {
                        decl.name.clone()
                    } else {
                        dotted_name(&decl.name).into_owned()
                    };
                    dotted_type_names.push(dotted);
                    if let Some(name_sym) = interner_ref.get(&decl.name) {
                        types_by_name.entry(name_sym).or_default().push(decl.id);
                        let short_sym = if short.len() == decl.name.len() {
                            name_sym
                        } else {
                            interner_ref.get(short).unwrap_or(name_sym)
                        };
                        types_by_short_name
                            .entry(short_sym)
                            .or_default()
                            .push(decl.id);
                        if let Some(file_map) = types_by_file_short.get_mut(decl.file_id.idx()) {
                            file_map.entry(short_sym).or_default().push(decl.id);
                        }
                        if let Some(file) = files_ref.get(decl.file_id.idx()) {
                            push_str_map_val(&mut types_by_dir, file.dir_path.as_str(), decl.id);
                            let dir_map =
                                types_by_dir_short.entry(file.dir_path.clone()).or_default();
                            dir_map.entry(short_sym).or_default().push(decl.id);
                        }
                    }
                }
                (
                    types_by_file,
                    types_by_file_short,
                    types_by_dir,
                    types_by_dir_short,
                    types_by_name,
                    types_by_short_name,
                    dotted_type_names,
                )
            });

            let h_globals = scope.spawn(move || {
                let mut globals_by_name: HashMap<SymId, Vec<usize>> = HashMap::default();
                let mut bindings_by_file_name: Vec<HashMap<String, Vec<usize>>> =
                    vec![HashMap::default(); file_count];
                for (binding_idx, binding) in bindings_ref.iter().enumerate() {
                    if let Some(file_map) = bindings_by_file_name.get_mut(binding.file_id.idx()) {
                        push_str_map_val(file_map, binding.name.as_str(), binding_idx);
                    }
                    if binding.enclosing_callable.is_none()
                        && let Some(sym) = interner_ref.get(&binding.name)
                    {
                        globals_by_name.entry(sym).or_default().push(binding_idx);
                    }
                }
                let mut calls_by_start: Vec<Vec<(u32, usize)>> = vec![Vec::new(); file_count];
                for (call_idx, call) in calls_ref.iter().enumerate() {
                    if let Some(slot) = calls_by_start.get_mut(call.file_id.idx()) {
                        slot.push((call.span.start_byte, call_idx));
                    }
                }
                for list in &mut calls_by_start {
                    if list.len() > 1 {
                        list.sort_unstable();
                    }
                }
                (globals_by_name, bindings_by_file_name, calls_by_start)
            });

            (
                h_files.join().unwrap_or_default(),
                h_callables.join().unwrap_or_default(),
                h_types.join().unwrap_or_default(),
                h_globals.join().unwrap_or_default(),
            )
        });

        let mut package_aliases_by_name: HashMap<String, HashMap<String, String>> =
            HashMap::default();
        for ((dir, alias), target) in &meta.package_aliases {
            drop(
                package_aliases_by_name
                    .entry(alias.clone())
                    .or_default()
                    .insert(dir.clone(), target.clone()),
            );
        }

        let import_target_memo = iter::repeat_with(OnceLock::new).take(file_count).collect();
        let interface_method_sets = iter::repeat_with(OnceLock::new).take(type_count).collect();
        let lookup_memo_epoch = LOOKUP_MEMO_EPOCH
            .fetch_add(1, Ordering::Relaxed)
            .saturating_add(1);

        let mut index = Self {
            files,
            callables,
            types,
            bindings,
            calls,
            calls_by_start,
            meta,
            interner,
            callables_by_name,
            callables_by_name_owner_short,
            callables_by_dir,
            callables_by_owner_method,
            types_by_name,
            interface_impls: HashMap::default(),
            files_by_path,
            types_by_file,
            types_by_dir,
            callables_by_file,
            type_methods,
            methods_of_type,
            interface_impl_ids,
            possible_impls,
            structural_method_owners,
            foreign_impls,
            unconstrained_blanket_traits,
            stdlib_blanket_traits,
            indexed_dirs,
            types_by_short_name,
            files_by_stem,
            subtypes,
            source_roots,
            generated_types,
            generated_languages,
            generated_rpcs,
            generated_extras,
            dispatch_evidence,
            globals_by_name,
            bindings_by_file_name,
            files_by_dir,
            types_by_dir_short,
            types_by_file_short,
            dotted_type_names,
            import_target_memo,
            interface_method_sets,
            package_dirs_by_suffix: None,
            mod_parents,
            lookup_memo_epoch,
            workspace_trait_methods,
            external_extension_methods,
            has_generic_types,
            constrained_type_param_names,
            package_aliases_by_name,
            type_bases,
            default_method_names,
            impl_default_interfaces,
            package_layouts: None,
            dir_single_language: HashMap::default(),
            file_has_glob_imports,
            has_slash_types,
            swift_module_importers: HashMap::default(),
        };

        let (pkg_dirs, dir_langs, pkg_layouts) = if file_count >= PARALLEL_MIN_FILES {
            let idx_ref = &index;
            thread::scope(|scope| {
                let h_dirs = scope.spawn(|| idx_ref.index_package_dirs());
                let h_langs = scope.spawn(|| idx_ref.index_dir_single_languages());
                let layouts = idx_ref.index_package_layouts();
                (
                    h_dirs.join().unwrap_or_default(),
                    h_langs.join().unwrap_or_default(),
                    layouts,
                )
            })
        } else {
            (
                index.index_package_dirs(),
                index.index_dir_single_languages(),
                index.index_package_layouts(),
            )
        };
        index.package_dirs_by_suffix = Some(pkg_dirs);
        index.dir_single_language = dir_langs;
        index.package_layouts = Some(pkg_layouts);
        index.swift_module_importers = index.index_swift_module_importers();
        index.hide_unnameable_callables();
        index
    }

    /// Marks the declaration stubs whose module's source is indexed too
    /// ([`IndexedFile::shadowed_stub`]), turns their callables into signatures (no body, no
    /// declaration: neither a node nor a call target), and removes from the name lookup tables
    /// every callable no name may bind: those signatures and the callables a later definition
    /// supersedes ([`IndexedCallable::superseded_at`]). The callables stay in
    /// [`Self::callables`] and [`Self::callables_by_file`]. A function of the file set and the
    /// callables alone, so fresh and cached workspaces agree.
    fn hide_unnameable_callables(&mut self) {
        let mut any_hidden = false;
        let mut ambient_stubs = vec![false; self.files.len()];
        for idx in 0..self.files.len() {
            // A file restored from a cached symbol table keeps the mark it was saved with.
            let (shadowed, ambient_stub) = self.files.get(idx).map_or((false, false), |file| {
                let shadowed = file.shadowed_stub
                    || file
                        .stub_for
                        .iter()
                        .any(|source| self.files_by_path.contains_key(source.as_str()));
                let ambient_stub = !file.is_module && !file.stub_for.is_empty();
                (shadowed, ambient_stub)
            });
            if let Some(file) = self.files.get_mut(idx) {
                file.shadowed_stub = shadowed;
            }
            if let Some(slot) = ambient_stubs.get_mut(idx) {
                *slot = ambient_stub;
            }
            any_hidden |= shadowed || ambient_stub;
        }
        let mut hidden: HashSet<CallableId> = HashSet::default();
        for callable in &mut self.callables {
            let file_idx = callable.file_id.idx();
            let in_stub = any_hidden
                && self
                    .files
                    .get(file_idx)
                    .is_some_and(|file| file.shadowed_stub);
            let in_ambient_stub = any_hidden
                && ambient_stubs.get(file_idx).copied().unwrap_or(false)
                && !callable.has_body;
            if in_stub || in_ambient_stub {
                callable.has_body = false;
                callable.is_declaration = false;
            }
            if in_stub || in_ambient_stub || callable.superseded_at.is_some() {
                let _: bool = hidden.insert(callable.id);
            }
        }
        if hidden.is_empty() {
            return;
        }
        let keep = |cid: &CallableId| !hidden.contains(cid);
        #[expect(
            clippy::iter_over_hash_type,
            reason = "filters each entry's own id list independently"
        )]
        for ids in self.callables_by_name.values_mut() {
            ids.retain(keep);
        }
        #[expect(
            clippy::iter_over_hash_type,
            reason = "filters each entry's own id list independently"
        )]
        for ids in self.callables_by_name_owner_short.values_mut() {
            ids.retain(keep);
        }
        #[expect(
            clippy::iter_over_hash_type,
            reason = "filters each entry's own id list independently"
        )]
        for ids in self.callables_by_owner_method.values_mut() {
            ids.retain(keep);
        }
        #[expect(
            clippy::iter_over_hash_type,
            reason = "filters each entry's own id list independently"
        )]
        for ids in self.callables_by_dir.values_mut() {
            ids.retain(keep);
        }
        self.callables_by_name.retain(|_, ids| !ids.is_empty());
        self.callables_by_name_owner_short
            .retain(|_, ids| !ids.is_empty());
        self.callables_by_owner_method
            .retain(|_, ids| !ids.is_empty());
    }

    /// Patches declaration spans and inserts fresh local bindings + call sites for a set of
    /// body-only edited files whose exported surface is unchanged.
    ///
    /// Returns `false` if any file's callable/type/import/global-binding counts do not match the
    /// cached symbol table (signalling the caller to fall back to a full rebuild).
    #[expect(
        clippy::too_many_lines,
        reason = "patches spans, local bindings, and call sites for body-only edited files"
    )]
    pub fn patch_body_only_files(
        &mut self,
        patches: Vec<(FileId, ExtractedFile)>,
        include_tests: bool,
    ) -> bool {
        for (file_id, extracted) in patches {
            let file_idx = file_id.idx();
            let Some(file_entry) = self.files.get_mut(file_idx) else {
                return false;
            };
            let file_is_test = file_entry.is_test;
            if file_entry.imports.len() != extracted.hir.imports.len()
                || file_entry.mod_decls.len() != extracted.hir.mod_decls.len()
            {
                return false;
            }
            for (dst, src) in file_entry.imports.iter_mut().zip(&extracted.hir.imports) {
                dst.span = src.span;
            }
            for (dst, src) in file_entry
                .mod_decls
                .iter_mut()
                .zip(&extracted.hir.mod_decls)
            {
                if dst.include_proto != src.include_proto || dst.cfg_test != src.cfg_test {
                    // A proto package mount changes what generated names resolve to; a
                    // test-only module changes which files are test code.
                    return false;
                }
                dst.span = src.span;
            }

            // Update type spans and original field spans (preserving any trait-impl fields
            // appended by `attach_trait_impls` after the declared fields).
            let skip_file_types = file_is_test && !include_tests;
            if !skip_file_types {
                let type_ids = self
                    .types_by_file
                    .get(file_idx)
                    .cloned()
                    .unwrap_or_default();
                if type_ids.len() != extracted.hir.types.len() {
                    return false;
                }
                for (tid, src_type) in type_ids.into_iter().zip(&extracted.hir.types) {
                    let Some(dst_type) = self.types.get_mut(tid.idx()) else {
                        return false;
                    };
                    if dst_type.fields.len() < src_type.fields.len() {
                        return false;
                    }
                    let old_line = dst_type.span.start_line;
                    let new_line = src_type.span.start_line;
                    dst_type.span = src_type.span;
                    if old_line != new_line {
                        update_disambiguated_line(
                            &mut dst_type.qualified_name,
                            old_line,
                            new_line,
                            dst_type.id.idx(),
                        );
                    }
                    for (dst_field, src_field) in dst_type.fields.iter_mut().zip(&src_type.fields) {
                        dst_field.span = src_field.span;
                    }
                }
            }

            // Remap local callable indices to existing global `CallableId`s and update spans.
            let callable_ids = self
                .callables_by_file
                .get(file_idx)
                .cloned()
                .unwrap_or_default();
            let mut local_to_global: Vec<Option<CallableId>> =
                Vec::with_capacity(extracted.hir.callables.len());
            let mut cid_iter = callable_ids.iter().copied();
            for src_callable in &extracted.hir.callables {
                let callable_is_test = file_is_test || src_callable.is_test;
                if callable_is_test && !include_tests {
                    local_to_global.push(None);
                    continue;
                }
                let Some(cid) = cid_iter.next() else {
                    return false;
                };
                let Some(dst_callable) = self.callables.get_mut(cid.idx()) else {
                    return false;
                };
                let old_line = dst_callable.span.start_line;
                let new_line = src_callable.span.start_line;
                dst_callable.span = src_callable.span;
                if old_line != new_line {
                    update_disambiguated_line(
                        &mut dst_callable.qualified_name,
                        old_line,
                        new_line,
                        dst_callable.id.idx(),
                    );
                }
                local_to_global.push(Some(cid));
            }
            if cid_iter.next().is_some() {
                return false;
            }

            // Patch spans of existing global bindings in this file, and append all local bindings.
            let mut existing_global_indices: Vec<usize> = self
                .bindings_by_file_name
                .get(file_idx)
                .map_or_else(Vec::new, |map| map.values().flatten().copied().collect());
            existing_global_indices.sort_unstable();
            let mut global_cursor = 0_usize;

            for binding in extracted.hir.bindings {
                let enclosing = match binding.enclosing_callable {
                    Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                        Some(cid) => Some(cid),
                        None => continue,
                    },
                    None => None,
                };
                if enclosing.is_none() {
                    let Some(&existing_idx) = existing_global_indices.get(global_cursor) else {
                        return false;
                    };
                    global_cursor = global_cursor.saturating_add(1);
                    if let Some(dst_binding) = self.bindings.get_mut(existing_idx) {
                        dst_binding.scope_span = binding.scope_span;
                        dst_binding.span = binding.span;
                        if let Some(extra) = dst_binding.extra.as_deref_mut() {
                            extra.exclusive_with = binding.exclusive_with;
                        }
                    }
                    continue;
                }
                let binding_idx = self.bindings.len();
                if let Some(file_map) = self.bindings_by_file_name.get_mut(file_idx) {
                    push_str_map_val(file_map, binding.name.as_str(), binding_idx);
                }
                let extra = (!binding.exclusive_with.is_empty()
                    || binding.arm.is_some()
                    || !binding.bounds.is_empty())
                .then(|| {
                    Box::new(IndexedBindingExtra {
                        exclusive_with: binding.exclusive_with,
                        arm: binding.arm,
                        bounds: binding.bounds,
                    })
                });
                self.bindings.push(IndexedBinding {
                    idx: u32::try_from(binding_idx).unwrap_or(u32::MAX),
                    file_id,
                    enclosing_callable: enclosing,
                    name: binding.name,
                    source: binding.source,
                    scope_span: binding.scope_span,
                    span: binding.span,
                    possible: binding.possible,
                    extra,
                });
            }
            if global_cursor != existing_global_indices.len() {
                return false;
            }

            // Replace `calls_by_start[file_idx]` with fresh call sites for this file.
            let mut file_call_starts: Vec<(u32, usize)> =
                Vec::with_capacity(extracted.hir.calls.len());
            for call in extracted.hir.calls {
                let enclosing = match call.enclosing_callable {
                    Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                        Some(cid) => Some(cid),
                        None => continue,
                    },
                    None => None,
                };
                let start = call.span.start_byte;
                let call_idx = self.calls.len();
                file_call_starts.push((start, call_idx));
                let mut callee = call.callee;
                if call.macro_invocation && !callee.ends_with('!') {
                    callee.push('!');
                }
                let has_extra = !call.type_args.is_empty()
                    || !call.callback_args.is_empty()
                    || call.arg_labels.is_some()
                    || !call.arg_types.is_empty()
                    || !call.outer_receivers.is_empty()
                    || call.contextual_arg.is_some()
                    || call.via_trait.is_some();
                let extra = has_extra.then(|| {
                    Box::new(IndexedCallExtra {
                        type_args: call.type_args,
                        callback_args: call.callback_args,
                        arg_labels: call.arg_labels,
                        arg_types: call.arg_types,
                        outer_receivers: call.outer_receivers,
                        contextual_arg: call.contextual_arg,
                        via_trait: call.via_trait,
                    })
                });
                self.calls.push(IndexedCall {
                    file_id,
                    enclosing_callable: enclosing,
                    qualifier: call.qualifier,
                    callee,
                    is_property_access: call.is_property_access,
                    arg_count: call.arg_count,
                    qualifier_is_path: call.qualifier_is_path,
                    non_virtual: call.non_virtual,
                    constructs_this_class: call.constructs_this_class,
                    function_reference: call.function_reference,
                    runs_initializer: call.runs_initializer,
                    receiver_is_ref: call.receiver_is_ref,
                    is_field_call: call.is_field_call,
                    span: call.span,
                    extra,
                });
            }
            if file_call_starts.len() > 1 {
                file_call_starts.sort_unstable();
            }
            if let Some(slot) = self.calls_by_start.get_mut(file_idx) {
                *slot = file_call_starts;
            }
        }
        true
    }

    /// Validates whether `patches` can be applied in-place without rebuilding global symbol or
    /// type-hierarchy tables, and if so patches callable/type signatures, spans, local bindings,
    /// and call sites directly on `self` in O(edited files).
    ///
    /// Returns `None` (leaving `self` untouched) whenever any file adds/removes/renames types,
    /// callables, imports, super-types, or global bindings, or uses structural subtyping where
    /// signature edits can alter interface satisfaction.
    #[expect(
        clippy::too_many_lines,
        clippy::cognitive_complexity,
        reason = "performs non-mutating validation followed by exact in-place signature patching"
    )]
    pub fn patch_signatures_in_place(
        &mut self,
        patches: &[(FileId, ExtractedFile)],
        include_tests: bool,
    ) -> Option<InPlaceSignatureDiff> {
        if !self.generated_rpcs.is_empty() {
            return None;
        }
        // Pass 1: strict read-only validation so `self` is never partially mutated on fallback.
        for (file_id, extracted) in patches {
            let file_idx = file_id.idx();
            let file = self.files.get(file_idx)?;
            if file.subtyping != Subtyping::Nominal
                || !extracted.hir.generated.is_empty()
                || !extracted.hir.trait_impls.is_empty()
                || !extracted.hir.implementations.is_empty()
                || !extracted.hir.unconstrained_blanket_traits.is_empty()
                || !extracted.hir.stdlib_blanket_traits.is_empty()
                || file.package != extracted.hir.package
                || file.is_test != extracted.is_test
                || file.is_module != extracted.hir.is_module
                || file.os_tags != extracted.os_tags
                || file.mod_decls.len() != extracted.hir.mod_decls.len()
                || file
                    .mod_decls
                    .iter()
                    .zip(&extracted.hir.mod_decls)
                    .any(|(old, new)| old.cfg_test != new.cfg_test)
                || file.default_export_members.len() != extracted.hir.default_export_members.len()
                || file.glob_exports != extracted.hir.glob_exports
                || file.imports.len() != extracted.hir.imports.len()
            {
                return None;
            }
            for (old_imp, new_imp) in file.imports.iter().zip(&extracted.hir.imports) {
                if old_imp.path != new_imp.path
                    || old_imp.symbol != new_imp.symbol
                    || old_imp.alias != new_imp.alias
                    || old_imp.is_glob != new_imp.is_glob
                    || old_imp.is_private != new_imp.is_private
                    || old_imp.yields_to_package != new_imp.yields_to_package
                {
                    return None;
                }
            }
            let skip_file_types = file.is_test && !include_tests;
            if !skip_file_types {
                let type_ids = self.types_by_file.get(file_idx)?;
                if type_ids.len() != extracted.hir.types.len() {
                    return None;
                }
                for (&tid, new_t) in type_ids.iter().zip(&extracted.hir.types) {
                    let old_t = self.types.get(tid.idx())?;
                    if old_t.name != new_t.name
                        || old_t.kind != new_t.kind
                        || old_t.alias_target != new_t.alias_target
                        || old_t.display_name != new_t.display_name
                        || old_t.namespace != new_t.namespace
                        || old_t.methods != new_t.methods
                        || old_t.type_params != new_t.type_params
                        || old_t.fields.len() != new_t.fields.len()
                    {
                        return None;
                    }
                    let old_anon = old_t.fields.iter().filter(|field| field.name.is_none());
                    let new_anon = new_t.fields.iter().filter(|field| field.name.is_none());
                    if old_anon.clone().count() != new_anon.clone().count()
                        || old_anon
                            .zip(new_anon)
                            .any(|(left, right)| left.type_name != right.type_name)
                    {
                        return None;
                    }
                }
            }

            let callable_ids = self.callables_by_file.get(file_idx)?;
            let mut cid_iter = callable_ids.iter().copied();
            for new_c in &extracted.hir.callables {
                let callable_is_test = file.is_test || new_c.is_test;
                if callable_is_test && !include_tests {
                    continue;
                }
                let cid = cid_iter.next()?;
                let old_c = self.callables.get(cid.idx())?;
                let name_matches = if new_c.kind == CallableKind::Macro {
                    old_c
                        .name
                        .strip_suffix('!')
                        .is_some_and(|base| base == new_c.name)
                } else {
                    old_c.name == new_c.name
                };
                let new_is_decl =
                    !new_c.has_body && !new_c.is_overload_signature && new_c.owner_type.is_some();
                if !name_matches
                    || old_c.kind != new_c.kind
                    || old_c.owner_type != new_c.owner_type
                    || old_c.implements != new_c.implements
                    || old_c.has_body != new_c.has_body
                    || old_c.is_declaration != new_is_decl
                    || old_c.is_test != callable_is_test
                    || old_c.type_params != new_c.type_params
                    || old_c.superseded_at != new_c.superseded_at
                {
                    return None;
                }
            }
            if cid_iter.next().is_some() {
                return None;
            }

            // Validate global bindings match in count and name order.
            let mut existing_globals: Vec<usize> = self
                .bindings_by_file_name
                .get(file_idx)
                .map_or_else(Vec::new, |map| {
                    map.values()
                        .flatten()
                        .copied()
                        .filter(|&idx| {
                            self.bindings
                                .get(idx)
                                .is_some_and(|binding| binding.enclosing_callable.is_none())
                        })
                        .collect()
                });
            existing_globals.sort_unstable();
            let mut g_cursor = 0_usize;
            for binding in &extracted.hir.bindings {
                if binding.enclosing_callable.is_none() {
                    let &existing_idx = existing_globals.get(g_cursor)?;
                    g_cursor = g_cursor.saturating_add(1);
                    let old_b = self.bindings.get(existing_idx)?;
                    if old_b.name != binding.name {
                        return None;
                    }
                }
            }
            if g_cursor != existing_globals.len() {
                return None;
            }
        }

        // Pass 2: apply exact in-place signature & body patches and record minimal diff summary.
        let mut diff = InPlaceSignatureDiff {
            edited_file_indices: Vec::with_capacity(patches.len()),
            ..InPlaceSignatureDiff::default()
        };
        for (file_id, extracted) in patches {
            let file_idx = file_id.idx();
            diff.edited_file_indices.push(file_idx);
            let file_is_test = self.files.get(file_idx).is_some_and(|file| file.is_test);

            if let Some(file_entry) = self.files.get_mut(file_idx) {
                for (dst, src) in file_entry.imports.iter_mut().zip(&extracted.hir.imports) {
                    dst.span = src.span;
                }
                for (dst, src) in file_entry
                    .mod_decls
                    .iter_mut()
                    .zip(&extracted.hir.mod_decls)
                {
                    dst.span = src.span;
                }
            }

            let skip_file_types = file_is_test && !include_tests;
            if !skip_file_types {
                let type_ids = self
                    .types_by_file
                    .get(file_idx)
                    .cloned()
                    .unwrap_or_default();
                for (tid, src_type) in type_ids.into_iter().zip(&extracted.hir.types) {
                    if let Some(dst_type) = self.types.get_mut(tid.idx()) {
                        let fields_changed =
                            dst_type
                                .fields
                                .iter()
                                .zip(&src_type.fields)
                                .any(|(left, right)| {
                                    left.name != right.name || left.type_name != right.type_name
                                });
                        if fields_changed {
                            diff.changed_types.push(tid);
                        }
                        let old_line = dst_type.span.start_line;
                        let new_line = src_type.span.start_line;
                        dst_type.span = src_type.span;
                        if old_line != new_line {
                            update_disambiguated_line(
                                &mut dst_type.qualified_name,
                                old_line,
                                new_line,
                                dst_type.id.idx(),
                            );
                        }
                        dst_type.fields.clone_from(&src_type.fields);
                        dst_type.method_sigs.clone_from(&src_type.method_sigs);
                    }
                }
            }

            let callable_ids = self
                .callables_by_file
                .get(file_idx)
                .cloned()
                .unwrap_or_default();
            let mut local_to_global: Vec<Option<CallableId>> =
                Vec::with_capacity(extracted.hir.callables.len());
            let mut cid_iter = callable_ids.iter().copied();
            for src_c in &extracted.hir.callables {
                let callable_is_test = file_is_test || src_c.is_test;
                if callable_is_test && !include_tests {
                    local_to_global.push(None);
                    continue;
                }
                let cid = cid_iter.next()?;
                if let Some(dst_c) = self.callables.get_mut(cid.idx()) {
                    let new_param_types: Vec<String> = src_c
                        .params
                        .iter()
                        .map(|param| param.type_name.clone())
                        .collect();
                    let override_sig_changed = dst_c.param_types != new_param_types
                        || dst_c.is_static != src_c.is_static
                        || dst_c.visibility != src_c.visibility
                        || dst_c.is_final != src_c.is_final
                        || dst_c.is_virtual != src_c.is_virtual;
                    let any_sig_changed = override_sig_changed
                        || dst_c.return_types != src_c.return_types
                        || dst_c.is_property != src_c.is_property
                        || dst_c.consumes_self != src_c.consumes_self
                        || dst_c.owner_is_ref != src_c.owner_is_ref
                        || dst_c.is_c_exported != src_c.is_c_exported
                        || dst_c.c_abi_export != src_c.c_abi_export
                        || dst_c.is_variadic != src_c.is_variadic
                        || dst_c.optional_params != src_c.optional_params
                        || dst_c.param_labels != src_c.param_labels;
                    if any_sig_changed {
                        diff.changed_callables.push(cid);
                    }
                    if override_sig_changed {
                        diff.override_changed_callables.push(cid);
                    }
                    dst_c.param_types = new_param_types;
                    dst_c.return_types.clone_from(&src_c.return_types);
                    dst_c.is_property = src_c.is_property;
                    dst_c.is_static = src_c.is_static;
                    dst_c.consumes_self = src_c.consumes_self;
                    dst_c.owner_is_ref = src_c.owner_is_ref;
                    dst_c.is_c_exported = src_c.is_c_exported;
                    dst_c.c_abi_export.clone_from(&src_c.c_abi_export);
                    dst_c.visibility = src_c.visibility;
                    dst_c.is_variadic = src_c.is_variadic;
                    dst_c.optional_params = src_c.optional_params;
                    dst_c.param_labels.clone_from(&src_c.param_labels);
                    dst_c.is_final = src_c.is_final;
                    dst_c.is_virtual = src_c.is_virtual;
                    dst_c.returned_values.clone_from(&src_c.returned_values);
                    let old_line = dst_c.span.start_line;
                    let new_line = src_c.span.start_line;
                    dst_c.span = src_c.span;
                    if old_line != new_line {
                        update_disambiguated_line(
                            &mut dst_c.qualified_name,
                            old_line,
                            new_line,
                            dst_c.id.idx(),
                        );
                    }
                }
                local_to_global.push(Some(cid));
            }

            let mut existing_globals: Vec<usize> = self
                .bindings_by_file_name
                .get(file_idx)
                .map_or_else(Vec::new, |map| {
                    map.values()
                        .flatten()
                        .copied()
                        .filter(|&idx| {
                            self.bindings
                                .get(idx)
                                .is_some_and(|binding| binding.enclosing_callable.is_none())
                        })
                        .collect()
                });
            if let Some(file_map) = self.bindings_by_file_name.get_mut(file_idx) {
                #[expect(
                    clippy::iter_over_hash_type,
                    reason = "retains global bindings per name independently without order dependence"
                )]
                for list in file_map.values_mut() {
                    list.retain(|&idx| {
                        self.bindings
                            .get(idx)
                            .is_some_and(|binding| binding.enclosing_callable.is_none())
                    });
                }
                file_map.retain(|_, list| !list.is_empty());
            }
            existing_globals.sort_unstable();
            let mut global_cursor = 0_usize;

            for binding in &extracted.hir.bindings {
                let enclosing = match binding.enclosing_callable {
                    Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                        Some(cid) => Some(cid),
                        None => continue,
                    },
                    None => None,
                };
                if enclosing.is_none() {
                    let &existing_idx = existing_globals.get(global_cursor)?;
                    global_cursor = global_cursor.saturating_add(1);
                    if let Some(dst_b) = self.bindings.get_mut(existing_idx) {
                        if dst_b.source != binding.source {
                            diff.changed_global_names.push(dst_b.name.clone());
                            dst_b.source = binding.source.clone();
                        }
                        dst_b.scope_span = binding.scope_span;
                        dst_b.span = binding.span;
                        dst_b.possible = binding.possible;
                        dst_b.extra = (!binding.exclusive_with.is_empty()
                            || binding.arm.is_some()
                            || !binding.bounds.is_empty())
                        .then(|| {
                            Box::new(IndexedBindingExtra {
                                exclusive_with: binding.exclusive_with.clone(),
                                arm: binding.arm,
                                bounds: binding.bounds.clone(),
                            })
                        });
                    }
                    continue;
                }
                let binding_idx = self.bindings.len();
                if let Some(file_map) = self.bindings_by_file_name.get_mut(file_idx) {
                    push_str_map_val(file_map, binding.name.as_str(), binding_idx);
                }
                let extra = (!binding.exclusive_with.is_empty()
                    || binding.arm.is_some()
                    || !binding.bounds.is_empty())
                .then(|| {
                    Box::new(IndexedBindingExtra {
                        exclusive_with: binding.exclusive_with.clone(),
                        arm: binding.arm,
                        bounds: binding.bounds.clone(),
                    })
                });
                self.bindings.push(IndexedBinding {
                    idx: u32::try_from(binding_idx).unwrap_or(u32::MAX),
                    file_id: *file_id,
                    enclosing_callable: enclosing,
                    name: binding.name.clone(),
                    source: binding.source.clone(),
                    scope_span: binding.scope_span,
                    span: binding.span,
                    possible: binding.possible,
                    extra,
                });
            }

            let mut file_call_starts: Vec<(u32, usize)> =
                Vec::with_capacity(extracted.hir.calls.len());
            for call in &extracted.hir.calls {
                let enclosing = match call.enclosing_callable {
                    Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                        Some(cid) => Some(cid),
                        None => continue,
                    },
                    None => None,
                };
                let start = call.span.start_byte;
                let call_idx = self.calls.len();
                file_call_starts.push((start, call_idx));
                let mut callee = call.callee.clone();
                if call.macro_invocation && !callee.ends_with('!') {
                    callee.push('!');
                }
                let has_extra = !call.type_args.is_empty()
                    || !call.callback_args.is_empty()
                    || call.arg_labels.is_some()
                    || !call.arg_types.is_empty()
                    || !call.outer_receivers.is_empty()
                    || call.contextual_arg.is_some()
                    || call.via_trait.is_some();
                let extra = has_extra.then(|| {
                    Box::new(IndexedCallExtra {
                        type_args: call.type_args.clone(),
                        callback_args: call.callback_args.clone(),
                        arg_labels: call.arg_labels.clone(),
                        arg_types: call.arg_types.clone(),
                        outer_receivers: call.outer_receivers.clone(),
                        contextual_arg: call.contextual_arg,
                        via_trait: call.via_trait.clone(),
                    })
                });
                self.calls.push(IndexedCall {
                    file_id: *file_id,
                    enclosing_callable: enclosing,
                    qualifier: call.qualifier.clone(),
                    callee,
                    is_property_access: call.is_property_access,
                    arg_count: call.arg_count,
                    qualifier_is_path: call.qualifier_is_path,
                    non_virtual: call.non_virtual,
                    constructs_this_class: call.constructs_this_class,
                    function_reference: call.function_reference,
                    runs_initializer: call.runs_initializer,
                    receiver_is_ref: call.receiver_is_ref,
                    is_field_call: call.is_field_call,
                    span: call.span,
                    extra,
                });
            }
            if file_call_starts.len() > 1 {
                file_call_starts.sort_unstable();
            }
            if let Some(slot) = self.calls_by_start.get_mut(file_idx) {
                *slot = file_call_starts;
            }
        }

        self.lookup_memo_epoch = LOOKUP_MEMO_EPOCH
            .fetch_add(1, Ordering::Relaxed)
            .saturating_add(1);
        Some(diff)
    }

    /// Lazily hydrates local bindings and call sites into a skeleton [`Workspace`] for a set of
    /// demand-driven dirty files (`(FileId, ExtractedFile)`).
    ///
    /// Files whose call sites are already populated in `self.calls_by_start` are skipped.
    /// Global bindings are assumed to already exist from the declaration skeleton.
    /// Returns `false` if any file's callable count does not match the skeleton.
    #[expect(
        clippy::too_many_lines,
        reason = "hydrates local bindings, call sites, and per-file lookup indices for dirty files"
    )]
    pub fn hydrate_file_bodies(
        &mut self,
        bodies: Vec<(FileId, ExtractedFile)>,
        include_tests: bool,
    ) -> bool {
        for (file_id, extracted) in bodies {
            let file_idx = file_id.idx();
            let Some(file_entry) = self.files.get(file_idx) else {
                return false;
            };
            if self
                .calls_by_start
                .get(file_idx)
                .is_some_and(|starts| !starts.is_empty())
            {
                continue;
            }
            let file_is_test = file_entry.is_test;
            let callable_ids = self
                .callables_by_file
                .get(file_idx)
                .cloned()
                .unwrap_or_default();
            let mut local_to_global: Vec<Option<CallableId>> =
                Vec::with_capacity(extracted.hir.callables.len());
            let mut cid_iter = callable_ids.iter().copied();
            for src_callable in &extracted.hir.callables {
                let callable_is_test = file_is_test || src_callable.is_test;
                if callable_is_test && !include_tests {
                    local_to_global.push(None);
                    continue;
                }
                let Some(cid) = cid_iter.next() else {
                    return false;
                };
                local_to_global.push(Some(cid));
            }
            if cid_iter.next().is_some() {
                return false;
            }

            // Append ONLY local bindings (global bindings are already indexed in the skeleton).
            for binding in extracted.hir.bindings {
                let Some(local_idx) = binding.enclosing_callable else {
                    continue;
                };
                let Some(cid) = local_to_global.get(local_idx).copied().flatten() else {
                    continue;
                };
                let binding_idx = self.bindings.len();
                if let Some(file_map) = self.bindings_by_file_name.get_mut(file_idx) {
                    push_str_map_val(file_map, binding.name.as_str(), binding_idx);
                }
                let extra = (!binding.exclusive_with.is_empty()
                    || binding.arm.is_some()
                    || !binding.bounds.is_empty())
                .then(|| {
                    Box::new(IndexedBindingExtra {
                        exclusive_with: binding.exclusive_with,
                        arm: binding.arm,
                        bounds: binding.bounds,
                    })
                });
                self.bindings.push(IndexedBinding {
                    idx: u32::try_from(binding_idx).unwrap_or(u32::MAX),
                    file_id,
                    enclosing_callable: Some(cid),
                    name: binding.name,
                    source: binding.source,
                    scope_span: binding.scope_span,
                    span: binding.span,
                    possible: binding.possible,
                    extra,
                });
            }

            // Append call sites and populate `calls_by_start[file_idx]`.
            let mut file_call_starts: Vec<(u32, usize)> =
                Vec::with_capacity(extracted.hir.calls.len());
            for call in extracted.hir.calls {
                let enclosing = match call.enclosing_callable {
                    Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                        Some(cid) => Some(cid),
                        None => continue,
                    },
                    None => None,
                };
                let start = call.span.start_byte;
                let call_idx = self.calls.len();
                file_call_starts.push((start, call_idx));
                let mut callee = call.callee;
                if call.macro_invocation && !callee.ends_with('!') {
                    callee.push('!');
                }
                let has_extra = !call.type_args.is_empty()
                    || !call.callback_args.is_empty()
                    || call.arg_labels.is_some()
                    || !call.arg_types.is_empty()
                    || !call.outer_receivers.is_empty()
                    || call.contextual_arg.is_some()
                    || call.via_trait.is_some();
                let extra = has_extra.then(|| {
                    Box::new(IndexedCallExtra {
                        type_args: call.type_args,
                        callback_args: call.callback_args,
                        arg_labels: call.arg_labels,
                        arg_types: call.arg_types,
                        outer_receivers: call.outer_receivers,
                        contextual_arg: call.contextual_arg,
                        via_trait: call.via_trait,
                    })
                });
                self.calls.push(IndexedCall {
                    file_id,
                    enclosing_callable: enclosing,
                    qualifier: call.qualifier,
                    callee,
                    is_property_access: call.is_property_access,
                    arg_count: call.arg_count,
                    qualifier_is_path: call.qualifier_is_path,
                    non_virtual: call.non_virtual,
                    constructs_this_class: call.constructs_this_class,
                    function_reference: call.function_reference,
                    runs_initializer: call.runs_initializer,
                    receiver_is_ref: call.receiver_is_ref,
                    is_field_call: call.is_field_call,
                    span: call.span,
                    extra,
                });
            }
            if file_call_starts.len() > 1 {
                file_call_starts.sort_unstable();
            }
            if let Some(slot) = self.calls_by_start.get_mut(file_idx) {
                *slot = file_call_starts;
            }
        }
        true
    }

    /// Releases all call sites from this [`Workspace`], keeping the declaration skeleton intact.
    pub fn release_call_bodies(&mut self) {
        self.calls = Vec::new();
        for starts in &mut self.calls_by_start {
            starts.clear();
            starts.shrink_to_fit();
        }
    }

    /// Releases call sites and hydrated local bindings for `dirty_files` (in `O(dirty_files)`),
    /// leaving all global bindings and declaration-skeleton tables intact for subsequent in-place
    /// incremental edits.
    pub fn release_hydrated_bodies(&mut self, dirty_files: &[usize]) {
        self.calls = Vec::new();
        for &fidx in dirty_files {
            if let Some(starts) = self.calls_by_start.get_mut(fidx) {
                starts.clear();
            }
            if let Some(file_map) = self.bindings_by_file_name.get_mut(fidx) {
                #[expect(
                    clippy::iter_over_hash_type,
                    reason = "retains global bindings per name independently without order dependence"
                )]
                for list in file_map.values_mut() {
                    list.retain(|&idx| {
                        self.bindings
                            .get(idx)
                            .is_some_and(|binding| binding.enclosing_callable.is_none())
                    });
                }
                file_map.retain(|_, list| !list.is_empty());
            }
        }
        // Trim any trailing local bindings appended during this revision.
        while self
            .bindings
            .last()
            .is_some_and(|binding| binding.enclosing_callable.is_some())
        {
            drop(self.bindings.pop());
        }
    }

    /// Resolves trait names from [`hir::File::unconstrained_blanket_traits`] into
    /// [`Self::unconstrained_blanket_traits`].
    fn resolve_unconstrained_blanket_traits(&mut self, entries: &[(FileId, String)]) {
        for (file_id, trait_name) in entries {
            if let TypeLookup::Found(ids) = self.lookup_type(*file_id, trait_name) {
                for id in ids {
                    if self
                        .types
                        .get(id.idx())
                        .is_some_and(|decl| decl.kind == TypeKind::Interface)
                    {
                        let _: bool = self.unconstrained_blanket_traits.insert(id);
                    }
                }
            }
        }
    }

    /// Resolves `(stdlib_bound, trait_name)` pairs from [`hir::File::stdlib_blanket_traits`]
    /// into [`Self::stdlib_blanket_traits`].
    fn resolve_stdlib_blanket_traits(&mut self, entries: &[(FileId, String, String)]) {
        for (file_id, bound, trait_name) in entries {
            if let TypeLookup::Found(ids) = self.lookup_type(*file_id, trait_name) {
                let list = self.stdlib_blanket_traits.entry(bound.clone()).or_default();
                for id in ids {
                    if self
                        .types
                        .get(id.idx())
                        .is_some_and(|decl| decl.kind == TypeKind::Interface)
                        && !list.contains(&id)
                    {
                        list.push(id);
                    }
                }
            }
        }
    }

    /// Precomputes [`Self::constrained_type_param_names`] across all types and callables.
    fn precompute_constrained_type_param_names(&mut self) {
        let mut names: HashSet<String> = HashSet::default();
        for decl in &self.types {
            for tp in &decl.type_params {
                if type_param_constraint(tp).is_some() {
                    let name = type_param_name(tp);
                    if !names.contains(name) {
                        let _: bool = names.insert(name.to_owned());
                    }
                }
            }
        }
        for callable in &self.callables {
            for tp in &callable.type_params {
                if type_param_constraint(tp).is_some() {
                    let name = type_param_name(tp);
                    if !names.contains(name) {
                        let _: bool = names.insert(name.to_owned());
                    }
                }
            }
        }
        self.constrained_type_param_names = names;
    }

    /// Precomputes [`Self::default_method_names`] and [`Self::impl_default_interfaces`] from
    /// [`Self::interface_impl_ids`] so [`Self::inherited_defaults`] runs in O(1) on misses and
    /// only visits interfaces that `ids` actually implement.
    fn precompute_inherited_defaults(&mut self) {
        let mut default_method_names: HashSet<SymId> = HashSet::default();
        let mut impl_default_interfaces: Vec<Vec<TypeId>> = vec![Vec::new(); self.types.len()];
        #[expect(
            clippy::iter_over_hash_type,
            reason = "results are deduplicated and sorted on query in inherited_defaults"
        )]
        for (&iface, impls) in &self.interface_impl_ids {
            let mut has_default = false;
            if let Some(methods) = self.methods_of_type.get(iface.idx()) {
                for &sym in methods {
                    if self.type_methods.get(&(iface, sym)).is_some_and(|cids| {
                        cids.iter().any(|cid| {
                            self.callables
                                .get(cid.idx())
                                .is_some_and(|callable| callable.has_body && !callable.is_static)
                        })
                    }) {
                        has_default = true;
                        let _: bool = default_method_names.insert(sym);
                    }
                }
            }
            if has_default {
                for &impl_type in impls {
                    if let Some(slot) = impl_default_interfaces.get_mut(impl_type.idx()) {
                        slot.push(iface);
                    }
                }
            }
        }
        self.default_method_names = default_method_names;
        self.impl_default_interfaces = impl_default_interfaces;
    }

    /// Precomputes [`Self::workspace_trait_methods`] and [`Self::external_extension_methods`]
    /// once per built workspace so call resolution answers both in O(1).
    fn precompute_external_method_sets(&mut self) {
        fn short(type_name: &str) -> &str {
            let bare = type_name.split('<').next().unwrap_or(type_name);
            bare.rsplit(['/', '$', '.', ':'])
                .next()
                .unwrap_or(bare)
                .trim_start_matches(['&', '*', '['])
        }
        let mut foreign_impl_methods: HashSet<(&str, &str)> = HashSet::default();
        let mut seen_traits: HashSet<&str> = HashSet::default();
        let mut candidate_traits: Vec<&str> = Vec::new();
        for callable in &self.callables {
            if let Some(implemented) = callable.implements.as_deref()
                && callable
                    .owner_type
                    .as_deref()
                    .is_some_and(|owner| self.types_short_named(short(owner)).is_none())
            {
                let trait_short = short(implemented);
                let _: bool = foreign_impl_methods.insert((trait_short, callable.name.as_str()));
                if seen_traits.insert(trait_short) {
                    candidate_traits.push(trait_short);
                }
            }
        }
        let mut foreign_impl_traits: HashSet<&str> = HashSet::default();
        for trait_short in candidate_traits {
            let has_iface_method = self
                .types_short_named(trait_short)
                .into_iter()
                .flatten()
                .filter_map(|id| self.types.get(id.idx()))
                .filter(|ty| matches!(ty.kind, TypeKind::Interface))
                .any(|ty| {
                    ty.methods.iter().any(|method| {
                        foreign_impl_methods.contains(&(trait_short, method.as_str()))
                    })
                });
            if has_iface_method {
                let _: bool = foreign_impl_traits.insert(trait_short);
            }
        }
        let mut workspace_trait_methods: HashSet<SymId> = HashSet::default();
        if !foreign_impl_traits.is_empty() {
            for callable in &self.callables {
                let matches_trait = callable
                    .owner_type
                    .as_deref()
                    .is_some_and(|owner| foreign_impl_traits.contains(short(owner)))
                    || callable.implements.as_deref().is_some_and(|implemented| {
                        foreign_impl_traits.contains(short(implemented))
                    });
                if matches_trait && let Some(sym) = self.interner.get(&callable.name) {
                    let _: bool = workspace_trait_methods.insert(sym);
                }
            }
        }
        let partial_sets = parallel_map_chunks(&self.callables, PARALLEL_MIN_ITEMS, |_, chunk| {
            self.collect_external_extension_methods(chunk)
        });
        let mut external_extension_methods: HashSet<SymId> = HashSet::default();
        for part in partial_sets {
            external_extension_methods.extend(part);
        }
        self.workspace_trait_methods = workspace_trait_methods;
        self.external_extension_methods = external_extension_methods;
    }

    /// Collects external extension method names over a slice of callables.
    fn collect_external_extension_methods(&self, callables: &[IndexedCallable]) -> HashSet<SymId> {
        let mut external_extension_methods: HashSet<SymId> = HashSet::default();
        for callable in callables {
            let Some(owner) = callable.owner_type.as_deref() else {
                continue;
            };
            let Some(sym) = self.interner.get(&callable.name) else {
                continue;
            };
            if external_extension_methods.contains(&sym) {
                continue;
            }
            let owner_short = owner.rsplit(['/', '$', '.', ':']).next().unwrap_or(owner);
            // `NodeInstance$1`: an anonymous class, declared in the workspace.
            if !owner_short.chars().all(|ch| ch.is_ascii_digit())
                && self.types_short_named(owner_short).is_none()
                && !matches!(
                    self.lookup_type(callable.file_id, owner),
                    TypeLookup::Found(found) if !found.is_empty()
                )
            {
                let _: bool = external_extension_methods.insert(sym);
            }
        }
        external_extension_methods
    }

    /// Marks as test code the files, types, and callables of every file that is only reached
    /// through test-only module declarations ([`hir::ModDecl::cfg_test`],
    /// `#[cfg(test)] mod name;`), and of the files of the out-of-line modules such a file
    /// declares in turn. A file some declaration compiles outside tests is left alone.
    ///
    /// When `!include_tests`, strips all excluded declarations from the workspace tables and
    /// returns the per-file exclusion mask so post-ingest side tables skip those files too.
    fn mark_cfg_test_modules(&mut self, include_tests: bool) -> Option<Vec<bool>> {
        let mut marked = vec![false; self.files.len()];
        loop {
            let mut changed = false;
            for (child, parents) in self.mod_parents.iter().enumerate() {
                if parents.is_empty() || marked.get(child).copied().unwrap_or(true) {
                    continue;
                }
                let test_only = parents.iter().all(|&(parent, at)| {
                    marked.get(parent.idx()).copied().unwrap_or(false)
                        || self.files.get(parent.idx()).is_some_and(|file| {
                            file.is_test || file.mod_decls.get(at).is_some_and(|decl| decl.cfg_test)
                        })
                });
                if test_only && let Some(slot) = marked.get_mut(child) {
                    *slot = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if !marked.iter().any(|&flag| flag) {
            return None;
        }
        for (file_idx, &is_marked) in marked.iter().enumerate() {
            if !is_marked {
                continue;
            }
            if let Some(file) = self.files.get_mut(file_idx) {
                file.is_test = true;
            }
            if let Some(tids) = self.types_by_file.get(file_idx) {
                for tid in tids {
                    if let Some(decl) = self.types.get_mut(tid.idx()) {
                        decl.is_test = true;
                    }
                }
            }
            if let Some(cids) = self.callables_by_file.get(file_idx) {
                for cid in cids {
                    if let Some(callable) = self.callables.get_mut(cid.idx()) {
                        callable.is_test = true;
                    }
                }
            }
        }
        if include_tests {
            return None;
        }
        self.strip_excluded_test_decls(&marked);
        Some(marked)
    }

    /// Removes types, callables, bindings, and call sites belonging to `excluded` files
    /// (`cfg(test)`-only modules under `--exclude-tests`), compacting IDs and remapping
    /// pre-finalize lookup tables in place.
    #[expect(
        clippy::too_many_lines,
        clippy::cognitive_complexity,
        reason = "compacts entity tables and remaps all pre-finalize indices in one pass"
    )]
    fn strip_excluded_test_decls(&mut self, excluded: &[bool]) {
        let is_excluded = |fid: FileId| excluded.get(fid.idx()).copied().unwrap_or(false);

        let mut type_remap: Vec<Option<TypeId>> = vec![None; self.types.len()];
        let mut kept_types = Vec::with_capacity(self.types.len());
        let mut kept_dotted = Vec::with_capacity(self.dotted_type_names.len());
        let mut has_slash = false;
        for (old_idx, (mut decl, dotted)) in mem::take(&mut self.types)
            .into_iter()
            .zip(mem::take(&mut self.dotted_type_names))
            .enumerate()
        {
            if is_excluded(decl.file_id) {
                continue;
            }
            let new_id = TypeId(to_u32(kept_types.len()));
            decl.id = new_id;
            has_slash |= decl.name.contains('/');
            if let Some(slot) = type_remap.get_mut(old_idx) {
                *slot = Some(new_id);
            }
            kept_types.push(decl);
            kept_dotted.push(dotted);
        }
        self.types = kept_types;
        self.dotted_type_names = kept_dotted;
        self.has_slash_types = has_slash;

        let remap_type_ids = |ids: &mut Vec<TypeId>| {
            let mut write = 0_usize;
            for read in 0..ids.len() {
                if let Some(&old_id) = ids.get(read)
                    && let Some(new_id) = type_remap.get(old_id.idx()).copied().flatten()
                {
                    if let Some(slot) = ids.get_mut(write) {
                        *slot = new_id;
                    }
                    write = write.saturating_add(1);
                }
            }
            ids.truncate(write);
        };
        for (f_idx, ids) in self.types_by_file.iter_mut().enumerate() {
            if excluded.get(f_idx).copied().unwrap_or(false) {
                ids.clear();
            } else {
                remap_type_ids(ids);
            }
        }
        for (f_idx, map) in self.types_by_file_short.iter_mut().enumerate() {
            if excluded.get(f_idx).copied().unwrap_or(false) {
                map.clear();
            } else {
                #[expect(
                    clippy::iter_over_hash_type,
                    reason = "remaps each bucket's own TypeId slice independently"
                )]
                for ids in map.values_mut() {
                    remap_type_ids(ids);
                }
                map.retain(|_, ids| !ids.is_empty());
            }
        }
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each bucket's own TypeId slice independently"
        )]
        for ids in self.types_by_name.values_mut() {
            remap_type_ids(ids);
        }
        self.types_by_name.retain(|_, ids| !ids.is_empty());
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each bucket's own TypeId slice independently"
        )]
        for ids in self.types_by_short_name.values_mut() {
            remap_type_ids(ids);
        }
        self.types_by_short_name.retain(|_, ids| !ids.is_empty());
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each bucket's own TypeId slice independently"
        )]
        for ids in self.types_by_dir.values_mut() {
            remap_type_ids(ids);
        }
        self.types_by_dir.retain(|_, ids| !ids.is_empty());
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each bucket's own TypeId slice independently"
        )]
        for inner in self.types_by_dir_short.values_mut() {
            #[expect(
                clippy::iter_over_hash_type,
                reason = "remaps each bucket's own TypeId slice independently"
            )]
            for ids in inner.values_mut() {
                remap_type_ids(ids);
            }
            inner.retain(|_, ids| !ids.is_empty());
        }
        self.types_by_dir_short.retain(|_, inner| !inner.is_empty());

        let mut callable_remap: Vec<Option<CallableId>> = vec![None; self.callables.len()];
        let mut kept_callables = Vec::with_capacity(self.callables.len());
        for (old_idx, mut callable) in mem::take(&mut self.callables).into_iter().enumerate() {
            if is_excluded(callable.file_id) {
                continue;
            }
            let new_id = CallableId(to_u32(kept_callables.len()));
            callable.id = new_id;
            if let Some(slot) = callable_remap.get_mut(old_idx) {
                *slot = Some(new_id);
            }
            kept_callables.push(callable);
        }
        self.callables = kept_callables;

        let remap_callable_ids = |ids: &mut Vec<CallableId>| {
            let mut write = 0_usize;
            for read in 0..ids.len() {
                if let Some(&old_id) = ids.get(read)
                    && let Some(new_id) = callable_remap.get(old_id.idx()).copied().flatten()
                {
                    if let Some(slot) = ids.get_mut(write) {
                        *slot = new_id;
                    }
                    write = write.saturating_add(1);
                }
            }
            ids.truncate(write);
        };
        for (f_idx, ids) in self.callables_by_file.iter_mut().enumerate() {
            if excluded.get(f_idx).copied().unwrap_or(false) {
                ids.clear();
            } else {
                remap_callable_ids(ids);
            }
        }
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each bucket's own CallableId slice independently"
        )]
        for ids in self.callables_by_name.values_mut() {
            remap_callable_ids(ids);
        }
        self.callables_by_name.retain(|_, ids| !ids.is_empty());
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each bucket's own CallableId slice independently"
        )]
        for ids in self.callables_by_name_owner_short.values_mut() {
            remap_callable_ids(ids);
        }
        self.callables_by_name_owner_short
            .retain(|_, ids| !ids.is_empty());
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each bucket's own CallableId slice independently"
        )]
        for ids in self.callables_by_dir.values_mut() {
            remap_callable_ids(ids);
        }
        self.callables_by_dir.retain(|_, ids| !ids.is_empty());
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each bucket's own CallableId slice independently"
        )]
        for ids in self.callables_by_owner_method.values_mut() {
            remap_callable_ids(ids);
        }
        self.callables_by_owner_method
            .retain(|_, ids| !ids.is_empty());

        let mut binding_remap: Vec<Option<usize>> = vec![None; self.bindings.len()];
        let mut kept_bindings = Vec::with_capacity(self.bindings.len());
        for (old_idx, mut binding) in mem::take(&mut self.bindings).into_iter().enumerate() {
            if is_excluded(binding.file_id) {
                continue;
            }
            if let Some(old_cid) = binding.enclosing_callable {
                let Some(new_cid) = callable_remap.get(old_cid.idx()).copied().flatten() else {
                    continue;
                };
                binding.enclosing_callable = Some(new_cid);
            }
            let new_idx = kept_bindings.len();
            binding.idx = to_u32(new_idx);
            if let Some(slot) = binding_remap.get_mut(old_idx) {
                *slot = Some(new_idx);
            }
            kept_bindings.push(binding);
        }
        self.bindings = kept_bindings;

        let remap_usize = |ids: &mut Vec<usize>, table: &[Option<usize>]| {
            let mut write = 0_usize;
            for read in 0..ids.len() {
                if let Some(&old_idx) = ids.get(read)
                    && let Some(new_idx) = table.get(old_idx).copied().flatten()
                {
                    if let Some(slot) = ids.get_mut(write) {
                        *slot = new_idx;
                    }
                    write = write.saturating_add(1);
                }
            }
            ids.truncate(write);
        };
        for (f_idx, map) in self.bindings_by_file_name.iter_mut().enumerate() {
            if excluded.get(f_idx).copied().unwrap_or(false) {
                map.clear();
            } else {
                #[expect(
                    clippy::iter_over_hash_type,
                    reason = "remaps each binding bucket independently"
                )]
                for idxs in map.values_mut() {
                    remap_usize(idxs, &binding_remap);
                }
                map.retain(|_, idxs| !idxs.is_empty());
            }
        }
        #[expect(
            clippy::iter_over_hash_type,
            reason = "remaps each global binding bucket independently"
        )]
        for idxs in self.globals_by_name.values_mut() {
            remap_usize(idxs, &binding_remap);
        }
        self.globals_by_name.retain(|_, idxs| !idxs.is_empty());

        let mut call_remap: Vec<Option<usize>> = vec![None; self.calls.len()];
        let mut kept_calls = Vec::with_capacity(self.calls.len());
        for (old_idx, mut call) in mem::take(&mut self.calls).into_iter().enumerate() {
            if is_excluded(call.file_id) {
                continue;
            }
            if let Some(old_cid) = call.enclosing_callable {
                let Some(new_cid) = callable_remap.get(old_cid.idx()).copied().flatten() else {
                    continue;
                };
                call.enclosing_callable = Some(new_cid);
            }
            let new_idx = kept_calls.len();
            if let Some(slot) = call_remap.get_mut(old_idx) {
                *slot = Some(new_idx);
            }
            kept_calls.push(call);
        }
        self.calls = kept_calls;
        for (f_idx, starts) in self.calls_by_start.iter_mut().enumerate() {
            if excluded.get(f_idx).copied().unwrap_or(false) {
                starts.clear();
            } else {
                let mut write = 0_usize;
                for read in 0..starts.len() {
                    if let Some(&(byte, old_idx)) = starts.get(read)
                        && let Some(new_idx) = call_remap.get(old_idx).copied().flatten()
                    {
                        if let Some(slot) = starts.get_mut(write) {
                            *slot = (byte, new_idx);
                        }
                        write = write.saturating_add(1);
                    }
                }
                starts.truncate(write);
            }
        }
    }

    /// Binds each out-of-line `mod` item to its file ([`IndexedFile::mod_files`]): the one
    /// indexed file among its candidates, else none (several, as with a `foo.rs` beside a
    /// `foo/mod.rs`, are not a module Rust would compile).
    fn bind_mod_files(&mut self) {
        self.mod_parents = vec![Vec::new(); self.files.len()];
        for file in &mut self.files {
            let candidates = mem::take(&mut file.mod_candidates);
            file.mod_files = file
                .mod_decls
                .iter()
                .enumerate()
                .map(|(at, _)| {
                    let mut found = candidates
                        .get(at)
                        .into_iter()
                        .flatten()
                        .filter_map(|path| self.files_by_path.get(path.as_str()).copied());
                    let first = found.next();
                    first.filter(|_| found.next().is_none())
                })
                .collect();
            for (at, mod_file) in file.mod_files.iter().enumerate() {
                if let Some(child) = *mod_file
                    && let Some(slot) = self.mod_parents.get_mut(child.idx())
                {
                    slot.push((file.id, at));
                }
            }
        }
    }

    /// Adds each `impl Trait for Type` made away from `Type`'s declaration as an embedded
    /// field of that declaration, as if declared there. Only when the impl's file names
    /// `Type` and `Trait` by scope ([`Self::scoped_type`]) as workspace non-trait type(s)
    /// and one workspace interface, and a spelling of the trait resolves to that same
    /// interface from `Type`'s own file; otherwise nothing.
    fn attach_trait_impls(&mut self, impls: &[(FileId, hir::TraitImpl)]) {
        let added_chunks = parallel_map_chunks(impls, PARALLEL_MIN_ITEMS, |_, chunk| {
            self.resolve_trait_impl_chunk(chunk)
        });
        for chunk in added_chunks {
            for (owner, field) in chunk {
                if let Some(decl) = self.types.get_mut(owner.idx()) {
                    decl.fields.push(field);
                }
            }
        }
    }

    /// Resolves a slice of [`hir::TraitImpl`]s into `(owner, embedded_field)` additions in order.
    fn resolve_trait_impl_chunk(
        &self,
        impls: &[(FileId, hir::TraitImpl)],
    ) -> Vec<(TypeId, hir::Field)> {
        let mut added: Vec<(TypeId, hir::Field)> = Vec::new();
        for (file_id, trait_impl) in impls {
            let owners = self.scoped_impl_owners(*file_id, &trait_impl.owner);
            let Some(supertype) = self.scoped_type(*file_id, &trait_impl.supertype) else {
                // A conformance to a generated server base made in an extension (Swift
                // `extension Provider: Foo_BarAsyncProvider` beside `Provider`'s own file)
                // is the same declaration made at the type: the base is no workspace type,
                // so it is carried by its written name, which the owner's file must read
                // as that same generated name.
                let role = hir::GeneratedRole::Server;
                let services = self.lookup_generated_as(*file_id, &trait_impl.supertype, role);
                if services.is_empty() {
                    continue;
                }
                for owner in owners {
                    let Some(owner_decl) = self.types.get(owner.idx()) else {
                        continue;
                    };
                    let declared = owner_decl.fields.iter().any(|field| {
                        field.name.is_none() && field.type_name == trait_impl.supertype
                    });
                    let same_from_owner =
                        self.lookup_generated_as(owner_decl.file_id, &trait_impl.supertype, role)
                            == services;
                    if owner_decl.kind != TypeKind::Interface && !declared && same_from_owner {
                        let base = trait_impl.supertype.clone();
                        added.push((owner, hir::Field::new(None, base, trait_impl.span)));
                    }
                }
                continue;
            };
            let Some(trait_decl) = self.types.get(supertype.idx()) else {
                continue;
            };
            // `impl Trait for dyn Other` is on a trait object, not on `Other`'s implementors.
            if trait_decl.kind != TypeKind::Interface {
                continue;
            }
            for owner in owners {
                let Some(owner_decl) = self.types.get(owner.idx()) else {
                    continue;
                };
                if owner_decl.kind == TypeKind::Interface || owner == supertype {
                    continue;
                }
                let resolves_from_owner = |spelling: &str| {
                    matches!(
                        self.lookup_type(owner_decl.file_id, spelling),
                        TypeLookup::Found(found) if found.as_slice() == [supertype]
                    )
                };
                let already = owner_decl
                    .fields
                    .iter()
                    .any(|field| field.name.is_none() && resolves_from_owner(&field.type_name));
                if already {
                    continue;
                }
                let spelling = if resolves_from_owner(&trait_impl.supertype) {
                    Some(trait_impl.supertype.clone())
                } else {
                    self.files
                        .get(trait_decl.file_id.idx())
                        .map(|file| {
                            format!(
                                "{}::{}",
                                file_stem(&file.rel_path),
                                trait_decl.name.replace('.', "::")
                            )
                        })
                        .filter(|candidate| resolves_from_owner(candidate))
                };
                if let Some(chosen) = spelling {
                    added.push((owner, hir::Field::new(None, chosen, trait_impl.span)));
                }
            }
        }
        added
    }

    /// Returns the workspace non-interface owner type(s) `text` names in `file_id` for a
    /// [`hir::TraitImpl`]: [`Self::scoped_type`] in the common single-declaration case, plus
    /// same-module duplicate declarations (e.g. synthesized stdlib extensions in two files of
    /// one Swift module) in module-scoped languages.
    fn scoped_impl_owners(&self, file_id: FileId, text: &str) -> Vec<TypeId> {
        if let Some(single) = self.scoped_type(file_id, text) {
            return vec![single];
        }
        let dir_visible = self
            .files
            .get(file_id.idx())
            .is_some_and(|file| file.dir_visible);
        if !dir_visible {
            return Vec::new();
        }
        let TypeLookup::Found(found) = self.lookup_type(file_id, text) else {
            return Vec::new();
        };
        let path = clean_type_path(text);
        found
            .into_iter()
            .filter(|id| {
                self.types.get(id.idx()).is_some_and(|decl| {
                    decl.kind != TypeKind::Interface
                        && decl.name == path
                        && self.dir_visible_type_in_scope(file_id, decl.file_id)
                })
            })
            .collect()
    }

    /// Whether `decl_file_id` is in the same module, same directory, or an imported
    /// module/file of `file_id` for a module-scoped language (`dir_visible == true`).
    fn dir_visible_type_in_scope(&self, file_id: FileId, decl_file_id: FileId) -> bool {
        let Some((src, dst)) = self
            .files
            .get(file_id.idx())
            .zip(self.files.get(decl_file_id.idx()))
        else {
            return false;
        };
        if !src.dir_visible || src.language_id != dst.language_id {
            return false;
        }
        if src.module == dst.module || src.dir_path == dst.dir_path {
            return true;
        }
        (0..src.imports.len()).any(|idx| match self.import_target_cow(file_id, idx).as_ref() {
            ImportTarget::Dir(dir) => dst.module == *dir || dst.dir_path == *dir,
            ImportTarget::File(target) => *target == decl_file_id,
            ImportTarget::External => false,
        })
    }

    /// The one workspace type `text` names in `file_id` by scoping alone: declared in
    /// the file under exactly that name, in the same module/directory for module-scoped
    /// languages (`dir_visible`), brought in by an import whose target holds it, or a
    /// `crate::`/`self::`/`super::` path. A name only a workspace-wide fallback reaches (a
    /// prelude `Result`, a same-named type of another module) names none.
    fn scoped_type(&self, file_id: FileId, text: &str) -> Option<TypeId> {
        let TypeLookup::Found(found) = self.lookup_type(file_id, text) else {
            return None;
        };
        let [id] = found.as_slice() else {
            return None;
        };
        let decl = self.types.get(id.idx())?;
        let path = clean_type_path(text);
        let mut segs = path.split('.').filter(|seg| !seg.is_empty());
        let first = segs.next()?;
        let has_more = segs.next().is_some();
        let scoped = if decl.file_id == file_id {
            !has_more && decl.name == first
        } else if (has_more && matches!(first, "crate" | "self" | "super"))
            || self.dir_visible_type_in_scope(file_id, decl.file_id)
        {
            true
        } else {
            self.find_import(file_id, first).is_some_and(|import_idx| {
                match self.import_target_cow(file_id, import_idx).as_ref() {
                    ImportTarget::File(target) => *target == decl.file_id,
                    ImportTarget::Dir(dir) => self
                        .files
                        .get(decl.file_id.idx())
                        .is_some_and(|file| file.dir_path == *dir),
                    ImportTarget::External => false,
                }
            })
        };
        scoped.then_some(*id)
    }

    /// Builds [`Self::package_dirs_by_suffix`].
    fn index_package_dirs(&self) -> HashMap<String, Vec<String>> {
        let mut by_suffix: HashMap<String, Vec<String>> =
            HashMap::with_capacity_and_hasher(self.types_by_dir.len(), FxBuildHasher::default());
        let mut dirs: Vec<&String> = self.types_by_dir.keys().collect();
        dirs.sort_unstable();
        let mut prefix_buf = String::new();
        for root in &self.source_roots {
            if root.is_empty() {
                for dir in &dirs {
                    if dir.contains('/') {
                        push_str_map_val(&mut by_suffix, dir.as_str(), (*dir).clone());
                    }
                }
            } else {
                prefix_buf.clear();
                prefix_buf.push_str(root);
                prefix_buf.push('/');
                let start = dirs.partition_point(|dir| dir.as_str() < prefix_buf.as_str());
                for dir in dirs.get(start..).unwrap_or(&[]) {
                    let Some(suffix) = dir.strip_prefix(prefix_buf.as_str()) else {
                        break;
                    };
                    if suffix.contains('/') {
                        push_str_map_val(&mut by_suffix, suffix, (*dir).clone());
                    }
                }
            }
        }
        by_suffix
    }

    /// Builds [`Self::dir_single_language`] once all files and types are ingested.
    fn index_dir_single_languages(&self) -> HashMap<String, Option<&'static str>> {
        let mut by_dir: HashMap<String, Option<&'static str>> =
            HashMap::with_capacity_and_hasher(self.types_by_dir.len(), FxBuildHasher::default());
        #[expect(
            clippy::iter_over_hash_type,
            reason = "each directory maps independently into a hash map"
        )]
        for (dir, ids) in &self.types_by_dir {
            let mut single: Option<&'static str> = None;
            let mut mixed = false;
            for id in ids {
                match (single, self.type_language(*id)) {
                    (None, Some(lang)) => single = Some(lang),
                    (Some(prev), Some(lang)) if prev == lang => {}
                    _ => {
                        mixed = true;
                        break;
                    }
                }
            }
            let value = if mixed { None } else { single };
            let _: Option<Option<&str>> = by_dir.insert(dir.clone(), value);
        }
        by_dir
    }

    /// Builds [`Self::package_layouts`] once all files and directories are indexed.
    fn index_package_layouts(&self) -> HashMap<String, PackageLayout> {
        let mut layouts: HashMap<String, PackageLayout> =
            HashMap::with_capacity_and_hasher(self.meta.packages.len(), FxBuildHasher::default());
        for (pkg_name, dir) in &self.meta.packages {
            let lib_path = self
                .meta
                .package_lib_paths
                .get(pkg_name)
                .map(String::as_str);
            let src = lib_path.map_or_else(
                || {
                    let candidate_src = join_rel(dir, "src");
                    if self.indexed_dirs.contains(&candidate_src) {
                        candidate_src
                    } else {
                        dir.clone()
                    }
                },
                |path| {
                    path.rsplit_once('/')
                        .map_or_else(String::new, |(parent, _)| parent.to_owned())
                },
            );
            let root_file = lib_path
                .and_then(|path| self.files_by_path.get(path).copied())
                .or_else(|| {
                    self.files_by_path
                        .get(&join_rel(&src, "lib.rs"))
                        .or_else(|| self.files_by_path.get(&join_rel(&src, "main.rs")))
                        .copied()
                });
            let root_target = lib_path
                .and_then(|lp| self.workspace_path_target(lp))
                .or_else(|| self.workspace_path_target(&join_rel(&src, "lib.rs")))
                .or_else(|| self.workspace_path_target(&join_rel(&src, "main.rs")))
                .or_else(|| {
                    (!src.is_empty())
                        .then(|| self.workspace_path_target(&src))
                        .flatten()
                });
            drop(layouts.insert(
                pkg_name.clone(),
                PackageLayout {
                    src,
                    root_file,
                    root_target,
                },
            ));
        }
        layouts
    }

    /// Fills [`Self::foreign_impls`]: each method declaring the trait it implements whose
    /// owner names no workspace type (or, in a module-scoped language, names a workspace
    /// type that does not declare that trait as a supertype), under every workspace type
    /// that trait names.
    fn collect_foreign_impls(&mut self) {
        let chunks = parallel_map_chunks(&self.callables, PARALLEL_MIN_ITEMS, |_, chunk| {
            self.collect_foreign_impls_chunk(chunk)
        });
        let mut found: HashMap<(TypeId, String), Vec<CallableId>> = HashMap::default();
        for chunk in chunks {
            for (trait_id, method_name, cid) in chunk {
                found.entry((trait_id, method_name)).or_default().push(cid);
            }
        }
        self.foreign_impls = found;
    }

    /// Collects foreign trait-impl entries for a slice of callables in order.
    fn collect_foreign_impls_chunk(
        &self,
        callables: &[IndexedCallable],
    ) -> Vec<(TypeId, String, CallableId)> {
        let mut out: Vec<(TypeId, String, CallableId)> = Vec::new();
        for callable in callables {
            let (Some(owner), Some(implements)) = (&callable.owner_type, &callable.implements)
            else {
                continue;
            };
            let owner_lookup = self.lookup_type(callable.file_id, owner);
            let is_foreign = matches!(
                owner_lookup,
                TypeLookup::NotFound | TypeLookup::External { import_path: _ }
            );
            let dir_visible = self
                .files
                .get(callable.file_id.idx())
                .is_some_and(|file| file.dir_visible);
            if !is_foreign && !dir_visible {
                continue;
            }
            if let TypeLookup::Found(traits) = self.lookup_type(callable.file_id, implements) {
                for id in traits {
                    let already_attached = match &owner_lookup {
                        TypeLookup::Found(owner_ids) => owner_ids.iter().any(|owner_id| {
                            self.types.get(owner_id.idx()).is_some_and(|owner_decl| {
                                owner_decl.fields.iter().any(|field| {
                                    field.name.is_none()
                                        && matches!(
                                            self.lookup_type(owner_decl.file_id, &field.type_name),
                                            TypeLookup::Found(bases) if bases.contains(&id)
                                        )
                                })
                            })
                        }),
                        TypeLookup::NotFound | TypeLookup::External { import_path: _ } => false,
                    };
                    if !already_attached {
                        out.push((id, callable.name.clone(), callable.id));
                    }
                }
            }
        }
        out
    }

    /// Rebinds each symbol-less dotted import `a.b` that names no workspace module, while its
    /// parent `a` names a workspace file declaring `b`, as the import of the member `b` from `a`
    /// (`from a import b` where `b` is a value, not a submodule): it is workspace code, not an
    /// external dependency.
    fn bind_member_imports(&mut self) {
        let parts = parallel_map_chunks(&self.files, PARALLEL_MIN_FILES, |base, chunk| {
            let mut local: Vec<(usize, usize, String, String, Vec<String>)> = Vec::new();
            for (offset, file) in chunk.iter().enumerate() {
                if file.member_candidates.is_empty() {
                    continue;
                }
                let file_idx = base.saturating_add(offset);
                let file_id = FileId(u32::try_from(file_idx).unwrap_or(u32::MAX));
                for (import_idx, candidates) in file.member_candidates.iter().enumerate() {
                    if candidates.is_empty()
                        || *self.import_target_cow(file_id, import_idx) != ImportTarget::External
                    {
                        continue;
                    }
                    if let Some((parent, member)) =
                        file.imports.get(import_idx).and_then(member_import)
                        && candidates.iter().any(|path| {
                            matches!(
                                self.workspace_path_target_for(path, language_family(file.language_id)),
                                Some(ImportTarget::File(target)) if self.declares_top_level(target, member)
                            )
                        })
                    {
                        local.push((
                            file_idx,
                            import_idx,
                            parent.to_owned(),
                            member.to_owned(),
                            candidates.clone(),
                        ));
                    }
                }
            }
            local
        });
        for rebound in parts {
            for (file_idx, import_idx, parent, member, candidates) in rebound {
                let Some(file) = self.files.get_mut(file_idx) else {
                    continue;
                };
                let imports = file.imports.len();
                if file.import_resolutions.len() < imports {
                    file.import_resolutions.resize(imports, None);
                }
                if file.import_candidates.len() < imports {
                    file.import_candidates.resize(imports, Vec::new());
                }
                if let Some(slot) = file.import_resolutions.get_mut(import_idx) {
                    *slot = candidates.first().cloned();
                }
                if let Some(slot) = file.import_candidates.get_mut(import_idx) {
                    *slot = candidates;
                }
                if let Some(import) = file.imports.get_mut(import_idx) {
                    import.path = parent;
                    if import.alias.is_none() {
                        import.alias = Some(member.clone());
                    }
                    import.symbol = Some(member);
                }
            }
        }
        for file in &mut self.files {
            file.member_candidates = Vec::new();
        }
    }

    /// Resolves `::`-separated imports that missed direct file paths because an intermediate
    /// segment is a `pub extern crate` / `pub use` re-export or submodule inside a workspace
    /// crate facade (e.g. `use tool::cli::...` where `crates/tool/src/lib.rs` has
    /// `pub extern crate tool_cli as cli;`, or `use eval::values::dict::Dict` where
    /// `eval/src/values.rs` has `pub use crate::values::types::dict;`).
    fn bind_reexported_module_imports(&mut self) {
        let mut pending: Option<Vec<(usize, usize)>> = None;
        for pass in 0..3_u8 {
            let track_next = pass < 2;
            let (rebound, next_pending) = pending.as_ref().map_or_else(
                || self.reexported_module_pass_all(),
                |worklist| self.reexported_module_pass_worklist(worklist, track_next),
            );
            if rebound.is_empty() {
                break;
            }
            self.apply_reexported_module_rebinds(rebound);
            pending = Some(next_pending);
        }
    }

    /// Evaluates one import for [`Self::bind_reexported_module_imports`], returning
    /// `(keep_for_next_pass, Some(new_target_path))` when it should be rebound.
    fn check_reexported_import(
        &self,
        file_idx: usize,
        import_idx: usize,
        import: &hir::Import,
        crate_root_cache: &mut CrateRootCache,
    ) -> (bool, Option<String>) {
        let file_id = FileId(u32::try_from(file_idx).unwrap_or(u32::MAX));
        let mut segs = import
            .path
            .split("::")
            .map(trim_fast)
            .filter(|seg| !seg.is_empty());
        let Some(first) = segs.next() else {
            return (false, None);
        };
        let root_opt = if first == "crate" {
            let walked_root = match *crate_root_cache {
                CrateRootCache::Unknown => {
                    let computed = self.crate_root_by_mod_parents(file_id);
                    *crate_root_cache =
                        computed.map_or(CrateRootCache::Missing, CrateRootCache::Found);
                    computed
                }
                CrateRootCache::Missing => None,
                CrateRootCache::Found(found) => Some(found),
            };
            walked_root.or_else(|| self.module_walk_root_from_candidates(file_id, import_idx))
        } else {
            self.module_walk_root(file_id, import_idx, first)
        };
        let Some(root) = root_opt else {
            return (false, None);
        };
        let last_seg = import
            .path
            .rsplit("::")
            .map(trim_fast)
            .find(|seg| !seg.is_empty());
        let cur_target = self.import_target_uncached_or_memo(file_id, import_idx);
        let needs_walk = match cur_target.as_ref() {
            ImportTarget::External => true,
            ImportTarget::File(target) => self.files.get(target.idx()).is_some_and(|target_file| {
                !last_seg.is_some_and(|seg| path_matches_module(&target_file.rel_path, seg))
            }),
            ImportTarget::Dir(_) => false,
        };
        if !needs_walk {
            return (false, None);
        }
        let walked = self.walk_reexported_module_from_root(file_id, root, segs);
        let rebound = walked.filter(|target_path| {
            !matches!(
                cur_target.as_ref(),
                ImportTarget::File(target)
                    if self.files.get(target.idx()).is_some_and(|tf| tf.rel_path == *target_path)
            )
        });
        (true, rebound)
    }

    /// Initial pass of [`Self::bind_reexported_module_imports`] across all files.
    fn reexported_module_pass_all(&self) -> ReexportedPassResult {
        let parts = parallel_map_chunks(&self.files, PARALLEL_MIN_FILES, |base, chunk| {
            self.reexported_module_pass_file_range(base, chunk)
        });
        let mut rebound = Vec::new();
        let mut next_pending = Vec::new();
        for (part_rebound, part_pending) in parts {
            rebound.extend(part_rebound);
            next_pending.extend(part_pending);
        }
        (rebound, next_pending)
    }

    /// Evaluates a contiguous slice of files starting at `base_file_idx` for
    /// [`Self::reexported_module_pass_all`].
    fn reexported_module_pass_file_range(
        &self,
        base_file_idx: usize,
        files: &[IndexedFile],
    ) -> ReexportedPassResult {
        let mut rebound = Vec::new();
        let mut next_pending = Vec::new();
        for (offset, file) in files.iter().enumerate() {
            let file_idx = base_file_idx.saturating_add(offset);
            let mut crate_root_cache = CrateRootCache::Unknown;
            for (import_idx, import) in file.imports.iter().enumerate() {
                if !import.path.contains("::") {
                    continue;
                }
                let (keep, target_path) = self.check_reexported_import(
                    file_idx,
                    import_idx,
                    import,
                    &mut crate_root_cache,
                );
                if let Some(path) = target_path {
                    rebound.push((file_idx, import_idx, path));
                }
                if keep {
                    next_pending.push((file_idx, import_idx));
                }
            }
        }
        (rebound, next_pending)
    }

    /// Follow-up pass of [`Self::bind_reexported_module_imports`] over imports whose crate root
    /// resolved in an earlier pass.
    fn reexported_module_pass_worklist(
        &self,
        worklist: &[(usize, usize)],
        track_next: bool,
    ) -> ReexportedPassResult {
        let parts = parallel_map_chunks(worklist, PARALLEL_MIN_ITEMS, |_, chunk| {
            self.reexported_module_pass_worklist_chunk(chunk, track_next)
        });
        let mut rebound = Vec::new();
        let mut next_pending = Vec::new();
        for (part_rebound, part_pending) in parts {
            rebound.extend(part_rebound);
            next_pending.extend(part_pending);
        }
        (rebound, next_pending)
    }

    /// Evaluates one chunk of a follow-up worklist for [`Self::reexported_module_pass_worklist`].
    fn reexported_module_pass_worklist_chunk(
        &self,
        worklist: &[(usize, usize)],
        track_next: bool,
    ) -> ReexportedPassResult {
        let mut rebound = Vec::new();
        let mut next_pending = Vec::new();
        let mut cached_file: Option<(usize, CrateRootCache)> = None;
        for &(file_idx, import_idx) in worklist {
            let Some(import) = self
                .files
                .get(file_idx)
                .and_then(|file| file.imports.get(import_idx))
            else {
                continue;
            };
            let crate_root_cache = match &mut cached_file {
                Some((prev_file, cache)) if *prev_file == file_idx => cache,
                _ => &mut cached_file.insert((file_idx, CrateRootCache::Unknown)).1,
            };
            let (keep, target_path) =
                self.check_reexported_import(file_idx, import_idx, import, crate_root_cache);
            if let Some(path) = target_path {
                rebound.push((file_idx, import_idx, path));
            }
            if keep && track_next {
                next_pending.push((file_idx, import_idx));
            }
        }
        (rebound, next_pending)
    }

    /// Applies rebound module paths collected by [`Self::bind_reexported_module_imports`].
    fn apply_reexported_module_rebinds(&mut self, rebound: Vec<(usize, usize, String)>) {
        for (file_idx, import_idx, target_path) in rebound {
            let Some(file) = self.files.get_mut(file_idx) else {
                continue;
            };
            let imports = file.imports.len();
            if file.import_resolutions.len() < imports {
                file.import_resolutions.resize(imports, None);
            }
            if file.import_candidates.len() < imports {
                file.import_candidates.resize(imports, Vec::new());
            }
            if let Some(slot) = file.import_resolutions.get_mut(import_idx) {
                *slot = Some(target_path.clone());
            }
            if let Some(slot) = file.import_candidates.get_mut(import_idx) {
                *slot = vec![target_path];
            }
            if let Some(cell) = self.import_target_memo.get_mut(file_idx) {
                *cell = OnceLock::new();
            }
        }
    }

    /// Walks remaining module segments from an already-resolved `root` file for
    /// [`Self::check_reexported_import`].
    fn walk_reexported_module_from_root<'segs>(
        &self,
        viewer: FileId,
        mut cur: FileId,
        segs: impl Iterator<Item = &'segs str>,
    ) -> Option<String> {
        for seg in segs {
            if seg == "self" {
                continue;
            }
            if seg == "super" {
                let parent = self
                    .mod_parents
                    .get(cur.idx())
                    .and_then(|parents| parents.first())
                    .map(|(parent, _)| *parent)?;
                cur = parent;
                continue;
            }
            let next = self.resolve_module_step(viewer, cur, seg, MAX_REEXPORT_HOPS)?;
            cur = next;
        }
        self.files
            .get(cur.idx())
            .map(|target| target.rel_path.clone())
    }

    /// Resolves the crate root of `viewer` by walking [`Self::mod_parents`] up to `lib.rs` /
    /// `main.rs`, independent of any individual import's candidates.
    fn crate_root_by_mod_parents(&self, viewer: FileId) -> Option<FileId> {
        let mut cur = viewer;
        for _ in 0..32_u8 {
            let Some((parent, _)) = self
                .mod_parents
                .get(cur.idx())
                .and_then(|parents| parents.first())
            else {
                break;
            };
            if *parent == cur {
                break;
            }
            cur = *parent;
        }
        if cur != viewer
            || self.files.get(cur.idx()).is_some_and(|file| {
                file.rel_path.ends_with("/lib.rs")
                    || file.rel_path == "lib.rs"
                    || file.rel_path.ends_with("/main.rs")
                    || file.rel_path == "main.rs"
            })
        {
            return Some(cur);
        }
        None
    }

    /// Fallback crate-root resolution from adapter-proposed import candidates.
    fn module_walk_root_from_candidates(
        &self,
        viewer: FileId,
        import_idx: usize,
    ) -> Option<FileId> {
        if !self.files_by_stem.contains_key("lib") {
            return None;
        }
        let candidates = self
            .files
            .get(viewer.idx())?
            .import_candidates
            .get(import_idx)?;
        candidates.iter().find_map(|cand| {
            if let Some((prefix, _)) = cand.split_once("/src/") {
                let root_path = format!("{prefix}/src/lib.rs");
                self.files_by_path.get(&root_path).copied()
            } else if cand.starts_with("src/") {
                self.files_by_path.get("src/lib.rs").copied()
            } else {
                None
            }
        })
    }

    /// Starting file for [`Self::walk_reexported_module_from_root`] given the first `::` segment.
    fn module_walk_root(&self, viewer: FileId, import_idx: usize, first: &str) -> Option<FileId> {
        if first == "self" {
            return Some(viewer);
        }
        if first == "super" {
            return self
                .mod_parents
                .get(viewer.idx())
                .and_then(|parents| parents.first())
                .map(|(parent, _)| *parent);
        }
        if first == "crate" {
            if let Some(root) = self.crate_root_by_mod_parents(viewer) {
                return Some(root);
            }
        } else if let Some(root) = self.workspace_package_root(viewer, first) {
            return Some(root);
        } else {
            // Fall through to adapter-proposed import candidates below.
        }
        self.module_walk_root_from_candidates(viewer, import_idx)
    }

    /// Advances one module segment `name` from `module` as seen by `viewer`: first an
    /// out-of-line `mod <name>;` declaration, else an inline `mod <name> { .. }`, else a
    /// visible `pub use` / `pub extern crate` re-export (following `reexport.symbol` into its
    /// submodule or declaring file), else a visible glob re-export (`pub use self::sub::*`).
    fn resolve_module_step(
        &self,
        viewer: FileId,
        module: FileId,
        name: &str,
        hops: u8,
    ) -> Option<FileId> {
        if hops == 0 {
            return None;
        }
        dep::record_u32(TableTag::File, module.0);
        if let Some(child) = self.mod_file_named(module, name) {
            return Some(child);
        }
        if self.has_inline_mod(module, name) {
            return Some(module);
        }
        if let Some(reexport_idx) = self.find_reexport(viewer, module, name) {
            let reexport = self.files.get(module.idx())?.imports.get(reexport_idx)?;
            let &ImportTarget::File(next) = self.import_target_cow(module, reexport_idx).as_ref()
            else {
                return None;
            };
            if let Some(symbol) = reexport.symbol.as_deref() {
                if next != module {
                    if let Some(sub) =
                        self.resolve_module_step(module, next, symbol, hops.saturating_sub(1))
                    {
                        return Some(sub);
                    }
                    if self.declares_top_level(next, symbol) {
                        return Some(next);
                    }
                }
                return None;
            }
            return Some(next);
        }
        let has_globs = self
            .file_has_glob_imports
            .get(module.idx())
            .copied()
            .unwrap_or(true);
        if !has_globs {
            return None;
        }
        let file = self.files.get(module.idx())?;
        for (import_idx, import) in file.imports.iter().enumerate() {
            if !import.is_glob || !self.import_visible(viewer, module, import_idx) {
                continue;
            }
            if let &ImportTarget::File(next) = self.import_target_cow(module, import_idx).as_ref()
                && next != module
                && let Some(sub) =
                    self.resolve_module_step(module, next, name, hops.saturating_sub(1))
            {
                return Some(sub);
            }
        }
        None
    }

    /// The module that the Rust path of import `import_idx` of `viewer` names, found by
    /// walking the path one segment at a time through the workspace's module tree: the file
    /// the module is (or is declared in) and, for an inline `mod`, that module's item span
    /// (`None`: the file's own module). Each segment is a module the one before declares
    /// (`mod x;` or `mod x { .. }`), or a name it re-exports (`pub use inner::deep;`,
    /// `pub use other as x;`, a glob). `None` for another language's import, or when some
    /// segment is none of those (the path then names nothing the workspace shows).
    #[must_use]
    pub fn import_module(
        &self,
        viewer: FileId,
        import_idx: usize,
    ) -> Option<(FileId, Option<Span>)> {
        let file = self.files.get(viewer.idx())?;
        if file.language_id != "rust" {
            return None;
        }
        let import = file.imports.get(import_idx)?;
        let epoch = self.lookup_memo_epoch;
        let walk = || {
            self.walk_module_path(
                viewer,
                import_idx,
                &import.path,
                MAX_REEXPORT_HOPS,
                &mut HashMap::default(),
            )
        };
        if epoch == 0 {
            return walk();
        }
        let key = (viewer, import_idx);
        let hit = IMPORT_MODULE_MEMO.with_borrow_mut(|memo| {
            memo.reset_if_stale(epoch);
            let &(found, deps) = memo.found.get(&key)?;
            (!dep::is_recording() || dep::replay_slab(epoch, deps?)).then_some(found)
        });
        if let Some(found) = hit {
            return found;
        }
        let mark = dep::begin_memo_frame();
        let found = walk();
        let deps = dep::finish_memo_frame_slab(epoch, mark);
        IMPORT_MODULE_MEMO.with_borrow_mut(|memo| {
            let _again: Option<ImportModuleEntry> = memo.found.insert(key, (found, deps));
        });
        found
    }

    /// The innermost inline `mod` of `file_id` strictly holding `span` (its item span), or
    /// `None` when `span` is at the file's top level.
    #[must_use]
    pub fn enclosing_inline_mod(&self, file_id: FileId, span: Span) -> Option<Span> {
        let file = self.files.get(file_id.idx())?;
        file.mod_decls
            .iter()
            .filter(|decl| {
                decl.inline
                    && decl.span != span
                    && decl.span.start_byte <= span.start_byte
                    && span.end_byte <= decl.span.end_byte
            })
            .min_by_key(|decl| decl.span.end_byte.saturating_sub(decl.span.start_byte))
            .map(|decl| decl.span)
    }

    /// Walks the module path `path`, written in the import `import_idx` of `viewer`, for
    /// [`Self::import_module`]. `missing` has the steps that found nothing so far.
    fn walk_module_path<'name>(
        &'name self,
        viewer: FileId,
        import_idx: usize,
        path: &'name str,
        hops: u8,
        missing: &mut MissingSteps<'name>,
    ) -> Option<(FileId, Option<Span>)> {
        let mut segs = path
            .split("::")
            .map(trim_fast)
            .filter(|seg| !seg.is_empty());
        let first = segs.next()?;
        let mut cur = if first == "super" {
            self.module_parent(viewer)?
        } else {
            (self.module_walk_root(viewer, import_idx, first)?, None)
        };
        for seg in segs {
            cur = match seg {
                "self" => cur,
                "super" => match cur.1 {
                    Some(inner) => (cur.0, self.enclosing_inline_mod(cur.0, inner)),
                    None => self.module_parent(cur.0)?,
                },
                _ => self.module_step_scoped(viewer, cur, seg, hops, missing)?,
            };
        }
        Some(cur)
    }

    /// The module declaring the out-of-line module file `file_id`: its file and the inline
    /// `mod` of it holding the `mod x;` item.
    fn module_parent(&self, file_id: FileId) -> Option<(FileId, Option<Span>)> {
        dep::record_u32(TableTag::ModParents, file_id.0);
        let &(parent, decl_idx) = self.mod_parents.get(file_id.idx())?.first()?;
        let decl_span = self.files.get(parent.idx())?.mod_decls.get(decl_idx)?.span;
        Some((parent, self.enclosing_inline_mod(parent, decl_span)))
    }

    /// Advances one path segment `name` from the module `(file, scope)` as `viewer` sees it,
    /// for [`Self::walk_module_path`]: a module declared there, else a visible re-export of
    /// that name, else a visible glob re-export offering it.
    ///
    /// A step that found nothing finds nothing with as many hops or fewer. Taking it again
    /// would walk every glob again: in a crate whose root re-exports its modules by globs,
    /// each of which imports the root by a glob, that is the number of modules to the power
    /// of the hops.
    fn module_step_scoped<'name>(
        &'name self,
        viewer: FileId,
        module: (FileId, Option<Span>),
        name: &'name str,
        hops: u8,
        missing: &mut MissingSteps<'name>,
    ) -> Option<(FileId, Option<Span>)> {
        let step = (viewer, module, name);
        if missing.get(&step).is_some_and(|&tried| tried >= hops) {
            return None;
        }
        let found = self.module_step_scoped_anew(viewer, module, name, hops, missing);
        if found.is_none() {
            let _fewer: Option<u8> = missing.insert(step, hops);
        }
        found
    }

    /// [`Self::module_step_scoped`], walked.
    fn module_step_scoped_anew<'name>(
        &'name self,
        viewer: FileId,
        (file_id, scope): (FileId, Option<Span>),
        name: &'name str,
        hops: u8,
        missing: &mut MissingSteps<'name>,
    ) -> Option<(FileId, Option<Span>)> {
        if hops == 0 {
            return None;
        }
        dep::record_u32(TableTag::File, file_id.0);
        let module = self.files.get(file_id.idx())?;
        for (decl, mod_file) in module.mod_decls.iter().zip(&module.mod_files) {
            if decl.name != name || self.enclosing_inline_mod(file_id, decl.span) != scope {
                continue;
            }
            if decl.inline {
                return Some((file_id, Some(decl.span)));
            }
            if let Some(child) = *mod_file {
                return Some((child, None));
            }
        }
        let next_hops = hops.saturating_sub(1);
        let in_scope = |idx: usize, import: &hir::Import| {
            self.enclosing_inline_mod(file_id, import.span) == scope
                && self.import_visible(viewer, file_id, idx)
        };
        for (idx, import) in module.imports.iter().enumerate() {
            if import.is_glob || import_local_name(import) != name || !in_scope(idx, import) {
                continue;
            }
            let Some(base) = self.walk_module_path(file_id, idx, &import.path, next_hops, missing)
            else {
                continue;
            };
            let found = import.symbol.as_deref().map_or(Some(base), |symbol| {
                self.module_step_scoped(file_id, base, symbol, next_hops, missing)
            });
            if found.is_some() {
                return found;
            }
        }
        for (idx, import) in module.imports.iter().enumerate() {
            if !import.is_glob || !in_scope(idx, import) {
                continue;
            }
            if let Some(base) =
                self.walk_module_path(file_id, idx, &import.path, next_hops, missing)
                && base != (file_id, scope)
                && let Some(found) =
                    self.module_step_scoped(file_id, base, name, next_hops, missing)
            {
                return Some(found);
            }
        }
        None
    }

    /// Whether `file_id` declares an inline `mod <name> { .. }`.
    fn has_inline_mod(&self, file_id: FileId, name: &str) -> bool {
        dep::record_u32(TableTag::File, file_id.0);
        self.files.get(file_id.idx()).is_some_and(|file| {
            file.mod_decls
                .iter()
                .any(|decl| decl.inline && decl.name == name)
        })
    }

    /// Returns the out-of-line module file declared by `mod <name>;` in `file_id`, if any.
    #[must_use]
    pub fn mod_file_named(&self, file_id: FileId, name: &str) -> Option<FileId> {
        let file = self.files.get(file_id.idx())?;
        file.mod_decls
            .iter()
            .zip(&file.mod_files)
            .find_map(|(decl, mod_file)| (decl.name == name).then_some(*mod_file).flatten())
    }

    /// Whether `file_id` declares `name` at its top level: a type, a free callable, or a binding.
    fn declares_top_level(&self, file_id: FileId, name: &str) -> bool {
        self.file_types_short(file_id, name)
            .is_some_and(|ids| !ids.is_empty())
            || self
                .callables_by_file
                .get(file_id.idx())
                .is_some_and(|ids| {
                    ids.iter().any(|id| {
                        self.callables.get(id.idx()).is_some_and(|callable| {
                            callable.owner_type.is_none() && callable.name == name
                        })
                    })
                })
            || self
                .bindings_by_file_name
                .get(file_id.idx())
                .and_then(|names| names.get(name))
                .is_some_and(|found| {
                    found.iter().any(|idx| {
                        self.bindings
                            .get(*idx)
                            .is_some_and(|binding| binding.enclosing_callable.is_none())
                    })
                })
    }

    /// Fills [`Self::dispatch_evidence`] and [`GeneratedExtras::server_evidence`]: each evidence
    /// entry whose interface and type both resolve (uniquely) in their file, and whose type is
    /// a computed implementer or concrete server implementing a generated server interface (or a
    /// workspace wrapper interface embedding one).
    #[expect(
        clippy::too_many_lines,
        reason = "builds wrapper-interface map before scanning dispatch evidence"
    )]
    fn resolve_dispatch_evidence(&mut self, evidence: &[(FileId, hir::ImplementsEvidence)]) {
        let unique = |index: &Self, file_id: FileId, raw: &str| -> Option<TypeId> {
            let cleaned = raw.trim_start_matches(['*', '&']).trim();
            match index.lookup_type(file_id, cleaned) {
                TypeLookup::Found(ids) if ids.len() == 1 => ids.first().copied(),
                TypeLookup::Found(_)
                | TypeLookup::External { import_path: _ }
                | TypeLookup::NotFound => None,
            }
        };
        // Workspace interfaces that embed a generated server base or server interface
        // (directly or up to 4 subtype hops) promote `ImplementsEvidence` for concrete types
        // onto `server_evidence`.
        let mut wrapper_services: HashMap<TypeId, Vec<TypeId>> = HashMap::default();
        if !self.generated_rpcs.is_empty() {
            for decl in &self.types {
                if decl.kind != TypeKind::Interface {
                    continue;
                }
                let mut services: Vec<TypeId> = Vec::new();
                for field in decl.fields.iter().filter(|field| field.name.is_none()) {
                    for role in [
                        hir::GeneratedRole::Server,
                        hir::GeneratedRole::ServerInterface,
                    ] {
                        for svc in self.lookup_generated_as(decl.file_id, &field.type_name, role) {
                            if !services.contains(&svc) {
                                services.push(svc);
                            }
                        }
                    }
                }
                if !services.is_empty() {
                    drop(wrapper_services.insert(decl.id, services));
                }
            }
            for _ in 0..4_u8 {
                let existing: Vec<(TypeId, Vec<TypeId>)> = wrapper_services
                    .iter()
                    .map(|(&iface, services)| (iface, services.clone()))
                    .collect();
                let mut changed = false;
                for (base, services) in existing {
                    for &sub in self.subtypes.get(&base).into_iter().flatten() {
                        if self
                            .types
                            .get(sub.idx())
                            .is_some_and(|decl| decl.kind == TypeKind::Interface)
                        {
                            let entry = wrapper_services.entry(sub).or_default();
                            for &svc in &services {
                                if !entry.contains(&svc) {
                                    entry.push(svc);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        let mut served: Vec<(TypeId, TypeId)> = Vec::new();
        for (file_id, entry) in evidence {
            // A conversion to a generated server interface is evidence the type serves the
            // service (the interface itself is declared by no workspace file, or by a
            // checked-in generated one).
            let impl_opt = unique(self, *file_id, &entry.type_name);
            let is_concrete = impl_opt.is_some_and(|impl_type| {
                self.types
                    .get(impl_type.idx())
                    .is_some_and(|decl| decl.kind != TypeKind::Interface)
            });
            if !self.generated_rpcs.is_empty()
                && is_concrete
                && let Some(impl_type) = impl_opt
            {
                let interface = entry.interface.trim_start_matches(['*', '&']).trim();
                for role in [
                    hir::GeneratedRole::Server,
                    hir::GeneratedRole::ServerInterface,
                ] {
                    for service in self.lookup_generated_as(*file_id, interface, role) {
                        served.push((service, impl_type));
                    }
                }
            }
            let (Some(iface), Some(impl_type)) =
                (unique(self, *file_id, &entry.interface), impl_opt)
            else {
                continue;
            };
            if is_concrete && let Some(services) = wrapper_services.get(&iface) {
                for &service in services {
                    served.push((service, impl_type));
                }
            }
            if self
                .interface_impl_ids
                .get(&iface)
                .is_some_and(|impls| impls.contains(&impl_type))
            {
                let _: bool = self.dispatch_evidence.insert((iface, impl_type));
            }
        }
        served.sort_unstable();
        served.dedup();
        self.generated_extras.server_evidence = served;
    }

    /// Fills [`GeneratedExtras::counterparts`] and [`GeneratedExtras::stub_methods`]: the
    /// workspace types that are generated code checked into the workspace, found by the
    /// name and module the generator gives a proto declaration, never by name alone:
    /// - a fully qualified generated name (Java `pkg/FooGrpc$FooBlockingStub`) equal to the
    ///   type's own name;
    /// - a module named after the `.proto` file (Python `user_pb2_grpc`) equal to trailing
    ///   segments of the type's file path;
    /// - a Go package: an import path through which some workspace file imports the type's
    ///   directory, matched as a reference through that import would be.
    #[expect(
        clippy::too_many_lines,
        reason = "one pass per kind of counterpart evidence"
    )]
    fn resolve_generated_counterparts(&mut self) {
        if self.generated_types.is_empty() {
            return;
        }
        // Go: the import paths by which workspace files reach each workspace directory.
        let mut reaching: HashMap<&str, Vec<&str>> = HashMap::default();
        for (pos, file) in self.files.iter().enumerate() {
            if file.language_id != "go" || !self.generated_languages.contains("go") {
                continue;
            }
            let Ok(raw) = u32::try_from(pos) else {
                continue;
            };
            for (idx, import) in file.imports.iter().enumerate() {
                if let Some(ImportTarget::Dir(dir)) = self.import_target_ref(FileId(raw), idx) {
                    let paths = reaching.entry(dir.as_str()).or_default();
                    if !paths.contains(&import.path.as_str()) {
                        paths.push(import.path.as_str());
                    }
                }
            }
        }
        let mut counterparts: HashMap<TypeId, Vec<TypeId>> = HashMap::default();
        let mut clients: Vec<(TypeId, Vec<TypeId>)> = Vec::new();
        for decl in &self.types {
            let Some(file) = self.files.get(decl.file_id.idx()) else {
                continue;
            };
            let lang = file.language_id;
            if lang == "proto" || !self.generated_languages.contains(lang) {
                continue;
            }
            let mut modules: Vec<Option<String>> = vec![None];
            if lang == "go" {
                for path in reaching.get(file.dir_path.as_str()).into_iter().flatten() {
                    let full = normalize_generated_module(path);
                    if let Some(bound) = self.generated_extras.module_aliases.get(&full) {
                        modules.extend(bound.iter().cloned().map(Some));
                    }
                    let mut rest = full.as_str();
                    modules.push(Some(full.clone()));
                    while let Some((_, tail)) = rest.split_once('/') {
                        modules.push(Some(tail.to_owned()));
                        rest = tail;
                    }
                }
            } else {
                let full =
                    normalize_generated_module(&strip_extension(&file.rel_path).replace('.', "_"));
                let mut rest = full.as_str();
                modules.push(Some(full.clone()));
                while let Some((_, tail)) = rest.split_once('/') {
                    modules.push(Some(tail.to_owned()));
                    rest = tail;
                }
            }
            let name = normalize_generated_name(&decl.name);
            let found = |key_lang: String| {
                modules.iter().find_map(|module| {
                    self.generated_types
                        .get(&(key_lang.clone(), module.clone(), name.clone()))
                        .cloned()
                })
            };
            let Some(ids) = found(lang.to_owned()) else {
                continue;
            };
            if found(generated_role_key(lang, hir::GeneratedRole::Client)).is_some() {
                clients.push((decl.id, ids.clone()));
            }
            drop(counterparts.insert(decl.id, ids));
        }
        // The methods of each checked-in client stub, and of the same-directory types
        // implementing a stub interface, that are named as a generated rpc method.
        let mut stub_methods: HashMap<CallableId, Vec<CallableId>> = HashMap::default();
        for (stub, services) in clients {
            let Some(decl) = self.types.get(stub.idx()) else {
                continue;
            };
            let Some(file) = self.files.get(decl.file_id.idx()) else {
                continue;
            };
            let mut holders = vec![stub];
            for &implementer in self.interface_impl_ids.get(&stub).into_iter().flatten() {
                let same_dir = self
                    .types
                    .get(implementer.idx())
                    .and_then(|other| self.files.get(other.file_id.idx()))
                    .is_some_and(|other| other.dir_path == file.dir_path);
                if same_dir && !holders.contains(&implementer) {
                    holders.push(implementer);
                }
            }
            for holder in holders {
                for &sym in self.methods_of_type.get(holder.idx()).into_iter().flatten() {
                    let method = self.interner.resolve(sym);
                    let rpcs: Vec<CallableId> = services
                        .iter()
                        .filter_map(|service| {
                            self.generated_rpcs.get(&(
                                *service,
                                file.language_id.to_owned(),
                                method.to_owned(),
                            ))
                        })
                        .flatten()
                        .copied()
                        .collect();
                    if rpcs.is_empty() {
                        continue;
                    }
                    for &cid in self.type_methods.get(&(holder, sym)).into_iter().flatten() {
                        if self
                            .callables
                            .get(cid.idx())
                            .is_some_and(|callable| callable.has_body)
                        {
                            drop(stub_methods.insert(cid, rpcs.clone()));
                        }
                    }
                }
            }
        }
        self.generated_extras.counterparts = counterparts;
        self.generated_extras.stub_methods = stub_methods;
    }

    /// Whether dispatch from `iface` to the methods of `impl_type` is certain: the interface is
    /// nominal (the implementer declared it), or a [`hir::ImplementsEvidence`] covers the pair.
    #[must_use]
    pub fn dispatch_is_evidenced(&self, iface: TypeId, impl_type: TypeId) -> bool {
        self.is_nominal(iface) || self.dispatch_evidence.contains(&(iface, impl_type))
    }

    /// Why dispatch from `iface` to the methods of `impl_type` is only possible, or `None`
    /// when it is certain. Evidence ([`Self::dispatch_is_evidenced`]: a declared or
    /// compiler-checked implementation) makes it certain even where the structural check
    /// was lossy; otherwise an implementation judged to hold only possibly
    /// ([`Self::possible_impls`]) carries its judged reason, and any other is possible for
    /// want of evidence.
    #[must_use]
    pub fn dispatch_possible(&self, iface: TypeId, impl_type: TypeId) -> Option<PossibleReason> {
        if self.dispatch_is_evidenced(iface, impl_type) {
            return None;
        }
        Some(
            self.possible_impls
                .get(&(iface, impl_type))
                .copied()
                .unwrap_or(PossibleReason::DispatchNoEvidence),
        )
    }

    /// Resolves direct subtype edges and [`TypeBaseEntry`] lists for a slice of types in order.
    fn resolve_subtypes_and_bases_chunk(
        &self,
        types: &[IndexedType],
    ) -> (Vec<(TypeId, TypeId)>, Vec<Vec<TypeBaseEntry>>) {
        let mut edges: Vec<(TypeId, TypeId)> = Vec::new();
        let mut bases_out: Vec<Vec<TypeBaseEntry>> = Vec::with_capacity(types.len());
        for decl in types {
            let mut entries: Vec<TypeBaseEntry> = Vec::new();
            for field in decl.fields.iter().filter(|field| field.name.is_none()) {
                match self.lookup_type(decl.file_id, &field.type_name) {
                    TypeLookup::Found(found_bases) => {
                        // Embedding an alias (`type ia = base.It`) embeds its target as well.
                        let has_alias = found_bases.iter().any(|id| {
                            self.types
                                .get(id.idx())
                                .is_some_and(|base_decl| base_decl.alias_target.is_some())
                        });
                        if has_alias {
                            for base in self
                                .expand_aliases(&found_bases)
                                .into_iter()
                                .filter(|base| *base != decl.id)
                            {
                                edges.push((base, decl.id));
                            }
                        } else {
                            for &base in found_bases.iter().filter(|base| **base != decl.id) {
                                edges.push((base, decl.id));
                            }
                        }
                        let bases: Vec<TypeId> = found_bases
                            .into_iter()
                            .filter(|base| *base != decl.id)
                            .collect();
                        if !bases.is_empty() {
                            entries.push(TypeBaseEntry::Workspace(bases));
                        }
                    }
                    TypeLookup::External { import_path } => {
                        entries.push(TypeBaseEntry::ExternalEmbed {
                            import_path,
                            type_name: field.type_name.clone(),
                        });
                    }
                    TypeLookup::NotFound => {}
                }
            }
            if let Some(alias) = decl.alias_target.as_deref() {
                let found_opt = match self.lookup_type(decl.file_id, alias) {
                    TypeLookup::Found(found_bases) => Some(found_bases),
                    TypeLookup::External { import_path: _ } | TypeLookup::NotFound => {
                        self.resolve_enclosing_param_alias(decl.file_id, &decl.name, alias)
                    }
                };
                if let Some(found_bases) = found_opt {
                    let bases: Vec<TypeId> = found_bases
                        .into_iter()
                        .filter(|base| *base != decl.id)
                        .collect();
                    if !bases.is_empty() {
                        entries.push(TypeBaseEntry::Workspace(bases));
                    }
                }
            }
            bases_out.push(entries);
        }
        (edges, bases_out)
    }

    /// Resolves a nested `typealias` target like `Element~Summary` on `Rope~Summary` when the
    /// enclosing type `Rope` declares a constrained generic parameter `Element: RopeElement`.
    fn resolve_enclosing_param_alias(
        &self,
        file_id: FileId,
        decl_name: &str,
        alias: &str,
    ) -> Option<Vec<TypeId>> {
        let (param, tail) = alias.split_once('~')?;
        let mut scope = decl_name.rsplit_once('~').map(|(outer, _)| outer);
        while let Some(outer) = scope {
            if let TypeLookup::Found(outer_ids) = self.lookup_type(file_id, outer) {
                for outer_id in outer_ids {
                    let Some(outer_decl) = self.types.get(outer_id.idx()) else {
                        continue;
                    };
                    for tp in &outer_decl.type_params {
                        let Some((tp_name, tp_bound)) = tp.split_once(':') else {
                            continue;
                        };
                        let bound = tp_bound.trim();
                        if tp_name.trim() == param && !bound.is_empty() {
                            let rewritten = format!("{bound}~{tail}");
                            if let TypeLookup::Found(found) =
                                self.lookup_type(outer_decl.file_id, &rewritten)
                            {
                                return Some(found);
                            }
                        }
                    }
                }
            }
            scope = outer.rsplit_once('~').map(|(parent, _)| parent);
        }
        None
    }

    /// Whether a call bound to `base` may run an override instead: never for a final or
    /// constructor target; always for a bodyless requirement or an interface's default
    /// method (Rust trait, Java `default`); otherwise not for a file-private target, else its
    /// declared virtual-ness, else `language_default`.
    ///
    /// A static member dispatches only when it is a bodyless requirement of an interface
    /// (a Swift `static func make() -> Self` protocol requirement) or explicitly virtual
    /// (`is_virtual == Some(true)`: a Swift `class func`); other statics (Java, C++, TS)
    /// are bound to their declaring type.
    #[must_use]
    pub fn dispatches_to_overrides(&self, base: CallableId, language_default: bool) -> bool {
        self.callables.get(base.idx()).is_some_and(|callable| {
            callable.owner_type.is_some()
                && (!callable.is_static
                    || callable.is_virtual == Some(true)
                    || !callable.has_body && self.owned_by_interface(callable))
                && !callable.is_final
                && callable.kind != CallableKind::Constructor
                && (!callable.has_body
                    || self.owned_by_interface(callable)
                    || callable.visibility != Visibility::File
                        && callable.is_virtual.unwrap_or(language_default))
        })
    }

    /// Whether `callable` is declared on an interface type of its own file.
    fn owned_by_interface(&self, callable: &IndexedCallable) -> bool {
        !self.owner_interfaces(callable).is_empty()
    }

    /// The interface types of `callable`'s file that declare it.
    fn owner_interfaces(&self, callable: &IndexedCallable) -> Vec<TypeId> {
        self.types_by_file
            .get(callable.file_id.idx())
            .into_iter()
            .flatten()
            .copied()
            .filter(|id| {
                self.types.get(id.idx()).is_some_and(|decl| {
                    decl.kind == TypeKind::Interface
                        && callable.owner_type.as_deref() == Some(decl.name.as_str())
                })
            })
            .collect()
    }

    /// Default methods named `name` (with a body) on the interfaces that `ids` implement
    /// ([`Self::interface_impl_ids`]), each paired with why the dispatch is only possible
    /// ([`Self::dispatch_possible`]; `None` when certain): what a call on a concrete type that
    /// does not override the method runs.
    #[must_use]
    pub fn inherited_defaults(
        &self,
        ids: &[TypeId],
        name: &str,
    ) -> Vec<(CallableId, Option<PossibleReason>)> {
        dep::record_str(TableTag::DefaultMethodNames, name);
        let Some(name_sym) = self.interner.get(name) else {
            return Vec::new();
        };
        if !self.default_method_names.contains(&name_sym) {
            return Vec::new();
        }
        let mut out = Vec::new();
        for &impl_type in ids {
            dep::record_u32(TableTag::ImplDefaultInterfaces, impl_type.0);
            let Some(ifaces) = self.impl_default_interfaces.get(impl_type.idx()) else {
                continue;
            };
            for &iface in ifaces {
                dep::record_u32_str(TableTag::TypeMethods, iface.0, name);
                let Some(cids) = self.type_methods.get(&(iface, name_sym)) else {
                    continue;
                };
                let possible = self.dispatch_possible(iface, impl_type);
                for cid in cids {
                    if self
                        .callables
                        .get(cid.idx())
                        .is_some_and(|callable| callable.has_body && !callable.is_static)
                    {
                        out.push((*cid, possible));
                    }
                }
            }
        }
        if out.len() > 1 {
            // One entry per method, certain over possible.
            out.sort_by(|(left, left_possible), (right, right_possible)| {
                right
                    .cmp(left)
                    .then_with(|| left_possible.cmp(right_possible))
            });
            out.dedup_by_key(|(cid, _)| *cid);
        }
        out
    }

    /// Overrides of an interface's default method `base`, for a receiver statically typed as
    /// that interface (one of `ids`), on the interface's implementers
    /// ([`Self::interface_impl_ids`], structural or nominal): non-static methods of the same
    /// name and parameter shape declared on the implementer itself, each paired with why the
    /// dispatch is only possible ([`Self::dispatch_possible`]; `None` when certain).
    #[must_use]
    pub fn interface_overrides(
        &self,
        base: CallableId,
        ids: &[TypeId],
    ) -> Vec<(CallableId, Option<PossibleReason>)> {
        let Some(base_callable) = self.callables.get(base.idx()) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        let ifaces = self.owner_interfaces(base_callable);
        let generics: BTreeSet<&str> = base_callable
            .type_params
            .iter()
            .chain(
                ifaces
                    .iter()
                    .filter_map(|id| self.types.get(id.idx()))
                    .flat_map(|decl| &decl.type_params),
            )
            .map(|param| generic_name(param))
            .collect();
        let is_swift = self
            .files
            .get(base_callable.file_id.idx())
            .is_some_and(|file| file.language_id == "swift");
        // Go compares types by identity: an alias (`type ID = string`) is its target.
        let by_identity = self
            .files
            .get(base_callable.file_id.idx())
            .is_some_and(|file| file.subtyping == Subtyping::StructuralIdentical);
        for iface in ifaces.iter().copied().filter(|iface| ids.contains(iface)) {
            for impl_type in self.interface_impls_of(iface) {
                let possible = self.dispatch_possible(iface, *impl_type);
                let direct = self.methods_of(*impl_type, &base_callable.name);
                let promoted;
                let candidates: &[CallableId] = if let Some(cids) = direct
                    && !cids.is_empty()
                {
                    cids
                } else {
                    promoted = self.promoted_type_methods(*impl_type, &base_callable.name, 0);
                    &promoted
                };
                let has_explicit_impl = candidates.iter().any(|cid| {
                    self.callables.get(cid.idx()).is_some_and(|candidate| {
                        candidate.implements.is_some()
                            && !self.implements_another_trait(candidate, &[iface])
                    })
                });
                for cid in candidates {
                    if *cid != base
                        && self.callables.get(cid.idx()).is_some_and(|candidate| {
                            !candidate.is_static
                                && candidate.is_property == base_callable.is_property
                                && (!is_swift
                                    || candidate.type_params.len()
                                        == base_callable.type_params.len())
                                && (!has_explicit_impl || candidate.implements.is_some())
                                && !self.implements_another_trait(candidate, &[iface])
                                && candidate.param_types.len() == base_callable.param_types.len()
                                && match (&candidate.param_labels, &base_callable.param_labels) {
                                    (Some(got), Some(want)) => got == want,
                                    (None, _) | (_, None) => true,
                                }
                                && candidate
                                    .param_types
                                    .iter()
                                    .zip(&base_callable.param_types)
                                    .all(|(got, want)| {
                                        param_type_overrides(got, want, &generics)
                                            || (by_identity
                                                && self.go_identity_text_in(candidate.file_id, got)
                                                    == self.go_identity_text_in(
                                                        base_callable.file_id,
                                                        want,
                                                    ))
                                    })
                        })
                    {
                        out.push((*cid, possible));
                    }
                }
            }
        }
        out
    }

    /// Methods named `method` promoted to `type_id` from embedded concrete types (up to
    /// [`MAX_BASE_DEPTH`] hops), used when an implementer satisfies an interface through an
    /// embedded struct (`acBlobAccessCreator` embedding `protoBlobAccessCreator[T]`).
    fn promoted_type_methods(&self, type_id: TypeId, method: &str, depth: u8) -> Vec<CallableId> {
        let mut visited = VisitedTypeIds::new();
        self.promoted_type_methods_inner(type_id, method, depth, &mut visited)
    }

    /// Recursive worker for [`Self::promoted_type_methods`] with cycle/diamond deduplication.
    fn promoted_type_methods_inner(
        &self,
        type_id: TypeId,
        method: &str,
        depth: u8,
        visited: &mut VisitedTypeIds,
    ) -> Vec<CallableId> {
        if depth >= MAX_BASE_DEPTH || !visited.insert(type_id) {
            return Vec::new();
        }
        let Some(decl) = self.types.get(type_id.idx()) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            let TypeLookup::Found(bases) = self.lookup_type(decl.file_id, &field.type_name) else {
                continue;
            };
            for base in self.expand_aliases(&bases) {
                if base == type_id
                    || self
                        .types
                        .get(base.idx())
                        .is_some_and(|base_decl| base_decl.kind == TypeKind::Interface)
                {
                    continue;
                }
                if let Some(cids) = self.methods_of(base, method)
                    && !cids.is_empty()
                {
                    out.extend(cids.iter().copied());
                } else {
                    out.extend(self.promoted_type_methods_inner(
                        base,
                        method,
                        depth.saturating_add(1),
                        visited,
                    ));
                }
            }
        }
        out
    }

    /// Whether `candidate` is declared in an impl of a trait other than `traits` (`impl B for
    /// S { fn full }` implements `B::full`, never a same-named member of another trait `A` that
    /// `S` also implements). False when `traits` is empty or the written trait is not found.
    fn implements_another_trait(&self, candidate: &IndexedCallable, traits: &[TypeId]) -> bool {
        !traits.is_empty()
            && candidate.implements.as_deref().is_some_and(|written| {
                match self.lookup_type(candidate.file_id, written) {
                    TypeLookup::Found(found) => !found.iter().any(|id| traits.contains(id)),
                    // A trait outside the workspace (`impl external_io::AsyncWrite for S`) is none
                    // of the workspace traits `traits`.
                    TypeLookup::External { import_path: _ } => true,
                    TypeLookup::NotFound => false,
                }
            })
    }

    /// Overrides of `base` declared on transitive workspace subtypes of `ids` (excluding
    /// `ids` themselves): non-static methods with its name and parameter shape (count,
    /// labels, and parameter types equal up to the base's generic parameters).
    #[expect(
        clippy::too_many_lines,
        reason = "walks subtype hierarchy with explicit-impl preference and inherited fallback"
    )]
    #[must_use]
    pub fn subtype_overrides(&self, base: CallableId, ids: &[TypeId]) -> Vec<CallableId> {
        let Some(base_callable) = self.callables.get(base.idx()) else {
            return Vec::new();
        };
        let mut generics: BTreeSet<&str> = base_callable
            .type_params
            .iter()
            .map(|param| generic_name(param))
            .collect();
        let base_owner: Vec<TypeId> = self
            .types_by_file
            .get(base_callable.file_id.idx())
            .into_iter()
            .flatten()
            .copied()
            .filter(|id| {
                self.types.get(id.idx()).is_some_and(|decl| {
                    base_callable.owner_type.as_deref() == Some(decl.name.as_str())
                })
            })
            .collect();
        for owner in ids
            .iter()
            .chain(&base_owner)
            .filter_map(|id| self.types.get(id.idx()))
        {
            generics.extend(owner.type_params.iter().map(|param| generic_name(param)));
        }
        // Without overloading a method overrides the base method of its name, whatever its
        // parameters.
        let by_name = self
            .files
            .get(base_callable.file_id.idx())
            .is_some_and(|file| !file.overloading);
        let base_traits: Vec<TypeId> = base_owner
            .iter()
            .copied()
            .filter(|id| {
                self.types
                    .get(id.idx())
                    .is_some_and(|decl| decl.kind == TypeKind::Interface)
            })
            .collect();
        let is_swift = self
            .files
            .get(base_callable.file_id.idx())
            .is_some_and(|file| file.language_id == "swift");
        let overrides = |candidate: &IndexedCallable| {
            !self.implements_another_trait(candidate, &base_traits)
                && !candidate.is_static
                && candidate.is_property == base_callable.is_property
                && candidate.kind != CallableKind::Constructor
                && (!is_swift || candidate.type_params.len() == base_callable.type_params.len())
                && (by_name || candidate.param_types.len() == base_callable.param_types.len())
                && (by_name
                    || match (&candidate.param_labels, &base_callable.param_labels) {
                        (Some(got), Some(want)) => got == want,
                        _ => true,
                    })
                && (by_name
                    || candidate
                        .param_types
                        .iter()
                        .zip(&base_callable.param_types)
                        .all(|(got, want)| param_type_overrides(got, want, &generics)))
        };
        let accepts = |cid: &CallableId| {
            *cid != base
                && self
                    .callables
                    .get(cid.idx())
                    .is_some_and(|candidate| candidate.has_body && overrides(candidate))
        };
        let mut seen: BTreeSet<TypeId> = ids.iter().copied().collect();
        let mut queue: Vec<TypeId> = ids.to_vec();
        let mut found: Vec<CallableId> = Vec::new();
        while let Some(id) = queue.pop() {
            for sub in self.subtypes.get(&id).into_iter().flatten() {
                if !seen.insert(*sub) {
                    continue;
                }
                queue.push(*sub);
                let mut own: Vec<CallableId> = self
                    .methods_of(*sub, &base_callable.name)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(accepts)
                    .collect();
                let has_explicit_impl = own.iter().any(|cid| {
                    self.callables
                        .get(cid.idx())
                        .is_some_and(|candidate| candidate.implements.is_some())
                });
                if has_explicit_impl {
                    own.retain(|cid| {
                        self.callables
                            .get(cid.idx())
                            .is_some_and(|candidate| candidate.implements.is_some())
                    });
                }
                if own.is_empty() && !base_callable.has_body {
                    // A subtype implementing a requirement through a base outside the
                    // hierarchy (`class B extends A implements I`, `A.run()`).
                    if let MethodLookup::Found(inherited) =
                        self.find_type_methods(&[*sub], &base_callable.name, 0)
                    {
                        found.extend(inherited.into_iter().filter(accepts));
                    }
                }
                found.extend(own);
            }
        }
        found.sort();
        found.dedup();
        found
    }

    /// Ensures every callable and type has a globally unique `qualified_name` by
    /// appending `#<start_line>` (and `#<index>` on same-line ties) only when duplicates exist
    /// (e.g. C++/Java overloads or Rust duplicate type/method names in one file).
    #[expect(
        clippy::too_many_lines,
        reason = "disambiguates duplicate callable and type qualified names via parallel per-file or global pass"
    )]
    fn disambiguate_qualified_names(&mut self) {
        let unique_clean_paths = self.files_by_path.len() == self.files.len()
            && self.files.iter().all(|file| !file.rel_path.contains("::"));
        if unique_clean_paths {
            let parts = parallel_map_chunks(&self.files, PARALLEL_MIN_FILES, |base, chunk| {
                let mut renames_c: Vec<(usize, String)> = Vec::new();
                let mut renames_t: Vec<(usize, String)> = Vec::new();
                let mut first_seen: HashMap<&str, usize> = HashMap::default();
                let mut file_dups: Vec<usize> = Vec::new();
                let mut seen_out: HashSet<String> = HashSet::default();
                for offset in 0..chunk.len() {
                    let file_idx = base.saturating_add(offset);
                    if let Some(cids) = self.callables_by_file.get(file_idx)
                        && cids.len() > 1
                    {
                        first_seen.clear();
                        file_dups.clear();
                        for &cid in cids {
                            let idx = cid.idx();
                            let Some(callable) = self.callables.get(idx) else {
                                continue;
                            };
                            match first_seen.entry(callable.qualified_name.as_str()) {
                                Entry::Occupied(mut occ) => {
                                    let prev = occ.get_mut();
                                    if *prev != usize::MAX {
                                        file_dups.push(*prev);
                                        *prev = usize::MAX;
                                    }
                                    file_dups.push(idx);
                                }
                                Entry::Vacant(vac) => {
                                    let _: &mut usize = vac.insert(idx);
                                }
                            }
                        }
                        if !file_dups.is_empty() {
                            if file_dups.len() > 1 {
                                file_dups.sort_unstable();
                            }
                            seen_out.clear();
                            for &idx in &file_dups {
                                if let Some(callable) = self.callables.get(idx) {
                                    let mut candidate = format!(
                                        "{}#{}",
                                        callable.qualified_name, callable.span.start_line
                                    );
                                    if !seen_out.insert(candidate.clone()) {
                                        candidate = format!("{candidate}#{}", callable.id.idx());
                                        let _: bool = seen_out.insert(candidate.clone());
                                    }
                                    renames_c.push((idx, candidate));
                                }
                            }
                        }
                    }
                    if let Some(tids) = self.types_by_file.get(file_idx)
                        && tids.len() > 1
                    {
                        first_seen.clear();
                        file_dups.clear();
                        for &tid in tids {
                            let idx = tid.idx();
                            let Some(type_decl) = self.types.get(idx) else {
                                continue;
                            };
                            match first_seen.entry(type_decl.qualified_name.as_str()) {
                                Entry::Occupied(mut occ) => {
                                    let prev = occ.get_mut();
                                    if *prev != usize::MAX {
                                        file_dups.push(*prev);
                                        *prev = usize::MAX;
                                    }
                                    file_dups.push(idx);
                                }
                                Entry::Vacant(vac) => {
                                    let _: &mut usize = vac.insert(idx);
                                }
                            }
                        }
                        if !file_dups.is_empty() {
                            if file_dups.len() > 1 {
                                file_dups.sort_unstable();
                            }
                            seen_out.clear();
                            for &idx in &file_dups {
                                if let Some(type_decl) = self.types.get(idx) {
                                    let mut candidate = format!(
                                        "{}#{}",
                                        type_decl.qualified_name, type_decl.span.start_line
                                    );
                                    if !seen_out.insert(candidate.clone()) {
                                        candidate = format!("{candidate}#{}", type_decl.id.idx());
                                        let _: bool = seen_out.insert(candidate.clone());
                                    }
                                    renames_t.push((idx, candidate));
                                }
                            }
                        }
                    }
                }
                (renames_c, renames_t)
            });
            for (renames_c, renames_t) in parts {
                for (idx, qname) in renames_c {
                    if let Some(callable) = self.callables.get_mut(idx) {
                        callable.qualified_name = qname;
                    }
                }
                for (idx, qname) in renames_t {
                    if let Some(type_decl) = self.types.get_mut(idx) {
                        type_decl.qualified_name = qname;
                    }
                }
            }
            return;
        }

        let (dup_callables, dup_types) = self.find_duplicate_qualified_names_global();
        if !dup_callables.is_empty() {
            let mut seen_callables: HashSet<String> =
                HashSet::with_capacity_and_hasher(dup_callables.len(), FxBuildHasher::default());
            for idx in dup_callables {
                if let Some(callable) = self.callables.get_mut(idx) {
                    let mut candidate =
                        format!("{}#{}", callable.qualified_name, callable.span.start_line);
                    if !seen_callables.insert(candidate.clone()) {
                        candidate = format!("{candidate}#{}", callable.id.idx());
                        let _: bool = seen_callables.insert(candidate.clone());
                    }
                    callable.qualified_name = candidate;
                }
            }
        }
        if !dup_types.is_empty() {
            let mut seen_types: HashSet<String> =
                HashSet::with_capacity_and_hasher(dup_types.len(), FxBuildHasher::default());
            for idx in dup_types {
                if let Some(type_decl) = self.types.get_mut(idx) {
                    let mut candidate =
                        format!("{}#{}", type_decl.qualified_name, type_decl.span.start_line);
                    if !seen_types.insert(candidate.clone()) {
                        candidate = format!("{candidate}#{}", type_decl.id.idx());
                        let _: bool = seen_types.insert(candidate.clone());
                    }
                    type_decl.qualified_name = candidate;
                }
            }
        }
    }

    /// Global fallback for [`Self::disambiguate_qualified_names`] when files share a `rel_path`
    /// or contain `"::"` in a path.
    fn find_duplicate_qualified_names_global(&self) -> (Vec<usize>, Vec<usize>) {
        let mut dup_callables: Vec<usize> = Vec::new();
        {
            let mut first_seen: HashMap<&str, usize> =
                HashMap::with_capacity_and_hasher(self.callables.len(), FxBuildHasher::default());
            for (idx, callable) in self.callables.iter().enumerate() {
                match first_seen.entry(callable.qualified_name.as_str()) {
                    Entry::Occupied(mut occ) => {
                        let prev = occ.get_mut();
                        if *prev != usize::MAX {
                            dup_callables.push(*prev);
                            *prev = usize::MAX;
                        }
                        dup_callables.push(idx);
                    }
                    Entry::Vacant(vac) => {
                        let _: &mut usize = vac.insert(idx);
                    }
                }
            }
        }
        dup_callables.sort_unstable();
        let mut dup_types: Vec<usize> = Vec::new();
        {
            let mut first_seen: HashMap<&str, usize> =
                HashMap::with_capacity_and_hasher(self.types.len(), FxBuildHasher::default());
            for (idx, type_decl) in self.types.iter().enumerate() {
                match first_seen.entry(type_decl.qualified_name.as_str()) {
                    Entry::Occupied(mut occ) => {
                        let prev = occ.get_mut();
                        if *prev != usize::MAX {
                            dup_types.push(*prev);
                            *prev = usize::MAX;
                        }
                        dup_types.push(idx);
                    }
                    Entry::Vacant(vac) => {
                        let _: &mut usize = vac.insert(idx);
                    }
                }
            }
        }
        dup_types.sort_unstable();
        (dup_callables, dup_types)
    }

    /// Ingests one extracted file into the global tables and lookup maps.
    #[expect(
        clippy::too_many_lines,
        clippy::cognitive_complexity,
        reason = "fills every per-file lookup table in one pass"
    )]
    fn ingest_file(&mut self, extracted: ExtractedFile, include_tests: bool) {
        let file_id = FileId(u32::try_from(self.files.len()).unwrap_or(u32::MAX));
        let rel_path = extracted.rel_path;
        let (dir_slice, file_name) = rel_path.rsplit_once('/').unwrap_or(("", rel_path.as_str()));
        let dir_len = dir_slice.len();
        let stem = file_name
            .split_once('.')
            .map_or(file_name, |(part, _)| part);

        let _: Option<FileId> = self.files_by_path.insert(rel_path.clone(), file_id);
        if !self.indexed_dirs.contains(dir_slice) {
            let _: bool = self.indexed_dirs.insert(dir_slice.to_owned());
        }
        push_str_map_val(&mut self.files_by_dir, dir_slice, file_id);
        push_str_map_val(&mut self.files_by_stem, stem, file_id);

        if let Some(pkg) = extracted.hir.package.as_deref() {
            if pkg.contains('.') {
                self.note_source_root(dir_slice, &pkg.replace('.', "/"));
            } else if pkg.contains('/') {
                self.note_source_root(dir_slice, pkg);
            } else {
                // Single-segment package says nothing about directory layout.
            }
        }

        let skip_file_types = extracted.is_test && !include_tests;
        let needs_qname = !skip_file_types
            && (!extracted.hir.types.is_empty() || !extracted.hir.callables.is_empty());
        let rel_prefix_len = rel_path.len().saturating_add(2);
        let file_qname_prefix = if needs_qname {
            let extra = extracted
                .hir
                .package
                .as_deref()
                .map_or(0, |pkg| pkg.len().saturating_add(1));
            let mut prefix = String::with_capacity(rel_prefix_len.saturating_add(extra));
            prefix.push_str(&rel_path);
            prefix.push_str("::");
            if let Some(pkg) = extracted.hir.package.as_deref() {
                prefix.push_str(pkg);
                prefix.push('.');
            }
            prefix
        } else {
            String::new()
        };

        let module = extracted
            .module
            .or_else(|| extracted.hir.package.clone())
            .unwrap_or_else(|| dir_slice.to_owned());
        let dir_owned = dir_slice.to_owned();
        let dir_path = rel_path.get(..dir_len).unwrap_or("");
        let has_glob_imports = extracted.hir.imports.iter().any(|import| import.is_glob);
        self.file_has_glob_imports.push(has_glob_imports);
        self.files.push(IndexedFile {
            id: file_id,
            rel_path: rel_path.clone(),
            dir_path: dir_owned,
            language_id: extracted.language_id,
            is_test: extracted.is_test,
            module,
            package: extracted.hir.package,
            import_by_name: first_import_by_name(&extracted.hir.imports),
            imports: extracted.hir.imports,
            os_tags: extracted.os_tags,
            import_resolutions: extracted.import_resolutions,
            import_candidates: extracted.import_candidates,
            member_candidates: extracted.member_candidates,
            nested_simple_names: extracted.flags.nested_simple_names,
            subtyping: extracted.subtyping,
            dir_visible: extracted.flags.dir_visible,
            overloading: extracted.flags.overloading,
            locals_type_earlier_uses: extracted.flags.locals_type_earlier_uses,
            is_module: extracted.hir.is_module,
            mod_files: Vec::new(),
            mod_decls: extracted.hir.mod_decls,
            mod_candidates: extracted.mod_candidates,
            default_export_members: extracted.hir.default_export_members,
            glob_exports: extracted.hir.glob_exports,
            stub_for: extracted.stub_for,
            shadowed_stub: false,
        });

        let mut file_types: Vec<TypeId> = if skip_file_types {
            Vec::new()
        } else {
            Vec::with_capacity(extracted.hir.types.len())
        };
        let mut file_types_short: HashMap<SymId, Vec<TypeId>> = if skip_file_types
            || extracted.hir.types.is_empty()
        {
            HashMap::default()
        } else {
            HashMap::with_capacity_and_hasher(extracted.hir.types.len(), FxBuildHasher::default())
        };
        let mut last_pkg_end: usize = 0;
        let mut last_type_idx: Option<usize> = None;
        for type_decl in extracted.hir.types {
            if let Some((pkg_path, _name)) = type_decl.name.rsplit_once('/') {
                if !skip_file_types {
                    self.has_slash_types = true;
                }
                let same_pkg = last_type_idx.is_some_and(|idx| {
                    self.types
                        .get(idx)
                        .and_then(|prev| prev.name.get(..last_pkg_end))
                        == Some(pkg_path)
                });
                if !same_pkg {
                    self.note_source_root(dir_path, pkg_path);
                    last_pkg_end = pkg_path.len();
                    last_type_idx = (!skip_file_types).then_some(self.types.len());
                }
            }
            if skip_file_types {
                continue;
            }
            let type_id = TypeId(u32::try_from(self.types.len()).unwrap_or(u32::MAX));
            let qualified_name = join_qname(&file_qname_prefix, &type_decl.name);
            let type_name_sym = self.interner.intern(&type_decl.name);
            self.types_by_name
                .entry(type_name_sym)
                .or_default()
                .push(type_id);
            let short = short_type_name(&type_decl.name);
            let (short_sym, dotted) = if short.len() == type_decl.name.len() {
                (type_name_sym, type_decl.name.clone())
            } else {
                (
                    self.interner.intern(short),
                    dotted_name(&type_decl.name).into_owned(),
                )
            };
            file_types_short.entry(short_sym).or_default().push(type_id);
            self.types_by_short_name
                .entry(short_sym)
                .or_default()
                .push(type_id);
            file_types.push(type_id);
            self.dotted_type_names.push(dotted);
            self.types.push(IndexedType {
                id: type_id,
                file_id,
                name: type_decl.name,
                qualified_name,
                kind: type_decl.kind,
                type_params: type_decl.type_params,
                fields: type_decl.fields,
                methods: type_decl.methods,
                method_sigs: type_decl.method_sigs,
                alias_target: type_decl.alias_target,
                is_test: extracted.is_test,
                span: type_decl.span,
                display_name: type_decl.display_name,
                namespace: type_decl.namespace,
            });
        }
        if !file_types.is_empty() {
            extend_str_map_slice(&mut self.types_by_dir, dir_path, &file_types);
            let dir_short = if let Some(existing) = self.types_by_dir_short.get_mut(dir_path) {
                existing
            } else {
                self.types_by_dir_short
                    .entry(dir_path.to_owned())
                    .or_default()
            };
            #[expect(
                clippy::iter_over_hash_type,
                reason = "each key inserts into its own independent bucket in TypeId order"
            )]
            for (&short_sym, ids) in &file_types_short {
                dir_short
                    .entry(short_sym)
                    .or_default()
                    .extend_from_slice(ids);
            }
            if let Some(file) = self.files.get(file_id.idx())
                && !file.module.is_empty()
                && file.module != dir_path
            {
                let file_module = file.module.as_str();
                if !self.indexed_dirs.contains(file_module) {
                    let _: bool = self.indexed_dirs.insert(file_module.to_owned());
                }
                let mod_short = if let Some(existing) = self.types_by_dir_short.get_mut(file_module)
                {
                    existing
                } else {
                    self.types_by_dir_short
                        .entry(file_module.to_owned())
                        .or_default()
                };
                #[expect(
                    clippy::iter_over_hash_type,
                    reason = "each key inserts into its own independent bucket in TypeId order"
                )]
                for (&short_sym, ids) in &file_types_short {
                    mod_short
                        .entry(short_sym)
                        .or_default()
                        .extend_from_slice(ids);
                }
            }
        }
        self.types_by_file_short.push(file_types_short);
        self.types_by_file.push(file_types);

        let mut local_to_global: Vec<Option<CallableId>> =
            Vec::with_capacity(extracted.hir.callables.len());
        let mut file_callables: Vec<CallableId> = Vec::with_capacity(extracted.hir.callables.len());

        let mut last_owner: Option<(SymId, SymId, (u32, u32))> = None;
        let mut owner_qname_prefix = String::new();
        let rel_qname_prefix = file_qname_prefix.get(..rel_prefix_len).unwrap_or("");

        for mut callable in extracted.hir.callables {
            let callable_is_test = extracted.is_test || callable.is_test;
            if callable_is_test && !include_tests {
                local_to_global.push(None);
                continue;
            }
            let cid = CallableId(u32::try_from(self.callables.len()).unwrap_or(u32::MAX));
            let owner_info = if let Some(owner) = callable.owner_type.as_deref() {
                let (owner_sym, owner_short_sym, range) =
                    if let Some((prev_sym, prev_short_sym, prev_range)) = last_owner
                        && self.interner.resolve(prev_sym) == owner
                    {
                        (prev_sym, prev_short_sym, prev_range)
                    } else {
                        let owner_sym = self.interner.intern(owner);
                        let owner_short = normalize_type_name(owner);
                        let owner_short_sym = if owner_short.len() == owner.len() {
                            owner_sym
                        } else {
                            self.interner.intern(owner_short)
                        };
                        let range = substr_range(owner, owner_short);
                        last_owner = Some((owner_sym, owner_short_sym, range));
                        owner_qname_prefix.clear();
                        owner_qname_prefix.reserve(
                            rel_qname_prefix
                                .len()
                                .saturating_add(owner.len())
                                .saturating_add(1),
                        );
                        owner_qname_prefix.push_str(rel_qname_prefix);
                        owner_qname_prefix.push_str(owner);
                        owner_qname_prefix.push('.');
                        (owner_sym, owner_short_sym, range)
                    };
                Some((owner_sym, owner_short_sym, range))
            } else {
                None
            };
            let qualified_name = if owner_info.is_some() {
                join_qname(&owner_qname_prefix, &callable.name)
            } else {
                join_qname(&file_qname_prefix, &callable.name)
            };
            let param_types: Vec<String> = if callable.params.is_empty() {
                Vec::new()
            } else {
                callable
                    .params
                    .into_iter()
                    .map(|param| param.type_name)
                    .collect()
            };
            // A macro lives in its own namespace: only a `name!` invocation names it.
            if callable.kind == CallableKind::Macro {
                callable.name.push('!');
            }

            let callable_name_sym = self.interner.intern(&callable.name);
            self.callables_by_name
                .entry(callable_name_sym)
                .or_default()
                .push(cid);
            file_callables.push(cid);
            let owner_short_range = if let Some((owner_sym, owner_short_sym, range)) = owner_info {
                self.callables_by_owner_method
                    .entry((owner_sym, callable_name_sym))
                    .or_default()
                    .push(cid);
                self.callables_by_name_owner_short
                    .entry((callable_name_sym, owner_short_sym))
                    .or_default()
                    .push(cid);
                range
            } else {
                (0, 0)
            };

            let is_declaration = !callable.has_body
                && !callable.is_overload_signature
                && callable.owner_type.is_some();
            self.callables.push(IndexedCallable {
                id: cid,
                file_id,
                name: callable.name,
                qualified_name,
                kind: callable.kind,
                owner_type: callable.owner_type,
                type_params: callable.type_params,
                param_types,
                return_types: callable.return_types,
                is_test: callable_is_test,
                is_property: callable.is_property,
                is_static: callable.is_static,
                consumes_self: callable.consumes_self,
                owner_is_ref: callable.owner_is_ref,
                is_c_exported: callable.is_c_exported,
                c_abi_export: callable.c_abi_export,
                visibility: callable.visibility,
                is_variadic: callable.is_variadic,
                optional_params: callable.optional_params,
                param_labels: callable.param_labels,
                is_final: callable.is_final,
                is_virtual: callable.is_virtual,
                has_body: callable.has_body,
                is_declaration,
                implements: callable.implements,
                returned_values: callable.returned_values,
                is_initializer: callable.is_initializer,
                superseded_at: callable.superseded_at,
                span: callable.span,
                owner_short_range,
            });
            local_to_global.push(Some(cid));
        }
        if !file_callables.is_empty() {
            extend_str_map_slice(&mut self.callables_by_dir, dir_path, &file_callables);
        }
        self.callables_by_file.push(file_callables);

        self.ingest_bindings(file_id, &local_to_global, extracted.hir.bindings);
        self.ingest_calls(file_id, &local_to_global, extracted.hir.calls);
        self.ingest_generated(file_id, extracted.hir.generated);
    }

    /// Serial file ingestion path used for small workspaces (`< PARALLEL_MIN_FILES`) and
    /// single-core hosts so unit tests and small repos pay zero thread-spawn overhead.
    #[expect(
        clippy::too_many_lines,
        reason = "pre-sizes every lookup map and runs the serial per-file ingest loop"
    )]
    fn ingest_files_serial(
        extracted: Vec<ExtractedFile>,
        meta: WorkspaceMeta,
        include_tests: bool,
    ) -> (Self, IngestSideTables) {
        let file_count = extracted.len();
        let mut type_count = 0_usize;
        let mut callable_count = 0_usize;
        let mut binding_count = 0_usize;
        let mut call_count = 0_usize;
        let mut evidence_count = 0_usize;
        let mut trait_impl_count = 0_usize;
        for file in &extracted {
            evidence_count = evidence_count.saturating_add(file.hir.implementations.len());
            trait_impl_count = trait_impl_count.saturating_add(file.hir.trait_impls.len());
            if !file.is_test || include_tests {
                type_count = type_count.saturating_add(file.hir.types.len());
                callable_count = callable_count.saturating_add(file.hir.callables.len());
                binding_count = binding_count.saturating_add(file.hir.bindings.len());
                call_count = call_count.saturating_add(file.hir.calls.len());
            }
        }
        let half_callables = callable_count >> 1_u32;
        let dir_est = file_count >> 2_u32;

        let mut index = Self {
            files: Vec::with_capacity(file_count),
            callables: Vec::with_capacity(callable_count),
            types: Vec::with_capacity(type_count),
            bindings: Vec::with_capacity(binding_count),
            calls: Vec::with_capacity(call_count),
            calls_by_start: Vec::with_capacity(file_count),
            meta,
            interner: StringInterner::with_capacity(type_count.saturating_add(callable_count)),
            callables_by_name: HashMap::with_capacity_and_hasher(
                half_callables,
                FxBuildHasher::default(),
            ),
            callables_by_name_owner_short: HashMap::with_capacity_and_hasher(
                callable_count,
                FxBuildHasher::default(),
            ),
            callables_by_dir: HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default()),
            callables_by_owner_method: HashMap::with_capacity_and_hasher(
                callable_count,
                FxBuildHasher::default(),
            ),
            types_by_name: HashMap::with_capacity_and_hasher(type_count, FxBuildHasher::default()),
            files_by_path: HashMap::with_capacity_and_hasher(file_count, FxBuildHasher::default()),
            types_by_file: Vec::with_capacity(file_count),
            types_by_dir: HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default()),
            callables_by_file: Vec::with_capacity(file_count),
            indexed_dirs: HashSet::with_capacity_and_hasher(dir_est, FxBuildHasher::default()),
            types_by_short_name: HashMap::with_capacity_and_hasher(
                type_count,
                FxBuildHasher::default(),
            ),
            files_by_stem: HashMap::with_capacity_and_hasher(file_count, FxBuildHasher::default()),
            globals_by_name: HashMap::with_capacity_and_hasher(
                binding_count >> 3_u32,
                FxBuildHasher::default(),
            ),
            bindings_by_file_name: Vec::with_capacity(file_count),
            files_by_dir: HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default()),
            types_by_dir_short: HashMap::with_capacity_and_hasher(
                dir_est,
                FxBuildHasher::default(),
            ),
            types_by_file_short: Vec::with_capacity(file_count),
            dotted_type_names: Vec::with_capacity(type_count),
            file_has_glob_imports: Vec::with_capacity(file_count),
            ..Self::default()
        };
        let mut evidence: Vec<(FileId, hir::ImplementsEvidence)> =
            Vec::with_capacity(evidence_count);
        let mut trait_impls: Vec<(FileId, hir::TraitImpl)> = Vec::with_capacity(trait_impl_count);
        let mut unconstrained_blankets: Vec<(FileId, String)> = Vec::new();
        let mut stdlib_blankets: Vec<(FileId, String, String)> = Vec::new();
        for mut file in extracted {
            let file_id = FileId(u32::try_from(index.files.len()).unwrap_or(u32::MAX));
            evidence.extend(
                mem::take(&mut file.hir.implementations)
                    .into_iter()
                    .map(|entry| (file_id, entry)),
            );
            trait_impls.extend(
                mem::take(&mut file.hir.trait_impls)
                    .into_iter()
                    .map(|entry| (file_id, entry)),
            );
            unconstrained_blankets.extend(
                mem::take(&mut file.hir.unconstrained_blanket_traits)
                    .into_iter()
                    .map(|trait_name| (file_id, trait_name)),
            );
            stdlib_blankets.extend(
                mem::take(&mut file.hir.stdlib_blanket_traits)
                    .into_iter()
                    .map(|(bound, trait_name)| (file_id, bound, trait_name)),
            );
            index.ingest_file(file, include_tests);
        }
        let side = IngestSideTables {
            evidence,
            trait_impls,
            unconstrained_blankets,
            stdlib_blankets,
        };
        (index, side)
    }

    /// Lock-free parallel file ingestion using prefix-sum ID offsets, parallel per-chunk file
    /// preparation with chunk-local string deduplication, deterministic interner merge, and
    /// parallel independent lookup-map construction.
    fn ingest_files_parallel(
        extracted: Vec<ExtractedFile>,
        meta: WorkspaceMeta,
        include_tests: bool,
        workers: usize,
    ) -> (Self, IngestSideTables) {
        let file_count = extracted.len();
        let (offsets, totals) = compute_file_offsets(&extracted, include_tests);

        // Stage 1: split owned files into contiguous chunks and prepare them in parallel.
        let chunk_size = parallel_chunk_size(file_count, workers);
        let mut file_chunks: Vec<(Vec<ExtractedFile>, &[FileOffsets], IngestTotals)> =
            Vec::with_capacity(workers);
        let mut remaining = extracted;
        let mut remaining_offsets = offsets.as_slice();
        let mut next_types = totals.types;
        let mut next_callables = totals.callables;
        let mut next_bindings = totals.bindings;
        let mut next_calls = totals.calls;
        while !remaining.is_empty() {
            let split_at = remaining.len().saturating_sub(chunk_size);
            let tail_files = remaining.split_off(split_at);
            let (head_off, tail_off) = remaining_offsets.split_at(split_at);
            remaining_offsets = head_off;
            let first = tail_off.first().copied().unwrap_or(FileOffsets {
                file_id: FileId(0),
                type_start: next_types,
                callable_start: next_callables,
                binding_start: next_bindings,
                call_start: next_calls,
            });
            let chunk_totals = IngestTotals {
                types: next_types.saturating_sub(first.type_start),
                callables: next_callables.saturating_sub(first.callable_start),
                bindings: next_bindings.saturating_sub(first.binding_start),
                calls: next_calls.saturating_sub(first.call_start),
                evidence: 0,
                trait_impls: 0,
            };
            next_types = first.type_start;
            next_callables = first.callable_start;
            next_bindings = first.binding_start;
            next_calls = first.call_start;
            file_chunks.push((tail_files, tail_off, chunk_totals));
        }
        file_chunks.reverse();

        let prepared_chunks: Vec<PreparedChunk> = thread::scope(|scope| {
            #[expect(
                clippy::needless_collect,
                reason = "must spawn all worker threads before joining any of them"
            )]
            let handles: Vec<_> = file_chunks
                .into_iter()
                .map(|(chunk_files, chunk_offsets, chunk_totals)| {
                    scope.spawn(move || {
                        prepare_chunk(chunk_files, chunk_offsets, chunk_totals, include_tests)
                    })
                })
                .collect();
            handles
                .into_iter()
                .filter_map(|handle| handle.join().ok())
                .collect()
        });

        Self::finalize_prepared_chunks(prepared_chunks, file_count, totals, meta, None)
    }

    /// Parallel ingestion directly from shared `&[Arc<ExtractedFile>]` skeletons, optionally
    /// reusing a pre-built [`StringInterner`] seed so unchanged symbols skip hashing & merging.
    fn ingest_skeleton_arcs_parallel(
        files: &[Arc<ExtractedFile>],
        meta: WorkspaceMeta,
        include_tests: bool,
        workers: usize,
        interner_seed: Option<StringInterner>,
    ) -> (Self, IngestSideTables) {
        type SkeletonChunkSpec<'files> = (
            &'files [Arc<ExtractedFile>],
            &'files [FileOffsets],
            IngestTotals,
        );
        let file_count = files.len();
        let (offsets, totals) = compute_file_offsets(files, include_tests);
        let chunk_size = parallel_chunk_size(file_count, workers);

        let mut chunk_specs: Vec<SkeletonChunkSpec<'_>> = Vec::with_capacity(workers);
        let mut pos = 0_usize;
        while pos < file_count {
            let end = pos.saturating_add(chunk_size).min(file_count);
            let slice_files = files.get(pos..end).unwrap_or(&[]);
            let slice_off = offsets.get(pos..end).unwrap_or(&[]);
            let first = slice_off.first().copied().unwrap_or(FileOffsets {
                file_id: FileId(0),
                type_start: totals.types,
                callable_start: totals.callables,
                binding_start: totals.bindings,
                call_start: totals.calls,
            });
            let (next_t, next_c, next_b, next_calls) = offsets.get(end).map_or(
                (
                    totals.types,
                    totals.callables,
                    totals.bindings,
                    totals.calls,
                ),
                |next| {
                    (
                        next.type_start,
                        next.callable_start,
                        next.binding_start,
                        next.call_start,
                    )
                },
            );
            let chunk_totals = IngestTotals {
                types: next_t.saturating_sub(first.type_start),
                callables: next_c.saturating_sub(first.callable_start),
                bindings: next_b.saturating_sub(first.binding_start),
                calls: next_calls.saturating_sub(first.call_start),
                evidence: 0,
                trait_impls: 0,
            };
            chunk_specs.push((slice_files, slice_off, chunk_totals));
            pos = end;
        }

        let seed_ref = interner_seed.as_ref();
        let prepared_chunks: Vec<PreparedChunk> = thread::scope(|scope| {
            #[expect(
                clippy::needless_collect,
                reason = "must spawn all worker threads before joining any of them"
            )]
            let handles: Vec<_> = chunk_specs
                .into_iter()
                .map(|(chunk_files, chunk_offsets, chunk_totals)| {
                    scope.spawn(move || {
                        prepare_chunk_arcs(
                            chunk_files,
                            chunk_offsets,
                            chunk_totals,
                            include_tests,
                            seed_ref,
                        )
                    })
                })
                .collect();
            handles
                .into_iter()
                .filter_map(|handle| handle.join().ok())
                .collect()
        });

        Self::finalize_prepared_chunks(prepared_chunks, file_count, totals, meta, interner_seed)
    }

    /// Merges prepared chunks (Stages 2-4) into a [`Workspace`] and [`IngestSideTables`].
    #[expect(
        clippy::too_many_lines,
        reason = "orchestrates interner merge, parallel map builds, and parallel vec concatenation"
    )]
    fn finalize_prepared_chunks(
        mut prepared_chunks: Vec<PreparedChunk>,
        file_count: usize,
        totals: IngestTotals,
        meta: WorkspaceMeta,
        interner_seed: Option<StringInterner>,
    ) -> (Self, IngestSideTables) {
        // Stage 2: merge chunk-local interners in exact chunk order.
        let (interner, sym_maps): (StringInterner, Vec<ChunkSymMap>) =
            if let Some(mut seed) = interner_seed {
                let extra_total: usize = prepared_chunks
                    .iter()
                    .map(|chunk| chunk.interner.len())
                    .sum();
                if extra_total > 0 {
                    seed.reserve_total(seed.len().saturating_add(extra_total));
                }
                let mut maps = Vec::with_capacity(prepared_chunks.len());
                for chunk in &prepared_chunks {
                    if chunk.interner.is_empty() {
                        maps.push(ChunkSymMap::Seeded(Vec::new()));
                    } else {
                        let mut map = Vec::with_capacity(chunk.interner.len());
                        for (hash, text) in chunk.interner.iter_hashes_and_strs() {
                            map.push(seed.intern_with_hash(hash, text));
                        }
                        maps.push(ChunkSymMap::Seeded(map));
                    }
                }
                (seed, maps)
            } else {
                let estimated_syms = prepared_chunks
                    .iter()
                    .map(|chunk| chunk.interner.len())
                    .sum::<usize>()
                    .min(totals.types.saturating_add(totals.callables));
                let mut interner = prepared_chunks
                    .first_mut()
                    .map_or_else(StringInterner::new, |first| mem::take(&mut first.interner));
                interner.reserve_total(estimated_syms);
                let mut maps: Vec<ChunkSymMap> = Vec::with_capacity(prepared_chunks.len());
                if !prepared_chunks.is_empty() {
                    let chunk0_len = interner.len();
                    maps.push(ChunkSymMap::Dense(
                        (0..chunk0_len)
                            .map(|idx| SymId(u32::try_from(idx).unwrap_or(u32::MAX)))
                            .collect(),
                    ));
                    for chunk in prepared_chunks.iter().skip(1) {
                        let mut map = Vec::with_capacity(chunk.interner.len());
                        for (hash, text) in chunk.interner.iter_hashes_and_strs() {
                            map.push(interner.intern_with_hash(hash, text));
                        }
                        maps.push(ChunkSymMap::Dense(map));
                    }
                }
                (interner, maps)
            };

        // Stage 3: build independent global lookup maps in parallel, iterating chunks in order.
        let dir_est = file_count >> 2_u32;
        let chunks_ref = &prepared_chunks;
        let sym_maps_ref = &sym_maps;
        let (
            callables_by_owner_method,
            callables_by_name_owner_short,
            callables_by_name,
            types_by_name,
            types_by_short_name,
            globals_by_name,
            (files_by_path, files_by_stem),
            (files_by_dir, indexed_dirs, callables_by_dir),
            (types_by_dir, types_by_dir_short, source_roots),
            types_by_file_short,
        ) = thread::scope(|scope| {
            let h_owner_method = scope
                .spawn(move || build_owner_method_map(chunks_ref, sym_maps_ref, totals.callables));
            let h_name_owner_short = scope.spawn(move || {
                build_name_owner_short_map(chunks_ref, sym_maps_ref, totals.callables)
            });
            let h_callables_by_name = scope.spawn(move || {
                build_callables_by_name_map(chunks_ref, sym_maps_ref, totals.callables)
            });
            let h_types_by_name = scope
                .spawn(move || build_types_by_name_map(chunks_ref, sym_maps_ref, totals.types));
            let h_types_by_short = scope.spawn(move || {
                build_types_by_short_name_map(chunks_ref, sym_maps_ref, totals.types)
            });
            let h_globals = scope.spawn(move || {
                build_globals_by_name_map(chunks_ref, sym_maps_ref, totals.bindings)
            });
            let h_path_stem =
                scope.spawn(move || build_file_path_and_stem_maps(chunks_ref, file_count));
            let h_dir_files =
                scope.spawn(move || build_dir_file_and_callable_maps(chunks_ref, dir_est));
            let h_dir_types =
                scope.spawn(move || build_dir_type_maps(chunks_ref, sym_maps_ref, dir_est));
            let by_file_short =
                build_types_by_file_short_parallel(chunks_ref, sym_maps_ref, file_count);
            (
                h_owner_method.join().unwrap_or_default(),
                h_name_owner_short.join().unwrap_or_default(),
                h_callables_by_name.join().unwrap_or_default(),
                h_types_by_name.join().unwrap_or_default(),
                h_types_by_short.join().unwrap_or_default(),
                h_globals.join().unwrap_or_default(),
                h_path_stem.join().unwrap_or_default(),
                h_dir_files.join().unwrap_or_default(),
                h_dir_types.join().unwrap_or_default(),
                by_file_short,
            )
        });

        // Stage 4: move flat Vec tables from chunks into exact-capacity Workspace storage in
        // parallel while dropping chunk-local scratch tables concurrently.
        let chunk_count = prepared_chunks.len();
        let mut files_parts = Vec::with_capacity(chunk_count);
        let mut glob_parts = Vec::with_capacity(chunk_count);
        let mut types_parts = Vec::with_capacity(chunk_count);
        let mut dotted_parts = Vec::with_capacity(chunk_count);
        let mut types_by_file_parts = Vec::with_capacity(chunk_count);
        let mut callables_parts = Vec::with_capacity(chunk_count);
        let mut callables_by_file_parts = Vec::with_capacity(chunk_count);
        let mut bindings_parts = Vec::with_capacity(chunk_count);
        let mut bindings_by_file_parts = Vec::with_capacity(chunk_count);
        let mut calls_parts = Vec::with_capacity(chunk_count);
        let mut calls_by_start_parts = Vec::with_capacity(chunk_count);
        let mut evidence_parts = Vec::with_capacity(chunk_count);
        let mut trait_impl_parts = Vec::with_capacity(chunk_count);
        let mut unconstrained_parts = Vec::with_capacity(chunk_count);
        let mut stdlib_parts = Vec::with_capacity(chunk_count);
        let mut generated_parts = Vec::with_capacity(chunk_count);
        let mut has_slash_types = false;

        for chunk in &mut prepared_chunks {
            has_slash_types |= chunk.has_slash_types;
            files_parts.push(mem::take(&mut chunk.files));
            glob_parts.push(mem::take(&mut chunk.file_has_glob_imports));
            types_parts.push(mem::take(&mut chunk.types));
            dotted_parts.push(mem::take(&mut chunk.dotted_type_names));
            types_by_file_parts.push(mem::take(&mut chunk.types_by_file));
            callables_parts.push(mem::take(&mut chunk.callables));
            callables_by_file_parts.push(mem::take(&mut chunk.callables_by_file));
            bindings_parts.push(mem::take(&mut chunk.bindings));
            bindings_by_file_parts.push(mem::take(&mut chunk.bindings_by_file_name));
            calls_parts.push(mem::take(&mut chunk.calls));
            calls_by_start_parts.push(mem::take(&mut chunk.calls_by_start));
            evidence_parts.push(mem::take(&mut chunk.evidence));
            trait_impl_parts.push(mem::take(&mut chunk.trait_impls));
            unconstrained_parts.push(mem::take(&mut chunk.unconstrained_blankets));
            stdlib_parts.push(mem::take(&mut chunk.stdlib_blankets));
            generated_parts.push(mem::take(&mut chunk.generated));
        }

        let (
            calls,
            bindings,
            callables,
            (types, dotted_type_names),
            (
                files,
                file_has_glob_imports,
                types_by_file,
                callables_by_file,
                bindings_by_file_name,
                calls_by_start,
            ),
            (evidence, trait_impls, unconstrained_blankets, stdlib_blankets, generated),
        ) = thread::scope(|scope| {
            let h_calls = scope.spawn(move || concat_vecs(calls_parts, totals.calls));
            let h_bindings = scope.spawn(move || concat_vecs(bindings_parts, totals.bindings));
            let h_callables = scope.spawn(move || concat_vecs(callables_parts, totals.callables));
            let h_types = scope.spawn(move || {
                (
                    concat_vecs(types_parts, totals.types),
                    concat_vecs(dotted_parts, totals.types),
                )
            });
            let h_file_vecs = scope.spawn(move || {
                (
                    concat_vecs(files_parts, file_count),
                    concat_vecs(glob_parts, file_count),
                    concat_vecs(types_by_file_parts, file_count),
                    concat_vecs(callables_by_file_parts, file_count),
                    concat_vecs(bindings_by_file_parts, file_count),
                    concat_vecs(calls_by_start_parts, file_count),
                )
            });
            let side_vecs = (
                concat_vecs(evidence_parts, totals.evidence),
                concat_vecs(trait_impl_parts, totals.trait_impls),
                concat_vecs(unconstrained_parts, 0),
                concat_vecs(stdlib_parts, 0),
                concat_vecs(generated_parts, 0),
            );
            drop(thread::spawn(move || {
                drop(prepared_chunks);
                drop(sym_maps);
            }));
            (
                h_calls.join().unwrap_or_default(),
                h_bindings.join().unwrap_or_default(),
                h_callables.join().unwrap_or_default(),
                h_types.join().unwrap_or_default(),
                h_file_vecs.join().unwrap_or_default(),
                side_vecs,
            )
        });

        let mut index = Self {
            files,
            callables,
            types,
            bindings,
            calls,
            calls_by_start,
            meta,
            interner,
            callables_by_name,
            callables_by_name_owner_short,
            callables_by_dir,
            callables_by_owner_method,
            types_by_name,
            files_by_path,
            types_by_file,
            types_by_dir,
            callables_by_file,
            indexed_dirs,
            types_by_short_name,
            files_by_stem,
            source_roots,
            globals_by_name,
            bindings_by_file_name,
            files_by_dir,
            types_by_dir_short,
            types_by_file_short,
            dotted_type_names,
            file_has_glob_imports,
            has_slash_types,
            ..Self::default()
        };
        for (file_id, entries) in generated {
            index.ingest_generated(file_id, entries);
        }
        let side = IngestSideTables {
            evidence,
            trait_impls,
            unconstrained_blankets,
            stdlib_blankets,
        };
        (index, side)
    }

    /// Indexes a file's [`hir::GeneratedName`]s against its own declarations and rpcs.
    #[expect(clippy::too_many_lines, reason = "one arm per kind of generated name")]
    fn ingest_generated(&mut self, file_id: FileId, generated: Vec<hir::GeneratedName>) {
        let (dir, rel_path) = self
            .files
            .get(file_id.idx())
            .map_or_else(Default::default, |file| {
                (file.dir_path.clone(), file.rel_path.clone())
            });
        let stem = file_stem(&rel_path);
        for entry in generated {
            // A build file binding an import path to a `.proto` file's generated code.
            if let Some(src) = entry.declared.strip_prefix(hir::GENERATED_MODULE_BINDING) {
                if let Some(module) = entry.module.as_deref() {
                    let target = generated_file_module(&entry.language, &join_rel(&dir, src));
                    let norm_mod = normalize_generated_module(module);
                    if entry.language == "go" || target.starts_with("#file:go:") {
                        let _: bool = self
                            .generated_extras
                            .generated_go_modules
                            .insert(norm_mod.clone());
                    }
                    let bound = self
                        .generated_extras
                        .module_aliases
                        .entry(norm_mod)
                        .or_default();
                    if !bound.contains(&target) {
                        bound.push(target);
                    }
                }
                continue;
            }
            // A Bazel root file naming a repository whose files the workspace holds.
            if entry.declared == hir::GENERATED_REPO_BINDING {
                let target = entry.module.as_deref().unwrap_or("");
                if let Some(target_dir) = join_normalized(&dir, target) {
                    let key = (dir.clone(), entry.name);
                    let _: &mut String = self
                        .generated_extras
                        .repo_dirs
                        .entry(key)
                        .or_insert(target_dir);
                }
                continue;
            }
            let Some(type_id) = self.types_by_file.get(file_id.idx()).and_then(|ids| {
                ids.iter().copied().find(|id| {
                    self.types
                        .get(id.idx())
                        .is_some_and(|decl| decl.name == entry.declared)
                })
            }) else {
                continue;
            };
            let modules: Vec<Option<String>> = entry.module.as_deref().map_or_else(
                || vec![None],
                |raw| {
                    let by_path = raw.contains(hir::GENERATED_STEM);
                    let filled = raw.replace(hir::GENERATED_STEM, stem);
                    let in_dir = if dir.is_empty() {
                        normalize_generated_module(&filled)
                    } else {
                        normalize_generated_module(&format!("{dir}/{filled}"))
                    };
                    if entry.language == "go" {
                        // A relative Go module (`go_package = "foopb"`, or none at all:
                        // Bazel sets the real `importpath`, conventionally `<module>/<the
                        // .proto's dir>/foopb`) is keyed by the `.proto`'s directory too;
                        // [`Self::lookup_generated_as`] matches it against the trailing
                        // segments of an import path. Each file's names are also keyed by
                        // the file, for a build file's binding of its import path.
                        let relative = !filled
                            .split('/')
                            .next()
                            .is_some_and(|head| head.contains('.'));
                        let module = if relative {
                            for go_mod in &self.meta.go_modules {
                                let qualified = if in_dir.is_empty() {
                                    normalize_generated_module(go_mod)
                                } else {
                                    normalize_generated_module(&format!("{go_mod}/{in_dir}"))
                                };
                                let _: bool =
                                    self.generated_extras.generated_go_modules.insert(qualified);
                            }
                            in_dir
                        } else {
                            let full_mod = normalize_generated_module(&filled);
                            let _: bool = self
                                .generated_extras
                                .generated_go_modules
                                .insert(full_mod.clone());
                            full_mod
                        };
                        vec![
                            Some(module),
                            Some(generated_file_module(&entry.language, &rel_path)),
                        ]
                    } else if by_path {
                        // A module named after the file (Python `user_pb2`) is generated
                        // into a directory of the caller's choosing: keyed by every
                        // trailing run of its path segments.
                        let mut tails = vec![Some(in_dir.clone())];
                        let mut rest = in_dir.as_str();
                        while let Some((_, tail)) = rest.split_once('/') {
                            tails.push(Some(tail.to_owned()));
                            rest = tail;
                        }
                        tails
                    } else {
                        vec![Some(normalize_generated_module(&filled))]
                    }
                },
            );
            let name = normalize_generated_name(&entry.name);
            let _: bool = self.generated_languages.insert(entry.language.clone());
            let mut keys = vec![entry.language.clone()];
            if entry.role != hir::GeneratedRole::Type {
                keys.push(generated_role_key(&entry.language, entry.role));
            }
            for module in &modules {
                for lang_key in &keys {
                    let ids = self
                        .generated_types
                        .entry((lang_key.clone(), module.clone(), name.clone()))
                        .or_default();
                    if !ids.contains(&type_id) {
                        ids.push(type_id);
                    }
                }
            }
            let face = generated_face(&entry.name).to_owned();
            let _: hir::GeneratedRole = *self
                .generated_extras
                .roles
                .entry((type_id, entry.language.clone(), face.clone()))
                .or_insert(entry.role);
            for (member, shape) in entry.returns {
                let key = (type_id, entry.language.clone(), face.clone(), member);
                let _: &mut String = self.generated_extras.returns.entry(key).or_insert(shape);
            }
            if matches!(
                entry.role,
                hir::GeneratedRole::Registrar | hir::GeneratedRole::Descriptor
            ) {
                let _: bool = self.generated_extras.registrar_names.insert(face.clone());
            }
            if let Some(arg) = entry.impl_arg {
                let key = (type_id, entry.language.clone(), face);
                let _: &mut u32 = self.generated_extras.impl_args.entry(key).or_insert(arg);
            }
            for (method, rpc) in entry.rpcs {
                let Some(rpc_ids) = self.owner_methods_named(&entry.declared, &rpc) else {
                    continue;
                };
                let in_file: Vec<CallableId> = rpc_ids
                    .iter()
                    .copied()
                    .filter(|cid| {
                        self.callables
                            .get(cid.idx())
                            .is_some_and(|callable| callable.file_id == file_id)
                    })
                    .collect();
                let targets = self
                    .generated_rpcs
                    .entry((type_id, entry.language.clone(), method))
                    .or_default();
                for cid in in_file {
                    if !targets.contains(&cid) {
                        targets.push(cid);
                    }
                }
            }
        }
    }

    /// The declarations a generated type reference from `file_id` stands for
    /// ([`hir::GeneratedName`]): an exact fully qualified generated name, or `q.Name` /
    /// an imported `Name` through the referring file's import of the generated module. Never
    /// matches by short name alone.
    #[must_use]
    pub fn lookup_generated(&self, file_id: FileId, raw: &str) -> Vec<TypeId> {
        self.lookup_generated_as(file_id, raw, hir::GeneratedRole::Type)
    }

    /// [`Self::lookup_generated`] restricted to generated names that play `role`
    /// ([`hir::GeneratedRole`]); [`hir::GeneratedRole::Type`] accepts every name.
    #[must_use]
    pub fn lookup_generated_as(
        &self,
        file_id: FileId,
        raw: &str,
        role: hir::GeneratedRole,
    ) -> Vec<TypeId> {
        if self.generated_types.is_empty() {
            return Vec::new();
        }
        let Some(file) = self.files.get(file_id.idx()) else {
            return Vec::new();
        };
        if !self.generated_languages.contains(file.language_id) {
            return Vec::new();
        }
        let lang = generated_role_key(file.language_id, role);
        let path = normalize_generated_name(&clean_type_path(raw));
        let get = |module: Option<String>, name: &str| {
            self.generated_types
                .get(&(lang.clone(), module, name.to_owned()))
                .cloned()
        };
        if let Some(ids) = get(None, &path) {
            return ids;
        }
        let keys_of = |raw_path: &str| self.generated_module_keys(file.language_id, raw_path);
        let modules_of = |import: &hir::Import| {
            let mut modules = import.symbol.as_deref().map_or_else(Vec::new, |symbol| {
                keys_of(&format!("{}/{symbol}", import.path))
            });
            modules.extend(keys_of(&import.path));
            modules
        };
        // `q.Name` through the import bound to `q`.
        if let Some((qualifier, rest)) = path.split_once('.')
            && let Some(import) = self
                .find_import(file_id, qualifier)
                .and_then(|idx| file.imports.get(idx))
            && let Some(ids) = modules_of(import)
                .into_iter()
                .find_map(|module| get(Some(module), rest))
        {
            return ids;
        }
        // An unqualified `Name` the import of a generated module binds.
        if let Some(import) = self
            .find_import(file_id, &path)
            .and_then(|idx| file.imports.get(idx))
        {
            let symbol = import.symbol.as_deref().unwrap_or(&path);
            if let Some(ids) = keys_of(&import.path)
                .into_iter()
                .find_map(|module| get(Some(module), symbol))
            {
                return ids;
            }
        }
        self.lookup_qualified_generated(file_id, file, &path, &lang)
    }

    /// Generated-module keys an import path `raw_path` may name from `language_id`, most specific
    /// first.
    fn generated_module_keys(&self, language_id: &str, raw_path: &str) -> Vec<String> {
        let full = normalize_generated_module(raw_path);
        // The path a build file binds to a `.proto` file's generated code (a Bazel
        // `go_proto_library`'s `importpath`).
        let mut modules: Vec<String> = self
            .generated_extras
            .module_aliases
            .get(&full)
            .cloned()
            .unwrap_or_default();
        modules.push(full.clone());
        // A relative `go_package` (`"buildbuddy_service"`, as Bazel repos write it, whose
        // `importpath` the BUILD file sets), keyed with its `.proto`'s directory
        // (`proto/buildbuddy_service`, [`Self::ingest_generated`]), names the trailing
        // segments of the import path, longest first. A full `go_package`
        // (`example.com/..`) only ever matches exactly: its domain is the import path's
        // first segment. Only a remote module path (a domain first: `github.com/..`) is
        // probed so, never the standard library (`net/http` is no `go_package = "http"`).
        // A module named after its `.proto` file (Python `gen.user_pb2`) is keyed by
        // every trailing run of its segments, and is probed the same way.
        let remote = raw_path
            .split('/')
            .next()
            .is_some_and(|head| head.contains('.'))
            && raw_path.contains('/');
        let by_tail = remote || language_id != "go";
        // The last segment alone (a `.proto` in the workspace root, keyed by no
        // directory) says too little about a Go import path of another module
        // (`google.golang.org/genproto/googleapis/bytestream`): it only names the
        // workspace's own generated package under one of the workspace's Go modules.
        let own_module = language_id != "go"
            || self.meta.go_modules.iter().any(|module| {
                raw_path
                    .strip_prefix(module.as_str())
                    .is_some_and(|rest| rest.starts_with('/'))
            });
        let mut rest = full.as_str();
        while by_tail && let Some((_, tail)) = rest.split_once('/') {
            if own_module || tail.contains('/') {
                modules.push(tail.to_owned());
            }
            rest = tail;
        }
        modules
    }

    /// Records into [`GeneratedExtras::generated_go_modules`] every Go import path in the
    /// workspace that resolves to a Go generated-code module.
    fn collect_generated_go_modules(&mut self) {
        if !self.generated_languages.contains("go") || self.generated_types.is_empty() {
            return;
        }
        let go_modules_in_types: HashSet<&str> = self
            .generated_types
            .keys()
            .filter_map(|(lang, module, _)| (lang == "go").then_some(module.as_deref()).flatten())
            .collect();
        if go_modules_in_types.is_empty() {
            return;
        }
        let mut found: Vec<String> = Vec::new();
        for file in &self.files {
            if file.language_id != "go" {
                continue;
            }
            for import in &file.imports {
                let norm = normalize_generated_module(&import.path);
                if self.generated_extras.generated_go_modules.contains(&norm) {
                    continue;
                }
                if self
                    .generated_module_keys("go", &import.path)
                    .iter()
                    .any(|key| go_modules_in_types.contains(key.as_str()))
                {
                    found.push(norm);
                }
            }
        }
        for module in found {
            let _: bool = self.generated_extras.generated_go_modules.insert(module);
        }
    }

    /// The fully qualified probes of [`Self::lookup_generated`] for languages whose generated
    /// names carry their package (Rust, Java, C++, Swift: [`hir::GeneratedName::module`] is
    /// `None`), given the reference `path` ([`normalize_generated_name`]) as written in
    /// `file`. Each probe rebuilds a fully qualified name the language's own lookup would
    /// reach, and must match a generated name exactly:
    /// - the import bound to the qualifier `q` of `q.Rest` (or to the whole unqualified name):
    ///   `<import path>[.<symbol>].Rest` (Rust `use user::v1::user_service_client` or the
    ///   extractor's synthetic path import; C++ `using user::v1::User`);
    /// - every glob / on-demand import: `<glob path>.<path>` (Java `import pkg.*;`, Rust
    ///   `use pkg::*`, C++ `using namespace pkg`);
    /// - Java: a name the extractor placed in the file's own package for want of a
    ///   single-type import (`app/UserServiceGrpc$Stub`), re-qualified by each on-demand
    ///   import (JLS 7.5.2);
    /// - C++: the enclosing namespaces of the file's declarations, innermost first
    ///   (`namespace user::v1 { .. UserService::Service .. }`);
    /// - Rust: the path with leading module segments dropped (`crate::proto::user::v1::User`
    ///   for a package `user.v1` mounted under `crate::proto`), so the package segments still
    ///   match in full. A mount whose module path does not end in the package's own segments
    ///   (`mod pb { tonic::include_proto!("user.v1"); }`) needs the extractor to report the
    ///   `include_proto!` package and is not matched here.
    ///
    /// `key_lang` is the [`Self::generated_types`] language key ([`generated_role_key`]).
    fn lookup_qualified_generated(
        &self,
        file_id: FileId,
        file: &IndexedFile,
        path: &str,
        key_lang: &str,
    ) -> Vec<TypeId> {
        let lang = file.language_id;
        let java = lang == "java";
        let key = |prefix: &str, rest: &str| -> String {
            if java {
                format!("{}/{rest}", prefix.trim().replace('.', "/"))
            } else {
                normalize_generated_name(&format!("{prefix}.{rest}"))
            }
        };
        let get = |name: &str| {
            self.generated_types
                .get(&(key_lang.to_owned(), None, name.to_owned()))
                .cloned()
        };
        let rust_suffixes = |full: &str| -> Option<Vec<TypeId>> {
            if lang != "rust" {
                return None;
            }
            let mut rest = full;
            while let Some((_, tail)) = rest.split_once('.') {
                if let Some(ids) = get(tail) {
                    return Some(ids);
                }
                rest = tail;
            }
            None
        };
        let mut fulls: Vec<String> = Vec::new();
        if let Some((qualifier, rest)) = path.split_once('.')
            && let Some(import) = self
                .find_import(file_id, qualifier)
                .and_then(|idx| file.imports.get(idx))
        {
            let prefix = import.symbol.as_deref().map_or_else(
                || import.path.clone(),
                |symbol| format!("{}.{symbol}", import.path),
            );
            fulls.push(key(&prefix, rest));
        }
        if let Some(import) = self
            .find_import(file_id, path)
            .and_then(|idx| file.imports.get(idx))
        {
            match import.symbol.as_deref() {
                Some(symbol) => fulls.push(key(&import.path, symbol)),
                // A Java whole-package import names no single declaration.
                None if java => {}
                None => fulls.push(normalize_generated_name(&import.path)),
            }
        }
        if lang == "rust" {
            fulls.push(path.to_owned());
        }
        for full in &fulls {
            if let Some(ids) = get(full).or_else(|| rust_suffixes(full)) {
                return ids;
            }
        }
        if let Some(ids) = self.rust_proto_mounted(lang, &fulls, &get) {
            return ids;
        }
        let globs = file.imports.iter().filter(|import| import.is_glob);
        let own_package_rest = java
            .then(|| self.java_own_package_rest(file_id, file, path))
            .flatten();
        for glob in globs {
            let mut probes = vec![key(&glob.path, path)];
            if let Some(rest) = own_package_rest {
                probes.push(key(&glob.path, rest));
            }
            for probe in &probes {
                if let Some(ids) = get(probe).or_else(|| rust_suffixes(probe)) {
                    return ids;
                }
            }
        }
        if lang == "cpp" {
            let mut namespaces: Vec<&str> = self
                .types_by_file
                .get(file_id.idx())
                .into_iter()
                .flatten()
                .filter_map(|id| self.types.get(id.idx())?.namespace.as_deref())
                .collect();
            namespaces
                .sort_unstable_by(|left, right| right.len().cmp(&left.len()).then(left.cmp(right)));
            namespaces.dedup();
            for namespace in namespaces {
                let mut scope = normalize_generated_name(namespace);
                loop {
                    if let Some(ids) = get(&key(&scope, path)) {
                        return ids;
                    }
                    let Some((outer, _)) = scope.rsplit_once('.') else {
                        break;
                    };
                    scope = outer.to_owned();
                }
            }
        }
        Vec::new()
    }

    /// Rust: the generated declarations the paths `fulls` ([`normalize_generated_name`]) name
    /// through a module that mounts a proto package ([`hir::ModDecl::include_proto`]:
    /// `mod pb { tonic::include_proto!("user.v1"); }` makes `crate::pb::User` the prost name
    /// `user::v1::User`). Every segment of a path equal to a mounting module's name is tried
    /// as that module, and the rest must then match a generated name of the mounted package
    /// exactly; every mount that matches contributes (two mounts of one name are ambiguous).
    /// `None` for another `lang` than Rust, or when nothing matches.
    fn rust_proto_mounted(
        &self,
        lang: &str,
        fulls: &[String],
        get: &dyn Fn(&str) -> Option<Vec<TypeId>>,
    ) -> Option<Vec<TypeId>> {
        if lang != "rust" {
            return None;
        }
        let mut mounts: Vec<(&str, String)> = self
            .files
            .iter()
            .filter(|file| file.language_id == "rust")
            .flat_map(|file| &file.mod_decls)
            .filter_map(|decl| {
                let package = decl.include_proto.as_deref()?;
                Some((decl.name.as_str(), normalize_generated_name(package)))
            })
            .collect();
        if mounts.is_empty() {
            return None;
        }
        mounts.sort_unstable();
        mounts.dedup();
        let mut out: Vec<TypeId> = Vec::new();
        for full in fulls {
            let segments: Vec<&str> = full.split('.').collect();
            for (at, segment) in segments.iter().enumerate() {
                let Some(tail) = segments
                    .get(at.saturating_add(1)..)
                    .filter(|tail| !tail.is_empty())
                else {
                    continue;
                };
                let rest = tail.join(".");
                for (name, package) in &mounts {
                    if name == segment
                        && let Some(ids) = get(&format!("{package}.{rest}"))
                    {
                        out.extend(ids);
                    }
                }
            }
            if !out.is_empty() {
                break;
            }
        }
        out.sort_unstable();
        out.dedup();
        (!out.is_empty()).then_some(out)
    }

    /// For a Java reference `path` (`app/UserServiceGrpc.Stub`) that the extractor placed in
    /// `file`'s own package, the part after the package (`UserServiceGrpc.Stub`).
    fn java_own_package_rest<'path>(
        &self,
        file_id: FileId,
        file: &IndexedFile,
        path: &'path str,
    ) -> Option<&'path str> {
        let (package, rest) = path.rsplit_once('/')?;
        let own = file
            .package
            .as_deref()
            .map(|pkg| pkg.replace('.', "/"))
            .or_else(|| {
                self.types_by_file
                    .get(file_id.idx())?
                    .iter()
                    .find_map(|id| {
                        let name = &self.types.get(id.idx())?.name;
                        name.rsplit_once('/').map(|(pkg, _)| pkg.to_owned())
                    })
            })?;
        (own == package).then_some(rest)
    }

    /// Whether `ids` are declarations of another language than `file_id`'s, i.e. a reference
    /// that resolved only through [`Self::lookup_generated`].
    #[must_use]
    pub fn is_generated_reference(&self, file_id: FileId, ids: &[TypeId]) -> bool {
        let lang = self
            .files
            .get(file_id.idx())
            .map(|file| language_family(file.language_id));
        !ids.is_empty() && ids.iter().all(|id| self.type_language(*id) != lang)
    }

    /// Ingests variable bindings for one file, remapping local callable indices.
    fn ingest_bindings(
        &mut self,
        file_id: FileId,
        local_to_global: &[Option<CallableId>],
        bindings: Vec<hir::Binding>,
    ) {
        if bindings.is_empty() {
            self.bindings_by_file_name.push(HashMap::default());
            return;
        }
        let mut file_bindings: HashMap<String, Vec<usize>> =
            HashMap::with_capacity_and_hasher(bindings.len() >> 1_u32, FxBuildHasher::default());
        for binding in bindings {
            let enclosing = match binding.enclosing_callable {
                Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                    Some(cid) => Some(cid),
                    None => continue,
                },
                None => None,
            };
            let binding_idx = self.bindings.len();
            push_str_map_val(&mut file_bindings, binding.name.as_str(), binding_idx);
            if enclosing.is_none() {
                let binding_sym = self.interner.intern(&binding.name);
                self.globals_by_name
                    .entry(binding_sym)
                    .or_default()
                    .push(binding_idx);
            }
            let extra = (!binding.exclusive_with.is_empty()
                || binding.arm.is_some()
                || !binding.bounds.is_empty())
            .then(|| {
                Box::new(IndexedBindingExtra {
                    exclusive_with: binding.exclusive_with,
                    arm: binding.arm,
                    bounds: binding.bounds,
                })
            });
            self.bindings.push(IndexedBinding {
                idx: u32::try_from(binding_idx).unwrap_or(u32::MAX),
                file_id,
                enclosing_callable: enclosing,
                name: binding.name,
                source: binding.source,
                scope_span: binding.scope_span,
                span: binding.span,
                possible: binding.possible,
                extra,
            });
        }
        self.bindings_by_file_name.push(file_bindings);
    }

    /// Ingests call sites for one file, remapping local callable indices.
    fn ingest_calls(
        &mut self,
        file_id: FileId,
        local_to_global: &[Option<CallableId>],
        calls: Vec<hir::CallSite>,
    ) {
        if calls.is_empty() {
            self.calls_by_start.push(Vec::new());
            return;
        }
        let mut file_call_starts: Vec<(u32, usize)> = Vec::with_capacity(calls.len());
        let mut sorted = true;
        for call in calls {
            let enclosing = match call.enclosing_callable {
                Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                    Some(cid) => Some(cid),
                    None => continue,
                },
                None => None,
            };
            let start = call.span.start_byte;
            let call_idx = self.calls.len();
            if sorted
                && let Some(&(last_start, _)) = file_call_starts.last()
                && start < last_start
            {
                file_call_starts.push((start, call_idx));
                let mut pos = file_call_starts.len().saturating_sub(1);
                let limit = pos.saturating_sub(16);
                while pos > limit {
                    let prev = pos.saturating_sub(1);
                    if file_call_starts
                        .get(prev)
                        .is_some_and(|&(prev_start, _)| prev_start > start)
                    {
                        file_call_starts.swap(prev, pos);
                        pos = prev;
                    } else {
                        break;
                    }
                }
                if pos > 0
                    && file_call_starts
                        .get(pos.saturating_sub(1))
                        .is_some_and(|&(prev_start, _)| prev_start > start)
                {
                    sorted = false;
                }
            } else {
                file_call_starts.push((start, call_idx));
            }
            // A macro invocation's callee ends in `!` ([`IndexedCall::is_macro_invocation`]).
            let mut callee = call.callee;
            if call.macro_invocation && !callee.ends_with('!') {
                callee.push('!');
            }
            let has_extra = !call.type_args.is_empty()
                || !call.callback_args.is_empty()
                || call.arg_labels.is_some()
                || !call.arg_types.is_empty()
                || !call.outer_receivers.is_empty()
                || call.contextual_arg.is_some()
                || call.via_trait.is_some();
            let extra = has_extra.then(|| {
                Box::new(IndexedCallExtra {
                    type_args: call.type_args,
                    callback_args: call.callback_args,
                    arg_labels: call.arg_labels,
                    arg_types: call.arg_types,
                    outer_receivers: call.outer_receivers,
                    contextual_arg: call.contextual_arg,
                    via_trait: call.via_trait,
                })
            });
            self.calls.push(IndexedCall {
                file_id,
                enclosing_callable: enclosing,
                qualifier: call.qualifier,
                callee,
                is_property_access: call.is_property_access,
                arg_count: call.arg_count,
                qualifier_is_path: call.qualifier_is_path,
                non_virtual: call.non_virtual,
                constructs_this_class: call.constructs_this_class,
                function_reference: call.function_reference,
                runs_initializer: call.runs_initializer,
                receiver_is_ref: call.receiver_is_ref,
                is_field_call: call.is_field_call,
                span: call.span,
                extra,
            });
        }
        if !sorted {
            file_call_starts.sort_unstable();
        }
        self.calls_by_start.push(file_call_starts);
    }

    /// Attaches every method to the exact type declaration(s) its owner name resolves to in
    /// the method's own file (same file, then same directory, then a unique same-language
    /// match; an ambiguous owner attaches to every same-language candidate).
    /// Runs method-to-type attachment and subtype/base resolution together, overlapping their
    /// serial hash-map merges concurrently on separate threads.
    fn attach_methods_and_compute_subtypes(&mut self) {
        let method_chunks: Vec<Vec<MethodOwnerGroup>> =
            parallel_map_chunks(&self.callables, PARALLEL_MIN_ITEMS, |_, chunk| {
                self.resolve_method_owners_chunk(chunk)
            });
        let subtype_chunks: Vec<SubtypesAndBasesChunk> =
            parallel_map_chunks(&self.types, PARALLEL_MIN_ITEMS, |_, chunk| {
                self.resolve_subtypes_and_bases_chunk(chunk)
            });
        let callable_count = self.callables.len();
        let type_count = self.types.len();
        let ((attached, methods_of_type), (subtypes, type_bases)) = thread::scope(|scope| {
            let h_methods = scope.spawn(move || {
                let mut attached: HashMap<(TypeId, SymId), Vec<CallableId>> =
                    HashMap::with_capacity_and_hasher(callable_count, FxBuildHasher::default());
                let mut methods_of_type: Vec<Vec<SymId>> = vec![Vec::new(); type_count];
                for chunk in method_chunks {
                    for (ids, methods) in chunk {
                        for (name_sym, cid) in methods {
                            for &id in &ids {
                                match attached.entry((id, name_sym)) {
                                    Entry::Occupied(mut occ) => occ.get_mut().push(cid),
                                    Entry::Vacant(vac) => {
                                        if let Some(slot) = methods_of_type.get_mut(id.idx()) {
                                            slot.push(name_sym);
                                        }
                                        let _: &mut Vec<CallableId> = vac.insert(vec![cid]);
                                    }
                                }
                            }
                        }
                    }
                }
                (attached, methods_of_type)
            });
            let mut subtypes: HashMap<TypeId, Vec<TypeId>> =
                HashMap::with_capacity_and_hasher(type_count >> 2_u32, FxBuildHasher::default());
            let mut type_bases: Vec<Vec<TypeBaseEntry>> = Vec::with_capacity(type_count);
            for (chunk_edges, chunk_bases) in subtype_chunks {
                for (base, sub) in chunk_edges {
                    subtypes.entry(base).or_default().push(sub);
                }
                type_bases.extend(chunk_bases);
            }
            #[expect(
                clippy::iter_over_hash_type,
                reason = "sorts each entry's own subtype list independently"
            )]
            for subs in subtypes.values_mut() {
                subs.sort();
                subs.dedup();
            }
            (h_methods.join().unwrap_or_default(), (subtypes, type_bases))
        });
        self.type_methods = attached;
        self.methods_of_type = methods_of_type;
        self.subtypes = subtypes;
        self.type_bases = type_bases;
    }

    /// Resolves owner type IDs for a slice of callables, grouping consecutive methods that share
    /// the same `(file_id, owner_type)` to avoid redundant lookups and `Vec<TypeId>` clones.
    fn resolve_method_owners_chunk(&self, callables: &[IndexedCallable]) -> Vec<MethodOwnerGroup> {
        let mut groups: Vec<MethodOwnerGroup> = Vec::new();
        let mut last_key: Option<(FileId, &str)> = None;
        for callable in callables {
            let Some(owner) = callable.owner_type.as_deref() else {
                continue;
            };
            let Some(name_sym) = self.interner.get(&callable.name) else {
                continue;
            };
            if callable.superseded_at.is_some()
                || self
                    .files
                    .get(callable.file_id.idx())
                    .is_some_and(|file| file.shadowed_stub)
            {
                continue;
            }
            if last_key == Some((callable.file_id, owner)) {
                if let Some((_, methods)) = groups.last_mut() {
                    methods.push((name_sym, callable.id));
                }
                continue;
            }
            let resolved = match self.lookup_type(callable.file_id, owner) {
                TypeLookup::Found(found) => found,
                TypeLookup::External { import_path: _ } => Vec::new(),
                TypeLookup::NotFound => {
                    if clean_type_path(owner).contains('.') {
                        Vec::new()
                    } else {
                        self.same_language_types_named(callable.file_id, normalize_type_name(owner))
                    }
                }
            };
            last_key = Some((callable.file_id, owner));
            if resolved.is_empty() {
                groups.push((Vec::new(), Vec::new()));
            } else {
                groups.push((resolved, vec![(name_sym, callable.id)]));
            }
        }
        groups.retain(|(ids, methods)| !ids.is_empty() && !methods.is_empty());
        groups
    }

    /// Returns every type named `name` declared in a file of the same language as `file_id`,
    /// given the already-interned [`short_type_name`] symbol `short_sym`.
    fn same_language_types_named_sym(
        &self,
        file_id: FileId,
        name: &str,
        short_sym: SymId,
    ) -> Vec<TypeId> {
        let Some((lang, nested)) = self
            .files
            .get(file_id.idx())
            .map(|file| (language_family(file.language_id), file.nested_simple_names))
        else {
            return Vec::new();
        };
        // When `nested` is false and `name` has no `.`, `type_named` reduces to exact
        // `decl.name == name`, so `types_by_name` avoids scanning all same-short-name types.
        if !nested && !name.contains('.') {
            let exact_sym = if short_type_name(name).len() == name.len() {
                short_sym
            } else {
                let Some(sym) = self.interner.get(name) else {
                    return Vec::new();
                };
                sym
            };
            return self.types_by_name.get(&exact_sym).map_or_default(|ids| {
                ids.iter()
                    .copied()
                    .filter(|id| self.type_language(*id) == Some(lang))
                    .collect()
            });
        }
        self.types_by_short_name
            .get(&short_sym)
            .map_or_default(|ids| {
                ids.iter()
                    .copied()
                    .filter(|id| {
                        self.types.get(id.idx()).is_some_and(|decl| {
                            self.files
                                .get(decl.file_id.idx())
                                .is_some_and(|file| language_family(file.language_id) == lang)
                                && self.type_named(decl, name, nested)
                        })
                    })
                    .collect()
            })
    }

    /// Returns every type named `name` declared in a file of the same language as `file_id`.
    #[must_use]
    pub fn same_language_types_named(&self, file_id: FileId, name: &str) -> Vec<TypeId> {
        let Some(short_sym) = self.interner.get(short_type_name(name)) else {
            return Vec::new();
        };
        self.same_language_types_named_sym(file_id, name, short_sym)
    }

    /// Whether `decl`'s name is `name`, written with `.`, `::` or `$` separators or (when
    /// `nested`) as the trailing part of a nested name.
    fn type_named(&self, decl: &IndexedType, name: &str, nested: bool) -> bool {
        decl.name == name
            || self
                .dotted_type_names
                .get(decl.id.idx())
                .is_some_and(|dotted| dotted_name_matches(dotted, name, nested))
    }

    /// The first of `cids` an instance of its owner has: any but a static member in a
    /// [`STATIC_OFF_INSTANCE_LANGUAGES`] language.
    #[must_use]
    pub fn first_instance_member(&self, cids: &[CallableId]) -> Option<&IndexedCallable> {
        cids.iter()
            .filter_map(|cid| self.callables.get(cid.idx()))
            .find(|callable| {
                !callable.is_static
                    || self.files.get(callable.file_id.idx()).is_some_and(|file| {
                        !STATIC_OFF_INSTANCE_LANGUAGES.contains(&file.language_id)
                    })
            })
    }

    /// Whether `type_id` is declared in a TS/JS script file (no `import`/`export`, e.g. an
    /// ambient `.d.ts`), whose top-level declarations are global and visible from every file.
    fn is_script_global_type(&self, type_id: TypeId) -> bool {
        self.types
            .get(type_id.idx())
            .and_then(|decl| self.files.get(decl.file_id.idx()))
            .is_some_and(|file| language_family(file.language_id) == "ts" && !file.is_module)
    }

    /// Whether `type_id` is declared under the same (non-empty) `package` as `file`.
    fn same_package_type(&self, file: &IndexedFile, type_id: TypeId) -> bool {
        let Some(package) = file.package.as_deref().filter(|pkg| !pkg.is_empty()) else {
            return false;
        };
        self.types
            .get(type_id.idx())
            .and_then(|decl| self.files.get(decl.file_id.idx()))
            .is_some_and(|other| other.package.as_deref() == Some(package))
    }

    /// Returns the [`language_family`] of the file declaring `type_id`.
    fn type_language(&self, type_id: TypeId) -> Option<&'static str> {
        let decl = self.types.get(type_id.idx())?;
        self.files
            .get(decl.file_id.idx())
            .map(|file| language_family(file.language_id))
    }

    /// Computes signature-precise structural interface satisfaction keyed by type declaration,
    /// flattening embedded interfaces across files and packages and including methods promoted
    /// from embedded types. Also fills the name-keyed [`Self::interface_impls`].
    fn compute_interface_impls(&mut self) {
        // Method sets only matter in languages with a structurally satisfied interface, and in
        // those matching by identical signature (Go), whose anonymous interface types are
        // satisfied structurally even where no named interface is declared
        // ([`Workspace::literal_interface_impls`]).
        let structural: BTreeSet<Option<&'static str>> = self
            .types
            .iter()
            .filter(|decl| {
                (decl.kind == TypeKind::Interface && !self.is_nominal(decl.id))
                    || self
                        .files
                        .get(decl.file_id.idx())
                        .is_some_and(|file| file.subtyping == Subtyping::StructuralIdentical)
            })
            .map(|decl| self.type_language(decl.id))
            .collect();
        let mut concrete: BTreeMap<TypeId, MethodSet> = BTreeMap::new();
        if !structural.is_empty() {
            let concrete_chunks =
                parallel_map_chunks(&self.types, PARALLEL_MIN_ITEMS, |_, chunk| {
                    self.compute_concrete_method_sets_chunk(chunk, &structural)
                });
            for chunk in concrete_chunks {
                for (tid, methods) in chunk {
                    drop(concrete.insert(tid, methods));
                }
            }
        }
        // Method name -> the concrete types declaring it, in `TypeId` order.
        let mut by_method: HashMap<&str, Vec<TypeId>> = HashMap::default();
        for (cand, methods) in &concrete {
            for method in methods.keys() {
                by_method.entry(method.as_str()).or_default().push(*cand);
            }
        }

        let iface_chunks = parallel_map_chunks(&self.types, PARALLEL_MIN_ITEMS, |_, chunk| {
            self.compute_interface_impls_chunk(chunk, &concrete, &by_method)
        });
        let mut by_id: HashMap<TypeId, Vec<TypeId>> = HashMap::default();
        let mut by_name: HashMap<String, Vec<String>> = HashMap::default();
        for chunk in iface_chunks {
            for (iface_id, iface_name, impls) in chunk {
                let names = by_name.entry(iface_name).or_default();
                for cand in &impls {
                    if let Some(decl) = self.types.get(cand.idx()) {
                        names.push(decl.name.clone());
                    }
                }
                names.sort();
                names.dedup();
                drop(by_id.insert(iface_id, impls));
            }
        }
        self.interface_impl_ids = by_id;
        self.interface_impls = by_name;
        self.structural_method_owners = by_method
            .into_iter()
            .map(|(method, owners)| (method.to_owned(), owners))
            .collect();
    }

    /// Computes concrete method sets for structurally-typed non-interface types in `types`.
    fn compute_concrete_method_sets_chunk(
        &self,
        types: &[IndexedType],
        structural: &BTreeSet<Option<&'static str>>,
    ) -> Vec<(TypeId, MethodSet)> {
        let mut out = Vec::new();
        for type_decl in types {
            if type_decl.kind == TypeKind::Interface
                || !structural.contains(&self.type_language(type_decl.id))
            {
                continue;
            }
            let methods = self.concrete_method_set(type_decl.id, 0);
            if !methods.is_empty() {
                out.push((type_decl.id, methods));
            }
        }
        out
    }

    /// Computes interface implementor lists for every interface in `types`.
    fn compute_interface_impls_chunk(
        &self,
        types: &[IndexedType],
        concrete: &BTreeMap<TypeId, MethodSet>,
        by_method: &HashMap<&str, Vec<TypeId>>,
    ) -> Vec<(TypeId, String, Vec<TypeId>)> {
        let mut out = Vec::new();
        for iface in types {
            if iface.kind != TypeKind::Interface {
                continue;
            }
            let mut impls: Vec<TypeId> = if self.is_nominal(iface.id) {
                self.declared_implementors(iface.id)
            } else {
                let required = self.interface_method_set_ref(iface.id);
                let Some((_, first)) = required.first() else {
                    continue;
                };
                let lang = self.type_language(iface.id);
                let generics: BTreeSet<&str> = iface
                    .type_params
                    .iter()
                    .map(|param| generic_name(param))
                    .collect();
                let identical = self
                    .files
                    .get(iface.file_id.idx())
                    .is_some_and(|file| file.subtyping == Subtyping::StructuralIdentical);
                let wanted: Vec<(&str, Vec<String>)> = required
                    .iter()
                    .map(|(_, req)| {
                        let params = req
                            .param_types
                            .iter()
                            .map(|ty| normalize_type_name(ty).to_owned())
                            .collect();
                        (req.name.as_str(), params)
                    })
                    .collect();
                let mut found: Vec<TypeId> = by_method
                    .get(first.name.as_str())
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|cand| {
                        self.type_language(*cand) == lang
                            && concrete.get(cand).is_some_and(|methods| {
                                self.satisfies(methods, required, &wanted, &generics, identical)
                            })
                    })
                    .collect();
                // A struct embedding an interface (e.g. Go decorator
                // `type writeConcurrencyLimitingBlockDevice struct { BlockDevice }`) satisfies that
                // interface unconditionally even when it only overrides a subset of methods.
                found.extend(self.declared_implementors(iface.id));
                found
            };
            impls.sort();
            impls.dedup();
            if impls.is_empty() {
                continue;
            }
            out.push((iface.id, iface.name.clone(), impls));
        }
        out
    }

    /// The concrete types satisfying an anonymous interface written in `file_id` that lists
    /// `methods` (Go `srv.(interface{ testEmbeddedByValue() })`), matched by signature as for a
    /// declared interface ([`Self::compute_interface_impls`]). An unexported method (one not
    /// upper-case) is satisfied only by a method declared in the literal's package.
    #[must_use]
    pub fn literal_interface_impls(&self, file_id: FileId, methods: &[MethodSig]) -> Vec<TypeId> {
        let (Some(file), Some(first)) = (self.files.get(file_id.idx()), methods.first()) else {
            return Vec::new();
        };
        let lang = Some(language_family(file.language_id));
        let identical = file.subtyping == Subtyping::StructuralIdentical;
        let required: Vec<(FileId, MethodSig)> =
            methods.iter().map(|sig| (file_id, sig.clone())).collect();
        let wanted: Vec<(&str, Vec<String>)> = methods
            .iter()
            .map(|sig| {
                let params = sig
                    .param_types
                    .iter()
                    .map(|ty| normalize_type_name(ty).to_owned())
                    .collect();
                (sig.name.as_str(), params)
            })
            .collect();
        let generics = BTreeSet::new();
        let in_package = |cid: CallableId| {
            self.callables
                .get(cid.idx())
                .and_then(|callable| self.files.get(callable.file_id.idx()))
                .is_some_and(|declaring| declaring.dir_path == file.dir_path)
        };
        self.structural_method_owners
            .get(&first.name)
            .into_iter()
            .flatten()
            .copied()
            .filter(|cand| {
                if self.type_language(*cand) != lang {
                    return false;
                }
                let found = self.concrete_method_set(*cand, 0);
                methods.iter().all(|sig| {
                    sig.name.starts_with(char::is_uppercase)
                        || found
                            .get(&sig.name)
                            .is_some_and(|(_, cid)| in_package(*cid))
                }) && self.satisfies(&found, &required, &wanted, &generics, identical)
            })
            .collect()
    }

    /// Whether the file declaring `type_id` implements interfaces nominally.
    #[must_use]
    pub fn is_nominal(&self, type_id: TypeId) -> bool {
        self.types
            .get(type_id.idx())
            .and_then(|decl| self.files.get(decl.file_id.idx()))
            .is_some_and(|file| file.subtyping == Subtyping::Nominal)
    }

    /// The non-interface types that declare `iface` as a (transitive) supertype.
    fn declared_implementors(&self, iface: TypeId) -> Vec<TypeId> {
        let mut seen: BTreeSet<TypeId> = BTreeSet::from([iface]);
        let mut queue = vec![iface];
        let mut out = Vec::new();
        while let Some(id) = queue.pop() {
            for sub in self.subtypes.get(&id).into_iter().flatten() {
                if seen.insert(*sub) {
                    queue.push(*sub);
                    if self
                        .types
                        .get(sub.idx())
                        .is_some_and(|decl| decl.kind != TypeKind::Interface)
                    {
                        out.push(*sub);
                    }
                }
            }
        }
        out
    }

    /// Whether a concrete type with `methods` satisfies the interface `required` (its
    /// requirements, and their names with normalized parameter types `wanted`): by
    /// [`Self::signature_identical`] under [`Subtyping::StructuralIdentical`], else by
    /// [`interface_satisfied`].
    fn satisfies(
        &self,
        methods: &MethodSet,
        required: &[(FileId, MethodSig)],
        wanted: &[(&str, Vec<String>)],
        generics: &BTreeSet<&str>,
        identical: bool,
    ) -> bool {
        if identical {
            return required.iter().all(|(file_id, req)| {
                methods
                    .get(&req.name)
                    .is_some_and(|got| self.signature_identical((*file_id, req), *got, generics))
            });
        }
        let params: BTreeMap<String, Vec<String>> = methods
            .iter()
            .map(|(name, (_, cid))| (name.clone(), self.normalized_params(*cid)))
            .collect();
        interface_satisfied(wanted, &params, generics)
    }

    /// The normalized parameter types of `cid` (qualifiers and wrappers stripped).
    fn normalized_params(&self, cid: CallableId) -> Vec<String> {
        self.callables.get(cid.idx()).map_or_default(|callable| {
            callable
                .param_types
                .iter()
                .map(|ty| normalize_type_name(ty).to_owned())
                .collect()
        })
    }

    /// Whether the method `got` (declared on the type `owner`) has the signature the interface
    /// requirement `req`, declared in `req_file`, demands under
    /// [`Subtyping::StructuralIdentical`]: as many parameters and results, each pair the
    /// same type. A pair whose types both resolve to workspace declarations matches when they
    /// share one and the wrappers (`*`, `[]`, `...`) agree. A parameter whose normalized name
    /// is one of the interface's `generics` matches anything. A pair mentioning the method's own
    /// type parameters falls back to comparing normalized names (parameters only). Any other
    /// pair (builtin, external or compound), parameter or result, must have the same
    /// [`go_type_identity_text`]: Go's identical-types rule never equates `*int` with `int`.
    fn signature_identical(
        &self,
        (req_file, req): (FileId, &MethodSig),
        (owner, got): (TypeId, CallableId),
        generics: &BTreeSet<&str>,
    ) -> bool {
        let Some(callable) = self.callables.get(got.idx()) else {
            return false;
        };
        if req.param_types.is_empty() && !generics.is_empty() {
            return true;
        }
        if callable.param_types.len() != req.param_types.len() {
            return false;
        }
        let mut own_generics: BTreeSet<&str> = callable
            .type_params
            .iter()
            .map(|param| generic_name(param))
            .collect();
        if let Some(decl) = self.types.get(owner.idx()) {
            own_generics.extend(decl.type_params.iter().map(|param| generic_name(param)));
        }
        let same = |want: &str, have: &str, by_name: bool| {
            // As in [`interface_satisfied`], a generic is seen in the normalized name only:
            // `Record[TKey, TValue]` is compared as `Record`.
            if mentions_generic(normalize_type_name(want), generics) {
                return true;
            }
            if mentions_generic(have, &own_generics) {
                return !by_name || normalize_type_name(want) == normalize_type_name(have);
            }
            let shapes = self.declared_type_shape(req_file, want).and_then(|wanted| {
                Some((wanted, self.declared_type_shape(callable.file_id, have)?))
            });
            // Identical types: every constructor (`*`, `[]`, `...`, `map[..]`, `chan`) must
            // agree, for results as for parameters, once aliases (`type ID = string`) are
            // expanded: an alias is its target ([`Self::go_identity_text_in`]).
            let identical_text = || {
                self.go_identity_text_in(req_file, want)
                    == self.go_identity_text_in(callable.file_id, have)
            };
            match shapes {
                Some(((want_wrap, want_ids), (have_wrap, have_ids))) => {
                    (want_wrap == have_wrap && !want_ids.is_disjoint(&have_ids)) || identical_text()
                }
                None => identical_text(),
            }
        };
        let params = callable
            .param_types
            .iter()
            .zip(&req.param_types)
            .all(|(have, want)| same(want, have, true));
        params
            && (callable.return_types.len() != req.return_types.len()
                || callable
                    .return_types
                    .iter()
                    .zip(&req.return_types)
                    .all(|(have, want)| same(want, have, false)))
    }

    /// A parameter or result type `raw` written in `file_id` that names workspace type
    /// declarations, as its wrapper prefix (`*`, `[]`, `...`, without spaces) and the
    /// declarations' identities (aliases expanded): module and name, so build-tag
    /// alternatives of one type (e.g. `treesteps.NodeInfo` in `tree_steps_on.go` and
    /// `tree_steps_off.go`) are the same type. `None` for a builtin, external, unresolved or
    /// compound type (`map[K]V`, `func(..)`, `chan T`, `G[T]`).
    fn declared_type_shape(
        &self,
        file_id: FileId,
        raw: &str,
    ) -> Option<(String, BTreeSet<(String, String)>)> {
        let trimmed = raw.trim();
        let core = trimmed.trim_start_matches(['*', '&', '[', ']', '.', ' ']);
        if core.is_empty() || core.contains(['[', ']', '<', '(', '{', ',', ' ']) {
            return None;
        }
        let wrapper: String = trimmed
            .get(..trimmed.len().saturating_sub(core.len()))?
            .chars()
            .filter(|ch| !ch.is_whitespace())
            .collect();
        let TypeLookup::Found(ids) = self.lookup_type(file_id, core) else {
            return None;
        };
        let identities = self
            .expand_transparent_aliases(&ids)
            .into_iter()
            .filter_map(|id| {
                let decl = self.types.get(id.idx())?;
                let file = self.files.get(decl.file_id.idx())?;
                Some((file.module.clone(), decl.name.clone()))
            })
            .collect();
        Some((wrapper, identities))
    }

    /// `ids` followed by the declarations their transparent aliases
    /// ([`hir::TRANSPARENT_ALIAS_FIELD`]: Go `type A = B`) denote, transitively (up to 4 hops).
    /// A defined type (`type A B`) is a type of its own and is not followed.
    fn expand_transparent_aliases(&self, ids: &[TypeId]) -> Vec<TypeId> {
        let mut out: Vec<TypeId> = ids.to_vec();
        let mut frontier: Vec<TypeId> = ids.to_vec();
        for _ in 0..4_u8 {
            let mut next = Vec::new();
            for id in &frontier {
                let Some((decl_file, target)) = self.transparent_alias_target(*id) else {
                    continue;
                };
                if let TypeLookup::Found(found) = self.lookup_type(decl_file, target) {
                    for target_id in found {
                        if !out.contains(&target_id) {
                            out.push(target_id);
                            next.push(target_id);
                        }
                    }
                }
            }
            if next.is_empty() {
                break;
            }
            frontier = next;
        }
        out
    }

    /// The declaring file and target type text of `id` when it is a transparent alias
    /// ([`hir::TRANSPARENT_ALIAS_FIELD`]).
    fn transparent_alias_target(&self, id: TypeId) -> Option<(FileId, &str)> {
        let decl = self.types.get(id.idx())?;
        let target = decl.alias_target.as_deref()?;
        decl.fields
            .iter()
            .any(|field| field.name.as_deref() == Some(hir::TRANSPARENT_ALIAS_FIELD))
            .then_some((decl.file_id, target))
    }

    /// The Go type `raw`, written in `file_id`, as text for type identity
    /// ([`go_type_identity_text`]) after expanding the workspace's transparent aliases
    /// (`type ID = string`: `ID` -> `string`, the target read in the alias's own file, up to 4
    /// levels) and spelling every other workspace type it names by its package and name (so
    /// `a.Key` and `b.Key` differ, and a qualified and an unqualified spelling of one type
    /// agree). A defined type (`type ID string`) stays its own type. Names outside the
    /// workspace are kept as written (their qualifier dropped, as [`go_type_identity_text`]
    /// does).
    #[must_use]
    pub fn go_identity_text_in(&self, file_id: FileId, raw: &str) -> String {
        go_type_identity_text(&self.go_alias_expanded(file_id, raw, 0))
    }

    /// [`Self::go_identity_text_in`] before canonicalization: `raw` with each workspace type
    /// name replaced by its alias target or its package-qualified identity token.
    fn go_alias_expanded(&self, file_id: FileId, raw: &str, depth: u8) -> String {
        let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
        let mut out = String::with_capacity(raw.len());
        let mut rest = raw;
        while let Some(ch) = rest.chars().next() {
            if !(ch.is_alphabetic() || ch == '_') {
                out.push(ch);
                rest = rest.get(ch.len_utf8()..).unwrap_or_default();
                continue;
            }
            // A name, possibly package-qualified (`pkg.Name`).
            let mut len = rest.find(|next: char| !is_word(next)).unwrap_or(rest.len());
            if rest.get(len..).is_some_and(|tail| {
                tail.strip_prefix('.')
                    .is_some_and(|name| name.starts_with(|next: char| next.is_alphabetic()))
            }) {
                let tail = rest.get(len.saturating_add(1)..).unwrap_or_default();
                len = len
                    .saturating_add(1)
                    .saturating_add(tail.find(|next: char| !is_word(next)).unwrap_or(tail.len()));
            }
            let (name, after) = rest.split_at(len);
            rest = after;
            if matches!(name, "map" | "chan" | "func" | "interface" | "struct") {
                out.push_str(name);
                continue;
            }
            let TypeLookup::Found(mut ids) = self.lookup_type(file_id, name) else {
                out.push_str(name);
                continue;
            };
            ids.sort_unstable();
            let aliases: Option<Vec<(FileId, &str)>> = ids
                .iter()
                .map(|id| self.transparent_alias_target(*id))
                .collect();
            match aliases.as_deref() {
                Some([(decl_file, target), ..]) if depth < 4 => {
                    out.push_str(&self.go_alias_expanded(
                        *decl_file,
                        target,
                        depth.saturating_add(1),
                    ));
                }
                _ => {
                    let identity = ids.first().and_then(|id| {
                        let decl = self.types.get(id.idx())?;
                        let module = &self.files.get(decl.file_id.idx())?.module;
                        Some(format!("{module}::{}", decl.name))
                    });
                    match identity {
                        Some(token) => out.extend(
                            token
                                .chars()
                                .map(|tok_ch| if is_word(tok_ch) { tok_ch } else { '_' }),
                        ),
                        None => out.push_str(name),
                    }
                }
            }
        }
        out
    }

    /// Returns `method name -> (owner, method)` for a concrete type, including methods promoted
    /// from embedded types (up to [`MAX_BASE_DEPTH`] hops).
    fn concrete_method_set(&self, type_id: TypeId, depth: u8) -> MethodSet {
        let mut visited = VisitedTypeIds::new();
        self.concrete_method_set_inner(type_id, depth, &mut visited)
    }

    /// Recursive worker for [`Self::concrete_method_set`] with cycle/diamond deduplication.
    fn concrete_method_set_inner(
        &self,
        type_id: TypeId,
        depth: u8,
        visited: &mut VisitedTypeIds,
    ) -> MethodSet {
        let mut out: MethodSet = BTreeMap::new();
        if !visited.insert(type_id) {
            return out;
        }
        for &method_sym in self
            .methods_of_type
            .get(type_id.idx())
            .into_iter()
            .flatten()
        {
            if let Some(cids) = self.type_methods.get(&(type_id, method_sym))
                && let Some(callable) = self.first_instance_member(cids)
            {
                let _: Option<(TypeId, CallableId)> = out.insert(
                    self.interner.resolve(method_sym).to_owned(),
                    (type_id, callable.id),
                );
            }
        }
        if depth >= MAX_BASE_DEPTH {
            return out;
        }
        let Some(decl) = self.types.get(type_id.idx()) else {
            return out;
        };
        for field in decl.fields.iter().filter(|field| field.name.is_none()) {
            if let TypeLookup::Found(bases) = self.lookup_type(decl.file_id, &field.type_name) {
                // An embedded alias (`type ia = base.It`) promotes its target's methods.
                for base in self.expand_aliases(&bases) {
                    if base == type_id {
                        continue;
                    }
                    for (method, found) in
                        self.concrete_method_set_inner(base, depth.saturating_add(1), visited)
                    {
                        let _: &mut (TypeId, CallableId) = out.entry(method).or_insert(found);
                    }
                }
            }
        }
        out
    }

    /// Returns the flattened method requirements of an interface: its own methods plus those of
    /// embedded interfaces (across files and packages) and of an interface alias target.
    #[must_use]
    pub fn interface_method_set(&self, iface: TypeId) -> Vec<(FileId, MethodSig)> {
        dep::record_u32(TableTag::InterfaceMethodSet, iface.0);
        self.interface_method_sets.get(iface.idx()).map_or_else(
            || self.compute_interface_method_set(iface),
            |cell| {
                cell.get_or_init(|| self.compute_interface_method_set(iface))
                    .clone()
            },
        )
    }

    /// Borrowed, cached version of [`Self::interface_method_set`] (returns `&[]` if `iface` is
    /// out of bounds or [`Self::build`] did not initialize the cache).
    #[must_use]
    pub fn interface_method_set_ref(&self, iface: TypeId) -> &[(FileId, MethodSig)] {
        dep::record_u32(TableTag::InterfaceMethodSet, iface.0);
        self.interface_method_sets
            .get(iface.idx())
            .map_or(&[], |cell| {
                cell.get_or_init(|| self.compute_interface_method_set(iface))
                    .as_slice()
            })
    }

    /// Computes [`Self::interface_method_set`] without reading the cache.
    fn compute_interface_method_set(&self, iface: TypeId) -> Vec<(FileId, MethodSig)> {
        let mut out: Vec<(FileId, MethodSig)> = Vec::new();
        let mut seen: Vec<TypeId> = Vec::new();
        self.collect_interface_methods(iface, 0, &mut seen, &mut out);
        out
    }

    /// Recursive worker for [`Self::interface_method_set`].
    fn collect_interface_methods(
        &self,
        type_id: TypeId,
        depth: u8,
        seen: &mut Vec<TypeId>,
        out: &mut Vec<(FileId, MethodSig)>,
    ) {
        if depth > 6 || seen.contains(&type_id) {
            return;
        }
        seen.push(type_id);
        let Some(decl) = self.types.get(type_id.idx()) else {
            return;
        };
        if decl.method_sigs.is_empty() {
            for method in &decl.methods {
                push_requirement(
                    out,
                    decl.file_id,
                    MethodSig::new(method.clone(), Vec::new()),
                );
            }
        } else {
            for sig in &decl.method_sigs {
                push_requirement(out, decl.file_id, sig.clone());
            }
        }
        let embedded = decl
            .fields
            .iter()
            .filter(|field| field.name.is_none())
            .map(|field| field.type_name.as_str());
        for type_name in embedded.chain(decl.alias_target.as_deref()) {
            if type_name.trim() == "error" {
                push_requirement(
                    out,
                    decl.file_id,
                    MethodSig::new("Error".to_owned(), Vec::new()),
                );
                continue;
            }
            if let TypeLookup::Found(bases) = self.lookup_type(decl.file_id, type_name) {
                for base in bases {
                    if self
                        .types
                        .get(base.idx())
                        .is_some_and(|base_decl| base_decl.kind == TypeKind::Interface)
                    {
                        self.collect_interface_methods(base, depth.saturating_add(1), seen, out);
                    }
                }
            }
        }
    }

    /// Resolves the raw import path `import_path` written in a file of language `language`
    /// to the workspace directory it names, ONLY if that directory actually contains indexed
    /// files of `language`'s family ([`Self::dir_holds_family`]).
    ///
    /// This is the last resort after the adapter's own candidates
    /// ([`IndexedFile::import_candidates`], which already carry `go.mod` / `go.work` /
    /// `replace` mappings), so it follows each language's loader:
    /// - Go: with a `go.mod` in the workspace an import path is workspace code only when a
    ///   module path is its prefix (`example.com/app/internal/util` -> `internal/util`); a
    ///   path such as `"errors"` or `"net/http"` is then the standard library even when an
    ///   `errors/` directory exists (that directory is `example.com/app/errors`). Without any
    ///   `go.mod` (GOPATH layout) the import path is the directory path, except that the
    ///   standard library wins (GOROOT is searched before GOPATH): an import whose first
    ///   segment is a standard-library top-level package ([`GO_STD_TOP_LEVEL`]) is never a
    ///   workspace directory.
    /// - Rust: a path's first segment is a crate, never a directory; crates are found through
    ///   Cargo metadata ([`Self::workspace_package_target`]), so there is no raw fallback.
    /// - Zig: `@import("name")` names a file or a build-system module, never a directory.
    /// - Every other language (Python, Java, Starlark, TS, C/C++, Swift): the raw path may name
    ///   a directory of the same language.
    #[must_use]
    pub fn resolve_workspace_import_dir(
        &self,
        language: &'static str,
        import_path: &str,
    ) -> Option<String> {
        let family = language_family(language);
        if family == "go" {
            for module in &self.meta.go_modules {
                if import_path == module
                    && self.indexed_dirs.contains("")
                    && self.dir_holds_family("", family)
                {
                    return Some(String::new());
                }
                if let Some(rest) = import_path.strip_prefix(module.as_str())
                    && let Some(sub) = rest.strip_prefix('/')
                    && self.indexed_dirs.contains(sub)
                    && self.dir_holds_family(sub, family)
                {
                    return Some(sub.to_owned());
                }
            }
            if !self.meta.go_modules.is_empty() {
                return None;
            }
            let first = import_path.split('/').next().unwrap_or(import_path);
            if GO_STD_TOP_LEVEL.contains(&first) {
                return None;
            }
        }
        if matches!(family, "rust" | "zig") {
            return None;
        }
        (self.indexed_dirs.contains(import_path) && self.dir_holds_family(import_path, family))
            .then(|| import_path.to_owned())
    }

    /// The directory, relative to its module's root, of a package that the import path
    /// `import_path` written in a file of `language` names inside one of the workspace's own
    /// Go modules (`example.com/app/internal/testdata` -> `internal/testdata` with the module
    /// `example.com/app`), whether or not that directory holds indexed files; `None` for any
    /// other path or language. Such a package is workspace code, never an external dependency.
    #[must_use]
    pub fn workspace_module_package<'path>(
        &self,
        language: &'static str,
        import_path: &'path str,
    ) -> Option<&'path str> {
        if language_family(language) != "go" {
            return None;
        }
        self.meta.go_modules.iter().find_map(|module| {
            let rest = import_path.strip_prefix(module.as_str())?;
            if rest.is_empty() {
                Some(rest)
            } else {
                rest.strip_prefix('/')
            }
        })
    }

    /// Borrowed lookup into [`Self::import_target_memo`], lazily resolving all imports of
    /// `file_id` once on first query and avoiding `String` clones for [`ImportTarget::Dir`].
    #[inline]
    #[must_use]
    pub fn import_target_ref(&self, file_id: FileId, import_idx: usize) -> Option<&ImportTarget> {
        dep::record_u32(TableTag::ImportTarget, file_id.0);
        let cell = self.import_target_memo.get(file_id.idx())?;
        let targets = cell.get_or_init(|| {
            let Some(file) = self.files.get(file_id.idx()) else {
                return Box::new([]);
            };
            (0..file.imports.len())
                .map(|idx| self.compute_import_target(file_id, idx))
                .collect::<Vec<_>>()
                .into_boxed_slice()
        });
        targets.get(import_idx)
    }

    /// Borrowed lookup into [`Self::import_target_memo`], falling back to computing on the fly
    /// when the memo is not initialized.
    #[inline]
    fn import_target_cow(&self, file_id: FileId, import_idx: usize) -> Cow<'_, ImportTarget> {
        self.import_target_ref(file_id, import_idx).map_or_else(
            || Cow::Owned(self.compute_import_target(file_id, import_idx)),
            Cow::Borrowed,
        )
    }

    /// Reads an already-initialized [`Self::import_target_memo`] entry if present, otherwise
    /// computes only `import_idx` without initializing the entire file's memo slot.
    #[inline]
    fn import_target_uncached_or_memo(
        &self,
        file_id: FileId,
        import_idx: usize,
    ) -> Cow<'_, ImportTarget> {
        dep::record_u32(TableTag::ImportTarget, file_id.0);
        if let Some(target) = self
            .import_target_memo
            .get(file_id.idx())
            .and_then(OnceLock::get)
            .and_then(|targets| targets.get(import_idx))
        {
            return Cow::Borrowed(target);
        }
        Cow::Owned(self.compute_import_target(file_id, import_idx))
    }

    /// Resolves the `import_idx`-th import of `file_id` to a workspace directory, a workspace
    /// file, or [`ImportTarget::External`]. Adapter-resolved targets
    /// ([`Adapter::resolve_import`]) win; then Go-module / plain directory paths; then exact
    /// file paths and repo-local Bazel labels (`//pkg:file`, `@<own module>//pkg:file`).
    #[must_use]
    pub fn import_target(&self, file_id: FileId, import_idx: usize) -> ImportTarget {
        self.import_target_ref(file_id, import_idx)
            .cloned()
            .unwrap_or_else(|| self.compute_import_target(file_id, import_idx))
    }

    /// For a Starlark package-relative label (`load(":f.bzl")`, whose candidates walk from
    /// the importer's directory up to the root, ending with the bare `f.bzl`), the one
    /// candidate in the importer's Bazel package: the nearest directory, its own or an
    /// ancestor, holding a `BUILD` or `BUILD.bazel` file. `None` (every candidate stays) for
    /// other imports or when no such directory exists.
    fn bazel_package_candidate<'cand>(
        &self,
        file: &IndexedFile,
        candidates: &'cand [String],
    ) -> Option<&'cand [String]> {
        if file.language_id != "starlark" || candidates.len() < 2 {
            return None;
        }
        let target = candidates.last()?;
        let mut dir = file.dir_path.as_str();
        loop {
            let join = |name: &str| {
                if dir.is_empty() {
                    name.to_owned()
                } else {
                    format!("{dir}/{name}")
                }
            };
            if ["BUILD", "BUILD.bazel"]
                .iter()
                .any(|marker| self.files_by_path.contains_key(&join(marker)))
            {
                let expected = join(target);
                let at = candidates.iter().position(|cand| *cand == expected)?;
                return candidates.get(at..=at);
            }
            if dir.is_empty() {
                return None;
            }
            dir = dir.rsplit_once('/').map_or("", |(parent, _child)| parent);
        }
    }

    /// The directory of the Bazel repository the directory `dir` belongs to: `dir` itself or
    /// its nearest ancestor holding a repository boundary file (`MODULE.bazel`, `WORKSPACE`,
    /// `WORKSPACE.bazel`, `WORKSPACE.bzlmod`, `REPO.bazel`), else the scan root (`""`). A
    /// ruleset's `examples/demo/` with its own `MODULE.bazel` is a repository of its own.
    fn bazel_repo_root<'dir>(&self, dir: &'dir str) -> &'dir str {
        let mut current = dir;
        loop {
            let holds_marker = [
                "MODULE.bazel",
                "WORKSPACE",
                "WORKSPACE.bazel",
                "WORKSPACE.bzlmod",
                "REPO.bazel",
            ]
            .iter()
            .any(|marker| self.files_by_path.contains_key(&join_rel(current, marker)));
            if holds_marker || current.is_empty() {
                return current;
            }
            current = current
                .rsplit_once('/')
                .map_or("", |(parent, _child)| parent);
        }
    }

    /// Where the Bazel label `spec`, written in the Starlark file `file`, points:
    /// - `Some(Some(path))`: the workspace path it names. A label of the file's own
    ///   repository (`//pkg:f`) is relative to the root of the repository `file` is in
    ///   ([`Self::bazel_repo_root`]), not to the scan root; a main-repository label
    ///   (`@//pkg:f`, `@@//pkg:f`) to that root or an enclosing one; `@name//pkg:f` is one too when
    ///   `name` is a name that repository has for itself, or for another workspace directory
    ///   ([`GeneratedExtras::repo_dirs`]). The file may not exist: the label is then a
    ///   missing workspace file, never an external dependency.
    /// - `Some(None)`: a label of a repository whose files the workspace does not hold: any
    ///   `//` or package-relative label of a build file written for another repository
    ///   ([`is_bazel_overlay_name`]).
    /// - `None`: not decided here (another language, a package-relative label, a label of a
    ///   repository unknown to the workspace).
    #[expect(
        clippy::option_option,
        reason = "three outcomes, documented above: a path, a foreign repository, undecided"
    )]
    fn bazel_label_path(&self, file: &IndexedFile, spec: &str) -> Option<Option<String>> {
        if file.language_id != "starlark" {
            return None;
        }
        let label = spec.trim();
        let name = file.rel_path.rsplit('/').next().unwrap_or("");
        let overlay = is_bazel_overlay_name(name);
        let root = self.bazel_repo_root(&file.dir_path);
        let (repo_dir, rest) = if let Some(rest) = label
            .strip_prefix("@@//")
            .or_else(|| label.strip_prefix("@//"))
            .or_else(|| label.strip_prefix("//"))
        {
            if overlay {
                return Some(None);
            }
            (root.to_owned(), rest)
        } else if let Some(named) = label.strip_prefix('@') {
            let (repo, rest) = named.trim_start_matches('@').split_once("//")?;
            let key = (root.to_owned(), repo.to_owned());
            let dir = self
                .generated_extras
                .repo_dirs
                .get(&key)
                .cloned()
                .or_else(|| {
                    (root.is_empty() && self.meta.bazel_module_name.as_deref() == Some(repo))
                        .then(String::new)
                })?;
            (dir, rest)
        } else {
            return (overlay && !label.is_empty()).then_some(None);
        };
        let path = match rest.split_once(':') {
            Some(("", target)) => target.to_owned(),
            Some((pkg, target)) => format!("{}/{target}", pkg.trim_end_matches('/')),
            None => rest.to_owned(),
        };
        // `@//` and `@@//` name the main repository, the one the build is run from: for a
        // file of a nested repository that is its own repository, or an outer one that uses
        // it as a dependency (rules_pkg's `tests/mappings/external_repo`, whose packages
        // load `@//pkg:install.bzl` of the ruleset around them). The nearest enclosing
        // repository that holds the file is the one meant.
        if label.starts_with('@') && label.trim_start_matches('@').starts_with("//") {
            let mut outer = repo_dir.as_str();
            while !outer.is_empty() {
                if self.files_by_path.contains_key(&join_rel(outer, &path)) {
                    break;
                }
                let parent = outer.rsplit_once('/').map_or("", |(parent, _child)| parent);
                outer = self.bazel_repo_root(parent);
            }
            if self.files_by_path.contains_key(&join_rel(outer, &path)) {
                return Some(Some(join_rel(outer, &path)));
            }
        }
        Some(Some(join_rel(&repo_dir, &path)))
    }

    /// Whether the import path `spec` written in `file_id` is a Bazel label naming a file of
    /// the workspace ([`Self::bazel_label_path`]), found or not: what such a label names is
    /// workspace code, so a name it does not supply is unresolved, never a dependency.
    #[must_use]
    pub fn names_workspace_label(&self, file_id: FileId, spec: &str) -> bool {
        self.files
            .get(file_id.idx())
            .and_then(|file| self.bazel_label_path(file, spec))
            .flatten()
            .is_some()
    }

    /// The workspace file a bare module specifier `spec` written in the TS/JS file `file`
    /// names through a workspace manifest
    /// ([`uhdiff_hir::parse::js_modules::JsModules::resolve`]: `tsconfig` `paths` and
    /// `baseUrl`, a workspace package, a `#` subpath import): the first mapped candidate the
    /// workspace indexes as a file of the family. `None` for another language or when no
    /// mapped file exists.
    fn js_mapped_file(&self, file: &IndexedFile, spec: &str) -> Option<FileId> {
        let family = language_family(file.language_id);
        if family != "ts" || self.meta.js_modules.is_empty() {
            return None;
        }
        let JsResolution::Mapped {
            candidates,
            mapping: _,
        } = self.meta.js_modules.resolve(&file.rel_path, spec)
        else {
            return None;
        };
        candidates.iter().find_map(|path| {
            let &target = self.files_by_path.get(path.as_str())?;
            self.target_holds_family(&ImportTarget::File(target), family)
                .then_some(target)
        })
    }

    /// TS/JS `import x from 'spec'` is recorded as binding the module's `default` export.
    /// For a bare specifier that names no workspace file through a workspace manifest (a
    /// package of `node_modules`, `import path from "path"`), the default export is the
    /// module object under `CommonJS` interop: the import binds like `import * as x`, so the
    /// `default` symbol is dropped. A mapped specifier keeps it, as a relative one does.
    fn bind_js_default_imports(&mut self) {
        let mut dropped: Vec<(usize, usize)> = Vec::new();
        for (file_idx, file) in self.files.iter().enumerate() {
            if language_family(file.language_id) != "ts" {
                continue;
            }
            for (import_idx, import) in file.imports.iter().enumerate() {
                if import.symbol.as_deref() == Some("default")
                    && import.alias.is_some()
                    && !import.is_glob
                    && !import.path.starts_with('.')
                    && !import.path.starts_with('/')
                    && self.js_mapped_file(file, &import.path).is_none()
                {
                    dropped.push((file_idx, import_idx));
                }
            }
        }
        for (file_idx, import_idx) in dropped {
            if let Some(import) = self
                .files
                .get_mut(file_idx)
                .and_then(|file| file.imports.get_mut(import_idx))
            {
                import.symbol = None;
            }
        }
    }

    /// The workspace manifest mapping (`tsconfig.json "paths" "@app/*"`, `workspace package
    /// "@x/core" (packages/core/package.json)`) that claims the bare TS/JS specifier `spec`
    /// written in `file_id` for the workspace although it names no file the workspace holds:
    /// what such an import names is missing workspace code, never a dependency. `None` when
    /// the specifier resolves, or no mapping claims it.
    #[must_use]
    pub fn unmapped_workspace_import(&self, file_id: FileId, spec: &str) -> Option<String> {
        let file = self.files.get(file_id.idx())?;
        if self.js_mapped_file(file, spec).is_some() {
            return None;
        }
        if language_family(file.language_id) != "ts" {
            return None;
        }
        if let JsResolution::Mapped {
            candidates: _,
            mapping: Some(mapping),
        } = self.meta.js_modules.resolve(&file.rel_path, spec)
        {
            Some(mapping)
        } else {
            None
        }
    }

    /// [`Self::import_target`] without the memo.
    fn compute_import_target(&self, file_id: FileId, import_idx: usize) -> ImportTarget {
        let Some(file) = self.files.get(file_id.idx()) else {
            return ImportTarget::External;
        };
        let family = language_family(file.language_id);
        if let Some(decided) = file
            .imports
            .get(import_idx)
            .and_then(|import| self.bazel_label_path(file, &import.path))
        {
            return decided
                .and_then(|path| self.workspace_path_target_for(&path, family))
                .unwrap_or(ImportTarget::External);
        }
        let all_candidates = file
            .import_candidates
            .get(import_idx)
            .map_or(&[][..], Vec::as_slice);
        let candidates = self
            .bazel_package_candidate(file, all_candidates)
            .unwrap_or(all_candidates);
        for path in candidates {
            if let Some(target) = self.workspace_path_target_for(path, family) {
                return target;
            }
        }
        if let Some(Some(resolved)) = file.import_resolutions.get(import_idx)
            && !all_candidates.contains(resolved)
            && let Some(target) = self.workspace_path_target_for(resolved, family)
        {
            return target;
        }
        let Some(import) = file.imports.get(import_idx) else {
            return ImportTarget::External;
        };
        if let Some(target) = self.js_mapped_file(file, &import.path) {
            return ImportTarget::File(target);
        }
        if let Some(dir) = self.resolve_workspace_import_dir(file.language_id, &import.path) {
            return ImportTarget::Dir(dir);
        }
        if let Some(&target) = self.files_by_path.get(import.path.as_str())
            && self.target_holds_family(&ImportTarget::File(target), family)
        {
            return ImportTarget::File(target);
        }
        let spec = canonical_self_label(&import.path, &self.meta);
        if let Some(label) = spec.strip_prefix("//") {
            let path = label.replacen(':', "/", 1);
            if let Some(target) =
                self.workspace_path_target_for(path.trim_start_matches('/'), family)
            {
                return target;
            }
        }
        if let Some(target) = self
            .workspace_package_target(file_id, &import.path)
            .filter(|target| self.target_holds_family(target, family))
        {
            return target;
        }
        if let Some(target) = self.module_path_target(file_id, &import.path) {
            return ImportTarget::File(target);
        }
        ImportTarget::External
    }

    /// Resolves a crate alias from the nearest enclosing `Cargo.toml` (or root
    /// `[workspace.dependencies]`) via [`WorkspaceMeta::package_aliases`].
    fn resolve_package_alias<'name>(&'name self, viewer: FileId, krate: &'name str) -> &'name str {
        let Some(by_dir) = self.package_aliases_by_name.get(krate) else {
            return krate;
        };
        let mut dir = self
            .files
            .get(viewer.idx())
            .map_or("", |file| file.dir_path.as_str());
        loop {
            if let Some(target) = by_dir.get(dir) {
                return target.as_str();
            }
            if dir.is_empty() {
                break;
            }
            dir = dir.rsplit_once('/').map_or("", |(parent, _)| parent);
        }
        krate
    }

    /// Returns `(custom_lib_path, source_root_dir)` for workspace package `krate` as seen from
    /// `viewer`, consulting [`WorkspaceMeta::package_aliases`], [`WorkspaceMeta::packages`],
    /// and [`WorkspaceMeta::package_lib_paths`].
    fn workspace_package_layout(
        &self,
        viewer: FileId,
        krate: &str,
    ) -> Option<(Option<&str>, String)> {
        let actual = self.resolve_package_alias(viewer, krate);
        let dir = self.meta.packages.get(actual)?;
        let lib_path = self.meta.package_lib_paths.get(actual).map(String::as_str);
        let src = lib_path.map_or_else(
            || {
                let candidate_src = join_rel(dir, "src");
                if self.indexed_dirs.contains(&candidate_src) {
                    candidate_src
                } else {
                    dir.clone()
                }
            },
            |path| {
                path.rsplit_once('/')
                    .map_or_else(String::new, |(parent, _)| parent.to_owned())
            },
        );
        Some((lib_path, src))
    }

    /// Returns the crate root file (`[lib] path`, `src/lib.rs`, or `src/main.rs`) of workspace
    /// package `krate` as seen from `viewer`.
    fn workspace_package_root(&self, viewer: FileId, krate: &str) -> Option<FileId> {
        if let Some(layouts) = &self.package_layouts {
            let actual = self.resolve_package_alias(viewer, krate);
            return layouts.get(actual)?.root_file;
        }
        let (lib_path, src) = self.workspace_package_layout(viewer, krate)?;
        if let Some(path) = lib_path
            && let Some(&file_id) = self.files_by_path.get(path)
        {
            return Some(file_id);
        }
        self.files_by_path
            .get(&join_rel(&src, "lib.rs"))
            .or_else(|| self.files_by_path.get(&join_rel(&src, "main.rs")))
            .copied()
    }

    /// Resolves `raw_rest` under precomputed `layout` for [`Self::workspace_package_target`].
    fn workspace_package_target_from_layout(
        &self,
        layout: &PackageLayout,
        raw_rest: Option<&str>,
    ) -> Option<ImportTarget> {
        let Some(rest_str) = raw_rest else {
            return layout.root_target.clone();
        };
        let src = layout.src.as_str();
        let mut buf =
            String::with_capacity(src.len().saturating_add(rest_str.len()).saturating_add(8));
        buf.push_str(src);
        if !src.is_empty() {
            buf.push('/');
        }
        let prefix_len = buf.len();
        let mut inline_ends = [0_usize; 16];
        let mut inline_len = 0_usize;
        let mut overflow_ends: Vec<usize> = Vec::new();
        for (idx, seg) in rest_str.split("::").map(trim_fast).enumerate() {
            if idx > 0 {
                buf.push('/');
            }
            buf.push_str(seg);
            if let Some(slot) = inline_ends.get_mut(inline_len) {
                *slot = buf.len();
                inline_len = inline_len.saturating_add(1);
            } else {
                overflow_ends.push(buf.len());
            }
        }
        let seg_ends = overflow_ends
            .iter()
            .rev()
            .chain(inline_ends.get(..inline_len).unwrap_or(&[]).iter().rev());
        for &end in seg_ends {
            if end == prefix_len {
                if let Some(target) = layout.root_target.as_ref() {
                    return Some(target.clone());
                }
                continue;
            }
            buf.truncate(end);
            buf.push_str(".rs");
            if let Some(target) = self.workspace_path_target(&buf) {
                return Some(target);
            }
            buf.truncate(end);
            buf.push_str("/mod.rs");
            if let Some(target) = self.workspace_path_target(&buf) {
                return Some(target);
            }
            buf.truncate(end);
            if let Some(target) = self.workspace_path_target(&buf) {
                return Some(target);
            }
        }
        layout.root_target.clone()
    }

    /// Maps `pkg::a::b` of a workspace package `pkg` ([`WorkspaceMeta::packages`]) to the
    /// deepest indexed module it names under the package's source root (`[lib] path`'s
    /// directory, else `src/`, else the crate dir): `a/b.rs`, `a/b/mod.rs`, or the `a/b`
    /// directory, falling back to shorter prefixes and finally the crate root.
    fn workspace_package_target(&self, file_id: FileId, path: &str) -> Option<ImportTarget> {
        let (first, raw_rest) = match path.split_once("::") {
            Some((head, tail)) => (trim_fast(head), Some(tail)),
            None => (trim_fast(path), None),
        };
        if let Some(layouts) = &self.package_layouts {
            let actual = self.resolve_package_alias(file_id, first);
            let layout = layouts.get(actual)?;
            return self.workspace_package_target_from_layout(layout, raw_rest);
        }
        let (lib_path, src) = self.workspace_package_layout(file_id, first)?;
        let mut buf = String::with_capacity(
            src.len()
                .saturating_add(raw_rest.map_or(0, str::len))
                .saturating_add(8),
        );
        buf.push_str(&src);
        if !src.is_empty() {
            buf.push('/');
        }
        let prefix_len = buf.len();
        let mut seg_ends: Vec<usize> = Vec::new();
        if let Some(rest_str) = raw_rest {
            for (idx, seg) in rest_str.split("::").map(trim_fast).enumerate() {
                if idx > 0 {
                    buf.push('/');
                }
                buf.push_str(seg);
                seg_ends.push(buf.len());
            }
        }
        let try_root = |scratch: &mut String| -> Option<ImportTarget> {
            if let Some(lp) = lib_path
                && let Some(target) = self.workspace_path_target(lp)
            {
                return Some(target);
            }
            scratch.truncate(prefix_len);
            scratch.push_str("lib.rs");
            if let Some(target) = self.workspace_path_target(scratch) {
                return Some(target);
            }
            scratch.truncate(prefix_len);
            scratch.push_str("main.rs");
            if let Some(target) = self.workspace_path_target(scratch) {
                return Some(target);
            }
            if !src.is_empty() {
                return self.workspace_path_target(&src);
            }
            None
        };
        for &end in seg_ends.iter().rev() {
            if end == prefix_len {
                if let Some(target) = try_root(&mut buf) {
                    return Some(target);
                }
                continue;
            }
            buf.truncate(end);
            buf.push_str(".rs");
            if let Some(target) = self.workspace_path_target(&buf) {
                return Some(target);
            }
            buf.truncate(end);
            buf.push_str("/mod.rs");
            if let Some(target) = self.workspace_path_target(&buf) {
                return Some(target);
            }
            buf.truncate(end);
            if let Some(target) = self.workspace_path_target(&buf) {
                return Some(target);
            }
        }
        try_root(&mut buf)
    }

    /// The display form of a type: its [`IndexedType::display_name`] (else its name), and its
    /// qualified name with the declared name replaced by the display name.
    #[must_use]
    pub fn type_display(&self, type_id: TypeId) -> Option<(String, String)> {
        let decl = self.types.get(type_id.idx())?;
        let Some(display) = decl.display_name.as_deref() else {
            return Some((decl.name.clone(), decl.qualified_name.clone()));
        };
        let file = self.files.get(decl.file_id.idx())?;
        Some((display.to_owned(), format!("{}::{display}", file.rel_path)))
    }

    /// The qualified display name of a callable: its owner type's display name replaces the
    /// owner key (`"A.java::Outer.Inner.run"` for owner `"pkg/Outer$Inner"`).
    #[must_use]
    pub fn callable_display_name(&self, callable_id: CallableId) -> Option<String> {
        let callable = self.callables.get(callable_id.idx())?;
        let owner = callable.owner_type.as_deref();
        let display = owner.and_then(|owner_name| {
            self.types_by_file
                .get(callable.file_id.idx())?
                .iter()
                .filter_map(|id| self.types.get(id.idx()))
                .find(|decl| decl.name == owner_name)?
                .display_name
                .clone()
        });
        let file = self.files.get(callable.file_id.idx())?;
        Some(display.map_or_else(
            || callable.qualified_name.clone(),
            |owner_display| format!("{}::{owner_display}.{}", file.rel_path, callable.name),
        ))
    }

    /// Records the source root under which `dir` holds the package laid out as `pkg_path`
    /// (`a/b`): `dir` itself when equal, else the prefix before `/a/b`. Single-segment
    /// packages (Go `package coder`) say nothing about layout and are ignored.
    fn note_source_root(&mut self, dir: &str, raw_pkg_path: &str) {
        note_source_root_into(&mut self.source_roots, dir, raw_pkg_path);
    }

    /// The indexed directory holding the package of the type path `spec`
    /// (`com.acme.cas.Blob`, `com/acme/cas/Outer$Inner`) under one of the
    /// [`Self::source_roots`], when it declares types only of `file_id`'s language. Such a type is
    /// workspace code even when no declaration matches its exact name (an inherited nested
    /// type), so it must not be treated as external.
    #[must_use]
    pub fn workspace_package_dir(&self, file_id: FileId, spec: &str) -> Option<String> {
        self.workspace_package_dir_only(file_id, spec)
            .or_else(|| self.type_member_dir(file_id, spec))
    }

    /// Like [`Self::workspace_package_dir`] without the [`Self::type_member_dir`] fallback.
    fn workspace_package_dir_only(&self, file_id: FileId, spec: &str) -> Option<String> {
        let lang = language_family(self.files.get(file_id.idx())?.language_id);
        let trimmed = trim_fast(spec);
        let lang_only = |dir: &String| -> bool {
            if let Some(&single) = self.dir_single_language.get(dir) {
                return single == Some(lang);
            }
            self.types_by_dir
                .get(dir)
                .is_some_and(|ids| ids.iter().all(|id| self.type_language(*id) == Some(lang)))
        };
        if let Some(by_suffix) = &self.package_dirs_by_suffix {
            if by_suffix.is_empty() {
                return None;
            }
            let lookup_suffix = |pkg_path: &str| -> Option<String> {
                if !pkg_path.contains('/') {
                    return None;
                }
                by_suffix
                    .get(pkg_path)
                    .and_then(|dirs| dirs.iter().find(|dir| lang_only(dir)))
                    .cloned()
            };
            if trimmed.contains("::") {
                let owned = trimmed.replace("::", "/");
                let (pkg_path, _name) = owned.trim_matches('/').rsplit_once('/')?;
                return lookup_suffix(pkg_path);
            }
            if trimmed.contains('/') {
                let (pkg_path, _name) = trimmed.trim_matches('/').rsplit_once('/')?;
                return lookup_suffix(pkg_path);
            }
            if trimmed.contains('.') {
                let core = trimmed.trim_matches('.');
                let (pkg_dotted, _name) = core.rsplit_once('.')?;
                if !pkg_dotted.contains('.') {
                    return None;
                }
                let bytes = pkg_dotted.as_bytes();
                if bytes.len() <= 256 {
                    let mut buf = [0_u8; 256];
                    if let Some(dst) = buf.get_mut(..bytes.len()) {
                        for (slot, &byte) in dst.iter_mut().zip(bytes) {
                            *slot = if byte == b'.' { b'/' } else { byte };
                        }
                        if let Ok(pkg_path) = str::from_utf8(dst) {
                            return lookup_suffix(pkg_path);
                        }
                    }
                }
                let owned = pkg_dotted.replace('.', "/");
                return lookup_suffix(&owned);
            }
            return None;
        }
        let path: Cow<'_, str> = if trimmed.contains("::") {
            Cow::Owned(trimmed.replace("::", "/"))
        } else if trimmed.contains('/') {
            Cow::Borrowed(trimmed)
        } else if trimmed.contains('.') {
            Cow::Owned(trimmed.replace('.', "/"))
        } else {
            return None;
        };
        let (pkg_path, _name) = path.trim_matches('/').rsplit_once('/')?;
        if !pkg_path.contains('/') {
            return None;
        }
        // One buffer for every root's candidate directory: there can be hundreds of roots.
        let mut dir = String::new();
        for root in &self.source_roots {
            dir.clear();
            if !root.is_empty() {
                dir.push_str(root);
                dir.push('/');
            }
            dir.push_str(pkg_path);
            // Types of another language in the same package (a `.proto` there) may generate
            // this language's code, so such a package is left to the external rule.
            if lang_only(&dir) {
                return Some(dir);
            }
        }
        None
    }

    /// The directory of the workspace type `spec` names a member of
    /// ([`Self::workspace_type_member`]): `org.example.internal.SimpleBufferedInput.BufferPool`.
    fn type_member_dir(&self, file_id: FileId, spec: &str) -> Option<String> {
        let (outer, _member) = self.workspace_type_member(file_id, spec)?;
        let decl = self.types.get(outer.idx())?;
        self.files
            .get(decl.file_id.idx())
            .map(|file| file.dir_path.clone())
    }

    /// Matches a module-style import path (`"web/params"`, `"com/example/Foo"`,
    /// `"pkg.sub.mod"`) against the extension-less path suffix of a same-language workspace
    /// file. Returns the match only when it is unique.
    fn module_path_target(&self, file_id: FileId, spec: &str) -> Option<FileId> {
        let lang = language_family(self.files.get(file_id.idx())?.language_id);
        let trimmed = trim_fast(spec);
        let (candidates, normalized): (&[FileId], Cow<'_, str>) = if trimmed.contains("::") {
            if trimmed.contains(":::") {
                let slashed = trimmed.replace("::", "/");
                let norm = slashed.trim_matches('/');
                if !norm.contains('/') {
                    return None;
                }
                let stem = norm.rsplit('/').next()?;
                let cands = self.files_by_stem.get(stem)?.as_slice();
                (cands, Cow::Owned(norm.to_owned()))
            } else {
                let mut tail = trimmed;
                loop {
                    if let Some(rest) = tail.strip_suffix('/') {
                        tail = rest;
                    } else if let Some(rest) = tail.strip_suffix("::") {
                        tail = rest;
                    } else {
                        break;
                    }
                }
                loop {
                    if let Some(rest) = tail.strip_prefix('/') {
                        tail = rest;
                    } else if let Some(rest) = tail.strip_prefix("::") {
                        tail = rest;
                    } else {
                        break;
                    }
                }
                let last_slash = tail.rfind('/').map(|pos| pos.saturating_add(1));
                let last_colons = tail.rfind("::").map(|pos| pos.saturating_add(2));
                let stem_start = last_slash.max(last_colons)?;
                let stem = tail.get(stem_start..)?;
                let cands = self.files_by_stem.get(stem)?.as_slice();
                (cands, Cow::Owned(tail.replace("::", "/")))
            }
        } else if trimmed.contains('/') {
            let norm = trimmed.trim_matches('/');
            if !norm.contains('/') {
                return None;
            }
            let stem = norm.rsplit('/').next()?;
            let cands = self.files_by_stem.get(stem)?.as_slice();
            (cands, Cow::Borrowed(norm))
        } else {
            let tail = trimmed.trim_matches('.');
            if !tail.contains('.') {
                // A single-segment spec (`"strconv"`, `"utils"`) is far too ambiguous.
                return None;
            }
            let stem = tail.rsplit('.').next()?;
            let cands = self.files_by_stem.get(stem)?.as_slice();
            (cands, Cow::Owned(tail.replace('.', "/")))
        };
        let norm_str = normalized.as_ref();
        let norm_len = norm_str.len();
        let mut found = candidates.iter().copied().filter(|cand| {
            *cand != file_id
                && self.files.get(cand.idx()).is_some_and(|file| {
                    if language_family(file.language_id) != lang {
                        return false;
                    }
                    let without_ext = strip_extension(&file.rel_path);
                    without_ext.ends_with(norm_str)
                        && (without_ext.len() == norm_len
                            || without_ext
                                .as_bytes()
                                .get(without_ext.len().saturating_sub(norm_len).saturating_sub(1))
                                == Some(&b'/'))
                })
        });
        let first = found.next()?;
        found.next().is_none().then_some(first)
    }

    /// Maps a repo-relative path to an indexed file or directory.
    fn workspace_path_target(&self, path: &str) -> Option<ImportTarget> {
        let mut cleaned = trim_fast(path);
        while let Some(rest) = cleaned.strip_prefix("./") {
            cleaned = rest;
        }
        if cleaned.starts_with('/') || cleaned.ends_with('/') {
            cleaned = cleaned.trim_matches('/');
        }
        if let Some(&target) = self.files_by_path.get(cleaned) {
            return Some(ImportTarget::File(target));
        }
        self.indexed_dirs
            .contains(cleaned)
            .then(|| ImportTarget::Dir(cleaned.to_owned()))
    }

    /// [`Self::workspace_path_target`] restricted to targets a file of language `family`
    /// ([`language_family`]) can import ([`Self::target_holds_family`]).
    fn workspace_path_target_for(&self, path: &str, family: &str) -> Option<ImportTarget> {
        self.workspace_path_target(path)
            .filter(|target| self.target_holds_family(target, family))
    }

    /// Whether an import written in a file of language `family` ([`language_family`]) may
    /// bind `target`.
    ///
    /// An import statement is resolved by its own language's loader, so it only ever
    /// reaches code of that language: Python `import yaml` loads a Python module or
    /// package (never a `yaml/` directory of TypeScript), a Go import path names a
    /// directory only when that directory holds Go files, a Rust `use` names Rust modules,
    /// Java imports Java types, and so on. A [`ImportTarget::File`] must be of `family`; a
    /// [`ImportTarget::Dir`] must hold at least one file (or, for a package laid out away
    /// from its directory, one type) of `family`. Cross-language bridges (proto `generated`
    /// code, the C ABI) never go through import targets.
    #[must_use]
    pub fn target_holds_family(&self, target: &ImportTarget, family: &str) -> bool {
        match target {
            ImportTarget::External => true,
            ImportTarget::File(file_id) => self
                .files
                .get(file_id.idx())
                .is_some_and(|file| language_family(file.language_id) == family),
            ImportTarget::Dir(dir) => self.dir_holds_family(dir, family),
        }
    }

    /// Whether directory (or package scope) `dir` declares code of language `family`
    /// ([`language_family`]): a file of that family directly in `dir`, or a type of that
    /// family whose package key is `dir` (a Java/Kotlin package laid out elsewhere).
    #[must_use]
    pub fn dir_holds_family(&self, dir: &str, family: &str) -> bool {
        dep::record_str(TableTag::FilesByDir, dir);
        let in_files = self.files_by_dir.get(dir).is_some_and(|ids| {
            ids.iter().any(|id| {
                self.files
                    .get(id.idx())
                    .is_some_and(|file| language_family(file.language_id) == family)
            })
        });
        if in_files {
            return true;
        }
        dep::record_str(TableTag::TypesByDir, dir);
        self.types_by_dir
            .get(dir)
            .is_some_and(|ids| ids.iter().any(|id| self.type_language(*id) == Some(family)))
    }

    /// Callables declared in a package scope: an indexed file path (a file-binding import such
    /// as Zig `@import("queue.zig")` or a Rust module file) or a directory.
    #[must_use]
    pub fn scope_callables(&self, scope: &str) -> &[CallableId] {
        self.files_by_path.get(scope).map_or_else(
            || {
                self.callables_by_dir
                    .get(scope)
                    .map_or(&[][..], Vec::as_slice)
            },
            |file_id| {
                self.callables_by_file
                    .get(file_id.idx())
                    .map_or(&[][..], Vec::as_slice)
            },
        )
    }

    /// Callables named `name` declared in `file_id`, in [`CallableId`] order.
    ///
    /// Uses `O(log N)` binary search on [`Self::callables_by_name`] against `file_id`'s
    /// contiguous [`CallableId`] range instead of scanning every callable in the file.
    #[must_use]
    pub fn file_callables_named(&self, file_id: FileId, name: &str) -> &[CallableId] {
        let Some(file_cids) = self.callables_by_file.get(file_id.idx()) else {
            return &[];
        };
        let (Some(&first), Some(&last)) = (file_cids.first(), file_cids.last()) else {
            return &[];
        };
        let Some(named) = self.callables_named(name) else {
            return &[];
        };
        let lo = named.partition_point(|cid| *cid < first);
        let rest = named.get(lo..).unwrap_or(&[]);
        let hi = rest.partition_point(|cid| *cid <= last);
        rest.get(..hi).unwrap_or(&[])
    }

    /// Callables named `name` declared in directory `dir`, in [`CallableId`] order.
    ///
    /// Narrows [`Self::callables_by_name`] to `dir`'s [`CallableId`] span and scans whichever of
    /// that narrowed slice or [`Self::callables_by_dir`] is smaller.
    #[must_use]
    pub fn dir_callables_named<'idx>(
        &'idx self,
        dir: &'idx str,
        name: &'idx str,
    ) -> ScopeCallablesNamed<'idx> {
        let Some(dir_cids) = self.callables_by_dir.get(dir) else {
            return ScopeCallablesNamed::empty();
        };
        let (Some(&first), Some(&last)) = (dir_cids.first(), dir_cids.last()) else {
            return ScopeCallablesNamed::empty();
        };
        let Some(named) = self.callables_named(name) else {
            return ScopeCallablesNamed::empty();
        };
        let lo = named.partition_point(|cid| *cid < first);
        let rest = named.get(lo..).unwrap_or(&[]);
        let hi = rest.partition_point(|cid| *cid <= last);
        let sub_named = rest.get(..hi).unwrap_or(&[]);
        if sub_named.is_empty() {
            return ScopeCallablesNamed::empty();
        }
        if sub_named.len() <= dir_cids.len() {
            ScopeCallablesNamed {
                index: Some(self),
                kind: ScopeCallablesKind::ByNameInDir {
                    iter: sub_named.iter(),
                    dir,
                },
            }
        } else {
            ScopeCallablesNamed {
                index: Some(self),
                kind: ScopeCallablesKind::ByDirWithName {
                    iter: dir_cids.iter(),
                    name,
                },
            }
        }
    }

    /// Callables named `name` declared in package scope `scope` (file path or directory), in
    /// [`CallableId`] order.
    #[must_use]
    pub fn scope_callables_named<'idx>(
        &'idx self,
        scope: &'idx str,
        name: &'idx str,
    ) -> ScopeCallablesNamed<'idx> {
        if let Some(&file_id) = self.files_by_path.get(scope) {
            return ScopeCallablesNamed {
                index: Some(self),
                kind: ScopeCallablesKind::Exact(self.file_callables_named(file_id, name).iter()),
            };
        }
        self.dir_callables_named(scope, name)
    }

    /// Types declared in a package scope (see [`Self::scope_callables`]).
    #[must_use]
    pub fn scope_types(&self, scope: &str) -> &[TypeId] {
        self.files_by_path.get(scope).map_or_else(
            || self.types_by_dir.get(scope).map_or(&[][..], Vec::as_slice),
            |file_id| {
                self.types_by_file
                    .get(file_id.idx())
                    .map_or(&[][..], Vec::as_slice)
            },
        )
    }

    /// Returns `true` if `file_id` lies in the package scope `scope` (a file path or directory).
    #[must_use]
    pub fn file_in_scope(&self, file_id: FileId, scope: &str) -> bool {
        self.files
            .get(file_id.idx())
            .is_some_and(|file| file.rel_path == scope || file.dir_path == scope)
    }

    /// The bindings named `name` declared in `file_id`, in [`Self::bindings`] order.
    pub fn file_bindings_named<'idx>(
        &'idx self,
        file_id: FileId,
        name: &str,
    ) -> impl Iterator<Item = &'idx IndexedBinding> {
        self.bindings_by_file_name
            .get(file_id.idx())
            .and_then(|by_name| by_name.get(name))
            .into_iter()
            .flatten()
            .filter_map(|idx| self.bindings.get(*idx))
    }

    /// The files of the package scope `scope` ([`Self::file_in_scope`]), in [`FileId`] order.
    #[must_use]
    pub fn scope_files(&self, scope: &str) -> Vec<FileId> {
        let mut files: Vec<FileId> = self.files_by_dir.get(scope).cloned().unwrap_or_default();
        if let Some(file_id) = self.files_by_path.get(scope) {
            files.push(*file_id);
            files.sort_unstable();
        }
        files
    }

    /// Returns the index of the first non-glob import of `file_id` whose local name is `name`.
    #[must_use]
    pub fn find_import(&self, file_id: FileId, name: &str) -> Option<usize> {
        self.files
            .get(file_id.idx())?
            .import_by_name
            .get(name)
            .copied()
    }

    /// [`Self::find_import`] of `module` as file `viewer` sees it. An import private to
    /// `module` ([`hir::Import::is_private`]) binds the name only for `module` and the modules
    /// nested in it (Rust `use super::Needed` sees the parent's private `use`), so for any
    /// other viewer (`use crate::Needed` through `pub use self::traits::*`, where traits.rs has
    /// a private `use crate::internal::Needed`) it is `None`.
    #[must_use]
    pub fn find_reexport(&self, viewer: FileId, module: FileId, name: &str) -> Option<usize> {
        let import_idx = self.find_import(module, name)?;
        self.import_visible(viewer, module, import_idx)
            .then_some(import_idx)
    }

    /// Whether import `import_idx` of `module` binds its name for file `viewer`: always,
    /// unless the import is private to `module` and `viewer` is not nested in it (see
    /// [`Self::find_reexport`]). A private glob (`use self::inner::*`) re-exports nothing.
    #[must_use]
    pub fn import_visible(&self, viewer: FileId, module: FileId, import_idx: usize) -> bool {
        self.files
            .get(module.idx())
            .and_then(|file| file.imports.get(import_idx))
            .is_some_and(|import| !import.is_private || self.nested_in(viewer, module))
    }

    /// Whether file `inner` is Rust module `outer` or a module nested in it: `outer`'s
    /// directory (that of `lib.rs`, `main.rs` or `mod.rs`, else `a.rs`'s `a/`) holds `inner`.
    fn nested_in(&self, inner: FileId, outer: FileId) -> bool {
        if inner == outer {
            return true;
        }
        let (Some(inner_file), Some(outer_file)) =
            (self.files.get(inner.idx()), self.files.get(outer.idx()))
        else {
            return false;
        };
        let stem = strip_extension(&outer_file.rel_path);
        let (dir, name) = stem.rsplit_once('/').unwrap_or(("", stem));
        let module_dir = if matches!(name, "lib" | "main" | "mod") {
            dir
        } else {
            stem
        };
        module_dir.is_empty()
            || inner_file
                .rel_path
                .strip_prefix(module_dir)
                .is_some_and(|rest| rest.starts_with('/'))
    }

    /// Returns `true` unless both files carry OS build-constraint tags and the tag sets are
    /// disjoint (e.g. `foo_windows.go` vs `foo_linux.go`).
    #[must_use]
    pub fn os_compatible(&self, left: FileId, right: FileId) -> bool {
        let (Some(left_file), Some(right_file)) =
            (self.files.get(left.idx()), self.files.get(right.idx()))
        else {
            return true;
        };
        left_file.os_tags.is_empty()
            || right_file.os_tags.is_empty()
            || left_file
                .os_tags
                .iter()
                .any(|tag| right_file.os_tags.contains(tag))
    }

    /// Resolves a raw type reference (e.g. `"*goflag.Value"`, `"Outer.Inner"`, `"[]Item"`)
    /// as seen from `file_id`.
    ///
    /// Lookup is scoped to the file's language. A qualified `pkg.T` resolves through the
    /// file's import of `pkg`; an unqualified `T` prefers the same file, then an import that
    /// binds `T`, then the same directory, then a workspace-unique same-language `T`.
    ///
    /// Declarations in files whose OS tags are disjoint from `file_id`'s are dropped when an
    /// OS-compatible candidate remains.
    #[must_use]
    pub fn lookup_type(&self, file_id: FileId, raw: &str) -> TypeLookup {
        let key = normalize_lookup_key(raw);
        if key.is_empty() {
            return TypeLookup::NotFound;
        }
        let epoch = self.lookup_memo_epoch;
        if epoch == 0 {
            return self.compute_lookup_type(file_id, key);
        }
        let recording = dep::is_recording();
        let interned = self.interner.get(key);
        let hit = LOOKUP_TYPE_MEMO.with_borrow_mut(|slot| {
            let memo = slot.get_or_insert_with(|| LookupTypeMemo::new(epoch));
            memo.reset_if_stale(epoch);
            let entry = if let Some(sym) = interned {
                memo.by_sym.get(&(file_id, sym))
            } else {
                let local_sym = memo.local_interner.get(key)?;
                memo.by_local.get(&(file_id, local_sym))
            }?;
            if recording {
                let deps = entry.1?;
                if !dep::replay_slab(epoch, deps) {
                    return None;
                }
            }
            Some(entry.0.clone())
        });
        if let Some(found) = hit {
            return found;
        }
        // Not borrowed while computing: a lookup may recurse.
        let mark = dep::begin_memo_frame();
        let found = self.compute_lookup_type(file_id, key);
        let deps = dep::finish_memo_frame_slab(epoch, mark);
        if INHERITED_FALLBACKS.with_borrow(|open| !open.is_empty()) {
            return found;
        }
        LOOKUP_TYPE_MEMO.with_borrow_mut(|slot| {
            let memo = slot.get_or_insert_with(|| LookupTypeMemo::new(epoch));
            if memo.epoch == epoch {
                if let Some(sym) = interned {
                    drop(memo.by_sym.insert((file_id, sym), (found.clone(), deps)));
                } else {
                    let local_sym = memo.local_interner.intern(key);
                    if local_sym.is_valid() {
                        drop(
                            memo.by_local
                                .insert((file_id, local_sym), (found.clone(), deps)),
                        );
                    }
                }
            }
        });
        found
    }

    /// [`Self::lookup_type`] without the memo. `key` is already normalized by
    /// [`normalize_lookup_key`].
    fn compute_lookup_type(&self, file_id: FileId, key: &str) -> TypeLookup {
        dep::record_u32(TableTag::File, file_id.0);
        dep::record_str(TableTag::TypesByName, key);
        dep::record_str(TableTag::TypesByShortName, short_type_name(key));
        if let Some(file) = self.files.get(file_id.idx()) {
            dep::record_str(TableTag::TypesByDir, &file.dir_path);
        }
        match self.lookup_type_any_os_normalized(file_id, key) {
            TypeLookup::Found(ids) => {
                if ids.len() <= 1
                    || self
                        .files
                        .get(file_id.idx())
                        .is_none_or(|file| file.os_tags.is_empty())
                {
                    return TypeLookup::Found(ids);
                }
                let compatible: Vec<TypeId> = ids
                    .iter()
                    .copied()
                    .filter(|id| {
                        self.types
                            .get(id.idx())
                            .is_none_or(|decl| self.os_compatible(file_id, decl.file_id))
                    })
                    .collect();
                TypeLookup::Found(if compatible.is_empty() {
                    ids
                } else {
                    compatible
                })
            }
            other @ (TypeLookup::External { import_path: _ } | TypeLookup::NotFound) => {
                let generated = self.lookup_generated(file_id, key);
                if !generated.is_empty() {
                    return TypeLookup::Found(generated);
                }
                self.proto_enclosing_package_type(file_id, key)
                    .map_or(other, TypeLookup::Found)
            }
        }
    }

    /// Protobuf scoping for a relative reference `key` (`User`, `sub.Thing`) the file's own
    /// declarations do not resolve: the file's package and each enclosing package, innermost
    /// first (`a.sub.User`, then `a.User` from `package a.sub;`), as protoc searches them.
    fn proto_enclosing_package_type(&self, file_id: FileId, key: &str) -> Option<Vec<TypeId>> {
        let file = self.files.get(file_id.idx())?;
        if file.language_id != "proto" || key.starts_with('.') {
            return None;
        }
        let mut scope = file.package.as_deref()?;
        loop {
            if let TypeLookup::Found(ids) =
                self.lookup_type_any_os_normalized(file_id, &format!("{scope}.{key}"))
                && !ids.is_empty()
            {
                return Some(ids);
            }
            scope = scope.rsplit_once('.')?.0;
        }
    }

    /// [`Self::lookup_type`] without the OS-compatibility preference, for a `key` already
    /// normalized by [`strip_type_wrappers`].
    fn lookup_type_any_os_normalized(&self, file_id: FileId, key: &str) -> TypeLookup {
        if key.contains("::") {
            let raw_base = key
                .split_once('(')
                .map_or(key, |(before, _)| trim_fast(before));
            if raw_base.contains("::")
                && let Some(import_idx) = self.find_import(file_id, raw_base)
            {
                let symbol = self
                    .files
                    .get(file_id.idx())
                    .and_then(|file| file.imports.get(import_idx))
                    .and_then(|import| import.symbol.as_deref())
                    .unwrap_or_else(|| raw_base.rsplit("::").next().unwrap_or(raw_base));
                if let Some(found) = self.lookup_import_symbol(file_id, import_idx, symbol) {
                    return found;
                }
            }
        }
        let path = clean_stripped_type_path(key);
        let path_str = path.as_ref();
        if !path_str.contains('.') {
            if path_str.is_empty() {
                return TypeLookup::NotFound;
            }
            return self.lookup_single_segment(file_id, path_str);
        }
        let segments: Vec<&str> = path_str.split('.').filter(|seg| !seg.is_empty()).collect();
        let Some((&first, rest)) = segments.split_first() else {
            return TypeLookup::NotFound;
        };
        if rest.is_empty() {
            return self.lookup_single_segment(file_id, first);
        }
        if let Some(import_idx) = self.find_import(file_id, first) {
            let member: Cow<'_, str> = match rest {
                [single] => Cow::Borrowed(single),
                _ => Cow::Owned(rest.join(".")),
            };
            return match self.import_target_cow(file_id, import_idx).as_ref() {
                ImportTarget::External => TypeLookup::External {
                    import_path: self
                        .files
                        .get(file_id.idx())
                        .and_then(|file| file.imports.get(import_idx))
                        .map_or_default(|import| import.path.clone()),
                },
                ImportTarget::Dir(dir) => found_or_none(self.types_in(
                    file_id,
                    self.dir_types_short(dir, &member),
                    &member,
                )),
                &ImportTarget::File(target) => found_or_none(
                    self.lookup_imported_file_member(file_id, import_idx, target, &member),
                ),
            };
        }
        if let Some(found) = self.lookup_qualified_suffix_types(file_id, path_str, &segments) {
            return found;
        }
        if let Some(found) = self.alias_nested_type(file_id, &segments) {
            return TypeLookup::Found(found);
        }
        found_or_none(self.package_qualified_types(file_id, &segments))
    }

    /// Dotted nested names and namespace paths: tries the longest suffix that names a type.
    /// When a qualifier is dropped, the match must live in a file whose package, directory or
    /// file name carries that qualifier (so `std.ArrayList` never binds to a workspace
    /// `ArrayList`, while `sample::details::X` and `crate::foo::Bar` still resolve).
    fn lookup_qualified_suffix_types(
        &self,
        file_id: FileId,
        path_str: &str,
        segments: &[&str],
    ) -> Option<TypeLookup> {
        let no_empty_segs = !path_str.contains("..");
        for start in 0..segments.len() {
            let tail = segments.get(start..).unwrap_or(&[]);
            let name: Cow<'_, str> = match tail {
                [single] => Cow::Borrowed(single),
                _ if start == 0 && no_empty_segs => Cow::Borrowed(path_str),
                _ => Cow::Owned(tail.join(".")),
            };
            let qualifier = start
                .checked_sub(1)
                .and_then(|idx| segments.get(idx))
                .copied();
            // A written qualifier (`crate::foo::Bar`, `sample::details::X`) names the
            // declaring module explicitly, so the suffix may come from anywhere in the
            // workspace as long as its file carries that qualifier; only a bare name is held
            // to the language's unqualified scope.
            let scope = qualifier.map(|_| UnqualifiedScope::Workspace);
            if let TypeLookup::Found(ids) = self.lookup_unqualified_in(file_id, &name, scope) {
                let kept: Vec<TypeId> = ids
                    .into_iter()
                    .filter(|id| {
                        qualifier.is_none_or(|qual| self.type_carries_qualifier(*id, qual))
                    })
                    .collect();
                if !kept.is_empty() {
                    return Some(TypeLookup::Found(kept));
                }
            }
            if let Some(qual) = qualifier
                && !matches!(qual, "crate" | "self" | "super" | "Self" | "this")
            {
                let prefix = segments.get(..start).unwrap_or(&[]);
                let kept: Vec<TypeId> = self
                    .same_language_types_named(file_id, &name)
                    .into_iter()
                    .filter(|id| {
                        prefix
                            .iter()
                            .all(|seg| self.type_carries_qualifier(*id, seg))
                    })
                    .collect();
                if !kept.is_empty() {
                    return Some(TypeLookup::Found(kept));
                }
            }
        }
        None
    }

    /// Looks up a type name with no `.` qualifier in the scope of `file_id`; a name the
    /// unqualified lookup misses that carries `~`-separated nesting (`Outer~Inner`) is retried as
    /// a nested type reached through an alias.
    fn lookup_single_segment(&self, file_id: FileId, name: &str) -> TypeLookup {
        let found = self.lookup_unqualified(file_id, name);
        if found == TypeLookup::NotFound && name.contains('~') {
            let tilde_segs: Vec<&str> = name.split('~').filter(|seg| !seg.is_empty()).collect();
            if let Some(aliased) = self.alias_nested_type_sep(file_id, &tilde_segs, '~') {
                return TypeLookup::Found(aliased);
            }
        }
        found
    }

    /// Resolves a member type `member` qualified by an import `import_idx` targeting `target`.
    fn lookup_imported_file_member(
        &self,
        file_id: FileId,
        import_idx: usize,
        target: FileId,
        member: &str,
    ) -> Vec<TypeId> {
        let mut found = self.types_in_exact(file_id, self.file_types_short(target, member), member);
        if found.is_empty() {
            // `abc.SocketStream` where `abc/__init__.py` or an inline `mod` re-exports it.
            found = self.reexported_types_for_import(file_id, import_idx, target, member);
        }
        if found.is_empty()
            && let Some(sym) = self
                .files
                .get(file_id.idx())
                .and_then(|file| file.imports.get(import_idx))
                .and_then(|import| import.symbol.as_deref())
            && let Some(sub_target) =
                self.resolve_module_step(file_id, target, sym, MAX_REEXPORT_HOPS)
        {
            if sub_target == target {
                found = self.inline_mod_reexported_types(file_id, target, sym, member);
            } else {
                found =
                    self.types_in_exact(file_id, self.file_types_short(sub_target, member), member);
                if found.is_empty() && self.has_inline_mod(sub_target, sym) {
                    found = self.inline_mod_reexported_types(file_id, sub_target, sym, member);
                }
                if found.is_empty() {
                    found = self.reexported_types(file_id, sub_target, member);
                }
                if found.is_empty() {
                    found =
                        self.types_in(file_id, self.file_types_short(sub_target, member), member);
                }
            }
        }
        if found.is_empty()
            && self
                .files
                .get(file_id.idx())
                .is_none_or(|file| file.language_id != "zig")
        {
            found = self.types_in(file_id, self.file_types_short(target, member), member);
        }
        found
    }

    /// Resolves a single imported `symbol` from `import_idx` in `file_id`.
    fn lookup_import_symbol(
        &self,
        file_id: FileId,
        import_idx: usize,
        symbol: &str,
    ) -> Option<TypeLookup> {
        match self.import_target_cow(file_id, import_idx).as_ref() {
            ImportTarget::External => Some(TypeLookup::External {
                import_path: self
                    .files
                    .get(file_id.idx())
                    .and_then(|file| file.imports.get(import_idx))
                    .map_or_default(|import| import.path.clone()),
            }),
            ImportTarget::Dir(dir) => {
                let found = self.types_in(file_id, self.dir_types_short(dir, symbol), symbol);
                (!found.is_empty()).then_some(TypeLookup::Found(found))
            }
            &ImportTarget::File(target) => {
                let mut found =
                    self.types_in_exact(file_id, self.file_types_short(target, symbol), symbol);
                if found.is_empty() {
                    found = self.reexported_types_for_import(file_id, import_idx, target, symbol);
                }
                if found.is_empty() {
                    found = self.types_in(file_id, self.file_types_short(target, symbol), symbol);
                }
                (!found.is_empty()).then_some(TypeLookup::Found(found))
            }
        }
    }

    /// Resolves `Alias.Member` (or `Alias~Member` in Swift) when `Alias` is a `TypeKind::Alias`
    /// targeting a type `Target` that declares nested type `Target.Member` / `Target~Member`.
    fn alias_nested_type(&self, file_id: FileId, segments: &[&str]) -> Option<Vec<TypeId>> {
        if let Some(found) = self.alias_nested_type_sep(file_id, segments, '.') {
            return Some(found);
        }
        if segments.iter().any(|seg| seg.contains('~'))
            || self
                .files
                .get(file_id.idx())
                .is_some_and(|file| file.language_id == "swift")
        {
            let tilde_segs: Vec<&str> = segments
                .iter()
                .flat_map(|seg| seg.split('~'))
                .filter(|seg| !seg.is_empty())
                .collect();
            return self.alias_nested_type_sep(file_id, &tilde_segs, '~');
        }
        None
    }

    /// Helper for [`Self::alias_nested_type`] using separator `sep` (`'.'` or `'~'`),
    /// recursively expanding nested `typealias` prefixes (`Owner~Alias~Nested` -> `Target~Nested`,
    /// chained aliases, and deeper suffixes `Owner~Alias~Nested~Sub`).
    fn alias_nested_type_sep(
        &self,
        file_id: FileId,
        segments: &[&str],
        sep: char,
    ) -> Option<Vec<TypeId>> {
        self.alias_nested_type_sep_within(file_id, segments, sep, 0)
    }

    /// Depth-bounded implementation of [`Self::alias_nested_type_sep`].
    fn alias_nested_type_sep_within(
        &self,
        file_id: FileId,
        segments: &[&str],
        sep: char,
        depth: u8,
    ) -> Option<Vec<TypeId>> {
        if depth >= 4 || segments.len() < 2 {
            return None;
        }
        let sep_str = sep.to_string();
        for split in (1..segments.len()).rev() {
            let Some((prefix_segs, tail_segs)) = segments.split_at_checked(split) else {
                continue;
            };
            let prefix = prefix_segs.join(&sep_str);
            let TypeLookup::Found(prefix_ids) = self.lookup_unqualified(file_id, &prefix) else {
                continue;
            };
            let [alias_id] = prefix_ids.as_slice() else {
                continue;
            };
            let Some(decl) = self.types.get(alias_id.idx()) else {
                continue;
            };
            if decl.kind != TypeKind::Alias {
                continue;
            }
            let Some(raw_target) = decl.alias_target.as_deref() else {
                continue;
            };
            let target_path = clean_type_path(raw_target);
            let target_segs: Vec<&str> = if sep == '~' {
                target_path
                    .split(['.', '~'])
                    .filter(|seg| !seg.is_empty())
                    .collect()
            } else {
                target_path
                    .split(sep)
                    .filter(|seg| !seg.is_empty())
                    .collect()
            };
            if target_segs.is_empty() {
                continue;
            }
            let target_joined = target_segs.join(&sep_str);
            if target_joined == prefix {
                continue;
            }
            let mut expanded_segs: Vec<&str> =
                Vec::with_capacity(target_segs.len().saturating_add(tail_segs.len()));
            expanded_segs.extend_from_slice(&target_segs);
            expanded_segs.extend_from_slice(tail_segs);
            let expanded = expanded_segs.join(&sep_str);
            if let TypeLookup::Found(found) = self.lookup_unqualified(decl.file_id, &expanded)
                && !found.is_empty()
            {
                return Some(found);
            }
            if let Some(found) = self.alias_nested_type_sep_within(
                decl.file_id,
                &expanded_segs,
                sep,
                depth.saturating_add(1),
            ) {
                return Some(found);
            }
        }
        None
    }

    /// A proto reference qualified by a package (`b.Configuration`, `p.sub.Status`): the types
    /// named by its tail in the files of exactly that package, resolved as protobuf scopes it,
    /// from the referring file's innermost package prefix outward (`p.sub` from package `p.x`
    /// tries `p.x.p.sub`, `p.p.sub`, then `p.sub`). The first scope holding such a type wins.
    /// `example.configuration.http.client.Configuration` binds to that
    /// package's message, never the referring file's own `Configuration`. Two files of the
    /// winning package declaring the name are alternatives: both are returned, and `type_dag`
    /// makes each edge possible (`AlternativeDefinition`).
    fn package_qualified_types(&self, file_id: FileId, segments: &[&str]) -> Vec<TypeId> {
        if let [krate, member] = segments
            && let Some(crate_root) = self.workspace_package_root(file_id, krate)
        {
            let bound = self.module_binding(file_id, crate_root, member, MAX_REEXPORT_HOPS);
            if !bound.is_empty() {
                return bound;
            }
        }
        let Some(file) = self
            .files
            .get(file_id.idx())
            .filter(|file| file.language_id == "proto")
        else {
            return Vec::new();
        };
        let own: Vec<&str> = file
            .package
            .as_deref()
            .map_or_default(|pkg| pkg.split('.').filter(|seg| !seg.is_empty()).collect());
        for start in 1..segments.len() {
            let (qualifier, tail) = segments.split_at(start);
            let name = tail.join(".");
            let candidates = self.same_language_types_named(file_id, &name);
            if candidates.is_empty() {
                continue;
            }
            for depth in (0..=own.len()).rev() {
                let mut scope: Vec<&str> = own.get(..depth).map_or_default(<[&str]>::to_vec);
                scope.extend_from_slice(qualifier);
                let package = scope.join(".");
                let found: Vec<TypeId> = candidates
                    .iter()
                    .copied()
                    .filter(|id| {
                        self.types.get(id.idx()).is_some_and(|decl| {
                            self.files.get(decl.file_id.idx()).is_some_and(|declaring| {
                                declaring.package.as_deref() == Some(package.as_str())
                            })
                        })
                    })
                    .collect();
                if !found.is_empty() {
                    return found;
                }
            }
        }
        Vec::new()
    }

    /// Returns `true` if `type_id`'s declaration name, file package, directory components or
    /// file stem contain the namespace qualifier `qual` (or `qual` is a relative path keyword).
    fn type_carries_qualifier(&self, type_id: TypeId, qual: &str) -> bool {
        if matches!(qual, "crate" | "self" | "super" | "Self" | "this") {
            return true;
        }
        let Some(decl) = self.types.get(type_id.idx()) else {
            return false;
        };
        let dotted = self
            .dotted_type_names
            .get(type_id.idx())
            .map_or("", String::as_str);
        if dotted.split('.').any(|seg| seg == qual)
            || decl
                .namespace
                .as_deref()
                .is_some_and(|ns| ns.split(['.', ':']).any(|seg| seg == qual))
        {
            return true;
        }
        self.files.get(decl.file_id.idx()).is_some_and(|file| {
            file.package
                .as_deref()
                .is_some_and(|pkg| pkg.split(['.', ':']).any(|seg| seg == qual))
                || file.dir_path.split('/').any(|seg| seg == qual)
                || file_stem(&file.rel_path) == qual
                || self.meta.packages.get(qual).is_some_and(|pkg_dir| {
                    pkg_dir.is_empty()
                        || (file.rel_path.starts_with(pkg_dir.as_str())
                            && file.rel_path.as_bytes().get(pkg_dir.len()) == Some(&b'/'))
                })
        })
    }

    /// Unqualified lookup: same file, then binding import, then the scopes the language makes
    /// visible without an import ([`unqualified_scope`]):
    /// - [`UnqualifiedScope::Module`] (Python, Starlark, Rust, TS/JS, Zig): glob/star
    ///   imports only (plus, for TS/JS, declarations of non-module script files, which are
    ///   global); never another file of the directory or a workspace-unique type.
    /// - [`UnqualifiedScope::Package`]: Go, the same directory (its package) and dot imports;
    ///   Java, the same directory, then the unique type of that name declared under the same
    ///   `package` elsewhere (another source root), then on-demand imports.
    /// - [`UnqualifiedScope::Workspace`] (C/C++, Swift, others): included files (C/C++), the
    ///   same directory, then a workspace-unique same-language declaration, then globs.
    ///
    /// In the same-file tier Rust matches names exactly: an inline `mod inner { struct S }`
    /// is `inner.S`, never reachable as bare `S` from the enclosing module (Rust has no
    /// nested types, so a dotted suffix match would bind the wrong module's type).
    fn lookup_unqualified(&self, file_id: FileId, name: &str) -> TypeLookup {
        self.lookup_unqualified_in(file_id, name, None)
    }

    /// [`Self::lookup_unqualified`] with the language's [`UnqualifiedScope`] replaced by
    /// `scope` when given (a suffix of an explicitly qualified path).
    fn lookup_unqualified_in(
        &self,
        file_id: FileId,
        name: &str,
        scope_override: Option<UnqualifiedScope>,
    ) -> TypeLookup {
        let Some(file) = self.files.get(file_id.idx()) else {
            return TypeLookup::NotFound;
        };
        // A package-qualified key (Java `q/Cache$Builder`) is not a bare name: its package is
        // written out, so it is looked up workspace-wide like any qualified path.
        let mut scope = scope_override.unwrap_or_else(|| {
            if name.contains('/') {
                UnqualifiedScope::Workspace
            } else {
                unqualified_scope(file.language_id)
            }
        });
        let short_sym = self.interner.get(short_type_name(name));
        if let Some(sym) = short_sym {
            let candidates = self.file_types_short_sym(file_id, sym);
            let same_file = if file.language_id == "rust" {
                self.types_in_exact(file_id, candidates, name)
            } else {
                self.types_in(file_id, candidates, name)
            };
            if !same_file.is_empty() {
                return TypeLookup::Found(same_file);
            }
        }
        if name.contains('$')
            && let Some(resolved) = self.lookup_inherited_member(file_id, name)
        {
            return resolved;
        }
        let mut external_import: Option<String> = None;
        let mut package_spec: Option<&str> = None;
        if let Some(import_idx) = self.find_import(file_id, name) {
            // A name that reached the file through an on-demand import denotes the type of
            // the file's own package when there is one (JLS 6.4.1).
            if let Some(shadowing) = self.package_type_shadowing(file_id, import_idx, name) {
                return TypeLookup::Found(shadowing);
            }
            let symbol = file
                .imports
                .get(import_idx)
                .and_then(|import| import.symbol.as_deref())
                .unwrap_or(name);
            let resolved_target = self.import_target_cow(file_id, import_idx);
            // An import binding the name to a workspace module that does not declare it
            // (a barrel `export * from`, a re-exporting `__init__.py` the index cannot
            // follow) still says the name is workspace code: a module-scoped language may
            // then take the workspace's unique declaration of it.
            if scope == UnqualifiedScope::Module
                && !matches!(resolved_target.as_ref(), ImportTarget::External)
            {
                scope = UnqualifiedScope::Workspace;
            }
            match resolved_target.as_ref() {
                ImportTarget::Dir(dir) => {
                    let found = self.types_in(file_id, self.dir_types_short(dir, symbol), symbol);
                    if !found.is_empty() {
                        return TypeLookup::Found(found);
                    }
                }
                &ImportTarget::File(target) => {
                    if let Some(found) = self
                        .lookup_symbol_imported_from_file(file_id, file, import_idx, target, symbol)
                    {
                        return found;
                    }
                }
                ImportTarget::External => {
                    let unbound = file.imports.get(import_idx);
                    package_spec = unbound.map(|import| import.path.as_str());
                    external_import = unbound
                        .filter(|import| import.symbol.is_some())
                        .map(|import| import.path.clone());
                    // An explicit symbol import binds the name: a same-directory or
                    // workspace-unique type of that name is shadowed.
                    if let Some(import_path) = external_import.clone()
                        && package_spec
                            .is_none_or(|spec| self.unique_in_package(file_id, spec).is_none())
                    {
                        return TypeLookup::External { import_path };
                    }
                }
            }
        }
        if scope == UnqualifiedScope::Module {
            // An extractor that rewrites an aliased import (`use crate::x::Thing as Run;`
            // in an inline `mod`) to the symbol it names (`Thing`) refers to that import.
            let aliased = self.aliased_import_symbol_types(file_id, file, name);
            if !aliased.is_empty() {
                return TypeLookup::Found(aliased);
            }
        }
        if let Some(sym) = short_sym {
            let nearby = self.included_or_same_dir_types(file_id, file, name, sym, scope);
            if !nearby.is_empty() {
                return TypeLookup::Found(nearby);
            }
        }
        if let Some(found) = self.lookup_global_type(file_id, file, name, short_sym, scope) {
            return TypeLookup::Found(found);
        }
        if let Some(found) = package_spec.and_then(|spec| self.unique_in_package(file_id, spec)) {
            return TypeLookup::Found(found);
        }
        if let Some(found) = self.file_inherited_member_type(file_id, name) {
            return TypeLookup::Found(found);
        }
        external_import.map_or(TypeLookup::NotFound, |import_path| TypeLookup::External {
            import_path,
        })
    }

    /// The lookup of `symbol` bound by import `import_idx` of `file` whose target is the
    /// workspace file `target`: the declaration there (exactly, then through a re-export, then by
    /// suffix outside Zig), or the module's own explicit external import of that name; `None`
    /// when the target neither declares nor imports it.
    fn lookup_symbol_imported_from_file(
        &self,
        file_id: FileId,
        file: &IndexedFile,
        import_idx: usize,
        target: FileId,
        symbol: &str,
    ) -> Option<TypeLookup> {
        let mut found = self.types_in_exact(file_id, self.file_types_short(target, symbol), symbol);
        if found.is_empty() {
            // `from pkg import A` where `pkg/__init__.py` or an inline `mod` re-exports `A`.
            found = self.reexported_types_for_import(file_id, import_idx, target, symbol);
        }
        if found.is_empty() && file.language_id != "zig" {
            found = self.types_in(file_id, self.file_types_short(target, symbol), symbol);
        }
        if !found.is_empty() {
            return Some(TypeLookup::Found(found));
        }
        // `use crate::body::Body` where `body` has `pub use http_body::Body`: the module's
        // explicit external import binds the name, so a same-named workspace type is shadowed.
        self.external_symbol_import(target, symbol)
            .map(|import_path| TypeLookup::External { import_path })
    }

    /// Types named `name` (short symbol `sym`) visible next to `file`: those of the files it
    /// includes (C/C++), else those declared in its directory, skipping test-only types from a
    /// non-test file and, under [`UnqualifiedScope::Module`], types that are not script globals.
    fn included_or_same_dir_types(
        &self,
        file_id: FileId,
        file: &IndexedFile,
        name: &str,
        sym: SymId,
        scope: UnqualifiedScope,
    ) -> Vec<TypeId> {
        if matches!(file.language_id, "c" | "cpp") {
            let included = self.included_file_types(file_id, name, sym);
            if !included.is_empty() {
                return included;
            }
        }
        self.types_in(file_id, self.dir_types_short_sym(&file.dir_path, sym), name)
            .into_iter()
            .filter(|id| {
                (file.is_test || self.types.get(id.idx()).is_some_and(|decl| !decl.is_test))
                    && (scope != UnqualifiedScope::Module || self.is_script_global_type(*id))
            })
            .collect()
    }

    /// The workspace types an aliased, non-glob import of `file` whose original symbol is
    /// `name` (`use crate::x::Thing as Run;`) names, in import order.
    fn aliased_import_symbol_types(
        &self,
        file_id: FileId,
        file: &IndexedFile,
        name: &str,
    ) -> Vec<TypeId> {
        let mut found: Vec<TypeId> = Vec::new();
        for (import_idx, import) in file.imports.iter().enumerate() {
            if import.is_glob
                || import.symbol.as_deref() != Some(name)
                || import.alias.as_deref().is_none_or(|alias| alias == name)
            {
                continue;
            }
            let ids = match self.import_target_cow(file_id, import_idx).as_ref() {
                ImportTarget::Dir(dir) => {
                    self.types_in(file_id, self.dir_types_short(dir, name), name)
                }
                &ImportTarget::File(target) => {
                    let own =
                        self.types_in_exact(file_id, self.file_types_short(target, name), name);
                    if own.is_empty() {
                        self.reexported_types_for_import(file_id, import_idx, target, name)
                    } else {
                        own
                    }
                }
                ImportTarget::External => Vec::new(),
            };
            for id in ids {
                if !found.contains(&id) {
                    found.push(id);
                }
            }
        }
        found
    }

    /// `pkg/Outer$Member` of a workspace `Outer` declaring no such nested type: the member
    /// type `Outer` inherits when exactly one supertype chain declares it, else none (a
    /// static field, whose type the caller reads, or an ambiguous inherited name).
    fn lookup_inherited_member(&self, file_id: FileId, name: &str) -> Option<TypeLookup> {
        let (outer, member) = self.workspace_type_member(file_id, name)?;
        let key = (file_id, name.to_owned());
        let blocked = INHERITED_FALLBACKS
            .with_borrow(|open| open.len() >= usize::from(MAX_BASE_DEPTH) || open.contains(&key));
        if blocked {
            return Some(TypeLookup::NotFound);
        }
        INHERITED_FALLBACKS.with_borrow_mut(|open| open.push(key));
        let inherited = self.inherited_member_type(outer, member, 0);
        INHERITED_FALLBACKS.with_borrow_mut(|open| drop(open.pop()));
        Some(if inherited.len() == 1 {
            TypeLookup::Found(inherited)
        } else {
            TypeLookup::NotFound
        })
    }

    /// Workspace-wide fallback for [`Self::lookup_unqualified`]: unique same-language type
    /// (filtering out test-only declarations when the caller is not a test file), else glob
    /// imports.
    fn lookup_global_type(
        &self,
        file_id: FileId,
        file: &IndexedFile,
        name: &str,
        short_sym: Option<SymId>,
        scope: UnqualifiedScope,
    ) -> Option<Vec<TypeId>> {
        let has_globs = self
            .file_has_glob_imports
            .get(file_id.idx())
            .copied()
            .unwrap_or_else(|| file.imports.iter().any(|import| import.is_glob));
        if let Some(sym) = short_sym {
            // In Go an unqualified name never leaves its package (save a dot import, handled
            // as a glob below), so a type of that name elsewhere in the workspace is not a
            // candidate. Java sees its own package, which may span several source roots.
            // Module-scoped languages see no other module's names, except TS/JS script
            // globals.
            let found = match scope {
                UnqualifiedScope::Workspace => self.unique_global_type(file, name, sym),
                UnqualifiedScope::Package if file.language_id == "java" => self
                    .unique_global_type(file, name, sym)
                    .filter(|ids| ids.iter().all(|id| self.same_package_type(file, *id))),
                UnqualifiedScope::Package => None,
                UnqualifiedScope::Module => self
                    .unique_global_type(file, name, sym)
                    .filter(|ids| ids.iter().all(|id| self.is_script_global_type(*id))),
            };
            if found.is_some() {
                return found;
            }
        }
        if !has_globs {
            return None;
        }
        let globbed = self.glob_imported_types(file_id, name, short_sym);
        if !globbed.is_empty() {
            return Some(globbed);
        }
        None
    }

    /// Resolves the unique (or single-file) same-language global type for `name` without
    /// allocating or scanning past the first ambiguous multi-file conflict.
    fn unique_global_type(
        &self,
        file: &IndexedFile,
        name: &str,
        short_sym: SymId,
    ) -> Option<Vec<TypeId>> {
        let lang = language_family(file.language_id);
        let nested = file.nested_simple_names;
        let (candidates, exact_only): (&[TypeId], bool) = if !nested && !name.contains('.') {
            let exact_sym = if short_type_name(name).len() == name.len() {
                short_sym
            } else {
                self.interner.get(name)?
            };
            (self.types_by_name.get(&exact_sym)?.as_slice(), true)
        } else {
            (self.types_by_short_name.get(&short_sym)?.as_slice(), false)
        };
        if file.is_test {
            let mut found: Vec<TypeId> = Vec::new();
            let mut first_file: Option<FileId> = None;
            for &id in candidates {
                let Some(decl) = self.types.get(id.idx()) else {
                    continue;
                };
                if self
                    .files
                    .get(decl.file_id.idx())
                    .is_none_or(|decl_file| language_family(decl_file.language_id) != lang)
                {
                    continue;
                }
                if !exact_only && !self.type_named(decl, name, nested) {
                    continue;
                }
                match first_file {
                    None => {
                        first_file = Some(decl.file_id);
                        found.push(id);
                    }
                    Some(prev) if prev == decl.file_id => found.push(id),
                    Some(_) => return None,
                }
            }
            return (!found.is_empty()).then_some(found);
        }
        let mut total_matches = 0_usize;
        let mut first_any: Option<TypeId> = None;
        let mut non_test: Vec<TypeId> = Vec::new();
        let mut non_test_file: Option<FileId> = None;
        for &id in candidates {
            let Some(decl) = self.types.get(id.idx()) else {
                continue;
            };
            if self
                .files
                .get(decl.file_id.idx())
                .is_none_or(|decl_file| language_family(decl_file.language_id) != lang)
            {
                continue;
            }
            if !exact_only && !self.type_named(decl, name, nested) {
                continue;
            }
            total_matches = total_matches.saturating_add(1);
            if first_any.is_none() {
                first_any = Some(id);
            }
            if !decl.is_test {
                match non_test_file {
                    None => {
                        non_test_file = Some(decl.file_id);
                        non_test.push(id);
                    }
                    Some(prev) if prev == decl.file_id => non_test.push(id),
                    // Two non-test matches in distinct files: global lookup is ambiguous.
                    Some(_) => return None,
                }
            }
        }
        if total_matches == 1 {
            return first_any.map(|id| vec![id]);
        }
        if total_matches > 1 && !non_test.is_empty() {
            return Some(non_test);
        }
        None
    }

    /// Searches files transitively included via bare file imports (`#include "a.h"`) up to
    /// 4 hops deep for a type named `name`.
    fn included_file_types(&self, file_id: FileId, name: &str, short_sym: SymId) -> Vec<TypeId> {
        let mut visited: HashSet<FileId> = HashSet::default();
        let _: bool = visited.insert(file_id);
        let mut frontier: Vec<FileId> = vec![file_id];
        for _ in 0..4_u8 {
            let mut next_frontier = Vec::new();
            for cur in frontier {
                let Some(cur_file) = self.files.get(cur.idx()) else {
                    continue;
                };
                for (import_idx, import) in cur_file.imports.iter().enumerate() {
                    if import.symbol.is_some() || import.alias.is_some() || import.is_glob {
                        continue;
                    }
                    if let &ImportTarget::File(target) =
                        self.import_target_cow(cur, import_idx).as_ref()
                        && visited.insert(target)
                    {
                        let found = self.types_in(
                            file_id,
                            self.file_types_short_sym(target, short_sym),
                            name,
                        );
                        if !found.is_empty() {
                            return found;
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
        Vec::new()
    }

    /// The types that shadow `name`, the package-qualified name (`java/util/Optional`) that
    /// import `import_idx` of `file_id` binds, when that import yields to the importing
    /// file's package ([`hir::Import::yields_to_package`]).
    ///
    /// They are the type of the same simple name in the package of the types `file_id`
    /// declares (`com/acme/Optional` seen from `com/acme/Use`), or the member type of that
    /// name a class of the file inherits. `None` when the import does not yield or the
    /// package has no such type, so the import binds the name.
    fn package_type_shadowing(
        &self,
        file_id: FileId,
        import_idx: usize,
        name: &str,
    ) -> Option<Vec<TypeId>> {
        let import = self.files.get(file_id.idx())?.imports.get(import_idx)?;
        if !import.yields_to_package {
            return None;
        }
        let (_, simple) = name.rsplit_once('/')?;
        let package = self
            .types_by_file
            .get(file_id.idx())?
            .iter()
            .find_map(|id| {
                let decl = self.types.get(id.idx())?;
                decl.name.rsplit_once('/').map(|(package, _)| package)
            })?;
        let candidate = format!("{package}/{simple}");
        if candidate == name {
            return None;
        }
        if let TypeLookup::Found(found) = self.lookup_type(file_id, &candidate) {
            Some(found)
        } else {
            None
        }
    }

    /// A Java simple name its adapter wrote as the file's own package's `pkg/Name`, which no
    /// workspace type, import or glob binds: in compiling Java it can only be a member type a
    /// class of the file inherits (JLS 8.5: `PutAllBlobsException` inside `NodeInstance
    /// extends InstanceBase implements Instance` is `Instance.PutAllBlobsException`). The one
    /// such inherited type, or none when the file's classes inherit several.
    fn file_inherited_member_type(&self, file_id: FileId, name: &str) -> Option<Vec<TypeId>> {
        if self
            .files
            .get(file_id.idx())
            .is_none_or(|file| file.language_id != "java")
        {
            return None;
        }
        let (package, member) = name.rsplit_once('/')?;
        if member.contains(['$', '.']) {
            return None;
        }
        let member_sym = self.interner.get(short_type_name(member))?;
        if !self.types_by_short_name.contains_key(&member_sym) {
            return None;
        }
        let outers = self.types_by_file.get(file_id.idx())?;
        // Java type names carry their package path (`com/acme/instance/Instance`).
        let own_package = outers.iter().any(|id| {
            self.types
                .get(id.idx())
                .and_then(|decl| decl.name.rsplit_once('/'))
                .is_some_and(|(declared, _)| declared == package)
        });
        // An inherited member type shadows on-demand imports in the class body (JLS 6.4.1), so a
        // glob import (the adapter's own on-demand import of a direct supertype's members
        // included) does not rule it out. The direct supertypes' members those imports reach;
        // this reaches the ones further up (`Base implements Instance`).
        if !own_package {
            return None;
        }
        let key = (file_id, name.to_owned());
        if INHERITED_FALLBACKS.with_borrow(|open| open.contains(&key)) {
            return None;
        }
        INHERITED_FALLBACKS.with_borrow_mut(|open| open.push(key));
        let mut found: Vec<TypeId> = Vec::new();
        for outer in outers {
            for id in self.inherited_member_type(*outer, member, 0) {
                if !found.contains(&id) {
                    found.push(id);
                }
            }
        }
        INHERITED_FALLBACKS.with_borrow_mut(|open| drop(open.pop()));
        (found.len() == 1).then_some(found)
    }

    /// The path of `module`'s explicit import of the symbol `name` from outside the workspace
    /// (`pub use http_body::Body;`), unless that package is one the workspace declares.
    fn external_symbol_import(&self, module: FileId, name: &str) -> Option<String> {
        if !self
            .types_in(module, self.file_types_short(module, name), name)
            .is_empty()
        {
            return None;
        }
        let import_idx = self.find_import(module, name)?;
        let import = self.files.get(module.idx())?.imports.get(import_idx)?;
        (import.symbol.is_some()
            && matches!(
                self.import_target_cow(module, import_idx).as_ref(),
                ImportTarget::External
            )
            && self.unique_in_package(module, &import.path).is_none())
        .then(|| import.path.clone())
    }

    /// Whether import `import_idx` of `file_id`, resolved to the file `target`, names that
    /// file's own module rather than an inline module inside it. Rust
    /// `use crate::lib::std::convert::Into` with `pub mod lib { pub mod std { .. } }` in
    /// `src/lib.rs` reaches `lib.rs` only as the file enclosing `lib::std::convert`, whose
    /// re-exports are not `lib.rs`'s (`pub use self::internal::*`). A Rust module path names
    /// the file when its last named segment is the file's module (`chain` for `buf/chain.rs`
    /// or `chain/mod.rs`, never a crate root `lib.rs` or `main.rs`), or when it has none
    /// (`crate`, `self`, `super`). Always `true` for
    /// other languages and for a path not rooted at `crate`, `self` or `super` (a workspace
    /// crate's name, which names its root file).
    #[must_use]
    pub fn import_names_file(&self, file_id: FileId, import_idx: usize, target: FileId) -> bool {
        let (Some(file), Some(module)) =
            (self.files.get(file_id.idx()), self.files.get(target.idx()))
        else {
            return false;
        };
        let Some(import) = file.imports.get(import_idx) else {
            return false;
        };
        let mut segments = import.path.split("::").map(str::trim);
        if file.language_id != "rust"
            || !segments
                .next()
                .is_some_and(|first| matches!(first, "crate" | "self" | "super"))
        {
            return true;
        }
        let Some(last) = segments
            .filter(|segment| !matches!(*segment, "crate" | "self" | "super"))
            .last()
        else {
            return true;
        };
        let stem = strip_extension(&module.rel_path);
        let mut parts = stem.rsplit('/');
        match parts.next() {
            // A crate root is named by no segment: `crate::lib` is an inline `mod lib` in it.
            Some("lib" | "main") | None => false,
            Some("mod") => parts.next() == Some(last),
            Some(name) => name == last,
        }
    }

    /// Last non-relative (`crate`/`self`/`super`) `::`-segment of `import_idx` in `file_id`,
    /// when `file_id` is Rust.
    fn import_last_named_segment(&self, file_id: FileId, import_idx: usize) -> Option<&str> {
        let file = self.files.get(file_id.idx())?;
        if file.language_id != "rust" {
            return None;
        }
        let import = file.imports.get(import_idx)?;
        import
            .path
            .split("::")
            .map(str::trim)
            .filter(|seg| !seg.is_empty() && !matches!(*seg, "crate" | "self" | "super"))
            .last()
    }

    /// Whether `span` lies within any inline `mod <mod_name> { .. }` of `file`.
    fn span_in_inline_mod(file: &IndexedFile, mod_name: &str, span: Span) -> bool {
        file.mod_decls.iter().any(|decl| {
            decl.inline
                && decl.name == mod_name
                && span.start_byte >= decl.span.start_byte
                && span.end_byte <= decl.span.end_byte
        })
    }

    /// Types re-exported as `name` from `target` for `import_idx` of `file_id`.
    ///
    /// When [`Self::import_names_file`] holds, follows `target`'s own re-exports. Otherwise,
    /// when the import's last segment names an inline `mod <last> { .. }` inside `target`,
    /// follows only visible re-exports declared within that inline module's span so `target`'s
    /// top-level re-exports (`pub use self::internal::*;`) never leak into the inline module.
    fn reexported_types_for_import(
        &self,
        file_id: FileId,
        import_idx: usize,
        target: FileId,
        name: &str,
    ) -> Vec<TypeId> {
        if self.import_names_file(file_id, import_idx, target) {
            return self.reexported_types(file_id, target, name);
        }
        let Some(mod_name) = self.import_last_named_segment(file_id, import_idx) else {
            return Vec::new();
        };
        self.inline_mod_reexported_types(file_id, target, mod_name, name)
    }

    /// Types re-exported as `name` by an inline `mod <mod_name> { .. }` inside `target`.
    fn inline_mod_reexported_types(
        &self,
        viewer: FileId,
        target: FileId,
        mod_name: &str,
        name: &str,
    ) -> Vec<TypeId> {
        if target == viewer || name.contains('.') {
            return Vec::new();
        }
        dep::record_u32(TableTag::File, target.0);
        let Some(module) = self.files.get(target.idx()) else {
            return Vec::new();
        };
        if !REEXPORT_LANGUAGES.contains(&module.language_id)
            || !module
                .mod_decls
                .iter()
                .any(|decl| decl.inline && decl.name == mod_name)
        {
            return Vec::new();
        }
        let next_hops = MAX_REEXPORT_HOPS.saturating_sub(1);
        let mut found: Vec<TypeId> = Vec::new();
        // Explicit visible re-exports declared inside `mod <mod_name> { .. }`.
        for (idx, import) in module.imports.iter().enumerate() {
            if import.is_glob
                || !Self::span_in_inline_mod(module, mod_name, import.span)
                || !self.import_visible(viewer, target, idx)
                || import_local_name(import) != name
            {
                continue;
            }
            let symbol = import.symbol.as_deref().unwrap_or(name);
            if let &ImportTarget::File(source) = self.import_target_cow(target, idx).as_ref()
                && source != target
            {
                for id in self.module_binding(target, source, symbol, next_hops) {
                    if !found.contains(&id) {
                        found.push(id);
                    }
                }
            }
        }
        if !found.is_empty() {
            return found;
        }
        // Glob visible re-exports declared inside `mod <mod_name> { .. }`.
        for (idx, import) in module.imports.iter().enumerate() {
            if !import.is_glob
                || !Self::span_in_inline_mod(module, mod_name, import.span)
                || !self.import_visible(viewer, target, idx)
            {
                continue;
            }
            if let &ImportTarget::File(source) = self.import_target_cow(target, idx).as_ref()
                && source != target
            {
                for id in self.module_binding(target, source, name, next_hops) {
                    if !found.contains(&id) {
                        found.push(id);
                    }
                }
            }
        }
        found
    }

    /// The types module `target`, imported by `file_id`, binds to `name` through re-exports
    /// alone ([`REEXPORT_LANGUAGES`]): what its import of `name`, or failing one each glob
    /// import offering it, binds, followed up to [`MAX_REEXPORT_HOPS`] modules. Only that
    /// chain counts, so a same-named type elsewhere in the workspace is never a candidate.
    fn reexported_types(&self, file_id: FileId, target: FileId, name: &str) -> Vec<TypeId> {
        let reexports = self
            .files
            .get(target.idx())
            .is_some_and(|module| REEXPORT_LANGUAGES.contains(&module.language_id));
        if !reexports || target == file_id || name.contains('.') {
            return Vec::new();
        }
        self.module_binding(file_id, target, name, MAX_REEXPORT_HOPS)
    }

    /// The types re-exported as `name` from a module file (`dir` itself when `dir` is a file
    /// path) or a module root file (`lib.rs`, `main.rs`, `mod.rs`, `__init__.py`) in directory
    /// `dir`, as seen from `viewer`.
    #[must_use]
    pub fn dir_reexported_types(&self, viewer: FileId, dir: &str, name: &str) -> Vec<TypeId> {
        if let Some(&file_id) = self.files_by_path.get(dir) {
            let bound = self.module_binding(viewer, file_id, name, MAX_REEXPORT_HOPS);
            if !bound.is_empty() {
                return bound;
            }
        }
        for root_name in ["lib.rs", "main.rs", "mod.rs", "__init__.py"] {
            let path = join_rel(dir, root_name);
            if let Some(&root_id) = self.files_by_path.get(&path) {
                let bound = self.module_binding(viewer, root_id, name, MAX_REEXPORT_HOPS);
                if !bound.is_empty() {
                    return bound;
                }
            }
        }
        Vec::new()
    }

    /// [`Self::reexported_types`] from module `module`, `hops` modules deep at most: its own
    /// declaration of `name`, else its import's binding, else what every glob offers.
    fn module_binding(&self, viewer: FileId, module: FileId, name: &str, hops: u8) -> Vec<TypeId> {
        let declared = self.types_in(module, self.file_types_short(module, name), name);
        if !declared.is_empty() {
            return declared;
        }
        let (Some(next), Some(file)) = (hops.checked_sub(1), self.files.get(module.idx())) else {
            return Vec::new();
        };
        if let Some(import_idx) = self.find_reexport(viewer, module, name) {
            let symbol = file
                .imports
                .get(import_idx)
                .and_then(|import| import.symbol.as_deref())
                .unwrap_or(name);
            return match self.import_target_cow(module, import_idx).as_ref() {
                &ImportTarget::File(source) if source != module => {
                    self.module_binding(module, source, symbol, next)
                }
                ImportTarget::File(_) | ImportTarget::Dir(_) | ImportTarget::External => Vec::new(),
            };
        }
        // Every glob offering `name` (`pub use self::internal::*; pub use self::traits::*;`):
        // the same type through two globs is one candidate, distinct ones are all returned.
        let mut offered: Vec<TypeId> = Vec::new();
        for (import_idx, _) in file
            .imports
            .iter()
            .enumerate()
            .filter(|(import_idx, import)| {
                import.is_glob && self.import_visible(viewer, module, *import_idx)
            })
        {
            if let &ImportTarget::File(source) = self.import_target_cow(module, import_idx).as_ref()
                && source != module
                && self.glob_export_listed(source, name)
            {
                for id in self.module_binding(module, source, name, next) {
                    if !offered.contains(&id) {
                        offered.push(id);
                    }
                }
            }
        }
        offered
    }

    /// Whether the export list of `file_id` ([`IndexedFile::glob_exports`], Python's
    /// `__all__`) lets a glob import of it bring in `name` (compared by its last segment).
    /// `true` when the file states no list: the language's default rule then applies.
    #[must_use]
    pub fn glob_export_listed(&self, file_id: FileId, name: &str) -> bool {
        let short = name.rsplit(['.', '/']).next().unwrap_or(name);
        self.files
            .get(file_id.idx())
            .and_then(|file| file.glob_exports.as_ref())
            .is_none_or(|names| names.iter().any(|listed| listed == short))
    }

    /// Types an on-demand import (`import a.b.*`) brings in for a name the adapter wrote in the
    /// file's own package (`<pkg>/<Name>`, `<pkg>/<Outer>$<Inner>`) that no file declares:
    /// `a/b/<Name>`, or a nested member when the import names a type (`a.B.*` ->
    /// `a/B$<Name>`). Several hits are ambiguous, and every one is returned.
    fn glob_imported_types(
        &self,
        file_id: FileId,
        name: &str,
        short_sym: Option<SymId>,
    ) -> Vec<TypeId> {
        let Some(file) = self.files.get(file_id.idx()) else {
            return Vec::new();
        };
        let has_globs = self
            .file_has_glob_imports
            .get(file_id.idx())
            .copied()
            .unwrap_or_else(|| file.imports.iter().any(|import| import.is_glob));
        if !has_globs {
            return Vec::new();
        }
        if let Some(sym) = short_sym {
            let mut dir_found: Vec<TypeId> = Vec::new();
            for (import_idx, import) in file.imports.iter().enumerate() {
                if !import.is_glob {
                    continue;
                }
                let found = match self.import_target_cow(file_id, import_idx).as_ref() {
                    ImportTarget::Dir(dir) => {
                        self.types_in(file_id, self.dir_types_short_sym(dir, sym), name)
                    }
                    // A glob of one module (Rust `use self::sub::*`, Python `from m import *`):
                    // its own declarations, else what it re-exports.
                    &ImportTarget::File(target) if !self.glob_export_listed(target, name) => {
                        Vec::new()
                    }
                    &ImportTarget::File(target) => {
                        let own = self.types_in_exact(
                            file_id,
                            self.file_types_short_sym(target, sym),
                            name,
                        );
                        if own.is_empty() {
                            self.reexported_types_for_import(file_id, import_idx, target, name)
                        } else {
                            own
                        }
                    }
                    ImportTarget::External => Vec::new(),
                };
                for id in found {
                    if !dir_found.contains(&id) {
                        dir_found.push(id);
                    }
                }
            }
            if !dir_found.is_empty() {
                return dir_found;
            }
        }
        // The adapter may leave `package` unset; the file's own type keys then carry it.
        let Some(own) = file
            .package
            .as_deref()
            .map(|pkg| pkg.replace('.', "/"))
            .or_else(|| {
                self.types_by_file
                    .get(file_id.idx())?
                    .iter()
                    .filter_map(|id| self.types.get(id.idx()))
                    .find_map(|decl| Some(decl.name.rsplit_once('/')?.0.to_owned()))
            })
        else {
            return Vec::new();
        };
        let Some(rest) = name
            .strip_prefix(own.as_str())
            .and_then(|rest| rest.strip_prefix('/'))
            .filter(|rest| !rest.is_empty() && !rest.contains('/'))
        else {
            return Vec::new();
        };
        let mut found: Vec<TypeId> = Vec::new();
        for import in file.imports.iter().filter(|import| import.is_glob) {
            let segments: Vec<&str> = import
                .path
                .split('.')
                .filter(|seg| !seg.is_empty())
                .collect();
            for split in 1..=segments.len() {
                let (package, outer) = segments.split_at(split);
                let mut candidate = package.join("/");
                candidate.push('/');
                for nested in outer {
                    candidate.push_str(nested);
                    candidate.push('$');
                }
                candidate.push_str(rest);
                for id in self.same_language_types_named(file_id, &candidate) {
                    if !found.contains(&id) {
                        found.push(id);
                    }
                }
            }
        }
        found
    }

    /// The one workspace type `spec` names a member of, and that member's name, when no type
    /// is declared under `spec` itself: `org/example/internal/SimpleBufferedInput$BufferPool`
    /// (the adapter's nested spelling) or `org.example.internal.SimpleBufferedInput.BufferPool`
    /// (its import path) for a `static final SoftPool<byte[]> BufferPool`
    /// (`SimpleBufferedInput.java`), or for a member type the outer type inherits.
    #[must_use]
    pub fn workspace_type_member<'spec>(
        &self,
        file_id: FileId,
        spec: &'spec str,
    ) -> Option<(TypeId, &'spec str)> {
        let lang = language_family(self.files.get(file_id.idx())?.language_id);
        let path = trim_fast(spec);
        let (is_dollar, member) = if let Some((_outer, member)) = path.rsplit_once('$') {
            if member.is_empty() || member.contains(['.', '/', '<', '[']) {
                return None;
            }
            (true, member)
        } else {
            if !self.has_slash_types || path.contains(['/', ':']) {
                return None;
            }
            let (outer_dotted, member) = path.rsplit_once('.')?;
            if member.is_empty()
                || member.contains(['.', '/', '<', '['])
                || !outer_dotted.contains('.')
            {
                return None;
            }
            (false, member)
        };
        if self.lookup_memo_epoch != 0 {
            let epoch = self.lookup_memo_epoch;
            let recording = dep::is_recording();
            let cached = TYPE_MEMBER_MEMO.with(|cell| {
                let mut slot = cell.borrow_mut();
                let memo = slot.get_or_insert_with(|| TypeMemberMemo::new(epoch));
                memo.reset_if_stale(epoch);
                let sym = memo.local_interner.intern(path);
                if let Some(&(hit, deps)) = memo.entries.get(&(lang, sym)) {
                    if !recording {
                        return hit;
                    }
                    if let Some(saved) = deps
                        && dep::replay_slab(epoch, saved)
                    {
                        return hit;
                    }
                }
                let mark = dep::begin_memo_frame();
                let result =
                    self.compute_workspace_type_member(lang, path, is_dollar, &mut memo.scratch);
                let deps = dep::finish_memo_frame_slab(epoch, mark);
                let _: Option<(Option<TypeId>, Option<DepSlice>)> =
                    memo.entries.insert((lang, sym), (result, deps));
                result
            });
            return cached.map(|id| (id, member));
        }
        let mut scratch = String::new();
        self.compute_workspace_type_member(lang, path, is_dollar, &mut scratch)
            .map(|id| (id, member))
    }

    /// Computes the outer [`TypeId`] for [`Self::workspace_type_member`] using a reusable
    /// scratch buffer for dotted path formatting.
    fn compute_workspace_type_member(
        &self,
        lang: &'static str,
        path: &str,
        is_dollar: bool,
        buf: &mut String,
    ) -> Option<TypeId> {
        // Returns `None` for 0 exact matches, `Some(Some(id))` for 1 match, `Some(None)` for 2+.
        let exact_match = |name: &str| -> Option<Option<TypeId>> {
            dep::record_str(TableTag::TypesByName, name);
            let sym = self.interner.get(name)?;
            let ids = self.types_by_name.get(&sym)?;
            let mut single: Option<TypeId> = None;
            for &id in ids {
                if self.type_language(id) == Some(lang) {
                    if single.is_some() {
                        return Some(None);
                    }
                    single = Some(id);
                }
            }
            single.map(Some)
        };
        if is_dollar {
            let (outer, _member) = path.rsplit_once('$')?;
            let outer_res = exact_match(outer)?;
            if exact_match(path).is_some() {
                return None;
            }
            return outer_res;
        }
        let (outer_dotted, member) = path.rsplit_once('.')?;
        let mut found: Option<TypeId> = None;
        buf.reserve(path.len().saturating_sub(buf.capacity()));
        let outer_bytes = outer_dotted.as_bytes();
        for (dot_pos, &byte) in outer_bytes.iter().enumerate() {
            if byte != b'.' {
                continue;
            }
            let (pkg_part, nest_part) = (
                outer_dotted.get(..dot_pos).unwrap_or(""),
                outer_dotted.get(dot_pos.saturating_add(1)..).unwrap_or(""),
            );
            buf.clear();
            for ch in pkg_part.chars() {
                buf.push(if ch == '.' { '/' } else { ch });
            }
            buf.push('/');
            for ch in nest_part.chars() {
                buf.push(if ch == '.' { '$' } else { ch });
            }
            let Some(outer_res) = exact_match(buf) else {
                continue;
            };
            buf.push('$');
            buf.push_str(member);
            if exact_match(buf).is_some() {
                continue;
            }
            match outer_res {
                Some(id) if found.is_none() => found = Some(id),
                _ => return None,
            }
        }
        found
    }

    /// The member type `member` that `outer` inherits: `Base$<member>` of the supertypes it
    /// declares, each walked until one declares it: `StreamFactory.Feature`
    /// names `TokenFactory.Feature` through `StreamFactory extends TextualFactory extends
    /// TokenFactory`. Every distinct declaration is returned.
    #[must_use]
    pub fn inherited_member_type(&self, outer: TypeId, member: &str, depth: u8) -> Vec<TypeId> {
        let mut visited = VisitedTypeIds::new();
        self.inherited_member_type_inner(outer, member, depth, &mut visited)
    }

    /// Recursive worker for [`Self::inherited_member_type`] with cycle/diamond deduplication.
    fn inherited_member_type_inner(
        &self,
        outer: TypeId,
        member: &str,
        depth: u8,
        visited: &mut VisitedTypeIds,
    ) -> Vec<TypeId> {
        let mut found: Vec<TypeId> = Vec::new();
        if depth >= MAX_BASE_DEPTH || !visited.insert(outer) {
            return found;
        }
        if depth == 0 {
            let Some(member_sym) = self.interner.get(short_type_name(member)) else {
                return found;
            };
            if !self.types_by_short_name.contains_key(&member_sym) {
                return found;
            }
        }
        let Some(decl) = self.types.get(outer.idx()) else {
            return found;
        };
        let bases = decl
            .fields
            .iter()
            .filter(|field| field.name.is_none())
            .map(|field| field.type_name.as_str());
        for base_name in bases {
            let TypeLookup::Found(base_ids) = self.lookup_type(decl.file_id, base_name) else {
                continue;
            };
            for base in base_ids.into_iter().filter(|base| *base != outer) {
                let Some(base_decl) = self.types.get(base.idx()) else {
                    continue;
                };
                let nested = format!("{}${member}", base_decl.name);
                let declared: Vec<TypeId> = self
                    .same_language_types_named(base_decl.file_id, &nested)
                    .into_iter()
                    .filter(|id| {
                        self.types
                            .get(id.idx())
                            .is_some_and(|candidate| candidate.name == nested)
                    })
                    .collect();
                let reached = if declared.is_empty() {
                    self.inherited_member_type_inner(base, member, depth.saturating_add(1), visited)
                } else {
                    declared
                };
                for id in reached {
                    if !found.contains(&id) {
                        found.push(id);
                    }
                }
            }
        }
        found
    }

    /// The single type of the workspace package that holds the type path `spec`
    /// ([`Self::workspace_package_dir`]) whose simple or nested name is `spec`'s last segment
    /// (an inherited nested `Blob` of `com/acme/cas`).
    fn unique_in_package(&self, file_id: FileId, spec: &str) -> Option<Vec<TypeId>> {
        let short = spec.rsplit(['/', '.', '$', ':']).next()?;
        let short_sym = self.interner.get(short)?;
        if !self.types_by_short_name.contains_key(&short_sym) {
            return None;
        }
        if self.workspace_type_member(file_id, spec).is_some() {
            // A member of a workspace type: [`Self::inherited_member_type`] or a field, never
            // another type that shares its name.
            return None;
        }
        let dir = self.workspace_package_dir_only(file_id, spec)?;
        let found = self.types_in(file_id, self.dir_types_short_sym(&dir, short_sym), short);
        (found.len() == 1).then_some(found)
    }

    /// The types of directory `dir` sharing interned short name `sym`.
    #[inline]
    fn dir_types_short_sym(&self, dir: &str, sym: SymId) -> Option<&Vec<TypeId>> {
        self.types_by_dir_short.get(dir)?.get(&sym)
    }

    /// The types of directory `dir` sharing `name`'s short name ([`short_type_name`]): a
    /// superset of those named `name`, in declaration order.
    fn dir_types_short(&self, dir: &str, name: &str) -> Option<&Vec<TypeId>> {
        let sym = self.interner.get(short_type_name(name))?;
        self.dir_types_short_sym(dir, sym)
    }

    /// The types of file `file_id` sharing interned short name `sym`.
    #[inline]
    fn file_types_short_sym(&self, file_id: FileId, sym: SymId) -> Option<&Vec<TypeId>> {
        self.types_by_file_short.get(file_id.idx())?.get(&sym)
    }

    /// The types of file `file_id` sharing `name`'s short name (see [`Self::dir_types_short`]).
    fn file_types_short(&self, file_id: FileId, name: &str) -> Option<&Vec<TypeId>> {
        let sym = self.interner.get(short_type_name(name))?;
        self.file_types_short_sym(file_id, sym)
    }

    /// Filters `candidates` to types named `name` in the same language as `file_id`,
    /// requiring an exact (non-nested) match.
    fn types_in_exact(
        &self,
        file_id: FileId,
        candidates: Option<&Vec<TypeId>>,
        name: &str,
    ) -> Vec<TypeId> {
        let Some(ids) = candidates else {
            return Vec::new();
        };
        let lang = self
            .files
            .get(file_id.idx())
            .map(|file| language_family(file.language_id));
        ids.iter()
            .copied()
            .filter(|id| {
                self.types
                    .get(id.idx())
                    .is_some_and(|decl| self.type_named(decl, name, false))
                    && self.type_language(*id) == lang
            })
            .collect()
    }

    /// Filters `candidates` to types named `name` in the same language as `file_id`.
    fn types_in(
        &self,
        file_id: FileId,
        candidates: Option<&Vec<TypeId>>,
        name: &str,
    ) -> Vec<TypeId> {
        let Some(ids) = candidates else {
            return Vec::new();
        };
        let (lang, nested) = self.files.get(file_id.idx()).map_or((None, true), |file| {
            (
                Some(language_family(file.language_id)),
                file.nested_simple_names,
            )
        });
        ids.iter()
            .copied()
            .filter(|id| {
                self.types
                    .get(id.idx())
                    .is_some_and(|decl| self.type_named(decl, name, nested))
                    && self.type_language(*id) == lang
            })
            .collect()
    }

    /// Looks up `method_name` on the given type declarations, walking embedded types and alias
    /// targets (resolved in each declaring file's context) up to [`MAX_BASE_DEPTH`] hops.
    #[must_use]
    pub fn find_type_methods(&self, ids: &[TypeId], method_name: &str, depth: u8) -> MethodLookup {
        self.find_type_methods_with(ids, method_name, depth, None)
    }

    /// Looks up `method_name` on `ids`, filtering embedded external bases through
    /// `accepts_external(base, method_name)` (`Some(true)` = confirmed match, `Some(false)` =
    /// surely lacks `method_name`, `None` = unknown unmodelled base used only as a single fallback).
    #[must_use]
    pub fn find_type_methods_matching(
        &self,
        ids: &[TypeId],
        method_name: &str,
        depth: u8,
        accepts_external: &dyn Fn(&str, &str) -> Option<bool>,
    ) -> MethodLookup {
        self.find_type_methods_with(ids, method_name, depth, Some(accepts_external))
    }

    /// Shared worker for [`Self::find_type_methods`] and [`Self::find_type_methods_matching`].
    fn find_type_methods_with(
        &self,
        ids: &[TypeId],
        method_name: &str,
        depth: u8,
        accepts_external: Option<ExternalBaseFilter<'_>>,
    ) -> MethodLookup {
        let method_sym = self.interner.get(method_name);
        if let (Some(sym), &[single]) = (method_sym, ids)
            && let Some(found) = self.find_python_mro_method(single, method_name, sym)
        {
            return MethodLookup::Found(found);
        }
        let mut visited = VisitedTypeIds::new();
        match self.find_type_methods_sym(
            ids,
            method_name,
            method_sym,
            depth,
            &mut visited,
            accepts_external,
        ) {
            MethodProbe::Found(found) => MethodLookup::Found(found),
            MethodProbe::ConfirmedExternal(import_path, type_name)
            | MethodProbe::UnknownExternal(import_path, type_name) => MethodLookup::ExternalEmbed {
                import_path,
                type_name,
            },
            MethodProbe::AmbiguousExternal | MethodProbe::NotFound => MethodLookup::NotFound,
        }
    }

    /// Python method lookup along the C3 method resolution order of class `id`: the first
    /// class in the MRO declaring `method_name` wins (`class D(B, C)` with `B(A)` and `C(A)`
    /// searches `D, B, C, A`, so `C.save` overrides `A.save` for a `D`). `None` when `id` is not
    /// a Python class, its workspace bases are ambiguous or inconsistent (no C3 order), or no
    /// class in the order declares the method; [`Self::find_type_methods`] then falls back to
    /// its depth-first walk (which also reports external bases).
    ///
    /// Other languages keep the depth-first walk: Java and Swift have single class
    /// inheritance with interface/protocol defaults behind it, Go embeds promote by depth, and
    /// C++ multiple inheritance makes an ambiguous name ill-formed rather than ordered.
    fn find_python_mro_method(
        &self,
        id: TypeId,
        method_name: &str,
        sym: SymId,
    ) -> Option<Vec<CallableId>> {
        let decl = self.types.get(id.idx())?;
        if self.files.get(decl.file_id.idx())?.language_id != "python" {
            return None;
        }
        let mut memo: HashMap<TypeId, Option<Vec<TypeId>>> = HashMap::default();
        let mro = self.python_c3_mro(id, 0, &mut memo)?;
        for class in mro {
            dep::record_u32_str(TableTag::TypeMethods, class.0, method_name);
            if let Some(cids) = self.type_methods.get(&(class, sym))
                && !cids.is_empty()
            {
                let mut found = cids.clone();
                found.sort();
                found.dedup();
                return Some(found);
            }
        }
        None
    }

    /// The C3 linearization of Python class `id` over its resolved workspace bases (external
    /// bases are skipped), or `None` when a base resolves ambiguously, the hierarchy is
    /// cyclic or deeper than [`MAX_BASE_DEPTH`], or no consistent order exists.
    fn python_c3_mro(
        &self,
        id: TypeId,
        depth: u8,
        memo: &mut HashMap<TypeId, Option<Vec<TypeId>>>,
    ) -> Option<Vec<TypeId>> {
        if let Some(done) = memo.get(&id) {
            return done.clone();
        }
        if depth >= MAX_BASE_DEPTH {
            return None;
        }
        // Provisional `None` breaks inheritance cycles.
        drop(memo.insert(id, None));
        dep::record_u32(TableTag::TypeBases, id.0);
        let mut direct: Vec<TypeId> = Vec::new();
        for entry in self.type_bases.get(id.idx()).into_iter().flatten() {
            if let TypeBaseEntry::Workspace(bases) = entry {
                let &[base] = bases.as_slice() else {
                    return None;
                };
                if base == id || direct.contains(&base) {
                    return None;
                }
                direct.push(base);
            }
        }
        let mut seqs: Vec<Vec<TypeId>> = Vec::with_capacity(direct.len().saturating_add(1));
        for base in &direct {
            seqs.push(self.python_c3_mro(*base, depth.saturating_add(1), memo)?);
        }
        seqs.push(direct);
        let mut out = vec![id];
        loop {
            seqs.retain(|seq| !seq.is_empty());
            if seqs.is_empty() {
                break;
            }
            let head = seqs
                .iter()
                .filter_map(|seq| seq.first().copied())
                .find(|cand| {
                    seqs.iter()
                        .all(|seq| !seq.get(1..).unwrap_or_default().contains(cand))
                })?;
            out.push(head);
            for seq in &mut seqs {
                if seq.first() == Some(&head) {
                    let _: TypeId = seq.remove(0);
                }
            }
        }
        drop(memo.insert(id, Some(out.clone())));
        Some(out)
    }

    /// Recursive worker for [`Self::find_type_methods`] using an already-interned method symbol,
    /// precomputed [`Self::type_bases`], and cycle/diamond deduplication.
    #[expect(
        clippy::too_many_lines,
        reason = "handles direct methods, precomputed type_bases, and fallback embedded/alias traversal"
    )]
    fn find_type_methods_sym(
        &self,
        ids: &[TypeId],
        method_name: &str,
        method_sym: Option<SymId>,
        depth: u8,
        visited: &mut VisitedTypeIds,
        accepts_external: Option<ExternalBaseFilter<'_>>,
    ) -> MethodProbe {
        if dep::is_recording() {
            for id in ids {
                if !visited.contains(*id) {
                    dep::record_u32_str(TableTag::TypeMethods, id.0, method_name);
                }
            }
        }
        if let Some(sym) = method_sym {
            let mut found: Vec<CallableId> = Vec::new();
            for id in ids {
                if visited.contains(*id) {
                    continue;
                }
                if let Some(cids) = self.type_methods.get(&(*id, sym)) {
                    found.extend(cids.iter().copied());
                }
            }
            if !found.is_empty() {
                found.sort();
                found.dedup();
                return MethodProbe::Found(found);
            }
        }
        if depth >= MAX_BASE_DEPTH {
            return MethodProbe::NotFound;
        }
        let mut external = MethodProbe::NotFound;
        for id in ids {
            if !visited.insert(*id) {
                continue;
            }
            dep::record_u32(TableTag::TypeBases, id.0);
            if let Some(entries) = self.type_bases.get(id.idx()) {
                for entry in entries {
                    match entry {
                        TypeBaseEntry::Workspace(bases) => {
                            let promoted = self.find_type_methods_sym(
                                bases,
                                method_name,
                                method_sym,
                                depth.saturating_add(1),
                                visited,
                                accepts_external,
                            );
                            if matches!(promoted, MethodProbe::Found(_)) {
                                return promoted;
                            }
                            merge_external_probe(&mut external, promoted);
                        }
                        TypeBaseEntry::ExternalEmbed {
                            import_path,
                            type_name,
                        } => {
                            let candidate = classify_external_probe(
                                import_path,
                                type_name,
                                method_name,
                                accepts_external,
                            );
                            merge_external_probe(&mut external, candidate);
                        }
                    }
                }
                continue;
            }
            let Some(decl) = self.types.get(id.idx()) else {
                continue;
            };
            let embedded = decl
                .fields
                .iter()
                .filter(|field| field.name.is_none())
                .map(|field| field.type_name.as_str());
            for type_name in embedded.chain(decl.alias_target.as_deref()) {
                match self.lookup_type(decl.file_id, type_name) {
                    TypeLookup::Found(found_bases) => {
                        let bases: Vec<TypeId> =
                            found_bases.into_iter().filter(|base| base != id).collect();
                        let promoted = self.find_type_methods_sym(
                            &bases,
                            method_name,
                            method_sym,
                            depth.saturating_add(1),
                            visited,
                            accepts_external,
                        );
                        if matches!(promoted, MethodProbe::Found(_)) {
                            return promoted;
                        }
                        merge_external_probe(&mut external, promoted);
                    }
                    TypeLookup::External { import_path } => {
                        let is_embed = decl
                            .fields
                            .iter()
                            .any(|field| field.name.is_none() && field.type_name == type_name);
                        if is_embed {
                            let candidate = classify_external_probe(
                                &import_path,
                                type_name,
                                method_name,
                                accepts_external,
                            );
                            merge_external_probe(&mut external, candidate);
                        }
                    }
                    TypeLookup::NotFound => {}
                }
            }
        }
        external
    }

    /// Returns `ids` followed by the declarations their alias targets resolve to (transitively,
    /// up to 4 hops), each resolved in its declaring file's context.
    #[must_use]
    pub fn expand_aliases(&self, ids: &[TypeId]) -> Vec<TypeId> {
        if dep::is_recording() {
            for id in ids {
                dep::record_u32(TableTag::Type, id.0);
            }
        }
        let mut out: Vec<TypeId> = ids.to_vec();
        if !ids.iter().any(|id| {
            self.types
                .get(id.idx())
                .is_some_and(|decl| decl.alias_target.is_some())
        }) {
            return out;
        }
        let mut frontier: Vec<TypeId> = ids.to_vec();
        for _ in 0..4_u8 {
            let mut next = Vec::new();
            for id in &frontier {
                dep::record_u32(TableTag::Type, id.0);
                let Some(decl) = self.types.get(id.idx()) else {
                    continue;
                };
                let Some(target) = decl.alias_target.as_deref() else {
                    continue;
                };
                if let TypeLookup::Found(found) = self.lookup_type(decl.file_id, target) {
                    for target_id in found {
                        if !out.contains(&target_id) {
                            out.push(target_id);
                            next.push(target_id);
                        }
                    }
                }
            }
            if next.is_empty() {
                break;
            }
            frontier = next;
        }
        out
    }

    /// Looks up a named field on the given type declarations (including promoted embedded
    /// fields), returning the declaring file and the raw field type.
    #[must_use]
    pub fn find_type_field(
        &self,
        ids: &[TypeId],
        field_name: &str,
        depth: u8,
    ) -> Option<(FileId, String)> {
        let mut visited = VisitedTypeIds::new();
        self.find_type_field_inner(ids, field_name, depth, &mut visited)
    }

    /// Recursive worker for [`Self::find_type_field`] with cycle/diamond deduplication.
    fn find_type_field_inner(
        &self,
        ids: &[TypeId],
        field_name: &str,
        depth: u8,
        visited: &mut VisitedTypeIds,
    ) -> Option<(FileId, String)> {
        for id in ids {
            if !visited.insert(*id) {
                continue;
            }
            dep::record_u32(TableTag::Type, id.0);
            dep::record_u32(TableTag::TypeBases, id.0);
            let Some(decl) = self.types.get(id.idx()) else {
                continue;
            };
            for (idx, field) in decl.fields.iter().enumerate() {
                if field.name.as_deref() == Some(field_name)
                    || (field.name.is_none() && normalize_type_name(&field.type_name) == field_name)
                {
                    if !field.type_name.contains('<') {
                        let first_base = field
                            .type_name
                            .split('<')
                            .next()
                            .unwrap_or(&field.type_name)
                            .trim();
                        // A nested type declared in an enclosing scope (`Outer~Inner`) shadows
                        // any top-level type of the same simple name (`Inner`).
                        if let Some(nested) = decl
                            .fields
                            .get(idx.saturating_add(1)..)
                            .into_iter()
                            .flatten()
                            .find(|other| {
                                other.name.as_deref() == Some(field_name)
                                    && other
                                        .type_name
                                        .strip_suffix(first_base)
                                        .is_some_and(|prefix| prefix.ends_with('~'))
                                    && !matches!(
                                        self.lookup_type(decl.file_id, &other.type_name),
                                        TypeLookup::NotFound
                                    )
                            })
                        {
                            return Some((decl.file_id, nested.type_name.clone()));
                        }
                    }
                    return Some((decl.file_id, field.type_name.clone()));
                }
            }
            if depth >= MAX_BASE_DEPTH {
                continue;
            }
            if let Some(entries) = self.type_bases.get(id.idx()) {
                for entry in entries {
                    if let TypeBaseEntry::Workspace(bases) = entry
                        && let Some(found) = self.find_type_field_inner(
                            bases,
                            field_name,
                            depth.saturating_add(1),
                            visited,
                        )
                    {
                        return Some(found);
                    }
                }
                continue;
            }
            let embedded = decl
                .fields
                .iter()
                .filter(|field| field.name.is_none())
                .map(|field| field.type_name.as_str());
            for type_name in embedded.chain(decl.alias_target.as_deref()) {
                if let TypeLookup::Found(found_bases) = self.lookup_type(decl.file_id, type_name) {
                    let bases: Vec<TypeId> =
                        found_bases.into_iter().filter(|base| base != id).collect();
                    if let Some(found) = self.find_type_field_inner(
                        &bases,
                        field_name,
                        depth.saturating_add(1),
                        visited,
                    ) {
                        return Some(found);
                    }
                }
            }
        }
        None
    }

    /// Looks up a method on `owner_type`, walking embedded structs up to `depth` hops.
    #[must_use]
    pub fn find_owner_methods(
        &self,
        owner_type: &str,
        method_name: &str,
        depth: u8,
    ) -> Vec<CallableId> {
        let mut visited = VisitedTypeIds::new();
        self.find_owner_methods_inner(owner_type, method_name, depth, &mut visited)
    }

    /// Recursive worker for [`Self::find_owner_methods`] with cycle/diamond deduplication.
    fn find_owner_methods_inner(
        &self,
        owner_type: &str,
        method_name: &str,
        depth: u8,
        visited: &mut VisitedTypeIds,
    ) -> Vec<CallableId> {
        if let Some(ids) = self.owner_methods_named(owner_type, method_name) {
            return ids.to_vec();
        }
        if depth >= MAX_BASE_DEPTH {
            return Vec::new();
        }

        if let Some(type_ids) = self.types_named(owner_type) {
            for type_id in type_ids {
                if !visited.insert(*type_id) {
                    continue;
                }
                if let Some(type_decl) = self.types.get(type_id.idx()) {
                    for field in &type_decl.fields {
                        if field.name.is_none() {
                            let base = normalize_type_name(&field.type_name);
                            let found = self.find_owner_methods_inner(
                                base,
                                method_name,
                                depth.saturating_add(1),
                                visited,
                            );
                            if !found.is_empty() {
                                return found;
                            }
                        }
                    }
                }
            }
        }
        Vec::new()
    }

    /// Looks up a named field's type on `owner_type` (including promoted embedded fields).
    #[must_use]
    pub fn find_field_type(&self, owner_type: &str, field_name: &str, depth: u8) -> Option<String> {
        let mut visited = VisitedTypeIds::new();
        self.find_field_type_inner(owner_type, field_name, depth, &mut visited)
    }

    /// Recursive worker for [`Self::find_field_type`] with cycle/diamond deduplication.
    fn find_field_type_inner(
        &self,
        owner_type: &str,
        field_name: &str,
        depth: u8,
        visited: &mut VisitedTypeIds,
    ) -> Option<String> {
        let type_ids = self.types_named(owner_type)?;
        for type_id in type_ids {
            if !visited.insert(*type_id) {
                continue;
            }
            let Some(type_decl) = self.types.get(type_id.idx()) else {
                continue;
            };
            for field in &type_decl.fields {
                if field.name.as_deref() == Some(field_name) {
                    return Some(field.type_name.clone());
                }
                if field.name.is_none() {
                    let base = normalize_type_name(&field.type_name);
                    if base == field_name {
                        return Some(field.type_name.clone());
                    }
                    if depth < MAX_BASE_DEPTH
                        && let Some(promoted) = self.find_field_type_inner(
                            base,
                            field_name,
                            depth.saturating_add(1),
                            visited,
                        )
                    {
                        return Some(promoted);
                    }
                }
            }
        }
        None
    }
}

/// A concrete type's methods by name, each with the type declaring it (the type itself or an
/// embedded one it is promoted from).
type MethodSet = BTreeMap<String, (TypeId, CallableId)>;

/// Checks whether a candidate type's methods satisfy flattened interface requirements (with
/// signature precision for requirements that declare parameter types).
///
/// A requirement without parameter types needs a method without parameters, unless the
/// interface is `generic`: adapters drop parameters that mention its type parameters, so
/// there an empty list means unknown.
///
/// A parameter naming one of the interface's type parameters `generics`, bare or nested, matches
/// any type at its position (the type DAG checks the substitution is consistent); a generic interface's
/// empty parameter list may be one the adapter dropped, so it matches any.
fn interface_satisfied(
    required: &[(&str, Vec<String>)],
    cand_methods: &BTreeMap<String, Vec<String>>,
    generics: &BTreeSet<&str>,
) -> bool {
    required.iter().all(|(name, req_params)| {
        let Some(cand_params) = cand_methods.get(*name) else {
            return false;
        };
        if req_params.is_empty() {
            return !generics.is_empty() || cand_params.is_empty();
        }
        // An unannotated parameter (gradual typing: Python, JS) is `Any` and agrees with
        // whatever the other side declares.
        cand_params.len() == req_params.len()
            && cand_params.iter().zip(req_params).all(|(got, want)| {
                got == want || got.is_empty() || want.is_empty() || mentions_generic(want, generics)
            })
    })
}

/// Whether the parameter type `want` names one of `generics`, bare or nested (`T`, `*T`,
/// `func(T) bool`, `map[string]T`): the type DAG unifies such a parameter with the candidate's.
fn mentions_generic(want: &str, generics: &BTreeSet<&str>) -> bool {
    generics.contains(want)
        || want
            .split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
            .any(|word| generics.contains(word))
}

/// The name of a generic parameter entry (`"T"`, `"T Item"`, `"T: Item"` give `T`).
#[must_use]
pub fn generic_name(param: &str) -> &str {
    param.split([' ', ':']).next().unwrap_or(param).trim()
}

/// Whether an override's parameter type `got` matches the base's `want`.
///
/// Matches the same simple name once normalized (adapters qualify unresolved names by the
/// declaring file's package, so the qualifier is not compared), untyped on either side, or a
/// generic parameter of the base, bare or as adapters mark one (`Input#generic`).
#[must_use]
pub fn param_type_overrides(got: &str, want: &str, generics: &BTreeSet<&str>) -> bool {
    let simple = |raw: &str| {
        let normalized = normalize_type_name(raw);
        normalized
            .rsplit(['/', '$'])
            .next()
            .unwrap_or_default()
            .to_owned()
    };
    let (have, need) = (simple(got), simple(want));
    let param = need.strip_suffix("#generic").unwrap_or(&need);
    have.is_empty() || need.is_empty() || have == need || generics.contains(param)
}

/// Returns `true` if a declared type name (`"Outer.Inner"`, `"ns::T"`, `"Outer$Inner"`) is
/// referenced by `wanted` (`"Inner"`, `"Outer.Inner"`, `"T"`). A trailing-segment match
/// (`Inner` for `Outer.Inner`) counts only when `nested_suffix` is set.
/// [`Workspace::type_named`] against a declared name already written by [`dotted_name`].
fn dotted_name_matches(dotted: &str, wanted: &str, nested_suffix: bool) -> bool {
    dotted == wanted
        || (nested_suffix
            && dotted
                .strip_suffix(wanted)
                .is_some_and(|prefix| prefix.ends_with('.')))
}

/// A type name with `::` and `$` separators written as `.`.
fn dotted_name(name: &str) -> Cow<'_, str> {
    let has_colons = name.contains("::");
    let has_dollar = name.contains('$');
    if !has_colons && !has_dollar {
        return Cow::Borrowed(name);
    }
    let replaced = if has_colons && has_dollar {
        name.replace("::", ".").replace('$', ".")
    } else if has_colons {
        name.replace("::", ".")
    } else {
        name.replace('$', ".")
    };
    Cow::Owned(replaced)
}

/// Splits a symbol-less, non-glob dotted import `a.b` (`.a.b`, `..b`) into its parent module
/// spec `a` (`.a`, `..`) and member `b`.
fn member_import(import: &hir::Import) -> Option<(&str, &str)> {
    if import.symbol.is_some() || import.is_glob || import.path.contains(['/', ':']) {
        return None;
    }
    let (head, member) = import.path.rsplit_once('.')?;
    if member.is_empty() {
        return None;
    }
    // `.b` and `..b` keep their dots: the parent is the importer's package (or above).
    let parent = if head.chars().all(|ch| ch == '.') {
        import.path.get(..=head.len())?
    } else {
        head
    };
    Some((parent, member))
}

/// Per-file item counts computed in parallel before the prefix-sum pass.
#[derive(Clone, Copy)]
struct FileItemCounts {
    /// Kept type count.
    types: usize,
    /// Kept callable count.
    callables: usize,
    /// Kept binding count.
    bindings: usize,
    /// Kept call count.
    calls: usize,
    /// Implementation evidence count.
    evidence: usize,
    /// Trait impl count.
    trait_impls: usize,
}

/// Counts kept items in one [`ExtractedFile`].
fn count_file_items(file: &ExtractedFile, include_tests: bool) -> FileItemCounts {
    let evidence = file.hir.implementations.len();
    let trait_impls = file.hir.trait_impls.len();
    let skip_file = file.is_test && !include_tests;
    let types = if skip_file { 0 } else { file.hir.types.len() };
    let callables = if skip_file {
        0
    } else if include_tests {
        file.hir.callables.len()
    } else {
        file.hir
            .callables
            .iter()
            .filter(|callable| !callable.is_test)
            .count()
    };
    let total_callables = file.hir.callables.len();
    let all_callables_kept = !skip_file && callables == total_callables;
    let bindings = if skip_file {
        file.hir
            .bindings
            .iter()
            .filter(|binding| binding.enclosing_callable.is_none())
            .count()
    } else if all_callables_kept {
        file.hir
            .bindings
            .iter()
            .filter(|binding| {
                binding
                    .enclosing_callable
                    .is_none_or(|local| local < total_callables)
            })
            .count()
    } else {
        file.hir
            .bindings
            .iter()
            .filter(|binding| {
                binding.enclosing_callable.is_none_or(|local| {
                    file.hir
                        .callables
                        .get(local)
                        .is_some_and(|callable| !callable.is_test)
                })
            })
            .count()
    };
    let calls = if skip_file {
        file.hir
            .calls
            .iter()
            .filter(|call| call.enclosing_callable.is_none())
            .count()
    } else if all_callables_kept {
        file.hir
            .calls
            .iter()
            .filter(|call| {
                call.enclosing_callable
                    .is_none_or(|local| local < total_callables)
            })
            .count()
    } else {
        file.hir
            .calls
            .iter()
            .filter(|call| {
                call.enclosing_callable.is_none_or(|local| {
                    file.hir
                        .callables
                        .get(local)
                        .is_some_and(|callable| !callable.is_test)
                })
            })
            .count()
    };
    FileItemCounts {
        types,
        callables,
        bindings,
        calls,
        evidence,
        trait_impls,
    }
}

/// Computes exact global starting IDs for every [`ExtractedFile`] before parallel ingestion,
/// counting per-file kept items in parallel and prefix-summing the compact count array.
fn compute_file_offsets<T>(extracted: &[T], include_tests: bool) -> (Vec<FileOffsets>, IngestTotals)
where
    T: Borrow<ExtractedFile> + Sync,
{
    let count_chunks = parallel_map_chunks(extracted, PARALLEL_MIN_FILES, |_, chunk| {
        let mut out = Vec::with_capacity(chunk.len());
        for file in chunk {
            out.push(count_file_items(file.borrow(), include_tests));
        }
        out
    });
    let mut offsets = Vec::with_capacity(extracted.len());
    let mut type_cursor = 0_usize;
    let mut callable_cursor = 0_usize;
    let mut binding_cursor = 0_usize;
    let mut call_cursor = 0_usize;
    let mut evidence = 0_usize;
    let mut trait_impls = 0_usize;
    let mut file_idx = 0_usize;
    for chunk in count_chunks {
        for counts in chunk {
            let file_id = FileId(u32::try_from(file_idx).unwrap_or(u32::MAX));
            file_idx = file_idx.saturating_add(1);
            offsets.push(FileOffsets {
                file_id,
                type_start: type_cursor,
                callable_start: callable_cursor,
                binding_start: binding_cursor,
                call_start: call_cursor,
            });
            type_cursor = type_cursor.saturating_add(counts.types);
            callable_cursor = callable_cursor.saturating_add(counts.callables);
            binding_cursor = binding_cursor.saturating_add(counts.bindings);
            call_cursor = call_cursor.saturating_add(counts.calls);
            evidence = evidence.saturating_add(counts.evidence);
            trait_impls = trait_impls.saturating_add(counts.trait_impls);
        }
    }
    let totals = IngestTotals {
        types: type_cursor,
        callables: callable_cursor,
        bindings: binding_cursor,
        calls: call_cursor,
        evidence,
        trait_impls,
    };
    (offsets, totals)
}

/// Concatenates owned `Vec<T>` parts into a single `Vec<T>` pre-sized to `total_cap`.
fn concat_vecs<T>(parts: Vec<Vec<T>>, total_cap: usize) -> Vec<T> {
    let cap = if total_cap > 0 {
        total_cap
    } else {
        parts.iter().map(Vec::len).sum()
    };
    let mut out = Vec::with_capacity(cap);
    for part in parts {
        out.extend(part);
    }
    out
}

/// Records the source root under which `dir` holds `raw_pkg_path` (`a/b`) into `source_roots`.
fn note_source_root_into(source_roots: &mut BTreeSet<String>, dir: &str, raw_pkg_path: &str) {
    let pkg_path = raw_pkg_path.trim_matches('/');
    if !pkg_path.contains('/') {
        return;
    }
    let root = if dir == pkg_path {
        Some("")
    } else {
        dir.strip_suffix(pkg_path)
            .and_then(|prefix| prefix.strip_suffix('/'))
    };
    if let Some(prefix) = root
        && !source_roots.contains(prefix)
    {
        let _: bool = source_roots.insert(prefix.to_owned());
    }
}

/// High-bit flag marking a chunk-local extra symbol when preparing against a seeded interner.
const SEEDED_EXTRA_SYM_BIT: u32 = 1_u32 << 31_u32;

/// Interns `text` against an optional read-only `seed` interner first, falling back to the
/// chunk-local `extra` interner (tagged with [`SEEDED_EXTRA_SYM_BIT`]) only for unseen symbols.
#[inline]
fn intern_or_seed(extra: &mut StringInterner, seed: Option<&StringInterner>, text: &str) -> SymId {
    if let Some(seed_interner) = seed {
        if let Some(global) = seed_interner.get(text) {
            return global;
        }
        let local = extra.intern(text);
        return SymId(local.0 | SEEDED_EXTRA_SYM_BIT);
    }
    extra.intern(text)
}

/// Allocates a pre-sized [`PreparedChunk`] for `file_cap` files and `totals`.
fn new_prepared_chunk(file_cap: usize, totals: IngestTotals, seeded: bool) -> PreparedChunk {
    let type_cap = totals.types;
    let callable_cap = totals.callables;
    let binding_cap = totals.bindings;
    let call_cap = totals.calls;
    PreparedChunk {
        interner: if seeded {
            StringInterner::new()
        } else {
            StringInterner::with_capacity(type_cap.saturating_add(callable_cap))
        },
        files: Vec::with_capacity(file_cap),
        file_has_glob_imports: Vec::with_capacity(file_cap),
        types: Vec::with_capacity(type_cap),
        dotted_type_names: Vec::with_capacity(type_cap),
        has_slash_types: false,
        types_by_file: Vec::with_capacity(file_cap),
        type_name_entries: Vec::with_capacity(type_cap),
        type_short_entries: Vec::with_capacity(type_cap),
        callables: Vec::with_capacity(callable_cap),
        callables_by_file: Vec::with_capacity(file_cap),
        callable_name_entries: Vec::with_capacity(callable_cap),
        callable_owner_method_entries: Vec::with_capacity(callable_cap),
        callable_name_owner_short_entries: Vec::with_capacity(callable_cap),
        bindings: Vec::with_capacity(binding_cap),
        bindings_by_file_name: Vec::with_capacity(file_cap),
        global_binding_entries: Vec::with_capacity(binding_cap >> 3_u32),
        calls: Vec::with_capacity(call_cap),
        calls_by_start: Vec::with_capacity(file_cap),
        source_roots: BTreeSet::new(),
        evidence: Vec::new(),
        trait_impls: Vec::new(),
        unconstrained_blankets: Vec::new(),
        stdlib_blankets: Vec::new(),
        generated: Vec::new(),
    }
}

/// Prepares one contiguous chunk of [`ExtractedFile`]s into a [`PreparedChunk`] on a worker
/// thread using precomputed global ID offsets and exact chunk totals.
fn prepare_chunk(
    files: Vec<ExtractedFile>,
    offsets: &[FileOffsets],
    totals: IngestTotals,
    include_tests: bool,
) -> PreparedChunk {
    let mut chunk = new_prepared_chunk(files.len(), totals, false);
    for (file, &off) in files.into_iter().zip(offsets) {
        prepare_file_into_chunk(&mut chunk, file, off, include_tests, None);
    }
    chunk
}

/// Prepares one contiguous chunk of shared `&[Arc<ExtractedFile>]` skeletons on a worker thread,
/// cloning each file in parallel and reusing `seed` for zero-rehash symbol lookups.
fn prepare_chunk_arcs(
    files: &[Arc<ExtractedFile>],
    offsets: &[FileOffsets],
    totals: IngestTotals,
    include_tests: bool,
    seed: Option<&StringInterner>,
) -> PreparedChunk {
    let mut chunk = new_prepared_chunk(files.len(), totals, seed.is_some());
    for (file, &off) in files.iter().zip(offsets) {
        prepare_file_into_chunk(&mut chunk, (**file).clone(), off, include_tests, seed);
    }
    chunk
}

/// Prepares a single [`ExtractedFile`] into `chunk` using its precomputed [`FileOffsets`].
#[expect(
    clippy::too_many_lines,
    reason = "constructs IndexedFile and dispatches per-file type, callable, binding, and call prep"
)]
fn prepare_file_into_chunk(
    chunk: &mut PreparedChunk,
    mut extracted: ExtractedFile,
    off: FileOffsets,
    include_tests: bool,
    seed: Option<&StringInterner>,
) {
    let file_id = off.file_id;
    chunk.evidence.extend(
        mem::take(&mut extracted.hir.implementations)
            .into_iter()
            .map(|entry| (file_id, entry)),
    );
    chunk.trait_impls.extend(
        mem::take(&mut extracted.hir.trait_impls)
            .into_iter()
            .map(|entry| (file_id, entry)),
    );
    chunk.unconstrained_blankets.extend(
        mem::take(&mut extracted.hir.unconstrained_blanket_traits)
            .into_iter()
            .map(|trait_name| (file_id, trait_name)),
    );
    chunk.stdlib_blankets.extend(
        mem::take(&mut extracted.hir.stdlib_blanket_traits)
            .into_iter()
            .map(|(bound, trait_name)| (file_id, bound, trait_name)),
    );

    let rel_path = extracted.rel_path;
    let dir_len = rel_path.rfind('/').unwrap_or(0);
    let dir_slice = rel_path.get(..dir_len).unwrap_or("");
    if let Some(pkg) = extracted.hir.package.as_deref() {
        if pkg.contains('.') {
            note_source_root_into(&mut chunk.source_roots, dir_slice, &pkg.replace('.', "/"));
        } else if pkg.contains('/') {
            note_source_root_into(&mut chunk.source_roots, dir_slice, pkg);
        } else {
            // Single-segment package says nothing about directory layout.
        }
    }

    let skip_file_types = extracted.is_test && !include_tests;
    let needs_qname = !skip_file_types
        && (!extracted.hir.types.is_empty() || !extracted.hir.callables.is_empty());
    let rel_prefix_len = rel_path.len().saturating_add(2);
    let file_qname_prefix = if needs_qname {
        let extra = extracted
            .hir
            .package
            .as_deref()
            .map_or(0, |pkg| pkg.len().saturating_add(1));
        let mut prefix = String::with_capacity(rel_prefix_len.saturating_add(extra));
        prefix.push_str(&rel_path);
        prefix.push_str("::");
        if let Some(pkg) = extracted.hir.package.as_deref() {
            prefix.push_str(pkg);
            prefix.push('.');
        }
        prefix
    } else {
        String::new()
    };

    let module = extracted
        .module
        .or_else(|| extracted.hir.package.clone())
        .unwrap_or_else(|| dir_slice.to_owned());
    let dir_owned = dir_slice.to_owned();
    let has_glob_imports = extracted.hir.imports.iter().any(|import| import.is_glob);
    chunk.file_has_glob_imports.push(has_glob_imports);
    let import_by_name = first_import_by_name(&extracted.hir.imports);
    chunk.files.push(IndexedFile {
        id: file_id,
        rel_path,
        dir_path: dir_owned,
        language_id: extracted.language_id,
        is_test: extracted.is_test,
        module,
        package: extracted.hir.package,
        import_by_name,
        imports: extracted.hir.imports,
        os_tags: extracted.os_tags,
        import_resolutions: extracted.import_resolutions,
        import_candidates: extracted.import_candidates,
        member_candidates: extracted.member_candidates,
        nested_simple_names: extracted.flags.nested_simple_names,
        subtyping: extracted.subtyping,
        dir_visible: extracted.flags.dir_visible,
        overloading: extracted.flags.overloading,
        locals_type_earlier_uses: extracted.flags.locals_type_earlier_uses,
        is_module: extracted.hir.is_module,
        mod_files: Vec::new(),
        mod_decls: extracted.hir.mod_decls,
        mod_candidates: extracted.mod_candidates,
        default_export_members: extracted.hir.default_export_members,
        glob_exports: extracted.hir.glob_exports,
        stub_for: extracted.stub_for,
        shadowed_stub: false,
    });

    prepare_file_types(
        chunk,
        file_id,
        off.type_start,
        extracted.is_test,
        skip_file_types,
        &file_qname_prefix,
        extracted.hir.types,
        seed,
    );
    let local_to_global = prepare_file_callables(
        chunk,
        file_id,
        off.callable_start,
        extracted.is_test,
        include_tests,
        &file_qname_prefix,
        rel_prefix_len,
        extracted.hir.callables,
        seed,
    );
    prepare_file_bindings(
        chunk,
        file_id,
        off.binding_start,
        &local_to_global,
        extracted.hir.bindings,
        seed,
    );
    prepare_file_calls(
        chunk,
        file_id,
        off.call_start,
        &local_to_global,
        extracted.hir.calls,
    );
    if !extracted.hir.generated.is_empty() {
        chunk.generated.push((file_id, extracted.hir.generated));
    }
}

/// Prepares one file's type declarations into `chunk` using precomputed `type_start`.
#[expect(
    clippy::too_many_arguments,
    reason = "internal per-file preparation helper receiving precomputed offsets and optional interner seed"
)]
fn prepare_file_types(
    chunk: &mut PreparedChunk,
    file_id: FileId,
    type_start: usize,
    file_is_test: bool,
    skip_file_types: bool,
    file_qname_prefix: &str,
    hir_types: Vec<hir::TypeDecl>,
    seed: Option<&StringInterner>,
) {
    let mut file_types: Vec<TypeId> = if skip_file_types {
        Vec::new()
    } else {
        Vec::with_capacity(hir_types.len())
    };
    let mut last_pkg_end: usize = 0;
    let mut last_type_local_idx: Option<usize> = None;
    let mut next_type_idx = type_start;
    for type_decl in hir_types {
        if let Some((pkg_path, _name)) = type_decl.name.rsplit_once('/') {
            if !skip_file_types {
                chunk.has_slash_types = true;
            }
            let same_pkg = last_type_local_idx.is_some_and(|idx| {
                chunk
                    .types
                    .get(idx)
                    .and_then(|prev| prev.name.get(..last_pkg_end))
                    == Some(pkg_path)
            });
            if !same_pkg {
                let dir_path = chunk.files.last().map_or("", |file| file.dir_path.as_str());
                note_source_root_into(&mut chunk.source_roots, dir_path, pkg_path);
                last_pkg_end = pkg_path.len();
                last_type_local_idx = (!skip_file_types).then_some(chunk.types.len());
            }
        }
        if skip_file_types {
            continue;
        }
        let type_id = TypeId(u32::try_from(next_type_idx).unwrap_or(u32::MAX));
        next_type_idx = next_type_idx.saturating_add(1);
        let qualified_name = join_qname(file_qname_prefix, &type_decl.name);
        let type_name_sym = intern_or_seed(&mut chunk.interner, seed, &type_decl.name);
        chunk.type_name_entries.push((type_name_sym, type_id));
        let short = short_type_name(&type_decl.name);
        let (short_sym, dotted) = if short.len() == type_decl.name.len() {
            (type_name_sym, type_decl.name.clone())
        } else {
            (
                intern_or_seed(&mut chunk.interner, seed, short),
                dotted_name(&type_decl.name).into_owned(),
            )
        };
        chunk.type_short_entries.push((short_sym, type_id));
        file_types.push(type_id);
        chunk.dotted_type_names.push(dotted);
        chunk.types.push(IndexedType {
            id: type_id,
            file_id,
            name: type_decl.name,
            qualified_name,
            kind: type_decl.kind,
            type_params: type_decl.type_params,
            fields: type_decl.fields,
            methods: type_decl.methods,
            method_sigs: type_decl.method_sigs,
            alias_target: type_decl.alias_target,
            is_test: file_is_test,
            span: type_decl.span,
            display_name: type_decl.display_name,
            namespace: type_decl.namespace,
        });
    }
    chunk.types_by_file.push(file_types);
}

/// Prepares one file's callables into `chunk` using precomputed `callable_start`, returning
/// the local-to-global [`CallableId`] remap table.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "per-file callable ingestion needs file metadata, prefix-sum offset, and HIR list"
)]
fn prepare_file_callables(
    chunk: &mut PreparedChunk,
    file_id: FileId,
    callable_start: usize,
    file_is_test: bool,
    include_tests: bool,
    file_qname_prefix: &str,
    rel_prefix_len: usize,
    hir_callables: Vec<hir::Callable>,
    seed: Option<&StringInterner>,
) -> Vec<Option<CallableId>> {
    let mut local_to_global: Vec<Option<CallableId>> = Vec::with_capacity(hir_callables.len());
    let mut file_callables: Vec<CallableId> = Vec::with_capacity(hir_callables.len());
    let mut last_owner: Option<(SymId, SymId, (u32, u32))> = None;
    let mut owner_qname_prefix = String::new();
    let rel_qname_prefix = file_qname_prefix.get(..rel_prefix_len).unwrap_or("");
    let mut next_callable_idx = callable_start;

    for mut callable in hir_callables {
        let callable_is_test = file_is_test || callable.is_test;
        if callable_is_test && !include_tests {
            local_to_global.push(None);
            continue;
        }
        let cid = CallableId(u32::try_from(next_callable_idx).unwrap_or(u32::MAX));
        next_callable_idx = next_callable_idx.saturating_add(1);
        let owner_info = if let Some(owner) = callable.owner_type.as_deref() {
            let (owner_sym, owner_short_sym, range) =
                if let Some((prev_sym, prev_short_sym, prev_range)) = last_owner
                    && chunk.interner.resolve(prev_sym) == owner
                {
                    (prev_sym, prev_short_sym, prev_range)
                } else {
                    let owner_sym = intern_or_seed(&mut chunk.interner, seed, owner);
                    let owner_short = normalize_type_name(owner);
                    let owner_short_sym = if owner_short.len() == owner.len() {
                        owner_sym
                    } else {
                        intern_or_seed(&mut chunk.interner, seed, owner_short)
                    };
                    let range = substr_range(owner, owner_short);
                    last_owner = Some((owner_sym, owner_short_sym, range));
                    owner_qname_prefix.clear();
                    owner_qname_prefix.reserve(
                        rel_qname_prefix
                            .len()
                            .saturating_add(owner.len())
                            .saturating_add(1),
                    );
                    owner_qname_prefix.push_str(rel_qname_prefix);
                    owner_qname_prefix.push_str(owner);
                    owner_qname_prefix.push('.');
                    (owner_sym, owner_short_sym, range)
                };
            Some((owner_sym, owner_short_sym, range))
        } else {
            None
        };
        let qualified_name = if owner_info.is_some() {
            join_qname(&owner_qname_prefix, &callable.name)
        } else {
            join_qname(file_qname_prefix, &callable.name)
        };
        let param_types: Vec<String> = if callable.params.is_empty() {
            Vec::new()
        } else {
            callable
                .params
                .into_iter()
                .map(|param| param.type_name)
                .collect()
        };
        if callable.kind == CallableKind::Macro {
            callable.name.push('!');
        }
        let callable_name_sym = intern_or_seed(&mut chunk.interner, seed, &callable.name);
        chunk.callable_name_entries.push((callable_name_sym, cid));
        file_callables.push(cid);
        let owner_short_range = if let Some((owner_sym, owner_short_sym, range)) = owner_info {
            chunk
                .callable_owner_method_entries
                .push((owner_sym, callable_name_sym, cid));
            chunk
                .callable_name_owner_short_entries
                .push((callable_name_sym, owner_short_sym, cid));
            range
        } else {
            (0, 0)
        };
        let is_declaration =
            !callable.has_body && !callable.is_overload_signature && callable.owner_type.is_some();
        chunk.callables.push(IndexedCallable {
            id: cid,
            file_id,
            name: callable.name,
            qualified_name,
            kind: callable.kind,
            owner_type: callable.owner_type,
            type_params: callable.type_params,
            param_types,
            return_types: callable.return_types,
            is_test: callable_is_test,
            is_property: callable.is_property,
            is_static: callable.is_static,
            consumes_self: callable.consumes_self,
            owner_is_ref: callable.owner_is_ref,
            is_c_exported: callable.is_c_exported,
            c_abi_export: callable.c_abi_export,
            visibility: callable.visibility,
            is_variadic: callable.is_variadic,
            optional_params: callable.optional_params,
            param_labels: callable.param_labels,
            is_final: callable.is_final,
            is_virtual: callable.is_virtual,
            has_body: callable.has_body,
            is_declaration,
            implements: callable.implements,
            returned_values: callable.returned_values,
            is_initializer: callable.is_initializer,
            superseded_at: callable.superseded_at,
            span: callable.span,
            owner_short_range,
        });
        local_to_global.push(Some(cid));
    }
    chunk.callables_by_file.push(file_callables);
    local_to_global
}

/// Prepares one file's bindings into `chunk` using precomputed `binding_start`.
fn prepare_file_bindings(
    chunk: &mut PreparedChunk,
    file_id: FileId,
    binding_start: usize,
    local_to_global: &[Option<CallableId>],
    bindings: Vec<hir::Binding>,
    seed: Option<&StringInterner>,
) {
    if bindings.is_empty() {
        chunk.bindings_by_file_name.push(HashMap::default());
        return;
    }
    let mut file_bindings: HashMap<String, Vec<usize>> = HashMap::with_capacity_and_hasher(
        (bindings.len() >> 1_u32).max(1),
        FxBuildHasher::default(),
    );
    let mut next_binding_idx = binding_start;
    for binding in bindings {
        let enclosing = match binding.enclosing_callable {
            Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                Some(cid) => Some(cid),
                None => continue,
            },
            None => None,
        };
        let binding_idx = next_binding_idx;
        next_binding_idx = next_binding_idx.saturating_add(1);
        push_str_map_val(&mut file_bindings, binding.name.as_str(), binding_idx);
        if enclosing.is_none() {
            let binding_sym = intern_or_seed(&mut chunk.interner, seed, &binding.name);
            chunk
                .global_binding_entries
                .push((binding_sym, binding_idx));
        }
        let extra = (!binding.exclusive_with.is_empty()
            || binding.arm.is_some()
            || !binding.bounds.is_empty())
        .then(|| {
            Box::new(IndexedBindingExtra {
                exclusive_with: binding.exclusive_with,
                arm: binding.arm,
                bounds: binding.bounds,
            })
        });
        chunk.bindings.push(IndexedBinding {
            idx: u32::try_from(binding_idx).unwrap_or(u32::MAX),
            file_id,
            enclosing_callable: enclosing,
            name: binding.name,
            source: binding.source,
            scope_span: binding.scope_span,
            span: binding.span,
            possible: binding.possible,
            extra,
        });
    }
    chunk.bindings_by_file_name.push(file_bindings);
}

/// Prepares one file's call sites into `chunk` using precomputed `call_start`, pre-sorting
/// per-file `(start_byte, call_idx)` entries on the worker thread.
fn prepare_file_calls(
    chunk: &mut PreparedChunk,
    file_id: FileId,
    call_start: usize,
    local_to_global: &[Option<CallableId>],
    calls: Vec<hir::CallSite>,
) {
    if calls.is_empty() {
        chunk.calls_by_start.push(Vec::new());
        return;
    }
    let mut file_call_starts: Vec<(u32, usize)> = Vec::with_capacity(calls.len());
    let mut sorted = true;
    let mut next_call_idx = call_start;
    for call in calls {
        let enclosing = match call.enclosing_callable {
            Some(local_idx) => match local_to_global.get(local_idx).copied().flatten() {
                Some(cid) => Some(cid),
                None => continue,
            },
            None => None,
        };
        let start = call.span.start_byte;
        let call_idx = next_call_idx;
        next_call_idx = next_call_idx.saturating_add(1);
        if sorted
            && let Some(&(last_start, _)) = file_call_starts.last()
            && start < last_start
        {
            file_call_starts.push((start, call_idx));
            let mut pos = file_call_starts.len().saturating_sub(1);
            let limit = pos.saturating_sub(16);
            while pos > limit {
                let prev = pos.saturating_sub(1);
                if file_call_starts
                    .get(prev)
                    .is_some_and(|&(prev_start, _)| prev_start > start)
                {
                    file_call_starts.swap(prev, pos);
                    pos = prev;
                } else {
                    break;
                }
            }
            if pos > 0
                && file_call_starts
                    .get(pos.saturating_sub(1))
                    .is_some_and(|&(prev_start, _)| prev_start > start)
            {
                sorted = false;
            }
        } else {
            file_call_starts.push((start, call_idx));
        }
        let mut callee = call.callee;
        if call.macro_invocation && !callee.ends_with('!') {
            callee.push('!');
        }
        let has_extra = !call.type_args.is_empty()
            || !call.callback_args.is_empty()
            || call.arg_labels.is_some()
            || !call.arg_types.is_empty()
            || !call.outer_receivers.is_empty()
            || call.contextual_arg.is_some()
            || call.via_trait.is_some();
        let extra = has_extra.then(|| {
            Box::new(IndexedCallExtra {
                type_args: call.type_args,
                callback_args: call.callback_args,
                arg_labels: call.arg_labels,
                arg_types: call.arg_types,
                outer_receivers: call.outer_receivers,
                contextual_arg: call.contextual_arg,
                via_trait: call.via_trait,
            })
        });
        chunk.calls.push(IndexedCall {
            file_id,
            enclosing_callable: enclosing,
            qualifier: call.qualifier,
            callee,
            is_property_access: call.is_property_access,
            arg_count: call.arg_count,
            qualifier_is_path: call.qualifier_is_path,
            non_virtual: call.non_virtual,
            constructs_this_class: call.constructs_this_class,
            function_reference: call.function_reference,
            runs_initializer: call.runs_initializer,
            receiver_is_ref: call.receiver_is_ref,
            is_field_call: call.is_field_call,
            span: call.span,
            extra,
        });
    }
    if !sorted {
        file_call_starts.sort_unstable();
    }
    chunk.calls_by_start.push(file_call_starts);
}

/// Mapping from chunk-local symbol IDs to global [`SymId`]s.
enum ChunkSymMap {
    /// Dense table mapping every chunk-local `SymId` to its merged global `SymId`.
    Dense(Vec<SymId>),
    /// Seeded mode: IDs without [`SEEDED_EXTRA_SYM_BIT`] are already global; flagged IDs index
    /// into `extra`.
    Seeded(Vec<SymId>),
}

/// Remaps a chunk-local [`SymId`] via a dense slice table.
#[inline]
fn remap_dense_sym(sym_map: &[SymId], local: SymId) -> SymId {
    sym_map.get(local.idx()).copied().unwrap_or(SymId::INVALID)
}

/// Remaps a chunk-local [`SymId`] into the merged workspace [`SymId`].
#[inline]
fn remap_sym(sym_map: &ChunkSymMap, local: SymId) -> SymId {
    match sym_map {
        ChunkSymMap::Dense(map) => remap_dense_sym(map, local),
        ChunkSymMap::Seeded(extra) => {
            if (local.0 & SEEDED_EXTRA_SYM_BIT) == 0 {
                local
            } else {
                let idx = usize::try_from(local.0 & !SEEDED_EXTRA_SYM_BIT).unwrap_or(usize::MAX);
                extra.get(idx).copied().unwrap_or(SymId::INVALID)
            }
        }
    }
}

/// Inserts `val` into `map[key]`, allocating capacity 1 for newly created buckets.
#[inline]
fn push_map_val<K, V>(map: &mut HashMap<K, Vec<V>>, key: K, val: V)
where
    K: Eq + Hash,
{
    match map.entry(key) {
        Entry::Occupied(mut occ) => occ.get_mut().push(val),
        Entry::Vacant(vac) => {
            let _: &mut Vec<V> = vac.insert(vec![val]);
        }
    }
}

/// Builds [`Workspace::callables_by_owner_method`] in exact chunk/callable order.
fn build_owner_method_map(
    chunks: &[PreparedChunk],
    sym_maps: &[ChunkSymMap],
    callable_count: usize,
) -> HashMap<(SymId, SymId), Vec<CallableId>> {
    let mut map: HashMap<(SymId, SymId), Vec<CallableId>> =
        HashMap::with_capacity_and_hasher(callable_count, FxBuildHasher::default());
    for (chunk, sym_map) in chunks.iter().zip(sym_maps) {
        for &(owner_local, name_local, cid) in &chunk.callable_owner_method_entries {
            let key = (
                remap_sym(sym_map, owner_local),
                remap_sym(sym_map, name_local),
            );
            push_map_val(&mut map, key, cid);
        }
    }
    map
}

/// Builds [`Workspace::callables_by_name_owner_short`] in exact chunk/callable order.
fn build_name_owner_short_map(
    chunks: &[PreparedChunk],
    sym_maps: &[ChunkSymMap],
    callable_count: usize,
) -> HashMap<(SymId, SymId), Vec<CallableId>> {
    let mut map: HashMap<(SymId, SymId), Vec<CallableId>> =
        HashMap::with_capacity_and_hasher(callable_count, FxBuildHasher::default());
    for (chunk, sym_map) in chunks.iter().zip(sym_maps) {
        for &(name_local, owner_short_local, cid) in &chunk.callable_name_owner_short_entries {
            let key = (
                remap_sym(sym_map, name_local),
                remap_sym(sym_map, owner_short_local),
            );
            push_map_val(&mut map, key, cid);
        }
    }
    map
}

/// Builds [`Workspace::callables_by_name`] in exact chunk/declaration order.
fn build_callables_by_name_map(
    chunks: &[PreparedChunk],
    sym_maps: &[ChunkSymMap],
    callable_count: usize,
) -> HashMap<SymId, Vec<CallableId>> {
    let mut map: HashMap<SymId, Vec<CallableId>> =
        HashMap::with_capacity_and_hasher(callable_count >> 1_u32, FxBuildHasher::default());
    for (chunk, sym_map) in chunks.iter().zip(sym_maps) {
        for &(local, cid) in &chunk.callable_name_entries {
            push_map_val(&mut map, remap_sym(sym_map, local), cid);
        }
    }
    map
}

/// Builds [`Workspace::types_by_name`] in exact chunk/declaration order.
fn build_types_by_name_map(
    chunks: &[PreparedChunk],
    sym_maps: &[ChunkSymMap],
    type_count: usize,
) -> HashMap<SymId, Vec<TypeId>> {
    let mut map: HashMap<SymId, Vec<TypeId>> =
        HashMap::with_capacity_and_hasher(type_count, FxBuildHasher::default());
    for (chunk, sym_map) in chunks.iter().zip(sym_maps) {
        for &(local, tid) in &chunk.type_name_entries {
            push_map_val(&mut map, remap_sym(sym_map, local), tid);
        }
    }
    map
}

/// Builds [`Workspace::types_by_short_name`] in exact chunk/declaration order.
fn build_types_by_short_name_map(
    chunks: &[PreparedChunk],
    sym_maps: &[ChunkSymMap],
    type_count: usize,
) -> HashMap<SymId, Vec<TypeId>> {
    let mut map: HashMap<SymId, Vec<TypeId>> =
        HashMap::with_capacity_and_hasher(type_count, FxBuildHasher::default());
    for (chunk, sym_map) in chunks.iter().zip(sym_maps) {
        for &(local, tid) in &chunk.type_short_entries {
            push_map_val(&mut map, remap_sym(sym_map, local), tid);
        }
    }
    map
}

/// Builds [`Workspace::globals_by_name`] in exact chunk/declaration order.
fn build_globals_by_name_map(
    chunks: &[PreparedChunk],
    sym_maps: &[ChunkSymMap],
    binding_count: usize,
) -> HashMap<SymId, Vec<usize>> {
    let mut map: HashMap<SymId, Vec<usize>> =
        HashMap::with_capacity_and_hasher(binding_count >> 3_u32, FxBuildHasher::default());
    for (chunk, sym_map) in chunks.iter().zip(sym_maps) {
        for &(local, bidx) in &chunk.global_binding_entries {
            push_map_val(&mut map, remap_sym(sym_map, local), bidx);
        }
    }
    map
}

/// Builds [`Workspace::files_by_path`] and [`Workspace::files_by_stem`] in exact file order.
fn build_file_path_and_stem_maps(
    chunks: &[PreparedChunk],
    file_count: usize,
) -> (HashMap<String, FileId>, HashMap<String, Vec<FileId>>) {
    let mut files_by_path: HashMap<String, FileId> =
        HashMap::with_capacity_and_hasher(file_count, FxBuildHasher::default());
    let mut files_by_stem: HashMap<String, Vec<FileId>> =
        HashMap::with_capacity_and_hasher(file_count, FxBuildHasher::default());
    for chunk in chunks {
        for file in &chunk.files {
            let _: Option<FileId> = files_by_path.insert(file.rel_path.clone(), file.id);
            push_str_map_val(&mut files_by_stem, file_stem(&file.rel_path), file.id);
        }
    }
    (files_by_path, files_by_stem)
}

/// Builds directory-keyed file and callable maps (`files_by_dir`, `indexed_dirs`,
/// `callables_by_dir`) in exact file order.
fn build_dir_file_and_callable_maps(chunks: &[PreparedChunk], dir_est: usize) -> DirFileMaps {
    let mut files_by_dir: HashMap<String, Vec<FileId>> =
        HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
    let mut indexed_dirs: HashSet<String> =
        HashSet::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
    let mut callables_by_dir: HashMap<String, Vec<CallableId>> =
        HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
    for chunk in chunks {
        for ((file, file_types), file_callables) in chunk
            .files
            .iter()
            .zip(&chunk.types_by_file)
            .zip(&chunk.callables_by_file)
        {
            if !indexed_dirs.contains(file.dir_path.as_str()) {
                let _: bool = indexed_dirs.insert(file.dir_path.clone());
            }
            push_str_map_val(&mut files_by_dir, file.dir_path.as_str(), file.id);
            if !file_types.is_empty()
                && !file.module.is_empty()
                && file.module != file.dir_path
                && !indexed_dirs.contains(file.module.as_str())
            {
                let _: bool = indexed_dirs.insert(file.module.clone());
            }
            if !file_callables.is_empty() {
                extend_str_map_slice(
                    &mut callables_by_dir,
                    file.dir_path.as_str(),
                    file_callables,
                );
            }
        }
    }
    (files_by_dir, indexed_dirs, callables_by_dir)
}

/// Builds directory-keyed type maps (`types_by_dir`, `types_by_dir_short`) and merged
/// `source_roots` in exact file/type order.
fn build_dir_type_maps(
    chunks: &[PreparedChunk],
    sym_maps: &[ChunkSymMap],
    dir_est: usize,
) -> DirTypeMaps {
    let mut types_by_dir: HashMap<String, Vec<TypeId>> =
        HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
    let mut types_by_dir_short: HashMap<String, HashMap<SymId, Vec<TypeId>>> =
        HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
    let mut source_roots: BTreeSet<String> = BTreeSet::new();
    for (chunk, sym_map) in chunks.iter().zip(sym_maps) {
        for root in &chunk.source_roots {
            if !source_roots.contains(root.as_str()) {
                let _: bool = source_roots.insert(root.clone());
            }
        }
        let mut short_cursor = 0_usize;
        for (file, file_types) in chunk.files.iter().zip(&chunk.types_by_file) {
            let count = file_types.len();
            if count == 0 {
                continue;
            }
            let short_end = short_cursor.saturating_add(count);
            let file_short_entries = chunk
                .type_short_entries
                .get(short_cursor..short_end)
                .unwrap_or(&[]);
            short_cursor = short_end;
            extend_str_map_slice(&mut types_by_dir, file.dir_path.as_str(), file_types);
            extend_dir_short_entries(
                &mut types_by_dir_short,
                file.dir_path.as_str(),
                file_short_entries,
                sym_map,
            );
            if !file.module.is_empty() && file.module != file.dir_path {
                extend_dir_short_entries(
                    &mut types_by_dir_short,
                    file.module.as_str(),
                    file_short_entries,
                    sym_map,
                );
            }
        }
    }
    (types_by_dir, types_by_dir_short, source_roots)
}

/// Appends one file's remapped short-name type entries into `types_by_dir_short[key]`.
fn extend_dir_short_entries(
    types_by_dir_short: &mut HashMap<String, HashMap<SymId, Vec<TypeId>>>,
    key: &str,
    entries: &[(SymId, TypeId)],
    sym_map: &ChunkSymMap,
) {
    if !types_by_dir_short.contains_key(key) {
        drop(types_by_dir_short.insert(key.to_owned(), HashMap::default()));
    }
    if let Some(target) = types_by_dir_short.get_mut(key) {
        for &(local_sym, tid) in entries {
            push_map_val(target, remap_sym(sym_map, local_sym), tid);
        }
    }
}

/// Builds per-file `types_by_file_short` maps directly with global [`SymId`]s in parallel across
/// chunks, eliminating intermediate chunk-local maps and `Vec<TypeId>` clones.
fn build_types_by_file_short_parallel(
    chunks: &[PreparedChunk],
    sym_maps: &[ChunkSymMap],
    file_count: usize,
) -> Vec<HashMap<SymId, Vec<TypeId>>> {
    let chunk_parts: Vec<Vec<HashMap<SymId, Vec<TypeId>>>> = thread::scope(|scope| {
        #[expect(
            clippy::needless_collect,
            reason = "must spawn all worker threads before joining any of them"
        )]
        let handles: Vec<_> = chunks
            .iter()
            .zip(sym_maps)
            .map(|(chunk, sym_map)| {
                scope.spawn(move || {
                    let mut out = Vec::with_capacity(chunk.types_by_file.len());
                    let mut short_cursor = 0_usize;
                    for file_types in &chunk.types_by_file {
                        let count = file_types.len();
                        if count == 0 {
                            out.push(HashMap::default());
                            continue;
                        }
                        let short_end = short_cursor.saturating_add(count);
                        let entries = chunk
                            .type_short_entries
                            .get(short_cursor..short_end)
                            .unwrap_or(&[]);
                        short_cursor = short_end;
                        let mut file_map: HashMap<SymId, Vec<TypeId>> =
                            HashMap::with_capacity_and_hasher(count, FxBuildHasher::default());
                        for &(local_sym, tid) in entries {
                            push_map_val(&mut file_map, remap_sym(sym_map, local_sym), tid);
                        }
                        out.push(file_map);
                    }
                    out
                })
            })
            .collect();
        handles
            .into_iter()
            .filter_map(|handle| handle.join().ok())
            .collect()
    });
    concat_vecs(chunk_parts, file_count)
}

/// Pushes `val` into `map[key]` without allocating a `String` key when `key` is already present.
fn push_str_map_val<T>(map: &mut HashMap<String, Vec<T>>, key: &str, val: T) {
    if let Some(list) = map.get_mut(key) {
        list.push(val);
    } else {
        drop(map.insert(key.to_owned(), vec![val]));
    }
}

/// Appends `vals` to `map[key]` without allocating a `String` key when `key` is already present.
fn extend_str_map_slice<T>(map: &mut HashMap<String, Vec<T>>, key: &str, vals: &[T])
where
    T: Copy,
{
    if let Some(list) = map.get_mut(key) {
        list.extend_from_slice(vals);
    } else {
        drop(map.insert(key.to_owned(), vals.to_vec()));
    }
}

/// Concatenates a pre-built qualified-name `prefix` and `name` with exact capacity.
#[inline]
fn join_qname(prefix: &str, name: &str) -> String {
    let mut out = String::with_capacity(prefix.len().saturating_add(name.len()));
    out.push_str(prefix);
    out.push_str(name);
    out
}

/// Updates a `#<line>` or `#<line>#<idx>` disambiguation suffix on `qualified_name` when a
/// body-only edit shifts a declaration's `start_line`.
fn update_disambiguated_line(
    qualified_name: &mut String,
    old_line: u32,
    new_line: u32,
    idx: usize,
) {
    let double_suffix = format!("#{old_line}#{idx}");
    if let Some(prefix) = qualified_name.strip_suffix(&double_suffix) {
        *qualified_name = format!("{prefix}#{new_line}#{idx}");
        return;
    }
    let single_suffix = format!("#{old_line}");
    if let Some(prefix) = qualified_name.strip_suffix(&single_suffix) {
        *qualified_name = format!("{prefix}#{new_line}");
    }
}

/// Each local name of `imports` mapped to its first non-glob import.
#[must_use]
pub fn first_import_by_name(imports: &[hir::Import]) -> HashMap<String, usize> {
    if imports.is_empty() {
        return HashMap::default();
    }
    let mut by_name: HashMap<String, usize> =
        HashMap::with_capacity_and_hasher(imports.len(), FxBuildHasher::default());
    for (idx, import) in imports.iter().enumerate() {
        if !import.is_glob {
            let local = import_local_name(import);
            if !by_name.contains_key(local) {
                let _: Option<usize> = by_name.insert(local.to_owned(), idx);
            }
        }
    }
    by_name
}

/// The [`Workspace::generated_types`] language key of `language`'s generated names that play
/// `role`: the language itself for [`hir::GeneratedRole::Type`] (every name is indexed under
/// it), else `language#role` (`go#server`), under which only the names of that role are
/// indexed again.
fn generated_role_key(language: &str, role: hir::GeneratedRole) -> String {
    let suffix = match role {
        hir::GeneratedRole::Type => return language.to_owned(),
        hir::GeneratedRole::Client => "client",
        hir::GeneratedRole::Server => "server",
        hir::GeneratedRole::ServerInterface => "server_interface",
        hir::GeneratedRole::Function => "function",
        hir::GeneratedRole::Registrar => "registrar",
        hir::GeneratedRole::Descriptor => "descriptor",
    };
    format!("{language}#{suffix}")
}

/// The last segment of a generated name.
///
/// `FooBlockingStub` for the Java key `pkg/FooGrpc$FooBlockingStub`, `Stub` for C++
/// `pkg::Foo::Stub`: what a reference to it is called once resolved, and the key of its
/// [`GeneratedExtras::returns`].
#[must_use]
pub fn generated_face(name: &str) -> &str {
    let cleaned = strip_type_wrappers(name);
    cleaned
        .rsplit(['.', ':', '$', '/'])
        .next()
        .map_or(cleaned, str::trim)
}

/// The [`Workspace::generated_types`] module key of the generated code of the proto file at
/// `rel_path` for `language`, whatever import path a build file binds to it
/// ([`GeneratedExtras::module_aliases`]).
fn generated_file_module(language: &str, rel_path: &str) -> String {
    format!("#file:{language}:{rel_path}")
}

/// Normalizes a generated module path for comparison (`.`, `::` and `/` alike).
fn normalize_generated_module(module: &str) -> String {
    module
        .trim()
        .trim_matches('"')
        .replace("::", "/")
        .replace('.', "/")
        .trim_matches('/')
        .to_owned()
}

/// Normalizes a generated type name for comparison (`$`, `::` and `.` alike).
fn normalize_generated_name(name: &str) -> String {
    name.trim().replace("::", ".").replace('$', ".")
}

/// Returns the last segment of a (possibly nested) type name.
#[must_use]
pub fn short_type_name(name: &str) -> &str {
    name.as_bytes()
        .iter()
        .rposition(|&byte| matches!(byte, b'.' | b':' | b'$'))
        .and_then(|pos| name.get(pos.saturating_add(1)..))
        .unwrap_or(name)
}

/// Returns a path's file name without its extension (`"a/b/params.py"` -> `"params"`).
fn file_stem(rel_path: &str) -> &str {
    let name = rel_path.rsplit('/').next().unwrap_or(rel_path);
    name.split_once('.').map_or(name, |(stem, _)| stem)
}

/// Returns a path without the extension of its file name (`"a/b.py"` -> `"a/b"`).
fn strip_extension(rel_path: &str) -> &str {
    let name_start = rel_path.rfind('/').map_or(0, |pos| pos.saturating_add(1));
    rel_path
        .get(name_start..)
        .and_then(|name| name.find('.'))
        .map_or(rel_path, |dot| {
            rel_path
                .get(..name_start.saturating_add(dot))
                .unwrap_or(rel_path)
        })
}

/// Wraps a candidate list as [`TypeLookup::Found`] or [`TypeLookup::NotFound`].
fn found_or_none(ids: Vec<TypeId>) -> TypeLookup {
    if ids.is_empty() {
        TypeLookup::NotFound
    } else {
        TypeLookup::Found(ids)
    }
}

/// Appends an interface requirement unless one with the same method name is already present.
fn push_requirement(out: &mut Vec<(FileId, MethodSig)>, file_id: FileId, sig: MethodSig) {
    if !out.iter().any(|(_, existing)| existing.name == sig.name) {
        out.push((file_id, sig));
    }
}

/// Returns the name an import binds in the importing file: its alias, else its symbol, else
/// the last path segment (e.g. `"util"` for `"example.com/app/util"`).
#[must_use]
pub fn import_local_name(import: &hir::Import) -> &str {
    import
        .alias
        .as_deref()
        .or(import.symbol.as_deref())
        .unwrap_or_else(|| {
            import
                .path
                .as_bytes()
                .iter()
                .rposition(|&byte| matches!(byte, b'/' | b'.' | b':'))
                .and_then(|pos| import.path.get(pos.saturating_add(1)..))
                .unwrap_or(import.path.as_str())
        })
}

/// Returns the name part of a generic parameter entry (`"T"` for `"T Item"` or `"T: Item"`).
#[must_use]
pub fn type_param_name(entry: &str) -> &str {
    entry.split([' ', ':', '\t']).next().unwrap_or(entry).trim()
}

/// Returns the constraint part of a generic parameter entry (`Some("Item")` for `"T Item"` or
/// `"T: Item"`), ignoring the universal constraints `any` / `interface{}` / `comparable`.
#[must_use]
pub fn type_param_constraint(entry: &str) -> Option<&str> {
    let name = type_param_name(entry);
    let rest = entry
        .trim()
        .get(name.len()..)?
        .trim_start_matches([' ', '\t', ':'])
        .trim();
    let bound = rest
        .strip_prefix("extends")
        .filter(|after| after.starts_with(char::is_whitespace))
        .map_or(rest, str::trim);
    if bound.is_empty() || matches!(bound, "any" | "interface{}" | "comparable") {
        return None;
    }
    Some(bound)
}

/// Fast-path `str::trim()` that skips UTF-8 whitespace scanning when both ends are printable ASCII.
#[inline]
fn trim_fast(text: &str) -> &str {
    let bytes = text.as_bytes();
    let (Some(&first), Some(&last)) = (bytes.first(), bytes.last()) else {
        return text;
    };
    if first > b' ' && first < 0x80 && last > b' ' && last < 0x80 {
        return text;
    }
    text.trim()
}

/// Finds the first byte offset of `b'['` or `b'<'` in `bytes` using 8-byte SWAR chunks.
#[inline]
#[expect(
    clippy::little_endian_bytes,
    reason = "SWAR byte scan uses trailing_zeros on little-endian 64-bit words"
)]
fn find_bracket_or_angle(bytes: &[u8]) -> Option<usize> {
    const LO: u64 = 0x0101_0101_0101_0101;
    const HI: u64 = 0x8080_8080_8080_8080;
    const OPEN_BRACKET: u64 = u64::from_le_bytes([b'['; 8]);
    const OPEN_ANGLE: u64 = u64::from_le_bytes([b'<'; 8]);
    let (chunks, rem) = bytes.as_chunks::<8>();
    let mut offset = 0_usize;
    for &arr in chunks {
        let word = u64::from_le_bytes(arr);
        let x1 = word ^ OPEN_BRACKET;
        let m1 = x1.wrapping_sub(LO) & !x1 & HI;
        let x2 = word ^ OPEN_ANGLE;
        let m2 = x2.wrapping_sub(LO) & !x2 & HI;
        let mask = m1 | m2;
        if mask != 0 {
            let shift = mask.trailing_zeros() >> 3_u32;
            return Some(offset.saturating_add(usize::try_from(shift).unwrap_or(0)));
        }
        offset = offset.saturating_add(8);
    }
    rem.iter()
        .position(|&byte| byte == b'[' || byte == b'<')
        .map(|pos| offset.saturating_add(pos))
}

/// Strips pointer/reference/slice/map prefixes and generic argument brackets from `raw`
/// without allocating, matching `clean_type_path` / `normalize_type_name` prefix stripping.
#[inline]
fn strip_type_wrappers(raw: &str) -> &str {
    let mut trimmed = trim_fast(raw);
    let bytes = trimmed.as_bytes();
    if let Some(&first) = bytes.first() {
        if first == b'm'
            && bytes.starts_with(b"map[")
            && let Some(rest) = trimmed.get(4..)
            && let Some(close) = rest.as_bytes().iter().position(|&byte| byte == b']')
            && let Some(val_ty) = rest.get(close.saturating_add(1)..)
        {
            trimmed = trim_fast(val_ty);
        }
        let b2 = trimmed.as_bytes();
        if let Some(&f2) = b2.first()
            && (matches!(f2, b'*' | b'&' | b'[') || b2.starts_with(b"mut "))
        {
            trimmed = trim_fast(
                trimmed
                    .trim_start_matches(['*', '&'])
                    .trim_start_matches("mut ")
                    .trim_start_matches("[]")
                    .trim_start_matches(['*', '&']),
            );
        }
    }
    if let Some(bracket) = find_bracket_or_angle(trimmed.as_bytes())
        && let Some(before) = trimmed.get(..bracket)
    {
        return trim_fast(before);
    }
    trimmed
}

/// Strips pointer/reference/slice/map prefixes and generic argument brackets from `raw`
/// without allocating, producing a canonical key for [`LOOKUP_TYPE_MEMO`].
#[inline]
fn normalize_lookup_key(raw: &str) -> &str {
    strip_type_wrappers(raw)
}

/// Cleans an already wrapper-stripped type expression ([`strip_type_wrappers`]) down to its
/// (possibly dotted) path.
#[inline]
fn clean_stripped_type_path(without_generics: &str) -> Cow<'_, str> {
    if without_generics.contains("::") {
        Cow::Owned(
            without_generics
                .replace("::", ".")
                .trim_matches(['.', ':'])
                .to_owned(),
        )
    } else if matches!(without_generics.as_bytes().first(), Some(b'.' | b':'))
        || matches!(without_generics.as_bytes().last(), Some(b'.' | b':'))
    {
        Cow::Borrowed(without_generics.trim_matches(['.', ':']))
    } else {
        Cow::Borrowed(without_generics)
    }
}

/// Cleans a raw type expression down to its (possibly dotted) path.
///
/// Drops pointers, references, slices, map keys and generic arguments, and turns `::` into
/// `.` (e.g. `"*pkg.Server[T]"` -> `"pkg.Server"`, `"map[K]*a::B"` -> `"a.B"`).
#[must_use]
pub fn clean_type_path(raw: &str) -> Cow<'_, str> {
    clean_stripped_type_path(strip_type_wrappers(raw))
}

/// A Go type expression as text for type identity when neither side names a workspace
/// declaration.
///
/// Whitespace is canonicalized (one space only between two word characters, as in
/// `chan T`), package qualifiers dropped (`*sync.Mutex` and `*Mutex` compare equal; the
/// declared-type comparison catches real package mismatches), and predeclared aliases unified
/// (`byte` = `uint8`, `rune` = `int32`, `interface{}` = `any`). Every type constructor is kept:
/// `*T`, `[]T`, `[N]T`, `...T`, `map[K]V`, `chan T`, `func(..)`, so `*int` and `int`,
/// `[]string` and `string`, `...any` and `[]any` all differ, as Go's identical-types rule
/// requires.
#[must_use]
pub fn go_type_identity_text(raw: &str) -> String {
    let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
    let mut out = String::with_capacity(raw.len());
    let mut word = String::new();
    let mut pending_space = false;
    let flush = |pending: &mut String, text: &mut String| {
        match pending.as_str() {
            "byte" => text.push_str("uint8"),
            "rune" => text.push_str("int32"),
            other => text.push_str(other),
        }
        pending.clear();
    };
    let mut chars = raw.trim().chars().peekable();
    while let Some(ch) = chars.next() {
        if ch.is_whitespace() {
            flush(&mut word, &mut out);
            pending_space = true;
            continue;
        }
        if is_word(ch) {
            if word.is_empty() {
                if pending_space && out.chars().next_back().is_some_and(is_word) {
                    out.push(' ');
                }
                pending_space = false;
            }
            word.push(ch);
            continue;
        }
        pending_space = false;
        if ch == '.'
            && !word.is_empty()
            && chars
                .peek()
                .is_some_and(|next| next.is_alphabetic() || *next == '_')
        {
            // `pkg.Name`: drop the qualifier.
            word.clear();
            continue;
        }
        flush(&mut word, &mut out);
        out.push(ch);
    }
    flush(&mut word, &mut out);
    if out.contains("interface{}") {
        out = out.replace("interface{}", "any");
    }
    out
}

/// Normalizes a raw type string (e.g. `"*pkg.Server[T]"` -> `"Server"`, `"map[K]*Flag"` -> `"Flag"`).
#[must_use]
pub fn normalize_type_name(raw: &str) -> &str {
    let without_generics = strip_type_wrappers(raw);
    if let Some(sep) = without_generics
        .as_bytes()
        .iter()
        .rposition(|&byte| byte == b'.' || byte == b':')
        && let Some(tail) = without_generics.get(sep.saturating_add(1)..)
    {
        return trim_fast(tail);
    }
    without_generics
}

/// The byte range of `part`, a subslice of `whole`, within `whole`.
fn substr_range(whole: &str, part: &str) -> (u32, u32) {
    let start = part.as_ptr().addr().saturating_sub(whole.as_ptr().addr());
    let end = start.saturating_add(part.len());
    (
        u32::try_from(start).unwrap_or(u32::MAX),
        u32::try_from(end).unwrap_or(u32::MAX),
    )
}

/// Joins a repo-relative directory (`""` for root) and a relative tail path.
fn join_rel(base: &str, tail: &str) -> String {
    if base.is_empty() {
        tail.to_owned()
    } else {
        format!("{base}/{tail}")
    }
}

/// Joins a repo-relative directory and a relative path that may step with `.` and `..`
/// (`examples/demo` + `../lib` -> `examples/lib`); `None` for an absolute path or one that
/// leaves the workspace.
fn join_normalized(base: &str, tail: &str) -> Option<String> {
    if tail.starts_with('/') {
        return None;
    }
    let mut parts: Vec<&str> = base.split('/').filter(|part| !part.is_empty()).collect();
    for part in tail.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                let _: &str = parts.pop()?;
            }
            name => parts.push(name),
        }
    }
    Some(parts.join("/"))
}

/// Whether a file named `name` is a Bazel build file written for another repository (the
/// `build_file` of a repository rule: `zlib.BUILD`, `BUILD.zlib`, `zlib.BUILD.bazel`): its
/// `//` and package-relative labels name that repository's files, never the workspace's.
fn is_bazel_overlay_name(name: &str) -> bool {
    !matches!(name, "BUILD" | "BUILD.bazel")
        && (name.starts_with("BUILD.")
            || name
                .strip_suffix(".BUILD")
                .or_else(|| name.strip_suffix(".BUILD.bazel"))
                .is_some())
}

/// Returns `true` when `rel_path` is the Rust module file for module segment `seg`
/// (`.../seg.rs`, `.../seg/mod.rs`, `seg.rs`, or `seg/mod.rs`).
fn path_matches_module(rel_path: &str, seg: &str) -> bool {
    let stem = strip_extension(rel_path);
    let mut parts = stem.rsplit('/');
    match parts.next() {
        Some("mod") => parts.next() == Some(seg),
        Some(name) => name == seg,
        None => false,
    }
}

/// Splits `a, map[K]V, func(x, y) z` on commas that are not nested in brackets.
#[must_use]
pub fn split_top_level_commas(list: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0_usize;
    let mut start = 0_usize;
    for (pos, ch) in list.char_indices() {
        match ch {
            '(' | '[' | '{' | '<' => depth = depth.saturating_add(1),
            ')' | ']' | '}' | '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(list.get(start..pos).unwrap_or_default().trim());
                start = pos.saturating_add(1);
            }
            _ => {}
        }
    }
    let tail = list.get(start..).unwrap_or_default().trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

/// Slice ranges for one file inside a [`PrePreparedBatch`]'s flat [`PreparedChunk`] tables.
#[derive(Debug, Clone, Copy)]
struct PrePreparedFileRanges {
    /// Range in `chunk.types`, `chunk.dotted_type_names`, `chunk.type_name_entries`,
    /// `chunk.type_short_entries`.
    types: (u32, u32),
    /// Range in `chunk.callables` and `chunk.callable_name_entries`.
    callables: (u32, u32),
    /// Range in `chunk.callable_owner_method_entries`.
    callable_owner_method: (u32, u32),
    /// Range in `chunk.callable_name_owner_short_entries`.
    callable_name_owner_short: (u32, u32),
    /// Range in `chunk.bindings`.
    bindings: (u32, u32),
    /// Range in `chunk.global_binding_entries`.
    global_bindings: (u32, u32),
    /// Range in `chunk.calls`.
    calls: (u32, u32),
    /// Range in `chunk.evidence`.
    evidence: (u32, u32),
    /// Range in `chunk.trait_impls`.
    trait_impls: (u32, u32),
    /// Range in `chunk.unconstrained_blankets`.
    unconstrained_blankets: (u32, u32),
    /// Range in `chunk.stdlib_blankets`.
    stdlib_blankets: (u32, u32),
    /// Range in `chunk.generated`.
    generated: (u32, u32),
}

/// Widens a `u32` index/offset to `usize`.
#[inline]
fn u32_idx(val: u32) -> usize {
    usize::try_from(val).unwrap_or(usize::MAX)
}

/// Converts a `(start, end)` `u32` pair into a `usize` range.
#[inline]
fn u32_range(bounds: (u32, u32)) -> Range<usize> {
    u32_idx(bounds.0)..u32_idx(bounds.1)
}

/// Converts `usize` to `u32` saturating at `u32::MAX`.
#[inline]
fn to_u32(val: usize) -> u32 {
    u32::try_from(val).unwrap_or(u32::MAX)
}

/// Per-worker Phase-2 accumulator that pre-prepares [`ExtractedFile`]s into flat [`PreparedChunk`]
/// tables and a worker-local [`StringInterner`] while each file's HIR is still hot in cache.
pub struct PrePreparedBatch {
    /// Flat per-worker prepared tables with 0-based per-file IDs (relocated in Phase 3).
    chunk: PreparedChunk,
    /// Per-file slice bounds into `chunk`, parallel to `chunk.files`.
    file_ranges: Vec<PrePreparedFileRanges>,
}

impl fmt::Debug for PrePreparedBatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PrePreparedBatch")
            .field("files", &self.chunk.files.len())
            .field("types", &self.chunk.types.len())
            .field("callables", &self.chunk.callables.len())
            .field("calls", &self.chunk.calls.len())
            .finish_non_exhaustive()
    }
}

impl Default for PrePreparedBatch {
    fn default() -> Self {
        Self::new()
    }
}

impl PrePreparedBatch {
    /// Creates an empty [`PrePreparedBatch`] for a Phase-2 parse worker.
    #[must_use]
    pub fn new() -> Self {
        Self {
            chunk: PreparedChunk {
                interner: StringInterner::new(),
                files: Vec::new(),
                file_has_glob_imports: Vec::new(),
                types: Vec::new(),
                dotted_type_names: Vec::new(),
                has_slash_types: false,
                types_by_file: Vec::new(),
                type_name_entries: Vec::new(),
                type_short_entries: Vec::new(),
                callables: Vec::new(),
                callables_by_file: Vec::new(),
                callable_name_entries: Vec::new(),
                callable_owner_method_entries: Vec::new(),
                callable_name_owner_short_entries: Vec::new(),
                bindings: Vec::new(),
                bindings_by_file_name: Vec::new(),
                global_binding_entries: Vec::new(),
                calls: Vec::new(),
                calls_by_start: Vec::new(),
                source_roots: BTreeSet::new(),
                evidence: Vec::new(),
                trait_impls: Vec::new(),
                unconstrained_blankets: Vec::new(),
                stdlib_blankets: Vec::new(),
                generated: Vec::new(),
            },
            file_ranges: Vec::new(),
        }
    }

    /// Returns the number of pre-prepared files in this batch.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.chunk.files.len()
    }

    /// Returns `true` when this batch contains no files.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.chunk.files.is_empty()
    }

    /// Mutable access to pre-prepared [`IndexedFile`]s (e.g. for applying Go module mappings).
    #[must_use]
    pub fn files_mut(&mut self) -> &mut [IndexedFile] {
        &mut self.chunk.files
    }

    /// Pre-prepares one [`ExtractedFile`] immediately while its HIR is hot in L1/L2 cache,
    /// recording per-file slice bounds and dropping the source HIR on the spot.
    pub fn push_extracted(&mut self, extracted: ExtractedFile, include_tests: bool) {
        let t0 = to_u32(self.chunk.types.len());
        let c0 = to_u32(self.chunk.callables.len());
        let com0 = to_u32(self.chunk.callable_owner_method_entries.len());
        let cnos0 = to_u32(self.chunk.callable_name_owner_short_entries.len());
        let b0 = to_u32(self.chunk.bindings.len());
        let gb0 = to_u32(self.chunk.global_binding_entries.len());
        let call0 = to_u32(self.chunk.calls.len());
        let ev0 = to_u32(self.chunk.evidence.len());
        let ti0 = to_u32(self.chunk.trait_impls.len());
        let ub0 = to_u32(self.chunk.unconstrained_blankets.len());
        let sb0 = to_u32(self.chunk.stdlib_blankets.len());
        let gen0 = to_u32(self.chunk.generated.len());

        let zero_offsets = FileOffsets {
            file_id: FileId(0),
            type_start: 0,
            callable_start: 0,
            binding_start: 0,
            call_start: 0,
        };
        prepare_file_into_chunk(
            &mut self.chunk,
            extracted,
            zero_offsets,
            include_tests,
            None,
        );

        self.file_ranges.push(PrePreparedFileRanges {
            types: (t0, to_u32(self.chunk.types.len())),
            callables: (c0, to_u32(self.chunk.callables.len())),
            callable_owner_method: (com0, to_u32(self.chunk.callable_owner_method_entries.len())),
            callable_name_owner_short: (
                cnos0,
                to_u32(self.chunk.callable_name_owner_short_entries.len()),
            ),
            bindings: (b0, to_u32(self.chunk.bindings.len())),
            global_bindings: (gb0, to_u32(self.chunk.global_binding_entries.len())),
            calls: (call0, to_u32(self.chunk.calls.len())),
            evidence: (ev0, to_u32(self.chunk.evidence.len())),
            trait_impls: (ti0, to_u32(self.chunk.trait_impls.len())),
            unconstrained_blankets: (ub0, to_u32(self.chunk.unconstrained_blankets.len())),
            stdlib_blankets: (sb0, to_u32(self.chunk.stdlib_blankets.len())),
            generated: (gen0, to_u32(self.chunk.generated.len())),
        });
    }
}

/// Zero-allocation placeholder for moving an [`IndexedFile`] out of a slice via `mem::replace`.
fn empty_indexed_file() -> IndexedFile {
    IndexedFile {
        id: FileId(0),
        rel_path: String::new(),
        dir_path: String::new(),
        language_id: "",
        is_test: false,
        package: None,
        imports: Vec::new(),
        os_tags: Vec::new(),
        import_resolutions: Vec::new(),
        import_candidates: Vec::new(),
        member_candidates: Vec::new(),
        module: String::new(),
        nested_simple_names: false,
        subtyping: Subtyping::Structural,
        dir_visible: false,
        overloading: false,
        locals_type_earlier_uses: false,
        is_module: false,
        mod_decls: Vec::new(),
        mod_files: Vec::new(),
        mod_candidates: Vec::new(),
        import_by_name: HashMap::default(),
        default_export_members: Vec::new(),
        glob_exports: None,
        stub_for: Vec::new(),
        shadowed_stub: false,
    }
}

/// Zero-allocation placeholder for moving an [`IndexedType`] out of a slice via `mem::replace`.
const fn empty_indexed_type() -> IndexedType {
    IndexedType {
        id: TypeId(0),
        file_id: FileId(0),
        name: String::new(),
        qualified_name: String::new(),
        kind: TypeKind::Struct,
        type_params: Vec::new(),
        fields: Vec::new(),
        methods: Vec::new(),
        method_sigs: Vec::new(),
        alias_target: None,
        is_test: false,
        span: Span::new(0, 0, 0, 0),
        display_name: None,
        namespace: None,
    }
}

/// Zero-allocation placeholder for moving an [`IndexedCallable`] out of a slice via `mem::replace`.
const fn empty_indexed_callable() -> IndexedCallable {
    IndexedCallable {
        id: CallableId(0),
        file_id: FileId(0),
        name: String::new(),
        qualified_name: String::new(),
        kind: CallableKind::Function,
        owner_type: None,
        type_params: Vec::new(),
        param_types: Vec::new(),
        return_types: Vec::new(),
        is_test: false,
        is_property: false,
        is_static: false,
        consumes_self: false,
        owner_is_ref: false,
        is_c_exported: false,
        c_abi_export: None,
        visibility: Visibility::Public,
        is_variadic: false,
        optional_params: 0,
        param_labels: None,
        is_final: false,
        is_virtual: None,
        has_body: false,
        is_declaration: false,
        implements: None,
        returned_values: Vec::new(),
        is_initializer: false,
        superseded_at: None,
        span: Span::new(0, 0, 0, 0),
        owner_short_range: (0, 0),
    }
}

/// Zero-allocation placeholder for moving an [`IndexedBinding`] out of a slice via `mem::replace`.
const fn empty_indexed_binding() -> IndexedBinding {
    IndexedBinding {
        idx: 0,
        file_id: FileId(0),
        enclosing_callable: None,
        name: String::new(),
        source: BindingSource::ExplicitType {
            type_name: String::new(),
        },
        scope_span: Span::new(0, 0, 0, 0),
        span: Span::new(0, 0, 0, 0),
        possible: None,
        extra: None,
    }
}

/// Zero-allocation placeholder for moving an [`IndexedCall`] out of a slice via `mem::replace`.
const fn empty_indexed_call() -> IndexedCall {
    IndexedCall {
        file_id: FileId(0),
        enclosing_callable: None,
        qualifier: None,
        callee: String::new(),
        is_property_access: false,
        arg_count: None,
        qualifier_is_path: false,
        non_virtual: false,
        constructs_this_class: false,
        function_reference: false,
        runs_initializer: false,
        receiver_is_ref: None,
        is_field_call: false,
        span: Span::new(0, 0, 0, 0),
        extra: None,
    }
}

/// Relocates only the compact index/symbol-entry tables inside `batch` in-place (the tables read
/// by Pass B's parallel lookup map builders). Heavy entity tables (`calls`, `bindings`,
/// `callables`, `types`, and side tables) are relocated on-the-fly during Pass C's single move
/// pass so they are only touched once in memory.
#[expect(
    clippy::too_many_lines,
    clippy::cognitive_complexity,
    clippy::iter_over_hash_type,
    reason = "relocates all compact index and symbol-entry tables in a single pass"
)]
fn relocate_prepared_batch_indices(
    batch: &mut PrePreparedBatch,
    offsets: &[FileOffsets],
    sym_map: &[SymId],
) {
    let chunk = &mut batch.chunk;
    for (file_idx, (&ranges, &off)) in batch.file_ranges.iter().zip(offsets).enumerate() {
        let fid = off.file_id;
        let t_off = to_u32(off.type_start);
        let c_off = to_u32(off.callable_start);
        let b_off = off.binding_start;

        if let Some(file) = chunk.files.get_mut(file_idx) {
            file.id = fid;
        }
        if let Some(slice) = chunk.types.get_mut(u32_range(ranges.types)) {
            for ty in slice {
                ty.id = TypeId(ty.id.0.saturating_add(t_off));
                ty.file_id = fid;
            }
        }
        if let Some(tids) = chunk.types_by_file.get_mut(file_idx) {
            for tid in tids {
                *tid = TypeId(tid.0.saturating_add(t_off));
            }
        }
        if let Some(slice) = chunk.type_name_entries.get_mut(u32_range(ranges.types)) {
            for (sym, tid) in slice {
                *sym = remap_dense_sym(sym_map, *sym);
                *tid = TypeId(tid.0.saturating_add(t_off));
            }
        }
        if let Some(slice) = chunk.type_short_entries.get_mut(u32_range(ranges.types)) {
            for (sym, tid) in slice {
                *sym = remap_dense_sym(sym_map, *sym);
                *tid = TypeId(tid.0.saturating_add(t_off));
            }
        }
        if let Some(slice) = chunk.callables.get_mut(u32_range(ranges.callables)) {
            for callable in slice {
                callable.id = CallableId(callable.id.0.saturating_add(c_off));
                callable.file_id = fid;
            }
        }
        if let Some(cids) = chunk.callables_by_file.get_mut(file_idx) {
            for cid in cids {
                *cid = CallableId(cid.0.saturating_add(c_off));
            }
        }
        if let Some(slice) = chunk
            .callable_name_entries
            .get_mut(u32_range(ranges.callables))
        {
            for (sym, cid) in slice {
                *sym = remap_dense_sym(sym_map, *sym);
                *cid = CallableId(cid.0.saturating_add(c_off));
            }
        }
        if let Some(slice) = chunk
            .callable_owner_method_entries
            .get_mut(u32_range(ranges.callable_owner_method))
        {
            for (owner_sym, name_sym, cid) in slice {
                *owner_sym = remap_dense_sym(sym_map, *owner_sym);
                *name_sym = remap_dense_sym(sym_map, *name_sym);
                *cid = CallableId(cid.0.saturating_add(c_off));
            }
        }
        if let Some(slice) = chunk
            .callable_name_owner_short_entries
            .get_mut(u32_range(ranges.callable_name_owner_short))
        {
            for (name_sym, owner_short_sym, cid) in slice {
                *name_sym = remap_dense_sym(sym_map, *name_sym);
                *owner_short_sym = remap_dense_sym(sym_map, *owner_short_sym);
                *cid = CallableId(cid.0.saturating_add(c_off));
            }
        }
        let b_off_u32 = to_u32(off.binding_start);
        if let Some(slice) = chunk.bindings.get_mut(u32_range(ranges.bindings)) {
            for binding in slice {
                binding.idx = binding.idx.saturating_add(b_off_u32);
                binding.file_id = fid;
                if let Some(cid) = binding.enclosing_callable.as_mut() {
                    *cid = CallableId(cid.0.saturating_add(c_off));
                }
            }
        }
        if let Some(slice) = chunk.calls.get_mut(u32_range(ranges.calls)) {
            for call in slice {
                call.file_id = fid;
                if let Some(cid) = call.enclosing_callable.as_mut() {
                    *cid = CallableId(cid.0.saturating_add(c_off));
                }
            }
        }
        if let Some(slice) = chunk
            .global_binding_entries
            .get_mut(u32_range(ranges.global_bindings))
        {
            for (sym, bidx) in slice {
                *sym = remap_dense_sym(sym_map, *sym);
                *bidx = bidx.saturating_add(b_off);
            }
        }
        if b_off != 0
            && let Some(file_bindings) = chunk.bindings_by_file_name.get_mut(file_idx)
        {
            for indices in file_bindings.values_mut() {
                for bidx in indices {
                    *bidx = bidx.saturating_add(b_off);
                }
            }
        }
        let call_off = off.call_start;
        if call_off != 0
            && let Some(starts) = chunk.calls_by_start.get_mut(file_idx)
        {
            for (_, cidx) in starts {
                *cidx = cidx.saturating_add(call_off);
            }
        }
    }
}

/// Ingests Phase-2 [`PrePreparedBatch`]es in sorted `rel_path` order, relocating IDs in-place,
/// building all global lookup maps in parallel, and moving flat entity tables directly into
/// exact-capacity [`Workspace`] storage.
#[expect(
    clippy::too_many_lines,
    reason = "orchestrates deterministic sort, interner merge, parallel relocation, map builds, and SoA assembly"
)]
fn ingest_prepared_batches(
    mut batches: Vec<PrePreparedBatch>,
    meta: WorkspaceMeta,
) -> (Workspace, IngestSideTables) {
    batches.retain(|batch| !batch.is_empty());
    if batches.is_empty() {
        return (
            Workspace {
                meta,
                ..Workspace::default()
            },
            IngestSideTables {
                evidence: Vec::new(),
                trait_impls: Vec::new(),
                unconstrained_blankets: Vec::new(),
                stdlib_blankets: Vec::new(),
            },
        );
    }

    let file_count: usize = batches.iter().map(PrePreparedBatch::len).sum();
    let mut order: Vec<(u16, u32)> = Vec::with_capacity(file_count);
    for (b_idx, batch) in batches.iter().enumerate() {
        let b_u16 = u16::try_from(b_idx).unwrap_or(u16::MAX);
        for f_idx in 0..batch.len() {
            order.push((b_u16, to_u32(f_idx)));
        }
    }
    order.sort_unstable_by(|&(lb, lf), &(rb, rf)| {
        let left_path = batches
            .get(usize::from(lb))
            .and_then(|batch| batch.chunk.files.get(u32_idx(lf)))
            .map_or("", |file| file.rel_path.as_str());
        let right_path = batches
            .get(usize::from(rb))
            .and_then(|batch| batch.chunk.files.get(u32_idx(rf)))
            .map_or("", |file| file.rel_path.as_str());
        left_path.cmp(right_path)
    });

    let zero_off = FileOffsets {
        file_id: FileId(0),
        type_start: 0,
        callable_start: 0,
        binding_start: 0,
        call_start: 0,
    };
    let mut per_batch_offsets: Vec<Vec<FileOffsets>> = batches
        .iter()
        .map(|batch| vec![zero_off; batch.len()])
        .collect();
    let mut type_cursor = 0_usize;
    let mut callable_cursor = 0_usize;
    let mut binding_cursor = 0_usize;
    let mut call_cursor = 0_usize;
    let mut total_evidence = 0_usize;
    let mut total_trait_impls = 0_usize;
    for (global_idx, &(b_u16, f_u32)) in order.iter().enumerate() {
        let b_idx = usize::from(b_u16);
        let f_idx = u32_idx(f_u32);
        let Some(ranges) = batches
            .get(b_idx)
            .and_then(|batch| batch.file_ranges.get(f_idx))
            .copied()
        else {
            continue;
        };
        if let Some(slot) = per_batch_offsets
            .get_mut(b_idx)
            .and_then(|vec| vec.get_mut(f_idx))
        {
            *slot = FileOffsets {
                file_id: FileId(to_u32(global_idx)),
                type_start: type_cursor,
                callable_start: callable_cursor,
                binding_start: binding_cursor,
                call_start: call_cursor,
            };
        }
        type_cursor = type_cursor.saturating_add(u32_range(ranges.types).len());
        callable_cursor = callable_cursor.saturating_add(u32_range(ranges.callables).len());
        binding_cursor = binding_cursor.saturating_add(u32_range(ranges.bindings).len());
        call_cursor = call_cursor.saturating_add(u32_range(ranges.calls).len());
        total_evidence = total_evidence.saturating_add(u32_range(ranges.evidence).len());
        total_trait_impls = total_trait_impls.saturating_add(u32_range(ranges.trait_impls).len());
    }
    let totals = IngestTotals {
        types: type_cursor,
        callables: callable_cursor,
        bindings: binding_cursor,
        calls: call_cursor,
        evidence: total_evidence,
        trait_impls: total_trait_impls,
    };
    // Merge worker-local interners, seeding from the largest batch so it needs zero probes.
    let largest_idx = batches
        .iter()
        .enumerate()
        .max_by_key(|(_, batch)| batch.chunk.interner.len())
        .map_or(0_usize, |(idx, _)| idx);
    let estimated_syms = batches
        .iter()
        .map(|batch| batch.chunk.interner.len())
        .sum::<usize>()
        .min(totals.types.saturating_add(totals.callables));
    let mut interner = batches
        .get_mut(largest_idx)
        .map_or_else(StringInterner::new, |largest| {
            mem::take(&mut largest.chunk.interner)
        });
    interner.reserve_total(estimated_syms);
    let mut sym_maps: Vec<Vec<SymId>> = Vec::with_capacity(batches.len());
    for (b_idx, batch) in batches.iter().enumerate() {
        if b_idx == largest_idx {
            sym_maps.push((0..interner.len()).map(|idx| SymId(to_u32(idx))).collect());
        } else {
            let mut map = Vec::with_capacity(batch.chunk.interner.len());
            for (hash, text) in batch.chunk.interner.iter_hashes_and_strs() {
                map.push(interner.intern_with_hash(hash, text));
            }
            sym_maps.push(map);
        }
    }
    // Parallel Pass A: relocate compact index/symbol entries in-place across batches.
    thread::scope(|scope| {
        let handles: Vec<_> = batches
            .iter_mut()
            .zip(&per_batch_offsets)
            .zip(&sym_maps)
            .map(|((batch, offsets), sym_map)| {
                scope.spawn(move || {
                    relocate_prepared_batch_indices(batch, offsets, sym_map);
                })
            })
            .collect();
        for handle in handles {
            drop(handle.join());
        }
    });
    // Parallel Pass B: build all 10 global lookup maps in parallel in exact `order`.
    let dir_est = file_count >> 2_u32;
    let batches_ref = batches.as_slice();
    let order_ref = order.as_slice();
    let (
        callables_by_owner_method,
        callables_by_name_owner_short,
        callables_by_name,
        types_by_name,
        types_by_short_name,
        globals_by_name,
        (files_by_path, files_by_stem),
        (files_by_dir, indexed_dirs, callables_by_dir),
        (types_by_dir, types_by_dir_short, source_roots),
        types_by_file_short,
    ) = thread::scope(|scope| {
        let h_owner_method = scope.spawn(move || {
            let mut map: HashMap<(SymId, SymId), Vec<CallableId>> =
                HashMap::with_capacity_and_hasher(totals.callables, FxBuildHasher::default());
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    continue;
                };
                let Some(ranges) = batch.file_ranges.get(u32_idx(f_u32)) else {
                    continue;
                };
                if let Some(slice) = batch
                    .chunk
                    .callable_owner_method_entries
                    .get(u32_range(ranges.callable_owner_method))
                {
                    for &(owner_sym, name_sym, cid) in slice {
                        push_map_val(&mut map, (owner_sym, name_sym), cid);
                    }
                }
            }
            map
        });
        let h_name_owner_short = scope.spawn(move || {
            let mut map: HashMap<(SymId, SymId), Vec<CallableId>> =
                HashMap::with_capacity_and_hasher(totals.callables, FxBuildHasher::default());
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    continue;
                };
                let Some(ranges) = batch.file_ranges.get(u32_idx(f_u32)) else {
                    continue;
                };
                if let Some(slice) = batch
                    .chunk
                    .callable_name_owner_short_entries
                    .get(u32_range(ranges.callable_name_owner_short))
                {
                    for &(name_sym, owner_short_sym, cid) in slice {
                        push_map_val(&mut map, (name_sym, owner_short_sym), cid);
                    }
                }
            }
            map
        });
        let h_callables_by_name = scope.spawn(move || {
            let mut map: HashMap<SymId, Vec<CallableId>> = HashMap::with_capacity_and_hasher(
                totals.callables >> 1_u32,
                FxBuildHasher::default(),
            );
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    continue;
                };
                let Some(ranges) = batch.file_ranges.get(u32_idx(f_u32)) else {
                    continue;
                };
                if let Some(slice) = batch
                    .chunk
                    .callable_name_entries
                    .get(u32_range(ranges.callables))
                {
                    for &(sym, cid) in slice {
                        push_map_val(&mut map, sym, cid);
                    }
                }
            }
            map
        });
        let h_types_by_name = scope.spawn(move || {
            let mut map: HashMap<SymId, Vec<TypeId>> =
                HashMap::with_capacity_and_hasher(totals.types, FxBuildHasher::default());
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    continue;
                };
                let Some(ranges) = batch.file_ranges.get(u32_idx(f_u32)) else {
                    continue;
                };
                if let Some(slice) = batch.chunk.type_name_entries.get(u32_range(ranges.types)) {
                    for &(sym, tid) in slice {
                        push_map_val(&mut map, sym, tid);
                    }
                }
            }
            map
        });
        let h_types_by_short = scope.spawn(move || {
            let mut map: HashMap<SymId, Vec<TypeId>> =
                HashMap::with_capacity_and_hasher(totals.types, FxBuildHasher::default());
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    continue;
                };
                let Some(ranges) = batch.file_ranges.get(u32_idx(f_u32)) else {
                    continue;
                };
                if let Some(slice) = batch.chunk.type_short_entries.get(u32_range(ranges.types)) {
                    for &(sym, tid) in slice {
                        push_map_val(&mut map, sym, tid);
                    }
                }
            }
            map
        });
        let h_globals = scope.spawn(move || {
            let mut map: HashMap<SymId, Vec<usize>> = HashMap::with_capacity_and_hasher(
                totals.bindings >> 3_u32,
                FxBuildHasher::default(),
            );
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    continue;
                };
                let Some(ranges) = batch.file_ranges.get(u32_idx(f_u32)) else {
                    continue;
                };
                if let Some(slice) = batch
                    .chunk
                    .global_binding_entries
                    .get(u32_range(ranges.global_bindings))
                {
                    for &(sym, bidx) in slice {
                        push_map_val(&mut map, sym, bidx);
                    }
                }
            }
            map
        });
        let h_path_stem = scope.spawn(move || {
            let mut files_by_path: HashMap<String, FileId> =
                HashMap::with_capacity_and_hasher(file_count, FxBuildHasher::default());
            let mut files_by_stem: HashMap<String, Vec<FileId>> =
                HashMap::with_capacity_and_hasher(file_count, FxBuildHasher::default());
            for &(b_u16, f_u32) in order_ref {
                let Some(file) = batches_ref
                    .get(usize::from(b_u16))
                    .and_then(|batch| batch.chunk.files.get(u32_idx(f_u32)))
                else {
                    continue;
                };
                let _: Option<FileId> = files_by_path.insert(file.rel_path.clone(), file.id);
                push_str_map_val(&mut files_by_stem, file_stem(&file.rel_path), file.id);
            }
            (files_by_path, files_by_stem)
        });
        let h_dir_files = scope.spawn(move || {
            let mut files_by_dir: HashMap<String, Vec<FileId>> =
                HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
            let mut indexed_dirs: HashSet<String> =
                HashSet::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
            let mut callables_by_dir: HashMap<String, Vec<CallableId>> =
                HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    continue;
                };
                let f_idx = u32_idx(f_u32);
                let (Some(file), Some(file_types), Some(file_callables)) = (
                    batch.chunk.files.get(f_idx),
                    batch.chunk.types_by_file.get(f_idx),
                    batch.chunk.callables_by_file.get(f_idx),
                ) else {
                    continue;
                };
                if !indexed_dirs.contains(file.dir_path.as_str()) {
                    let _: bool = indexed_dirs.insert(file.dir_path.clone());
                }
                push_str_map_val(&mut files_by_dir, file.dir_path.as_str(), file.id);
                if !file_types.is_empty()
                    && !file.module.is_empty()
                    && file.module != file.dir_path
                    && !indexed_dirs.contains(file.module.as_str())
                {
                    let _: bool = indexed_dirs.insert(file.module.clone());
                }
                if !file_callables.is_empty() {
                    extend_str_map_slice(
                        &mut callables_by_dir,
                        file.dir_path.as_str(),
                        file_callables,
                    );
                }
            }
            (files_by_dir, indexed_dirs, callables_by_dir)
        });
        let h_dir_types = scope.spawn(move || {
            let mut types_by_dir: HashMap<String, Vec<TypeId>> =
                HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
            let mut types_by_dir_short: HashMap<String, HashMap<SymId, Vec<TypeId>>> =
                HashMap::with_capacity_and_hasher(dir_est, FxBuildHasher::default());
            let mut source_roots: BTreeSet<String> = BTreeSet::new();
            for batch in batches_ref {
                for root in &batch.chunk.source_roots {
                    if !source_roots.contains(root.as_str()) {
                        let _: bool = source_roots.insert(root.clone());
                    }
                }
            }
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    continue;
                };
                let f_idx = u32_idx(f_u32);
                let (Some(file), Some(file_types), Some(ranges)) = (
                    batch.chunk.files.get(f_idx),
                    batch.chunk.types_by_file.get(f_idx),
                    batch.file_ranges.get(f_idx),
                ) else {
                    continue;
                };
                if file_types.is_empty() {
                    continue;
                }
                let short_entries = batch
                    .chunk
                    .type_short_entries
                    .get(u32_range(ranges.types))
                    .unwrap_or(&[]);
                extend_str_map_slice(&mut types_by_dir, file.dir_path.as_str(), file_types);
                if !types_by_dir_short.contains_key(file.dir_path.as_str()) {
                    drop(types_by_dir_short.insert(file.dir_path.clone(), HashMap::default()));
                }
                if let Some(target) = types_by_dir_short.get_mut(file.dir_path.as_str()) {
                    for &(sym, tid) in short_entries {
                        push_map_val(target, sym, tid);
                    }
                }
                if !file.module.is_empty() && file.module != file.dir_path {
                    if !types_by_dir_short.contains_key(file.module.as_str()) {
                        drop(types_by_dir_short.insert(file.module.clone(), HashMap::default()));
                    }
                    if let Some(target) = types_by_dir_short.get_mut(file.module.as_str()) {
                        for &(sym, tid) in short_entries {
                            push_map_val(target, sym, tid);
                        }
                    }
                }
            }
            (types_by_dir, types_by_dir_short, source_roots)
        });
        let by_file_short = {
            let mut out = Vec::with_capacity(file_count);
            for &(b_u16, f_u32) in order_ref {
                let Some(batch) = batches_ref.get(usize::from(b_u16)) else {
                    out.push(HashMap::default());
                    continue;
                };
                let Some(ranges) = batch.file_ranges.get(u32_idx(f_u32)) else {
                    out.push(HashMap::default());
                    continue;
                };
                let range = u32_range(ranges.types);
                if range.is_empty() {
                    out.push(HashMap::default());
                    continue;
                }
                let mut file_map: HashMap<SymId, Vec<TypeId>> =
                    HashMap::with_capacity_and_hasher(range.len(), FxBuildHasher::default());
                if let Some(entries) = batch.chunk.type_short_entries.get(range) {
                    for &(sym, tid) in entries {
                        push_map_val(&mut file_map, sym, tid);
                    }
                }
                out.push(file_map);
            }
            out
        };
        (
            h_owner_method.join().unwrap_or_default(),
            h_name_owner_short.join().unwrap_or_default(),
            h_callables_by_name.join().unwrap_or_default(),
            h_types_by_name.join().unwrap_or_default(),
            h_types_by_short.join().unwrap_or_default(),
            h_globals.join().unwrap_or_default(),
            h_path_stem.join().unwrap_or_default(),
            h_dir_files.join().unwrap_or_default(),
            h_dir_types.join().unwrap_or_default(),
            by_file_short,
        )
    });
    // Parallel Pass C: detach SoA vectors per batch and move directly into final exact-capacity
    // Workspace Vecs in `order` across 6 threads, then drop empty shells in background.
    let batch_count = batches.len();
    let mut ranges_parts = Vec::with_capacity(batch_count);
    let mut files_parts = Vec::with_capacity(batch_count);
    let mut glob_parts = Vec::with_capacity(batch_count);
    let mut types_parts = Vec::with_capacity(batch_count);
    let mut dotted_parts = Vec::with_capacity(batch_count);
    let mut types_by_file_parts = Vec::with_capacity(batch_count);
    let mut callables_parts = Vec::with_capacity(batch_count);
    let mut callables_by_file_parts = Vec::with_capacity(batch_count);
    let mut bindings_parts = Vec::with_capacity(batch_count);
    let mut bindings_by_file_parts = Vec::with_capacity(batch_count);
    let mut calls_parts = Vec::with_capacity(batch_count);
    let mut calls_by_start_parts = Vec::with_capacity(batch_count);
    let mut evidence_parts = Vec::with_capacity(batch_count);
    let mut trait_impl_parts = Vec::with_capacity(batch_count);
    let mut unconstrained_parts = Vec::with_capacity(batch_count);
    let mut stdlib_parts = Vec::with_capacity(batch_count);
    let mut generated_parts = Vec::with_capacity(batch_count);
    let mut has_slash_types = false;

    for batch in &mut batches {
        has_slash_types |= batch.chunk.has_slash_types;
        ranges_parts.push(mem::take(&mut batch.file_ranges));
        files_parts.push(mem::take(&mut batch.chunk.files));
        glob_parts.push(mem::take(&mut batch.chunk.file_has_glob_imports));
        types_parts.push(mem::take(&mut batch.chunk.types));
        dotted_parts.push(mem::take(&mut batch.chunk.dotted_type_names));
        types_by_file_parts.push(mem::take(&mut batch.chunk.types_by_file));
        callables_parts.push(mem::take(&mut batch.chunk.callables));
        callables_by_file_parts.push(mem::take(&mut batch.chunk.callables_by_file));
        bindings_parts.push(mem::take(&mut batch.chunk.bindings));
        bindings_by_file_parts.push(mem::take(&mut batch.chunk.bindings_by_file_name));
        calls_parts.push(mem::take(&mut batch.chunk.calls));
        calls_by_start_parts.push(mem::take(&mut batch.chunk.calls_by_start));
        evidence_parts.push(mem::take(&mut batch.chunk.evidence));
        trait_impl_parts.push(mem::take(&mut batch.chunk.trait_impls));
        unconstrained_parts.push(mem::take(&mut batch.chunk.unconstrained_blankets));
        stdlib_parts.push(mem::take(&mut batch.chunk.stdlib_blankets));
        generated_parts.push(mem::take(&mut batch.chunk.generated));
    }

    let ranges_ref = ranges_parts.as_slice();
    let offsets_ref = per_batch_offsets.as_slice();
    let (
        calls,
        bindings,
        callables,
        (types, dotted_type_names),
        (
            files,
            file_has_glob_imports,
            types_by_file,
            callables_by_file,
            bindings_by_file_name,
            calls_by_start,
        ),
        (evidence, trait_impls, unconstrained_blankets, stdlib_blankets, generated),
    ) = thread::scope(|scope| {
        let h_calls = scope.spawn(move || {
            let mut out = Vec::with_capacity(totals.calls);
            for &(b_u16, f_u32) in order_ref {
                let b_idx = usize::from(b_u16);
                let Some(range_rec) = ranges_ref
                    .get(b_idx)
                    .and_then(|vec| vec.get(u32_idx(f_u32)))
                else {
                    continue;
                };
                if let Some(slice) = calls_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(u32_range(range_rec.calls)))
                {
                    for item in slice {
                        out.push(mem::replace(item, empty_indexed_call()));
                    }
                }
            }
            drop(thread::spawn(move || drop(calls_parts)));
            out
        });
        let h_bindings = scope.spawn(move || {
            let mut out = Vec::with_capacity(totals.bindings);
            for &(b_u16, f_u32) in order_ref {
                let b_idx = usize::from(b_u16);
                let Some(range_rec) = ranges_ref
                    .get(b_idx)
                    .and_then(|vec| vec.get(u32_idx(f_u32)))
                else {
                    continue;
                };
                if let Some(slice) = bindings_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(u32_range(range_rec.bindings)))
                {
                    for item in slice {
                        out.push(mem::replace(item, empty_indexed_binding()));
                    }
                }
            }
            drop(thread::spawn(move || drop(bindings_parts)));
            out
        });
        let h_callables = scope.spawn(move || {
            let mut out = Vec::with_capacity(totals.callables);
            for &(b_u16, f_u32) in order_ref {
                let b_idx = usize::from(b_u16);
                let Some(range_rec) = ranges_ref
                    .get(b_idx)
                    .and_then(|vec| vec.get(u32_idx(f_u32)))
                else {
                    continue;
                };
                if let Some(slice) = callables_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(u32_range(range_rec.callables)))
                {
                    for item in slice {
                        out.push(mem::replace(item, empty_indexed_callable()));
                    }
                }
            }
            drop(thread::spawn(move || drop(callables_parts)));
            out
        });
        let h_types = scope.spawn(move || {
            let mut out_types = Vec::with_capacity(totals.types);
            let mut out_dotted = Vec::with_capacity(totals.types);
            for &(b_u16, f_u32) in order_ref {
                let b_idx = usize::from(b_u16);
                let Some(range_rec) = ranges_ref
                    .get(b_idx)
                    .and_then(|vec| vec.get(u32_idx(f_u32)))
                else {
                    continue;
                };
                let range = u32_range(range_rec.types);
                if let Some(slice) = types_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(range.clone()))
                {
                    for item in slice {
                        out_types.push(mem::replace(item, empty_indexed_type()));
                    }
                }
                if let Some(slice) = dotted_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(range))
                {
                    for item in slice {
                        out_dotted.push(mem::take(item));
                    }
                }
            }
            drop(thread::spawn(move || {
                drop(types_parts);
                drop(dotted_parts);
            }));
            (out_types, out_dotted)
        });
        let h_file_vecs = scope.spawn(move || {
            let mut out_files = Vec::with_capacity(file_count);
            let mut out_glob = Vec::with_capacity(file_count);
            let mut out_types_by_file = Vec::with_capacity(file_count);
            let mut out_callables_by_file = Vec::with_capacity(file_count);
            let mut out_bindings_by_file = Vec::with_capacity(file_count);
            let mut out_calls_by_start = Vec::with_capacity(file_count);
            for &(b_u16, f_u32) in order_ref {
                let b_idx = usize::from(b_u16);
                let f_idx = u32_idx(f_u32);
                if let Some(slot) = files_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(f_idx))
                {
                    out_files.push(mem::replace(slot, empty_indexed_file()));
                }
                if let Some(&flag) = glob_parts.get(b_idx).and_then(|vec| vec.get(f_idx)) {
                    out_glob.push(flag);
                }
                if let Some(slot) = types_by_file_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(f_idx))
                {
                    out_types_by_file.push(mem::take(slot));
                }
                if let Some(slot) = callables_by_file_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(f_idx))
                {
                    out_callables_by_file.push(mem::take(slot));
                }
                if let Some(slot) = bindings_by_file_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(f_idx))
                {
                    out_bindings_by_file.push(mem::take(slot));
                }
                if let Some(slot) = calls_by_start_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(f_idx))
                {
                    out_calls_by_start.push(mem::take(slot));
                }
            }
            drop(thread::spawn(move || {
                drop(files_parts);
                drop(glob_parts);
                drop(types_by_file_parts);
                drop(callables_by_file_parts);
                drop(bindings_by_file_parts);
                drop(calls_by_start_parts);
            }));
            (
                out_files,
                out_glob,
                out_types_by_file,
                out_callables_by_file,
                out_bindings_by_file,
                out_calls_by_start,
            )
        });
        let side_vecs = {
            let mut out_ev = Vec::with_capacity(totals.evidence);
            let mut out_ti = Vec::with_capacity(totals.trait_impls);
            let mut out_unconstrained = Vec::new();
            let mut out_stdlib = Vec::new();
            let mut out_gen = Vec::new();
            for &(b_u16, f_u32) in order_ref {
                let b_idx = usize::from(b_u16);
                let f_idx = u32_idx(f_u32);
                let (Some(range_rec), Some(off)) = (
                    ranges_ref.get(b_idx).and_then(|vec| vec.get(f_idx)),
                    offsets_ref.get(b_idx).and_then(|vec| vec.get(f_idx)),
                ) else {
                    continue;
                };
                let fid = off.file_id;
                if let Some(slice) = evidence_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(u32_range(range_rec.evidence)))
                {
                    for item in slice {
                        let (_, ev) = mem::replace(
                            item,
                            (
                                FileId(0),
                                hir::ImplementsEvidence {
                                    type_name: String::new(),
                                    interface: String::new(),
                                },
                            ),
                        );
                        out_ev.push((fid, ev));
                    }
                }
                if let Some(slice) = trait_impl_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(u32_range(range_rec.trait_impls)))
                {
                    for item in slice {
                        let (_, ti) = mem::replace(
                            item,
                            (
                                FileId(0),
                                hir::TraitImpl {
                                    owner: String::new(),
                                    supertype: String::new(),
                                    span: Span::new(0, 0, 0, 0),
                                },
                            ),
                        );
                        out_ti.push((fid, ti));
                    }
                }
                if let Some(slice) = unconstrained_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(u32_range(range_rec.unconstrained_blankets)))
                {
                    for item in slice {
                        let (_, name) = mem::replace(item, (FileId(0), String::new()));
                        out_unconstrained.push((fid, name));
                    }
                }
                if let Some(slice) = stdlib_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(u32_range(range_rec.stdlib_blankets)))
                {
                    for item in slice {
                        let (_, bound, name) =
                            mem::replace(item, (FileId(0), String::new(), String::new()));
                        out_stdlib.push((fid, bound, name));
                    }
                }
                if let Some(slice) = generated_parts
                    .get_mut(b_idx)
                    .and_then(|vec| vec.get_mut(u32_range(range_rec.generated)))
                {
                    for item in slice {
                        let (_, entries) = mem::replace(item, (FileId(0), Vec::new()));
                        out_gen.push((fid, entries));
                    }
                }
            }
            drop(thread::spawn(move || {
                drop(evidence_parts);
                drop(trait_impl_parts);
                drop(unconstrained_parts);
                drop(stdlib_parts);
                drop(generated_parts);
            }));
            (out_ev, out_ti, out_unconstrained, out_stdlib, out_gen)
        };
        (
            h_calls.join().unwrap_or_default(),
            h_bindings.join().unwrap_or_default(),
            h_callables.join().unwrap_or_default(),
            h_types.join().unwrap_or_default(),
            h_file_vecs.join().unwrap_or_default(),
            side_vecs,
        )
    });
    drop(thread::spawn(move || {
        drop(batches);
        drop(sym_maps);
        drop(per_batch_offsets);
        drop(ranges_parts);
        drop(order);
    }));

    let mut index = Workspace {
        files,
        callables,
        types,
        bindings,
        calls,
        calls_by_start,
        meta,
        interner,
        callables_by_name,
        callables_by_name_owner_short,
        callables_by_dir,
        callables_by_owner_method,
        types_by_name,
        files_by_path,
        types_by_file,
        types_by_dir,
        callables_by_file,
        indexed_dirs,
        types_by_short_name,
        files_by_stem,
        source_roots,
        globals_by_name,
        bindings_by_file_name,
        files_by_dir,
        types_by_dir_short,
        types_by_file_short,
        dotted_type_names,
        file_has_glob_imports,
        has_slash_types,
        ..Workspace::default()
    };
    for (file_id, entries) in generated {
        index.ingest_generated(file_id, entries);
    }
    let side = IngestSideTables {
        evidence,
        trait_impls,
        unconstrained_blankets,
        stdlib_blankets,
    };
    (index, side)
}

#[cfg(test)]
mod cargo_import_tests {
    use super::{ExtractedFile, ImportTarget, TypeLookup, Workspace};
    use uhdiff_hir::hir::{self, Import, ModDecl, TypeDecl, TypeKind};
    use uhdiff_hir::ids::FileId;
    use uhdiff_hir::parse::discover::WorkspaceMeta;
    use uhdiff_hir::parse::treesitter::Span;

    fn rust_file(
        rel_path: &str,
        hir: hir::File,
        mod_candidates: Vec<Vec<String>>,
    ) -> ExtractedFile {
        let mut file = ExtractedFile::new(rel_path.to_owned(), "rust", false, hir);
        file.mod_candidates = mod_candidates;
        file
    }

    fn struct_decl(name: &str, span: Span) -> TypeDecl {
        TypeDecl::new(
            name.to_owned(),
            TypeKind::Struct,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            span,
        )
    }

    #[test]
    fn resolves_custom_lib_path_and_dep_alias() {
        let mut meta = WorkspaceMeta::default();
        meta.record_cargo_toml(
            "tools/fmt_tool",
            "[package]\nname = \"fmt_tool_lib\"\n[lib]\npath = \"lib/lib.rs\"\n",
        );
        meta.record_cargo_toml(
            "app/consumer",
            "[package]\nname = \"consumer\"\n[dependencies]\nmy_fmt = { package = \"fmt_tool_lib\", path = \"../../tools/fmt_tool\" }\n",
        );

        let span = Span::new(1, 1, 0, 0);
        let mut lib_hir = hir::File::default();
        lib_hir.types.push(struct_decl("Config", span));
        let mut sub_hir = hir::File::default();
        sub_hir.types.push(struct_decl("Rules", span));
        let mut consumer_hir = hir::File::default();
        consumer_hir.imports.push(Import::new(
            "fmt_tool_lib".to_owned(),
            Some("Config".to_owned()),
            None,
            false,
            span,
        ));
        consumer_hir.imports.push(Import::new(
            "my_fmt::rules".to_owned(),
            Some("Rules".to_owned()),
            None,
            false,
            span,
        ));

        let ws = Workspace::build(
            vec![
                rust_file("tools/fmt_tool/lib/lib.rs", lib_hir, Vec::new()),
                rust_file("tools/fmt_tool/lib/rules.rs", sub_hir, Vec::new()),
                rust_file("app/consumer/src/main.rs", consumer_hir, Vec::new()),
            ],
            meta,
            false,
        );
        let consumer_id = FileId(2);
        assert_eq!(
            ws.import_target(consumer_id, 0),
            ImportTarget::File(FileId(0))
        );
        assert_eq!(
            ws.import_target(consumer_id, 1),
            ImportTarget::File(FileId(1))
        );
        assert!(matches!(
            ws.lookup_type(consumer_id, "Config"),
            TypeLookup::Found(ids) if ids.len() == 1
        ));
        assert!(matches!(
            ws.lookup_type(consumer_id, "Rules"),
            TypeLookup::Found(ids) if ids.len() == 1
        ));
    }

    fn import_sym(path: &str, symbol: &str, alias: Option<&str>, span: Span) -> Import {
        Import::new(
            path.to_owned(),
            Some(symbol.to_owned()),
            alias.map(str::to_owned),
            false,
            span,
        )
    }

    #[test]
    fn resolves_reexported_modules_across_workspace_crates_and_intermediate_mods() {
        let mut meta = WorkspaceMeta::default();
        meta.record_cargo_toml("app/env_crate", "[package]\nname = \"env_crate\"\n");
        meta.record_cargo_toml("app/core_crate", "[package]\nname = \"core_crate\"\n");
        meta.record_cargo_toml("app/server", "[package]\nname = \"server\"\n");
        let span = Span::new(1, 1, 0, 0);

        let mut env_lib = hir::File::default();
        env_lib
            .mod_decls
            .push(ModDecl::new("soft_error".to_owned(), false, false, span));
        let mut env_soft_err = hir::File::default();
        env_soft_err.types.push(struct_decl("SoftError", span));

        let mut core_lib = hir::File::default();
        core_lib
            .imports
            .push(import_sym("env_crate", "soft_error", Some("error"), span));
        core_lib
            .mod_decls
            .push(ModDecl::new("values".to_owned(), false, false, span));

        let mut core_values = hir::File::default();
        core_values
            .mod_decls
            .push(ModDecl::new("types".to_owned(), false, false, span));
        core_values
            .imports
            .push(import_sym("crate::values::types", "dict", None, span));

        let mut core_types = hir::File::default();
        core_types
            .mod_decls
            .push(ModDecl::new("dict".to_owned(), false, false, span));
        let mut core_dict = hir::File::default();
        core_dict.types.push(struct_decl("Dict", span));

        let mut server_main = hir::File::default();
        server_main
            .imports
            .push(import_sym("core_crate::error", "SoftError", None, span));
        server_main
            .imports
            .push(import_sym("core_crate::values::dict", "Dict", None, span));
        server_main
            .imports
            .push(import_sym("env_crate", "soft_error", None, span));

        let ws = Workspace::build(
            vec![
                rust_file(
                    "app/env_crate/src/lib.rs",
                    env_lib,
                    vec![vec!["app/env_crate/src/soft_error.rs".to_owned()]],
                ),
                rust_file("app/env_crate/src/soft_error.rs", env_soft_err, Vec::new()),
                rust_file(
                    "app/core_crate/src/lib.rs",
                    core_lib,
                    vec![vec!["app/core_crate/src/values.rs".to_owned()]],
                ),
                rust_file(
                    "app/core_crate/src/values.rs",
                    core_values,
                    vec![vec!["app/core_crate/src/values/types.rs".to_owned()]],
                ),
                rust_file(
                    "app/core_crate/src/values/types.rs",
                    core_types,
                    vec![vec!["app/core_crate/src/values/types/dict.rs".to_owned()]],
                ),
                rust_file(
                    "app/core_crate/src/values/types/dict.rs",
                    core_dict,
                    Vec::new(),
                ),
                rust_file("app/server/src/main.rs", server_main, Vec::new()),
            ],
            meta,
            false,
        );

        let server_id = FileId(6);
        assert_eq!(
            ws.import_target(server_id, 0),
            ImportTarget::File(FileId(1))
        );
        assert_eq!(
            ws.import_target(server_id, 1),
            ImportTarget::File(FileId(5))
        );
        assert!(matches!(
            ws.lookup_type(server_id, "soft_error::SoftError"),
            TypeLookup::Found(ids) if ids.len() == 1
        ));
    }

    fn build_parallel_test_fixture(count: usize) -> Vec<ExtractedFile> {
        let span = Span::new(1, 1, 0, 10);
        let mut extracted = Vec::with_capacity(count);
        for idx in 0..count {
            let mod_idx = idx.rem_euclid(6);
            let is_test = idx.rem_euclid(9) == 0;
            let mut method = hir::Callable::new(
                format!("run_{}", idx.rem_euclid(4)),
                super::CallableKind::Method,
                Some(format!("com/example/mod{mod_idx}/Outer{idx}")),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            );
            method.is_test = idx.rem_euclid(11) == 0;
            let free_fn = hir::Callable::new(
                format!("helper_{}", idx.rem_euclid(5)),
                super::CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            );
            let file = hir::File {
                package: Some(format!("com.example.mod{mod_idx}")),
                types: vec![
                    struct_decl(&format!("com/example/mod{mod_idx}/Outer{idx}"), span),
                    struct_decl(&format!("com/example/mod{mod_idx}/Outer{idx}$Inner"), span),
                ],
                callables: vec![method, free_fn],
                bindings: vec![
                    hir::Binding::new(
                        format!("GLOBAL_{idx}"),
                        super::BindingSource::ExplicitType {
                            type_name: "int".to_owned(),
                        },
                        None,
                        span,
                        span,
                    ),
                    hir::Binding::new(
                        "local_var".to_owned(),
                        super::BindingSource::ExplicitType {
                            type_name: "int".to_owned(),
                        },
                        Some(0),
                        span,
                        span,
                    ),
                ],
                calls: vec![
                    hir::CallSite::new(
                        "helper_0".to_owned(),
                        None,
                        Vec::new(),
                        Some(1),
                        Span::new(2, 2, 20, 28),
                    ),
                    hir::CallSite::new(
                        "helper_1".to_owned(),
                        None,
                        Vec::new(),
                        Some(0),
                        Span::new(1, 1, 5, 13),
                    ),
                ],
                ..hir::File::default()
            };
            let mut ef = ExtractedFile::new(
                format!("src/com/example/mod{mod_idx}/File{idx}.java"),
                "java",
                is_test,
                file,
            );
            ef.module = Some(format!("mod{mod_idx}"));
            extracted.push(ef);
        }
        extracted
    }

    #[test]
    #[expect(
        clippy::cognitive_complexity,
        reason = "asserts field-by-field parity across every Workspace table"
    )]
    fn parallel_ingest_matches_serial_ingest_and_caches_type_member() {
        let extracted = build_parallel_test_fixture(72);

        let (serial, _) =
            Workspace::ingest_files_serial(extracted.clone(), WorkspaceMeta::default(), false);
        let (parallel, _) =
            Workspace::ingest_files_parallel(extracted.clone(), WorkspaceMeta::default(), false, 4);

        assert_eq!(serial.files.len(), parallel.files.len());
        assert_eq!(serial.types.len(), parallel.types.len());
        assert_eq!(serial.callables.len(), parallel.callables.len());
        assert_eq!(serial.bindings.len(), parallel.bindings.len());
        assert_eq!(serial.calls.len(), parallel.calls.len());
        assert_eq!(serial.interner.len(), parallel.interner.len());
        for (s_entry, p_entry) in serial.interner.iter().zip(parallel.interner.iter()) {
            assert_eq!(s_entry, p_entry);
        }
        assert_eq!(serial.types_by_name, parallel.types_by_name);
        assert_eq!(serial.types_by_short_name, parallel.types_by_short_name);
        assert_eq!(serial.types_by_file, parallel.types_by_file);
        assert_eq!(serial.types_by_file_short, parallel.types_by_file_short);
        assert_eq!(serial.types_by_dir, parallel.types_by_dir);
        assert_eq!(serial.types_by_dir_short, parallel.types_by_dir_short);
        assert_eq!(serial.callables_by_name, parallel.callables_by_name);
        assert_eq!(
            serial.callables_by_owner_method,
            parallel.callables_by_owner_method
        );
        assert_eq!(
            serial.callables_by_name_owner_short,
            parallel.callables_by_name_owner_short
        );
        assert_eq!(serial.callables_by_file, parallel.callables_by_file);
        assert_eq!(serial.callables_by_dir, parallel.callables_by_dir);
        assert_eq!(serial.globals_by_name, parallel.globals_by_name);
        assert_eq!(serial.bindings_by_file_name, parallel.bindings_by_file_name);
        assert_eq!(serial.calls_by_start, parallel.calls_by_start);
        assert_eq!(serial.files_by_path, parallel.files_by_path);
        assert_eq!(serial.files_by_dir, parallel.files_by_dir);
        assert_eq!(serial.files_by_stem, parallel.files_by_stem);
        assert_eq!(serial.indexed_dirs, parallel.indexed_dirs);
        assert_eq!(serial.source_roots, parallel.source_roots);
        assert_eq!(serial.dotted_type_names, parallel.dotted_type_names);
        assert_eq!(serial.file_has_glob_imports, parallel.file_has_glob_imports);
        assert_eq!(serial.has_slash_types, parallel.has_slash_types);

        // Full Workspace::build exercises the parallel path (>= 64 files) and sets lookup_memo_epoch.
        let built = Workspace::build(extracted, WorkspaceMeta::default(), false);
        let fid = FileId(1);
        let first = built.workspace_type_member(fid, "com.example.mod1.Outer1.STATIC_FIELD");
        let second = built.workspace_type_member(fid, "com.example.mod1.Outer1.STATIC_FIELD");
        assert!(first.is_some());
        assert_eq!(first, second);
        assert_eq!(
            built.workspace_type_member(fid, "com.example.mod1.Outer1.Inner"),
            None
        );
    }

    #[test]
    fn diamond_and_cyclic_type_hierarchy_lookups_stay_linear() {
        let span = Span::new(1, 1, 0, 1);
        let mut types = Vec::new();
        let mut callables = Vec::new();
        let levels = 16_usize;

        let make_struct = |name: String, fields: Vec<hir::Field>| {
            TypeDecl::new(
                name,
                TypeKind::Struct,
                Vec::new(),
                fields,
                Vec::new(),
                None,
                span,
            )
        };

        for level in 0..levels {
            let next = level.saturating_add(1);
            let mut fields_a = Vec::new();
            let mut fields_b = Vec::new();
            if next < levels {
                fields_a.push(hir::Field::new(None, format!("Tier{next}A"), span));
                fields_a.push(hir::Field::new(None, format!("Tier{next}B"), span));
                fields_b.push(hir::Field::new(None, format!("Tier{next}A"), span));
                fields_b.push(hir::Field::new(None, format!("Tier{next}B"), span));
            } else {
                fields_a.push(hir::Field::new(
                    Some("leaf_field".to_owned()),
                    "i32".to_owned(),
                    span,
                ));
            }
            types.push(make_struct(format!("Tier{level}A"), fields_a));
            types.push(make_struct(format!("Tier{level}B"), fields_b));
        }

        // Add a mutual inheritance cycle (`CycleAlpha` <-> `CycleBeta`).
        types.push(make_struct(
            "CycleAlpha".to_owned(),
            vec![hir::Field::new(None, "CycleBeta".to_owned(), span)],
        ));
        types.push(make_struct(
            "CycleBeta".to_owned(),
            vec![hir::Field::new(None, "CycleAlpha".to_owned(), span)],
        ));

        callables.push(hir::Callable::new(
            "leaf_method".to_owned(),
            super::CallableKind::Method,
            Some(format!("Tier{}A", levels.saturating_sub(1))),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span,
        ));

        let file = hir::File {
            types,
            callables,
            ..hir::File::default()
        };
        let ws = Workspace::build(
            vec![ExtractedFile::new(
                "src/hierarchy.cpp".to_owned(),
                "cpp",
                false,
                file,
            )],
            WorkspaceMeta::default(),
            false,
        );

        let root_ids = ws.types_named("Tier0A").expect("Tier0A should exist");
        assert_eq!(ws.find_type_field(root_ids, "missing_field", 0), None);
        assert_eq!(
            ws.find_type_field(root_ids, "leaf_field", 0),
            Some((FileId(0), "i32".to_owned()))
        );
        assert!(matches!(
            ws.find_type_methods(root_ids, "missing_method", 0),
            super::MethodLookup::NotFound
        ));
        assert!(matches!(
            ws.find_type_methods(root_ids, "leaf_method", 0),
            super::MethodLookup::Found(cids) if cids.len() == 1
        ));

        let cycle_ids = ws
            .types_named("CycleAlpha")
            .expect("CycleAlpha should exist");
        assert_eq!(ws.find_type_field(cycle_ids, "missing_field", 0), None);
        assert!(matches!(
            ws.find_type_methods(cycle_ids, "missing_method", 0),
            super::MethodLookup::NotFound
        ));
    }

    /// GO-4: Go type identity keeps every type constructor and drops only qualifiers.
    #[test]
    fn go_type_identity_text_keeps_constructors() {
        use super::go_type_identity_text as text;
        assert_ne!(text("*int"), text("int"));
        assert_ne!(text("[]string"), text("string"));
        assert_ne!(text("...any"), text("[]any"));
        assert_ne!(text("map[string]int"), text("int"));
        assert_eq!(text("...interface{}"), text("...any"));
        assert_eq!(text("*sync.Mutex"), text("*Mutex"));
        assert_eq!(text("[]byte"), text("[]uint8"));
        assert_eq!(text("chan  pkg.T"), text("chan T"));
        assert_eq!(text("map[string] *a.Config"), text("map[string]*Config"));
    }

    #[test]
    fn multi_external_embeds_and_find_type_methods_matching() {
        let span = Span::new(1, 1, 0, 1);
        let go_file = hir::File {
            imports: vec![
                Import::new("io".to_owned(), None, None, false, span),
                Import::new("example.com/third".to_owned(), None, None, false, span),
                Import::new("example.com/other".to_owned(), None, None, false, span),
            ],
            types: vec![
                TypeDecl::new(
                    "RC".to_owned(),
                    TypeKind::Interface,
                    Vec::new(),
                    vec![
                        hir::Field::new(None, "io.Writer".to_owned(), span),
                        hir::Field::new(None, "io.Reader".to_owned(), span),
                        hir::Field::new(None, "io.Closer".to_owned(), span),
                    ],
                    Vec::new(),
                    None,
                    span,
                ),
                TypeDecl::new(
                    "TwoUnknown".to_owned(),
                    TypeKind::Struct,
                    Vec::new(),
                    vec![
                        hir::Field::new(None, "third.A".to_owned(), span),
                        hir::Field::new(None, "other.B".to_owned(), span),
                    ],
                    Vec::new(),
                    None,
                    span,
                ),
                TypeDecl::new(
                    "OneUnknown".to_owned(),
                    TypeKind::Struct,
                    Vec::new(),
                    vec![hir::Field::new(None, "third.A".to_owned(), span)],
                    Vec::new(),
                    None,
                    span,
                ),
            ],
            ..hir::File::default()
        };
        let ws = Workspace::build(
            vec![ExtractedFile::new(
                "pkg/rc.go".to_owned(),
                "go",
                false,
                go_file,
            )],
            WorkspaceMeta::default(),
            true,
        );
        let pred = |base: &str, method: &str| match base {
            "io.Reader" => Some(method == "Read"),
            "io.Writer" => Some(method == "Write"),
            "io.Closer" => Some(method == "Close"),
            _ => None,
        };
        let rc_ids = ws.types_named("RC").expect("RC should exist");
        assert_eq!(
            ws.find_type_methods_matching(rc_ids, "Read", 0, &pred),
            super::MethodLookup::ExternalEmbed {
                import_path: "io".to_owned(),
                type_name: "io.Reader".to_owned(),
            }
        );
        assert_eq!(
            ws.find_type_methods_matching(rc_ids, "Close", 0, &pred),
            super::MethodLookup::ExternalEmbed {
                import_path: "io".to_owned(),
                type_name: "io.Closer".to_owned(),
            }
        );
        assert_eq!(
            ws.find_type_methods_matching(rc_ids, "Missing", 0, &pred),
            super::MethodLookup::NotFound
        );
        let two_ids = ws
            .types_named("TwoUnknown")
            .expect("TwoUnknown should exist");
        assert_eq!(
            ws.find_type_methods_matching(two_ids, "Foo", 0, &pred),
            super::MethodLookup::NotFound
        );
        let one_ids = ws
            .types_named("OneUnknown")
            .expect("OneUnknown should exist");
        assert_eq!(
            ws.find_type_methods_matching(one_ids, "Foo", 0, &pred),
            super::MethodLookup::ExternalEmbed {
                import_path: "example.com/third".to_owned(),
                type_name: "third.A".to_owned(),
            }
        );
    }

    #[test]
    fn lone_ambient_dts_hides_bodyless_declarations_while_module_dts_keeps_them() {
        let span = Span::new(1, 1, 0, 1);
        let mut ambient = ExtractedFile::new(
            "globals.d.ts".to_owned(),
            "ts",
            false,
            hir::File {
                types: vec![TypeDecl::new(
                    "Window".to_owned(),
                    TypeKind::Interface,
                    Vec::new(),
                    Vec::new(),
                    vec!["uhTrack".to_owned()],
                    None,
                    span,
                )],
                callables: vec![
                    hir::Callable::new(
                        "uhTrack".to_owned(),
                        super::CallableKind::Method,
                        Some("Window".to_owned()),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        span,
                    )
                    .with_body(false),
                ],
                is_module: false,
                ..hir::File::default()
            },
        );
        ambient.stub_for = vec!["globals.ts".to_owned()];

        let mut mod_dts = ExtractedFile::new(
            "alone.d.ts".to_owned(),
            "ts",
            false,
            hir::File {
                types: vec![TypeDecl::new(
                    "Lone".to_owned(),
                    TypeKind::Interface,
                    Vec::new(),
                    Vec::new(),
                    vec!["go".to_owned()],
                    None,
                    span,
                )],
                callables: vec![
                    hir::Callable::new(
                        "go".to_owned(),
                        super::CallableKind::Method,
                        Some("Lone".to_owned()),
                        Vec::new(),
                        Vec::new(),
                        Vec::new(),
                        span,
                    )
                    .with_body(false),
                ],
                is_module: true,
                ..hir::File::default()
            },
        );
        mod_dts.stub_for = vec!["alone.ts".to_owned()];

        let ws = Workspace::build(vec![ambient, mod_dts], WorkspaceMeta::default(), true);
        assert!(ws.callables_named("uhTrack").is_none());
        let uh_track = ws
            .callables
            .iter()
            .find(|callable| callable.name == "uhTrack")
            .expect("uhTrack callable remains in flat Vec");
        assert!(!uh_track.is_declaration);
        assert!(!uh_track.has_body);

        let go_cids = ws
            .callables_named("go")
            .expect("module .d.ts Lone.go stays visible");
        assert_eq!(go_cids.len(), 1);
        let go_callable = ws.callables.get(go_cids[0].idx()).expect("valid id");
        assert!(go_callable.is_declaration);
    }

    #[test]
    fn generated_extras_roles_go_modules_and_wrapper_server_evidence() {
        let span = Span::new(1, 1, 0, 1);
        let mut proto = hir::File::default();
        proto.types.push(TypeDecl::new(
            "ApiService".to_owned(),
            TypeKind::Interface,
            Vec::new(),
            Vec::new(),
            vec!["Get".to_owned()],
            None,
            span,
        ));
        proto.callables.push(
            hir::Callable::new(
                "Get".to_owned(),
                super::CallableKind::Method,
                Some("ApiService".to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            )
            .with_body(false),
        );
        proto.generated.push(
            hir::GeneratedName::new(
                "go".to_owned(),
                Some("example.com/acme/apipb".to_owned()),
                "ApiServiceServer".to_owned(),
                "ApiService".to_owned(),
            )
            .with_role(hir::GeneratedRole::ServerInterface)
            .with_rpcs(vec![("Get".to_owned(), "Get".to_owned())]),
        );

        let go_wrapper = hir::File {
            imports: vec![Import::new(
                "example.com/acme/apipb".to_owned(),
                None,
                Some("apipb".to_owned()),
                false,
                span,
            )],
            types: vec![
                TypeDecl::new(
                    "WrapperIface".to_owned(),
                    TypeKind::Interface,
                    Vec::new(),
                    vec![hir::Field::new(
                        None,
                        "apipb.ApiServiceServer".to_owned(),
                        span,
                    )],
                    Vec::new(),
                    None,
                    span,
                ),
                struct_decl("ConcreteServer", span),
            ],
            implementations: vec![hir::ImplementsEvidence::new(
                "*ConcreteServer".to_owned(),
                "WrapperIface".to_owned(),
            )],
            ..hir::File::default()
        };

        let ws = Workspace::build(
            vec![
                ExtractedFile::new("proto/api.proto".to_owned(), "proto", false, proto),
                ExtractedFile::new("server/api.go".to_owned(), "go", false, go_wrapper),
            ],
            WorkspaceMeta::default(),
            true,
        );
        assert!(
            ws.generated_extras
                .is_generated_go_module("example.com/acme/apipb")
        );
        assert!(!ws.generated_extras.is_generated_go_module("net/http"));

        let go_file_id = FileId(1);
        let svc_ids = ws.lookup_generated_as(
            go_file_id,
            "apipb.ApiServiceServer",
            hir::GeneratedRole::ServerInterface,
        );
        assert_eq!(svc_ids.len(), 1);
        assert_eq!(
            ws.generated_extras
                .role_of(&svc_ids, "go", "*apipb.ApiServiceServer"),
            Some(hir::GeneratedRole::ServerInterface)
        );
        let concrete_id = ws
            .types_named("ConcreteServer")
            .expect("ConcreteServer exists")[0];
        assert!(
            ws.generated_extras
                .server_evidence
                .contains(&(svc_ids[0], concrete_id))
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "constructs multi-file cfg(test) module tree and verifies both modes"
    )]
    fn exclude_tests_strips_cfg_test_only_modules_and_keeps_shared_modules() {
        let span = Span::new(1, 1, 0, 1);
        let mut lib_hir = hir::File::default();
        lib_hir
            .mod_decls
            .push(ModDecl::new("checks".to_owned(), false, false, span).with_cfg_test(true));
        lib_hir
            .mod_decls
            .push(ModDecl::new("unit".to_owned(), false, false, span).with_cfg_test(true));
        lib_hir
            .mod_decls
            .push(ModDecl::new("shared".to_owned(), false, false, span));
        lib_hir
            .mod_decls
            .push(ModDecl::new("shared_test".to_owned(), false, false, span).with_cfg_test(true));
        lib_hir.types.push(struct_decl("ProdType", span));
        lib_hir.callables.push(hir::Callable::new(
            "prod_fn".to_owned(),
            super::CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span,
        ));

        let checks_hir = hir::File {
            types: vec![struct_decl("CheckType", span)],
            callables: vec![hir::Callable::new(
                "check_helper".to_owned(),
                super::CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            )],
            calls: vec![hir::CallSite::new(
                "prod_fn".to_owned(),
                None,
                Vec::new(),
                Some(0),
                span,
            )],
            ..hir::File::default()
        };

        let mut unit_hir = hir::File::default();
        unit_hir
            .mod_decls
            .push(ModDecl::new("helpers".to_owned(), false, false, span));

        let helpers_hir = hir::File {
            types: vec![struct_decl("HelperType", span)],
            callables: vec![hir::Callable::new(
                "helper_fn".to_owned(),
                super::CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            )],
            ..hir::File::default()
        };

        let shared_hir = hir::File {
            types: vec![struct_decl("SharedType", span)],
            callables: vec![hir::Callable::new(
                "used_in_prod".to_owned(),
                super::CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            )],
            ..hir::File::default()
        };

        let files = vec![
            rust_file(
                "src/lib.rs",
                lib_hir,
                vec![
                    vec!["src/checks.rs".to_owned()],
                    vec!["src/unit/mod.rs".to_owned()],
                    vec!["src/shared.rs".to_owned()],
                    vec!["src/shared.rs".to_owned()],
                ],
            ),
            rust_file("src/checks.rs", checks_hir, Vec::new()),
            rust_file(
                "src/unit/mod.rs",
                unit_hir,
                vec![vec!["src/unit/helpers.rs".to_owned()]],
            ),
            rust_file("src/unit/helpers.rs", helpers_hir, Vec::new()),
            rust_file("src/shared.rs", shared_hir, Vec::new()),
        ];

        let excluded_meta = WorkspaceMeta {
            tests_excluded: true,
            ..WorkspaceMeta::default()
        };
        let ws_excluded = Workspace::build(files.clone(), excluded_meta, false);
        assert!(ws_excluded.files[1].is_test);
        assert!(ws_excluded.files[2].is_test);
        assert!(ws_excluded.files[3].is_test);
        assert!(!ws_excluded.files[4].is_test);
        assert!(ws_excluded.types_named("CheckType").is_none());
        assert!(ws_excluded.types_named("HelperType").is_none());
        assert!(ws_excluded.callables_named("check_helper").is_none());
        assert!(ws_excluded.callables_named("helper_fn").is_none());
        assert!(ws_excluded.types_named("ProdType").is_some());
        assert!(ws_excluded.types_named("SharedType").is_some());
        assert!(ws_excluded.callables_named("used_in_prod").is_some());

        let ws_included = Workspace::build(files, WorkspaceMeta::default(), true);
        assert!(ws_included.files[1].is_test);
        assert!(ws_included.files[3].is_test);
        assert!(!ws_included.files[4].is_test);
        let check_type_id = ws_included
            .types_named("CheckType")
            .expect("CheckType exists with tests")[0];
        assert!(ws_included.types[check_type_id.idx()].is_test);
        let check_fn_id = ws_included
            .callables_named("check_helper")
            .expect("check_helper exists with tests")[0];
        assert!(ws_included.callables[check_fn_id.idx()].is_test);
    }
}
