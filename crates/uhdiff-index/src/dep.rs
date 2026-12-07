//! Thread-local dependency recording and workspace ID remapping.
//!
//! Provides [`DepKey`], memo dependency replay ([`DepSlice`]), stable item keys ([`StableKey`]),
//! dense ID remapping ([`IdRemap`], [`WorkspaceRemap`]), and source-order-preserving
//! [`KeyedIndex`] for push-driven incremental call/type resolution.

use alloc::collections::BTreeSet;
use core::borrow::Borrow;
use core::cell::{Cell, RefCell};
use core::cmp::Ordering;
use core::hash::{Hash, Hasher as _};
use core::iter;
use core::num::NonZeroUsize;
use std::panic;
use std::thread;

use uhdiff_hir::fx::{FxHashMap, FxHashSet, FxHasher};
use uhdiff_hir::hir::BindingSource;
use uhdiff_hir::ids::TypeId;

use crate::{TypeBaseEntry, Workspace, short_type_name};

/// Compact dependency key identifying a single logical read against a [`Workspace`] table.
///
/// Entity IDs are stored unhashed in [`Self::id`] so [`Self::remap`] can translate every
/// recorded dependency into a new workspace revision's ID space in O(1) across multi-commit
/// sessions without re-hashing or re-resolving untouched files. String-hash collisions are
/// strictly conservative (they can only cause an extra file to be re-resolved, never a missed
/// invalidation).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[expect(
    clippy::module_name_repetitions,
    reason = "DepKey is the canonical cross-crate dependency key name"
)]
pub struct DepKey {
    /// Logical [`Workspace`] table tag.
    pub tag: TableTag,
    /// Dense entity ID (`FileId::0`, `TypeId::0`, or `CallableId::0`), or `0` for unkeyed /
    /// string-only tags.
    pub id: u32,
    /// 64-bit `FxHash` of any string key component(s), or `0` for ID-only / global tags.
    pub hash: u64,
}

/// Which entity ID space [`DepKey::id`] belongs to for a given [`TableTag`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::module_name_repetitions,
    reason = "DepIdKind pairs directly with DepKey"
)]
pub enum DepIdKind {
    /// No entity ID (global or string-keyed table).
    None,
    /// `FileId` space (`WorkspaceRemap::files`).
    File,
    /// `TypeId` space (`WorkspaceRemap::types`).
    Type,
    /// `CallableId` space (`WorkspaceRemap::callables`).
    Callable,
}

/// Logical [`Workspace`] table tag mixed into every [`DepKey`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
#[non_exhaustive]
pub enum TableTag {
    /// `Workspace::files[FileId]`.
    File = 1,
    /// `Workspace::types[TypeId]`.
    Type = 2,
    /// `Workspace::callables[CallableId]`.
    Callable = 3,
    /// `Workspace::bindings[idx]`.
    Binding = 4,
    /// `Workspace::files_by_path[path]`.
    FilesByPath = 10,
    /// `Workspace::files_by_dir[dir]`.
    FilesByDir = 11,
    /// `Workspace::files_by_stem[stem]`.
    FilesByStem = 12,
    /// `Workspace::indexed_dirs[dir]`.
    IndexedDirs = 13,
    /// `Workspace::dir_single_language[dir]`.
    DirSingleLanguage = 14,
    /// `Workspace::package_dirs_by_suffix[suffix]`.
    PackageDirsBySuffix = 15,
    /// `Workspace::package_layouts[pkg]`.
    PackageLayout = 16,
    /// `Workspace::package_aliases_by_name[alias]`.
    PackageAlias = 17,
    /// `Workspace::mod_parents[FileId]`.
    ModParents = 18,
    /// `Workspace::import_target(FileId, ..)` (logical key covering the `OnceLock` memo).
    ImportTarget = 19,
    /// `Workspace::swift_module_importers[module]`.
    SwiftModuleImporters = 20,
    /// `Workspace::types_by_name[name]`.
    TypesByName = 30,
    /// `Workspace::types_by_short_name[short_name]`.
    TypesByShortName = 31,
    /// `Workspace::types_by_file[FileId]`.
    TypesByFile = 32,
    /// `Workspace::types_by_file_short[FileId][short_name]`.
    TypesByFileShort = 33,
    /// `Workspace::types_by_dir[dir]`.
    TypesByDir = 34,
    /// `Workspace::types_by_dir_short[dir][short_name]`.
    TypesByDirShort = 35,
    /// `Workspace::type_methods[(TypeId, method_name)]`.
    TypeMethods = 36,
    /// `Workspace::methods_of_type[TypeId]`.
    MethodsOfType = 37,
    /// `Workspace::type_bases[TypeId]`.
    TypeBases = 38,
    /// `Workspace::subtypes[TypeId]`.
    Subtypes = 39,
    /// `Workspace::interface_impl_ids[TypeId]`.
    InterfaceImplIds = 40,
    /// `Workspace::possible_impls[(iface, impl_id)]`.
    PossibleImpls = 41,
    /// `Workspace::interface_method_sets[TypeId]` (logical key covering the `OnceLock` memo).
    InterfaceMethodSet = 42,
    /// `Workspace::structural_method_owners[method_name]`.
    StructuralMethodOwners = 43,
    /// `Workspace::unconstrained_blanket_traits`.
    UnconstrainedBlanketTraits = 44,
    /// `Workspace::stdlib_blanket_traits[trait_name]`.
    StdlibBlanketTraits = 45,
    /// `Workspace::default_method_names[method_name]`.
    DefaultMethodNames = 46,
    /// `Workspace::impl_default_interfaces[TypeId]`.
    ImplDefaultInterfaces = 47,
    /// `Workspace::dispatch_evidence[(iface, impl_id)]`.
    DispatchEvidence = 48,
    /// `Workspace::has_generic_types`.
    HasGenericTypes = 49,
    /// `Workspace::has_slash_types`.
    HasSlashTypes = 50,
    /// `Workspace::constrained_type_param_names[param]`.
    ConstrainedTypeParamNames = 51,
    /// `Workspace::generated_types[(lang, module, name)]`.
    GeneratedTypes = 52,
    /// `Workspace::generated_languages[lang]`.
    GeneratedLanguages = 53,
    /// `Workspace::callables_by_name[name]`.
    CallablesByName = 60,
    /// `Workspace::callables_by_name_owner_short[(name, owner_short)]`.
    CallablesByNameOwnerShort = 61,
    /// `Workspace::callables_by_owner_method[(owner, method)]`.
    CallablesByOwnerMethod = 62,
    /// `Workspace::callables_by_dir[dir]`.
    CallablesByDir = 63,
    /// `Workspace::callables_by_file[FileId]`.
    CallablesByFile = 64,
    /// `Workspace::foreign_impls[(TypeId, method)]`.
    ForeignImpls = 65,
    /// `Workspace::generated_rpcs[(TypeId, lang, method)]`.
    GeneratedRpcs = 66,
    /// `Workspace::workspace_trait_methods[method]`.
    WorkspaceTraitMethods = 67,
    /// `Workspace::external_extension_methods[method]`.
    ExternalExtensionMethods = 68,
    /// `Workspace::globals_by_name[name]`.
    GlobalsByName = 70,
    /// `Workspace::bindings_by_file_name[FileId][name]`.
    BindingsByFileName = 71,
}

impl TableTag {
    /// Returns which entity ID space [`DepKey::id`] belongs to for this table tag.
    #[must_use]
    #[inline]
    pub const fn id_kind(self) -> DepIdKind {
        match self {
            Self::File
            | Self::ModParents
            | Self::ImportTarget
            | Self::TypesByFile
            | Self::TypesByFileShort
            | Self::CallablesByFile
            | Self::BindingsByFileName => DepIdKind::File,
            Self::Type
            | Self::TypeMethods
            | Self::MethodsOfType
            | Self::TypeBases
            | Self::Subtypes
            | Self::InterfaceImplIds
            | Self::InterfaceMethodSet
            | Self::ImplDefaultInterfaces
            | Self::ForeignImpls => DepIdKind::Type,
            Self::Callable => DepIdKind::Callable,
            Self::Binding
            | Self::FilesByPath
            | Self::FilesByDir
            | Self::FilesByStem
            | Self::IndexedDirs
            | Self::DirSingleLanguage
            | Self::PackageDirsBySuffix
            | Self::PackageLayout
            | Self::PackageAlias
            | Self::SwiftModuleImporters
            | Self::TypesByName
            | Self::TypesByShortName
            | Self::TypesByDir
            | Self::TypesByDirShort
            | Self::PossibleImpls
            | Self::StructuralMethodOwners
            | Self::UnconstrainedBlanketTraits
            | Self::StdlibBlanketTraits
            | Self::DefaultMethodNames
            | Self::DispatchEvidence
            | Self::HasGenericTypes
            | Self::HasSlashTypes
            | Self::ConstrainedTypeParamNames
            | Self::GeneratedTypes
            | Self::GeneratedLanguages
            | Self::CallablesByName
            | Self::CallablesByNameOwnerShort
            | Self::CallablesByOwnerMethod
            | Self::CallablesByDir
            | Self::GeneratedRpcs
            | Self::WorkspaceTraitMethods
            | Self::ExternalExtensionMethods
            | Self::GlobalsByName => DepIdKind::None,
        }
    }
}

/// Computes a 64-bit `FxHash` of `val`.
#[inline]
fn hash_val<T>(val: &T) -> u64
where
    T: Hash,
{
    let mut hasher = FxHasher::default();
    val.hash(&mut hasher);
    hasher.finish()
}

impl DepKey {
    /// Creates a dependency key for a table-wide (unkeyed) property.
    #[must_use]
    #[inline]
    pub const fn global(tag: TableTag) -> Self {
        Self {
            tag,
            id: 0,
            hash: 0,
        }
    }

    /// Creates a dependency key for a `u32` entity ID lookup.
    #[must_use]
    #[inline]
    pub const fn from_u32(tag: TableTag, id: u32) -> Self {
        Self { tag, id, hash: 0 }
    }

    /// Creates a dependency key for a `(u32, u32)` pair lookup.
    #[must_use]
    #[inline]
    pub fn from_u32_pair(tag: TableTag, first: u32, second: u32) -> Self {
        Self {
            tag,
            id: 0,
            hash: hash_val(&(first, second)),
        }
    }

    /// Creates a dependency key for a string-keyed lookup.
    #[must_use]
    #[inline]
    pub fn from_str(tag: TableTag, key: &str) -> Self {
        Self {
            tag,
            id: 0,
            hash: hash_val(&key),
        }
    }

    /// Creates a dependency key for a `(str, str)` pair lookup.
    #[must_use]
    #[inline]
    pub fn from_str_pair(tag: TableTag, first: &str, second: &str) -> Self {
        Self {
            tag,
            id: 0,
            hash: hash_val(&(first, second)),
        }
    }

    /// Creates a dependency key for a `(u32, str)` pair lookup.
    #[must_use]
    #[inline]
    pub fn from_u32_str(tag: TableTag, id: u32, key: &str) -> Self {
        Self {
            tag,
            id,
            hash: hash_val(&key),
        }
    }

    /// Translates any entity ID embedded in this key from `old` to `new` using `remap`.
    /// Returns `None` if the referenced entity was deleted.
    #[must_use]
    #[inline]
    pub fn remap(self, remap: &WorkspaceRemap) -> Option<Self> {
        match self.tag.id_kind() {
            DepIdKind::None => Some(self),
            DepIdKind::File => remap.files.map_old(self.id).map(|id| Self { id, ..self }),
            DepIdKind::Type => remap.types.map_old(self.id).map(|id| Self { id, ..self }),
            DepIdKind::Callable => remap
                .callables
                .map_old(self.id)
                .map(|id| Self { id, ..self }),
        }
    }
}

/// Compact copyable slice handle into the thread-local dependency slab for a single memo epoch.
///
/// Replaces per-memo-miss `Box<[DepKey]>` heap allocations with O(1) appends into a flat
/// thread-local `Vec<DepKey>` slab reset whenever [`Workspace::lookup_memo_epoch`] changes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::module_name_repetitions,
    reason = "DepSlice pairs directly with DepKey"
)]
pub struct DepSlice {
    /// Start index in the thread-local slab.
    start: u32,
    /// Number of [`DepKey`] entries (`0` = empty, no slab lookup needed).
    len: u16,
}

impl DepSlice {
    /// Empty dependency slice.
    pub const EMPTY: Self = Self { start: 0, len: 0 };
}

/// Unified thread-local dependency recorder and flat memo slab.
struct DepTls {
    /// Accumulated dependency keys for the active [`record_scope`].
    buf: Vec<DepKey>,
    /// Epoch of the flat memo slab (`slab` resets when epoch changes).
    slab_epoch: u64,
    /// Flat append-only slab holding deduplicated memo dependency slices.
    slab: Vec<DepKey>,
    /// Reusable scratch buffer for sorting/deduping memo frames without heap allocation.
    scratch: Vec<DepKey>,
}

impl DepTls {
    /// Creates an empty recorder + slab.
    const fn new() -> Self {
        Self {
            buf: Vec::new(),
            slab_epoch: 0,
            slab: Vec::new(),
            scratch: Vec::new(),
        }
    }

    /// Pushes `key` unless it equals the immediately preceding recorded key.
    #[inline]
    fn push(&mut self, key: DepKey) {
        if self.buf.last() != Some(&key) {
            self.buf.push(key);
        }
    }

    /// Ensures the memo slab matches `epoch`, clearing it if stale.
    #[inline]
    fn sync_slab_epoch(&mut self, epoch: u64) {
        if self.slab_epoch != epoch {
            self.slab_epoch = epoch;
            self.slab.clear();
        }
    }
}

thread_local! {
    /// Fast-path flag checked before any hashing or `RefCell` borrow.
    static RECORDING: Cell<bool> = const { Cell::new(false) };
    /// Thread-local flat buffer + memo slab.
    static DEP_TLS: RefCell<DepTls> = const { RefCell::new(DepTls::new()) };
}

/// RAII guard restoring [`RECORDING`] and truncating [`DEP_TLS`] on drop (including unwind).
struct RecordGuard {
    /// Previous recording state before entering the scope.
    prev_recording: bool,
    /// Previous buffer length before entering the scope.
    prev_len: usize,
}

impl Drop for RecordGuard {
    fn drop(&mut self) {
        RECORDING.set(self.prev_recording);
        DEP_TLS.with_borrow_mut(|tls| {
            tls.buf.truncate(self.prev_len);
        });
    }
}

/// Returns whether dependency recording is currently active on this thread.
#[must_use]
#[inline]
pub fn is_recording() -> bool {
    RECORDING.get()
}

/// Records `key` into the active thread-local dependency buffer if recording is enabled.
#[inline]
pub fn record(key: DepKey) {
    if !RECORDING.get() {
        return;
    }
    DEP_TLS.with_borrow_mut(|tls| {
        tls.push(key);
    });
}

/// Records a global (unkeyed) dependency if recording is enabled.
#[inline]
pub fn record_global(tag: TableTag) {
    if !RECORDING.get() {
        return;
    }
    record(DepKey::global(tag));
}

/// Records a `u32` ID dependency if recording is enabled.
#[inline]
pub fn record_u32(tag: TableTag, id: u32) {
    if !RECORDING.get() {
        return;
    }
    record(DepKey::from_u32(tag, id));
}

/// Records a `(u32, u32)` pair dependency if recording is enabled.
#[inline]
pub fn record_u32_pair(tag: TableTag, first: u32, second: u32) {
    if !RECORDING.get() {
        return;
    }
    record(DepKey::from_u32_pair(tag, first, second));
}

/// Records a string-keyed dependency if recording is enabled.
#[inline]
pub fn record_str(tag: TableTag, key: &str) {
    if !RECORDING.get() {
        return;
    }
    record(DepKey::from_str(tag, key));
}

/// Records a `(str, str)` pair dependency if recording is enabled.
#[inline]
pub fn record_str_pair(tag: TableTag, first: &str, second: &str) {
    if !RECORDING.get() {
        return;
    }
    record(DepKey::from_str_pair(tag, first, second));
}

/// Records a `(u32, str)` pair dependency if recording is enabled.
#[inline]
pub fn record_u32_str(tag: TableTag, id: u32, key: &str) {
    if !RECORDING.get() {
        return;
    }
    record(DepKey::from_u32_str(tag, id, key));
}

/// Replays a slice of cached memo dependencies into the active thread-local recorder.
#[inline]
pub fn replay(deps: &[DepKey]) {
    if !RECORDING.get() || deps.is_empty() {
        return;
    }
    DEP_TLS.with_borrow_mut(|tls| {
        tls.buf.extend_from_slice(deps);
    });
}

/// Replays a [`DepSlice`] stored in the thread-local memo slab for `epoch`.
///
/// Returns `false` if the slab epoch no longer matches `epoch` (in which case the caller treats
/// the memo probe as a miss and recomputes).
#[must_use]
#[inline]
pub fn replay_slab(epoch: u64, slice: DepSlice) -> bool {
    if !RECORDING.get() {
        return true;
    }
    if slice.len == 0 {
        return true;
    }
    DEP_TLS.with_borrow_mut(|tls| {
        if tls.slab_epoch != epoch {
            return false;
        }
        let Ok(start) = usize::try_from(slice.start) else {
            return false;
        };
        let end = start.saturating_add(usize::from(slice.len));
        if end > tls.slab.len() {
            return false;
        }
        if slice.len == 1 {
            if let Some(&key) = tls.slab.get(start) {
                tls.push(key);
            }
        } else {
            let DepTls {
                buf,
                slab,
                slab_epoch: _,
                scratch: _,
            } = &mut *tls;
            if let Some(entries) = slab.get(start..end) {
                buf.extend_from_slice(entries);
            }
        }
        true
    })
}

/// Starts a nested memo frame when recording is active, returning the start offset into the flat
/// thread-local buffer (or `None` when recording is disabled).
#[must_use]
#[inline]
pub fn begin_memo_frame() -> Option<usize> {
    if !RECORDING.get() {
        return None;
    }
    Some(DEP_TLS.with_borrow(|tls| tls.buf.len()))
}

/// Finishes a nested memo frame started by [`begin_memo_frame`], appending the deduplicated
/// [`DepKey`]s into the thread-local slab for `epoch` with zero per-miss heap allocation.
#[must_use]
pub fn finish_memo_frame_slab(epoch: u64, mark: Option<usize>) -> Option<DepSlice> {
    let start_buf = mark?;
    DEP_TLS.with_borrow_mut(|tls| {
        tls.sync_slab_epoch(epoch);
        let slice_len = tls.buf.len().saturating_sub(start_buf);
        if slice_len == 0 {
            return Some(DepSlice::EMPTY);
        }
        let Ok(slab_start) = u32::try_from(tls.slab.len()) else {
            return None;
        };
        if slice_len == 1 {
            if let Some(&first) = tls.buf.get(start_buf) {
                tls.slab.push(first);
                return Some(DepSlice {
                    start: slab_start,
                    len: 1,
                });
            }
            return Some(DepSlice::EMPTY);
        }
        if slice_len == 2 {
            if let (Some(&first), Some(&second)) = (
                tls.buf.get(start_buf),
                tls.buf.get(start_buf.saturating_add(1)),
            ) {
                tls.slab.push(first);
                if first == second {
                    return Some(DepSlice {
                        start: slab_start,
                        len: 1,
                    });
                }
                tls.slab.push(second);
                return Some(DepSlice {
                    start: slab_start,
                    len: 2,
                });
            }
            return Some(DepSlice::EMPTY);
        }
        let DepTls {
            buf,
            slab,
            scratch,
            slab_epoch: _,
        } = &mut *tls;
        scratch.clear();
        if let Some(entries) = buf.get(start_buf..) {
            scratch.extend_from_slice(entries);
        }
        scratch.sort_unstable();
        scratch.dedup();
        let Ok(len) = u16::try_from(scratch.len()) else {
            return None;
        };
        slab.extend_from_slice(scratch);
        Some(DepSlice {
            start: slab_start,
            len,
        })
    })
}

/// Executes `func` with thread-local dependency recording enabled, returning `(result, deps)` where
/// `deps` is the sorted, deduplicated set of [`DepKey`]s read during `func`.
pub fn record_scope<R, F>(func: F) -> (R, Vec<DepKey>)
where
    F: FnOnce() -> R,
{
    let prev_recording = RECORDING.replace(true);
    let prev_len = DEP_TLS.with_borrow(|tls| tls.buf.len());
    let guard = RecordGuard {
        prev_recording,
        prev_len,
    };
    let result = func();
    let deps = DEP_TLS.with_borrow_mut(|tls| {
        tls.buf.get_mut(prev_len..).map_or_else(Vec::new, |slice| {
            slice.sort_unstable();
            let mut out = Vec::with_capacity(slice.len());
            let mut last: Option<DepKey> = None;
            for &key in slice.iter() {
                if last != Some(key) {
                    out.push(key);
                    last = Some(key);
                }
            }
            out
        })
    });
    drop(guard);
    (result, deps)
}

/// Stable, ID-independent identity of a callable or type declaration across edits that add or
/// remove files or items.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StableKey {
    /// Slash-normalized relative path of the declaring file.
    pub path: String,
    /// Normalized enclosing/owner type name (empty for free functions / top-level types).
    pub owner: String,
    /// Declared short name.
    pub name: String,
    /// Zero-based occurrence index among declarations sharing `(path, owner, name)` in source order.
    pub disambiguator: u32,
}

impl StableKey {
    /// Constructs a [`StableKey`] from its four components.
    #[must_use]
    pub const fn new(path: String, owner: String, name: String, disambiguator: u32) -> Self {
        Self {
            path,
            owner,
            name,
            disambiguator,
        }
    }
}

/// Sentinel value in dense `Vec<u32>` remap tables indicating a deleted or newly added ID.
const MISSING_ID: u32 = u32::MAX;

/// Maximum number of piecewise [`ShiftRun`] entries kept in L1-resident piecewise representation
/// before materializing a dense `Vec<u32>` table.
const MAX_PIECEWISE_RUNS: usize = 128;

/// Contiguous half-open old-ID range `[old_start, old_end)` mapped linearly to
/// `[new_start, new_start + (old_end - old_start))`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ShiftRun {
    /// Inclusive start in the old ID space.
    old_start: u32,
    /// Exclusive end in the old ID space.
    old_end: u32,
    /// Inclusive start in the new ID space.
    new_start: u32,
}

impl ShiftRun {
    /// Exclusive end in the new ID space.
    #[inline]
    const fn new_end(self) -> u32 {
        self.new_start
            .saturating_add(self.old_end.saturating_sub(self.old_start))
    }
}

/// Internal storage for [`IdRemap`].
#[derive(Debug, Clone, PartialEq, Eq)]
enum IdRemapRepr {
    /// Exact identity mapping over `0..len` (zero heap allocation).
    Identity(u32),
    /// Piecewise-linear run-length mapping (L1-cache resident for small edits).
    Piecewise {
        /// Disjoint, non-empty runs sorted by `old_start`.
        runs_by_old: Vec<ShiftRun>,
        /// Disjoint, non-empty runs sorted by `new_start`.
        runs_by_new: Vec<ShiftRun>,
        /// Smallest old ID that is NOT identity-mapped (`old_id < first_shifted => Some(old_id)`).
        first_shifted: u32,
    },
    /// Dense flat array mapping (`MISSING_ID` = deleted/added), 4 bytes per ID.
    Dense {
        /// `old_to_new[old_idx] = new_idx` if survived, `MISSING_ID` if deleted.
        old_to_new: Vec<u32>,
        /// `new_to_old[new_idx] = old_idx` if existed before, `MISSING_ID` if newly added.
        new_to_old: Vec<u32>,
        /// Smallest old ID that is NOT identity-mapped.
        first_shifted: u32,
    },
}

/// Builder that coalesces contiguous `(old_start..old_end -> new_start..)` ranges into an
/// [`IdRemap`], choosing `Identity`, `Piecewise`, or `Dense` automatically.
struct RunBuilder {
    /// Accumulated shift runs.
    runs: Vec<ShiftRun>,
    /// Total length of the old ID space.
    old_len: u32,
    /// Total length of the new ID space.
    new_len: u32,
}

impl RunBuilder {
    /// Creates an empty builder for `old_len` -> `new_len`.
    const fn new(old_len: u32, new_len: u32) -> Self {
        Self {
            runs: Vec::new(),
            old_len,
            new_len,
        }
    }

    /// Appends a contiguous range `[old_start, old_start + len) -> [new_start, new_start + len)`.
    #[inline]
    fn push_range(&mut self, old_start: u32, len: u32, new_start: u32) {
        if len == 0 {
            return;
        }
        let old_end = old_start.saturating_add(len);
        if let Some(last) = self.runs.last_mut()
            && last.old_end == old_start
            && last.new_end() == new_start
        {
            last.old_end = old_end;
            return;
        }
        self.runs.push(ShiftRun {
            old_start,
            old_end,
            new_start,
        });
    }

    /// Coalesces adjacent runs with identical shift in a sorted run slice.
    fn coalesce(runs: &mut Vec<ShiftRun>) {
        if runs.len() <= 1 {
            return;
        }
        let mut write = 0_usize;
        for read in 1..runs.len() {
            let Some(&cur) = runs.get(read) else {
                continue;
            };
            let merged = runs.get_mut(write).is_some_and(|prev| {
                if prev.old_end == cur.old_start && prev.new_end() == cur.new_start {
                    prev.old_end = cur.old_end;
                    true
                } else {
                    false
                }
            });
            if !merged {
                write = write.saturating_add(1);
                if write != read
                    && let Some(slot) = runs.get_mut(write)
                {
                    *slot = cur;
                }
            }
        }
        runs.truncate(write.saturating_add(1));
    }

    /// Finalizes accumulated runs into an [`IdRemap`].
    fn finish(mut self) -> IdRemap {
        let is_old_sorted = self.runs.windows(2).all(|win| {
            win.first()
                .zip(win.get(1))
                .is_none_or(|(left, right)| left.old_end <= right.old_start)
        });
        if !is_old_sorted {
            self.runs.sort_unstable_by_key(|run| run.old_start);
            Self::coalesce(&mut self.runs);
        }

        if self.old_len == self.new_len {
            if self.old_len == 0 {
                return IdRemap {
                    repr: IdRemapRepr::Identity(0),
                };
            }
            if let [only] = self.runs.as_slice()
                && only.old_start == 0
                && only.old_end == self.old_len
                && only.new_start == 0
            {
                return IdRemap {
                    repr: IdRemapRepr::Identity(self.old_len),
                };
            }
        }

        let first_shifted = self.runs.first().map_or(0, |first| {
            if first.old_start == 0 && first.new_start == 0 {
                first.old_end
            } else {
                0
            }
        });

        if self.runs.len() <= MAX_PIECEWISE_RUNS {
            let mut runs_by_new = self.runs.clone();
            let is_new_sorted = runs_by_new.windows(2).all(|win| {
                win.first()
                    .zip(win.get(1))
                    .is_none_or(|(left, right)| left.new_end() <= right.new_start)
            });
            if !is_new_sorted {
                runs_by_new.sort_unstable_by_key(|run| run.new_start);
                Self::coalesce(&mut runs_by_new);
            }
            return IdRemap {
                repr: IdRemapRepr::Piecewise {
                    runs_by_old: self.runs,
                    runs_by_new,
                    first_shifted,
                },
            };
        }

        let old_cap = usize::try_from(self.old_len).unwrap_or(0);
        let new_cap = usize::try_from(self.new_len).unwrap_or(0);
        let mut old_to_new = vec![MISSING_ID; old_cap];
        let mut new_to_old = vec![MISSING_ID; new_cap];
        for run in &self.runs {
            let len = run.old_end.saturating_sub(run.old_start);
            for offset in 0..len {
                let old_raw = run.old_start.saturating_add(offset);
                let new_raw = run.new_start.saturating_add(offset);
                if let Ok(old_idx) = usize::try_from(old_raw)
                    && let Some(slot) = old_to_new.get_mut(old_idx)
                {
                    *slot = new_raw;
                }
                if let Ok(new_idx) = usize::try_from(new_raw)
                    && let Some(slot) = new_to_old.get_mut(new_idx)
                {
                    *slot = old_raw;
                }
            }
        }
        IdRemap {
            repr: IdRemapRepr::Dense {
                old_to_new,
                new_to_old,
                first_shifted,
            },
        }
    }
}

/// Old-ID -> new-ID permutation computed when files, types, or callables are added, edited, or
/// deleted between two workspace revisions.
///
/// Uses zero-allocation `Identity` when unchanged, L1-cache-resident `Piecewise` shift runs for
/// typical edits, and a compact 4-byte-per-ID `Dense` table for large scattered diffs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdRemap {
    /// Selected representation.
    repr: IdRemapRepr,
}

impl Default for IdRemap {
    fn default() -> Self {
        Self {
            repr: IdRemapRepr::Identity(0),
        }
    }
}

impl IdRemap {
    /// Creates an O(1) identity remap for `len` dense IDs (`0..len`).
    #[must_use]
    pub fn identity(len: usize) -> Self {
        Self {
            repr: IdRemapRepr::Identity(u32::try_from(len).unwrap_or(u32::MAX)),
        }
    }

    /// Computes the linear-time bijection between `old_keys` and `new_keys`.
    #[must_use]
    pub fn compute<K>(old_keys: &[K], new_keys: &[K]) -> Self
    where
        K: Eq + Hash,
    {
        let mut new_index: FxHashMap<&K, u32> = FxHashMap::default();
        new_index.reserve(new_keys.len());
        for (idx, key) in new_keys.iter().enumerate() {
            if let Ok(raw) = u32::try_from(idx) {
                let _: Option<u32> = new_index.insert(key, raw);
            }
        }

        let mut old_to_new = Vec::with_capacity(old_keys.len());
        let mut new_to_old = vec![MISSING_ID; new_keys.len()];
        let mut is_identity = old_keys.len() == new_keys.len();
        let mut first_shifted: Option<u32> = None;

        for (old_idx, old_key) in old_keys.iter().enumerate() {
            let mapped = new_index.get(old_key).copied();
            if let Some(new_raw) = mapped {
                let new_usize = usize::try_from(new_raw).unwrap_or(usize::MAX);
                if let (Some(slot), Ok(old_raw)) =
                    (new_to_old.get_mut(new_usize), u32::try_from(old_idx))
                {
                    *slot = old_raw;
                }
                if new_usize != old_idx {
                    is_identity = false;
                    if first_shifted.is_none() {
                        first_shifted = u32::try_from(old_idx).ok();
                    }
                }
                old_to_new.push(new_raw);
            } else {
                is_identity = false;
                if first_shifted.is_none() {
                    first_shifted = u32::try_from(old_idx).ok();
                }
                old_to_new.push(MISSING_ID);
            }
        }

        if is_identity {
            return Self {
                repr: IdRemapRepr::Identity(u32::try_from(old_keys.len()).unwrap_or(u32::MAX)),
            };
        }

        Self {
            repr: IdRemapRepr::Dense {
                old_to_new,
                new_to_old,
                first_shifted: first_shifted
                    .unwrap_or_else(|| u32::try_from(old_keys.len()).unwrap_or(u32::MAX)),
            },
        }
    }

    /// Maps an old dense ID to its new dense ID, or `None` if the item was deleted.
    #[must_use]
    #[inline]
    pub fn map_old(&self, old_id: u32) -> Option<u32> {
        match &self.repr {
            IdRemapRepr::Identity(len) => (old_id < *len).then_some(old_id),
            IdRemapRepr::Piecewise {
                runs_by_old,
                runs_by_new: _,
                first_shifted,
            } => {
                if old_id < *first_shifted {
                    return Some(old_id);
                }
                let idx = runs_by_old.partition_point(|run| run.old_end <= old_id);
                let run = runs_by_old.get(idx)?;
                (old_id >= run.old_start).then(|| {
                    run.new_start
                        .wrapping_add(old_id.wrapping_sub(run.old_start))
                })
            }
            IdRemapRepr::Dense {
                old_to_new,
                new_to_old: _,
                first_shifted,
            } => {
                if old_id < *first_shifted {
                    return Some(old_id);
                }
                let idx = usize::try_from(old_id).ok()?;
                let raw = *old_to_new.get(idx)?;
                (raw != MISSING_ID).then_some(raw)
            }
        }
    }

    /// Maps a new dense ID back to its old dense ID, or `None` if the item was newly added.
    #[must_use]
    #[inline]
    pub fn map_new(&self, new_id: u32) -> Option<u32> {
        match &self.repr {
            IdRemapRepr::Identity(len) => (new_id < *len).then_some(new_id),
            IdRemapRepr::Piecewise {
                runs_by_old: _,
                runs_by_new,
                first_shifted,
            } => {
                if new_id < *first_shifted {
                    return Some(new_id);
                }
                let idx = runs_by_new.partition_point(|run| run.new_end() <= new_id);
                let run = runs_by_new.get(idx)?;
                (new_id >= run.new_start).then(|| {
                    run.old_start
                        .wrapping_add(new_id.wrapping_sub(run.new_start))
                })
            }
            IdRemapRepr::Dense {
                old_to_new: _,
                new_to_old,
                first_shifted,
            } => {
                if new_id < *first_shifted {
                    return Some(new_id);
                }
                let idx = usize::try_from(new_id).ok()?;
                let raw = *new_to_old.get(idx)?;
                (raw != MISSING_ID).then_some(raw)
            }
        }
    }

    /// Returns whether every old ID maps to the exact same new ID with no additions or deletions.
    #[must_use]
    #[inline]
    pub const fn is_identity(&self) -> bool {
        matches!(self.repr, IdRemapRepr::Identity(_))
    }

    /// Returns the smallest old ID that is not identity-mapped (`old_id < first_shifted` is
    /// guaranteed to map to `Some(old_id)`).
    #[must_use]
    #[inline]
    pub const fn first_shifted(&self) -> u32 {
        match &self.repr {
            IdRemapRepr::Identity(len) => *len,
            IdRemapRepr::Piecewise {
                runs_by_old: _,
                runs_by_new: _,
                first_shifted,
            }
            | IdRemapRepr::Dense {
                old_to_new: _,
                new_to_old: _,
                first_shifted,
            } => *first_shifted,
        }
    }

    /// Moves elements of an ID-indexed `Vec<T>` from old ID positions into new ID positions of
    /// length `new_len`, using contiguous slice swaps for piecewise runs.
    #[must_use]
    pub fn remap_vec<T>(&self, mut old: Vec<T>, new_len: usize) -> Vec<T>
    where
        T: Default,
    {
        match &self.repr {
            IdRemapRepr::Identity(_) => {
                if old.len() != new_len {
                    old.resize_with(new_len, T::default);
                }
                old
            }
            IdRemapRepr::Piecewise {
                runs_by_old,
                runs_by_new: _,
                first_shifted: _,
            } => {
                let mut next: Vec<T> = iter::repeat_with(T::default).take(new_len).collect();
                for run in runs_by_old {
                    let Ok(old_s) = usize::try_from(run.old_start) else {
                        continue;
                    };
                    let Ok(old_e) = usize::try_from(run.old_end) else {
                        continue;
                    };
                    let Ok(new_s) = usize::try_from(run.new_start) else {
                        continue;
                    };
                    let clamped_old_e = old_e.min(old.len());
                    if clamped_old_e <= old_s {
                        continue;
                    }
                    let count = clamped_old_e.saturating_sub(old_s);
                    let new_e = new_s.saturating_add(count);
                    if let (Some(src), Some(dst)) = (
                        old.get_mut(old_s..clamped_old_e),
                        next.get_mut(new_s..new_e),
                    ) {
                        dst.swap_with_slice(src);
                    }
                }
                next
            }
            IdRemapRepr::Dense {
                old_to_new,
                new_to_old: _,
                first_shifted: _,
            } => {
                let mut next: Vec<T> = iter::repeat_with(T::default).take(new_len).collect();
                for (val, &new_raw) in old.into_iter().zip(old_to_new) {
                    if new_raw != MISSING_ID
                        && let Ok(new_idx) = usize::try_from(new_raw)
                        && let Some(slot) = next.get_mut(new_idx)
                    {
                        *slot = val;
                    }
                }
                next
            }
        }
    }
}

/// One source-ordered entry inside a [`KeyedIndex`] bucket.
#[derive(Debug, Clone, PartialEq, Eq)]
struct KeyedEntry<V> {
    /// Stable file path key for O(bucket) removal and deterministic cross-file ordering.
    file_path: String,
    /// Declaration order within the file.
    local_ord: u32,
    /// Stored value.
    value: V,
}

/// Incremental, source-order-preserving multi-map (`K -> Vec<V>`) supporting per-file
/// add/update/delete with early cutoff on unchanged buckets.
///
/// Entries within every bucket are kept strictly sorted by `(file_path, local_ord)`, matching the
/// exact order produced by a cold build over path-sorted files.
#[derive(Debug, Clone)]
pub struct KeyedIndex<K, V> {
    /// Table tag used to synthesize [`DepKey`]s for changed buckets.
    tag: TableTag,
    /// Forward multi-map: key -> entries sorted by `(file_path, local_ord)`.
    buckets: FxHashMap<K, Vec<KeyedEntry<V>>>,
    /// Reverse index: `file_path` -> keys that `file_path` currently contributes to.
    keys_by_file: FxHashMap<String, Vec<K>>,
}

impl<K, V> KeyedIndex<K, V>
where
    K: Eq + Hash + Clone + AsRef<str>,
    V: Eq + Clone,
{
    /// Creates an empty [`KeyedIndex`] tagged with `tag`.
    #[must_use]
    pub fn new(tag: TableTag) -> Self {
        Self {
            tag,
            buckets: FxHashMap::default(),
            keys_by_file: FxHashMap::default(),
        }
    }

    /// Reads the values currently stored under `key` (in deterministic `(file_path, local_ord)`
    /// order), recording a [`DepKey`] if thread-local recording is active.
    #[must_use]
    pub fn get(&self, key: &str) -> Vec<V>
    where
        K: Borrow<str>,
    {
        record_str(self.tag, key);
        self.buckets.get(key).map_or_else(Vec::new, |entries| {
            entries.iter().map(|entry| entry.value.clone()).collect()
        })
    }

    /// Replaces all contributions of `file_path` with `new_items` (each `(key, local_ord, value)`),
    /// returning the exact list of [`DepKey`]s whose bucket contents actually changed (early cutoff
    /// when a file edit leaves a key's bucket identical).
    pub fn replace_file(&mut self, file_path: &str, new_items: Vec<(K, u32, V)>) -> Vec<DepKey> {
        let mut touched_keys: BTreeSet<String> = BTreeSet::new();
        let mut affected: FxHashMap<K, Vec<(u32, V)>> = FxHashMap::default();

        if let Some(old_keys) = self.keys_by_file.remove(file_path) {
            for key in old_keys {
                let _: &mut Vec<(u32, V)> = affected.entry(key).or_default();
            }
        }
        let mut new_file_keys: Vec<K> = Vec::new();
        for (key, local_ord, value) in new_items {
            let slot = affected.entry(key.clone()).or_default();
            if slot.is_empty() && !new_file_keys.contains(&key) {
                new_file_keys.push(key);
            }
            slot.push((local_ord, value));
        }
        if !new_file_keys.is_empty() {
            drop(
                self.keys_by_file
                    .insert(file_path.to_owned(), new_file_keys),
            );
        }

        let mut changed_deps = Vec::new();
        #[expect(
            clippy::iter_over_hash_type,
            reason = "changed_deps is sorted and deduplicated before returning"
        )]
        for (key, mut added) in affected {
            added.sort_unstable_by_key(|(ord, _)| *ord);
            let old_bucket = self.buckets.get(&key).cloned().unwrap_or_default();
            let mut next_bucket: Vec<KeyedEntry<V>> = old_bucket
                .iter()
                .filter(|entry| entry.file_path != file_path)
                .cloned()
                .collect();
            for (local_ord, value) in added {
                next_bucket.push(KeyedEntry {
                    file_path: file_path.to_owned(),
                    local_ord,
                    value,
                });
            }
            next_bucket.sort_unstable_by(|left, right| {
                left.file_path
                    .cmp(&right.file_path)
                    .then_with(|| left.local_ord.cmp(&right.local_ord))
            });

            let changed = old_bucket != next_bucket;
            if next_bucket.is_empty() {
                drop(self.buckets.remove(&key));
            } else {
                drop(self.buckets.insert(key.clone(), next_bucket));
            }
            if changed && touched_keys.insert(key.as_ref().to_owned()) {
                changed_deps.push(DepKey::from_str(self.tag, key.as_ref()));
            }
        }
        changed_deps.sort_unstable();
        changed_deps.dedup();
        changed_deps
    }

    /// Removes all contributions of `file_path` (file deletion), returning the [`DepKey`]s of
    /// buckets that changed.
    pub fn remove_file(&mut self, file_path: &str) -> Vec<DepKey> {
        self.replace_file(file_path, Vec::new())
    }
}

/// Stable item key tables extracted from a [`Workspace`] for O(N) ID remapping.
#[derive(Debug, Clone)]
pub struct WorkspaceStableKeys {
    /// File paths in `FileId` order.
    pub files: Vec<String>,
    /// Type keys in `TypeId` order.
    pub types: Vec<StableKey>,
    /// Callable keys in `CallableId` order.
    pub callables: Vec<StableKey>,
}

impl WorkspaceStableKeys {
    /// Extracts deterministic [`StableKey`] lists for every file, type, and callable in `ws`.
    #[must_use]
    pub fn extract(ws: &Workspace) -> Self {
        let files: Vec<String> = ws.files.iter().map(|file| file.rel_path.clone()).collect();

        let mut type_counts: FxHashMap<(u32, &str), u32> = FxHashMap::default();
        let mut types = Vec::with_capacity(ws.types.len());
        for decl in &ws.types {
            let path = ws
                .files
                .get(decl.file_id.idx())
                .map_or("", |file| file.rel_path.as_str());
            let slot = type_counts
                .entry((decl.file_id.0, decl.name.as_str()))
                .or_insert(0);
            let disamb = *slot;
            *slot = slot.saturating_add(1);
            types.push(StableKey::new(
                path.to_owned(),
                String::new(),
                decl.name.clone(),
                disamb,
            ));
        }

        let mut callable_counts: FxHashMap<(u32, &str, &str), u32> = FxHashMap::default();
        let mut callables = Vec::with_capacity(ws.callables.len());
        for callable in &ws.callables {
            let path = ws
                .files
                .get(callable.file_id.idx())
                .map_or("", |file| file.rel_path.as_str());
            let owner = callable.owner_type.as_deref().unwrap_or("");
            let slot = callable_counts
                .entry((callable.file_id.0, owner, callable.name.as_str()))
                .or_insert(0);
            let disamb = *slot;
            *slot = slot.saturating_add(1);
            callables.push(StableKey::new(
                path.to_owned(),
                owner.to_owned(),
                callable.name.clone(),
                disamb,
            ));
        }

        Self {
            files,
            types,
            callables,
        }
    }
}

/// Complete `(FileId, TypeId, CallableId)` permutation between two workspace revisions.
#[derive(Debug, Clone)]
pub struct WorkspaceRemap {
    /// Old `FileId` <-> new `FileId` mapping.
    pub files: IdRemap,
    /// Old `TypeId` <-> new `TypeId` mapping.
    pub types: IdRemap,
    /// Old `CallableId` <-> new `CallableId` mapping.
    pub callables: IdRemap,
}

/// Result of [`WorkspaceRemap::compute_delta`]: `(remap, deleted_old_fidxs, added_new_fidxs, edited_old_new_pairs)`.
pub type DeltaRemap = (WorkspaceRemap, Vec<usize>, Vec<usize>, Vec<(usize, usize)>);

impl WorkspaceRemap {
    /// Creates an O(1) identity [`WorkspaceRemap`] when no file, type, or callable IDs shifted.
    #[must_use]
    pub fn identity(files: usize, types: usize, callables: usize) -> Self {
        Self {
            files: IdRemap::identity(files),
            types: IdRemap::identity(types),
            callables: IdRemap::identity(callables),
        }
    }

    /// Extracts borrowed `(rel_path, type_name, disambiguator)` keys for all types in `ws`.
    fn borrow_types(ws: &Workspace) -> Vec<(&str, &str, u32)> {
        let mut counts: FxHashMap<(u32, &str), u32> = FxHashMap::default();
        let mut out = Vec::with_capacity(ws.types.len());
        for decl in &ws.types {
            let path = ws
                .files
                .get(decl.file_id.idx())
                .map_or("", |file| file.rel_path.as_str());
            let slot = counts
                .entry((decl.file_id.0, decl.name.as_str()))
                .or_insert(0);
            let disamb = *slot;
            *slot = slot.saturating_add(1);
            out.push((path, decl.name.as_str(), disamb));
        }
        out
    }

    /// Extracts borrowed `(rel_path, owner, callable_name, disambiguator)` keys for all callables.
    fn borrow_callables(ws: &Workspace) -> Vec<(&str, &str, &str, u32)> {
        let mut counts: FxHashMap<(u32, &str, &str), u32> = FxHashMap::default();
        let mut out = Vec::with_capacity(ws.callables.len());
        for callable in &ws.callables {
            let path = ws
                .files
                .get(callable.file_id.idx())
                .map_or("", |file| file.rel_path.as_str());
            let owner = callable.owner_type.as_deref().unwrap_or("");
            let slot = counts
                .entry((callable.file_id.0, owner, callable.name.as_str()))
                .or_insert(0);
            let disamb = *slot;
            *slot = slot.saturating_add(1);
            out.push((path, owner, callable.name.as_str(), disamb));
        }
        out
    }

    /// Computes the linear-time ID remapping from `old` to `new` using borrowed key tuples
    /// (zero per-item `String` allocations).
    #[must_use]
    pub fn compute(old: &Workspace, new: &Workspace) -> Self {
        let old_files: Vec<&str> = old
            .files
            .iter()
            .map(|file| file.rel_path.as_str())
            .collect();
        let new_files: Vec<&str> = new
            .files
            .iter()
            .map(|file| file.rel_path.as_str())
            .collect();
        let files = IdRemap::compute(&old_files, &new_files);

        let old_types = Self::borrow_types(old);
        let new_types = Self::borrow_types(new);
        let types = IdRemap::compute(&old_types, &new_types);

        let old_callables = Self::borrow_callables(old);
        let new_callables = Self::borrow_callables(new);
        let callables = IdRemap::compute(&old_callables, &new_callables);

        Self {
            files,
            types,
            callables,
        }
    }

    /// Returns the first entity ID at or after `start_fidx` in a per-file ID table, or `total` if
    /// all files from `start_fidx` onward are empty.
    fn first_id_from<T>(by_file: &[Vec<T>], start_fidx: usize, total: u32, raw: fn(T) -> u32) -> u32
    where
        T: Copy,
    {
        for list in by_file.get(start_fidx..).unwrap_or(&[]) {
            if let Some(&first) = list.first() {
                return raw(first);
            }
        }
        total
    }

    /// Checks whether a per-file entity ID slice is contiguous starting at `expected_start`.
    fn is_contiguous_from<T>(slice: &[T], expected_start: u32, raw: fn(T) -> u32) -> bool
    where
        T: Copy,
    {
        let Some(&first) = slice.first() else {
            return true;
        };
        let Some(&last) = slice.last() else {
            return true;
        };
        let len_u32 = u32::try_from(slice.len()).unwrap_or(u32::MAX);
        raw(first) == expected_start
            && raw(last) >= expected_start
            && raw(last).saturating_sub(expected_start).saturating_add(1) == len_u32
    }

    /// Fast path for [`Self::compute_delta`] when `old.files` and `new.files` have identical
    /// strictly-sorted `rel_path` sequences (no file additions, deletions, or renames).
    ///
    /// Computes `types` and `callables` shift runs in O(`edited_files`) without dereferencing
    /// `types_by_file` / `callables_by_file` for untouched files. Returns `None` if any invariant
    /// does not hold, in which case the caller falls back to the general 2-pointer merge.
    #[expect(
        clippy::cognitive_complexity,
        clippy::too_many_lines,
        reason = "in-place edit fast path coalescing untouched gaps between edited files"
    )]
    fn compute_delta_same_files(
        old: &Workspace,
        new: &Workspace,
        edited_old_indices: &[usize],
    ) -> Option<DeltaRemap> {
        if old.files.len() != new.files.len() {
            return None;
        }
        let workers = thread::available_parallelism().map_or(1, NonZeroUsize::get);
        let all_match_sorted = if workers <= 1 || old.files.len() < 4096 {
            let mut prev_path: Option<&str> = None;
            let mut ok = true;
            for (of, nf) in old.files.iter().zip(&new.files) {
                if of.rel_path != nf.rel_path
                    || prev_path.is_some_and(|prev| prev >= of.rel_path.as_str())
                {
                    ok = false;
                    break;
                }
                prev_path = Some(of.rel_path.as_str());
            }
            ok
        } else {
            let chunk_size = old.files.len().div_ceil(workers).max(512);
            thread::scope(|scope| {
                let handles: Vec<_> = old
                    .files
                    .chunks(chunk_size)
                    .zip(new.files.chunks(chunk_size))
                    .enumerate()
                    .map(|(chunk_idx, (old_chunk, new_chunk))| {
                        let boundary_prev = chunk_idx
                            .checked_mul(chunk_size)
                            .and_then(|start| start.checked_sub(1))
                            .and_then(|prev_idx| old.files.get(prev_idx))
                            .map(|file| file.rel_path.as_str());
                        scope.spawn(move || {
                            let mut prev_path = boundary_prev;
                            for (of, nf) in old_chunk.iter().zip(new_chunk) {
                                if of.rel_path != nf.rel_path
                                    || prev_path.is_some_and(|prev| prev >= of.rel_path.as_str())
                                {
                                    return false;
                                }
                                prev_path = Some(of.rel_path.as_str());
                            }
                            true
                        })
                    })
                    .collect();
                let mut ok = true;
                for handle in handles {
                    if !handle
                        .join()
                        .unwrap_or_else(|payload| panic::resume_unwind(payload))
                    {
                        ok = false;
                    }
                }
                ok
            })
        };
        if !all_match_sorted {
            return None;
        }

        let old_type_total = u32::try_from(old.types.len()).ok()?;
        let new_type_total = u32::try_from(new.types.len()).ok()?;
        let old_call_total = u32::try_from(old.callables.len()).ok()?;
        let new_call_total = u32::try_from(new.callables.len()).ok()?;

        let mut type_runs = RunBuilder::new(old_type_total, new_type_total);
        let mut callable_runs = RunBuilder::new(old_call_total, new_call_total);
        let mut edited_pairs = Vec::with_capacity(edited_old_indices.len());

        let (mut old_type_cur, mut new_type_cur) = (0_u32, 0_u32);
        let (mut old_call_cur, mut new_call_cur) = (0_u32, 0_u32);

        for &fidx in edited_old_indices {
            edited_pairs.push((fidx, fidx));

            let old_type_end =
                Self::first_id_from(&old.types_by_file, fidx, old_type_total, |id| id.0);
            let new_type_end =
                Self::first_id_from(&new.types_by_file, fidx, new_type_total, |id| id.0);
            if old_type_end < old_type_cur || new_type_end < new_type_cur {
                return None;
            }
            let old_type_gap = old_type_end.saturating_sub(old_type_cur);
            let new_type_gap = new_type_end.saturating_sub(new_type_cur);
            if old_type_gap != new_type_gap {
                return None;
            }
            type_runs.push_range(old_type_cur, old_type_gap, new_type_cur);

            let old_types = old.types_by_file.get(fidx).map_or(&[][..], Vec::as_slice);
            let new_types = new.types_by_file.get(fidx).map_or(&[][..], Vec::as_slice);
            if !Self::is_contiguous_from(old_types, old_type_end, |id| id.0)
                || !Self::is_contiguous_from(new_types, new_type_end, |id| id.0)
            {
                return None;
            }
            let mut type_counts: FxHashMap<&str, u32> = FxHashMap::default();
            let mut type_new_map: FxHashMap<(&str, u32), u32> = FxHashMap::default();
            for &nt in new_types {
                if let Some(decl) = new.types.get(nt.idx()) {
                    let count = type_counts.entry(decl.name.as_str()).or_insert(0);
                    let disamb = *count;
                    *count = count.saturating_add(1);
                    let _: Option<u32> = type_new_map.insert((decl.name.as_str(), disamb), nt.0);
                }
            }
            type_counts.clear();
            for &ot in old_types {
                if let Some(decl) = old.types.get(ot.idx()) {
                    let count = type_counts.entry(decl.name.as_str()).or_insert(0);
                    let disamb = *count;
                    *count = count.saturating_add(1);
                    if let Some(&nt_raw) = type_new_map.get(&(decl.name.as_str(), disamb)) {
                        type_runs.push_range(ot.0, 1, nt_raw);
                    }
                }
            }
            old_type_cur = old_type_end.saturating_add(u32::try_from(old_types.len()).ok()?);
            new_type_cur = new_type_end.saturating_add(u32::try_from(new_types.len()).ok()?);

            let old_call_end =
                Self::first_id_from(&old.callables_by_file, fidx, old_call_total, |id| id.0);
            let new_call_end =
                Self::first_id_from(&new.callables_by_file, fidx, new_call_total, |id| id.0);
            if old_call_end < old_call_cur || new_call_end < new_call_cur {
                return None;
            }
            let old_call_gap = old_call_end.saturating_sub(old_call_cur);
            let new_call_gap = new_call_end.saturating_sub(new_call_cur);
            if old_call_gap != new_call_gap {
                return None;
            }
            callable_runs.push_range(old_call_cur, old_call_gap, new_call_cur);

            let old_callables = old
                .callables_by_file
                .get(fidx)
                .map_or(&[][..], Vec::as_slice);
            let new_callables = new
                .callables_by_file
                .get(fidx)
                .map_or(&[][..], Vec::as_slice);
            if !Self::is_contiguous_from(old_callables, old_call_end, |id| id.0)
                || !Self::is_contiguous_from(new_callables, new_call_end, |id| id.0)
            {
                return None;
            }
            let mut call_counts: FxHashMap<(&str, &str), u32> = FxHashMap::default();
            let mut call_new_map: FxHashMap<(&str, &str, u32), u32> = FxHashMap::default();
            for &nc in new_callables {
                if let Some(callable) = new.callables.get(nc.idx()) {
                    let owner = callable.owner_type.as_deref().unwrap_or("");
                    let count = call_counts
                        .entry((owner, callable.name.as_str()))
                        .or_insert(0);
                    let disamb = *count;
                    *count = count.saturating_add(1);
                    let _: Option<u32> =
                        call_new_map.insert((owner, callable.name.as_str(), disamb), nc.0);
                }
            }
            call_counts.clear();
            for &oc in old_callables {
                if let Some(callable) = old.callables.get(oc.idx()) {
                    let owner = callable.owner_type.as_deref().unwrap_or("");
                    let count = call_counts
                        .entry((owner, callable.name.as_str()))
                        .or_insert(0);
                    let disamb = *count;
                    *count = count.saturating_add(1);
                    if let Some(&nc_raw) =
                        call_new_map.get(&(owner, callable.name.as_str(), disamb))
                    {
                        callable_runs.push_range(oc.0, 1, nc_raw);
                    }
                }
            }
            old_call_cur = old_call_end.saturating_add(u32::try_from(old_callables.len()).ok()?);
            new_call_cur = new_call_end.saturating_add(u32::try_from(new_callables.len()).ok()?);
        }

        if old_type_total < old_type_cur || new_type_total < new_type_cur {
            return None;
        }
        let tail_type_old = old_type_total.saturating_sub(old_type_cur);
        let tail_type_new = new_type_total.saturating_sub(new_type_cur);
        if tail_type_old != tail_type_new {
            return None;
        }
        type_runs.push_range(old_type_cur, tail_type_old, new_type_cur);

        if old_call_total < old_call_cur || new_call_total < new_call_cur {
            return None;
        }
        let tail_call_old = old_call_total.saturating_sub(old_call_cur);
        let tail_call_new = new_call_total.saturating_sub(new_call_cur);
        if tail_call_old != tail_call_new {
            return None;
        }
        callable_runs.push_range(old_call_cur, tail_call_old, new_call_cur);

        let file_count = u32::try_from(old.files.len()).ok()?;
        Some((
            Self {
                files: IdRemap {
                    repr: IdRemapRepr::Identity(file_count),
                },
                types: type_runs.finish(),
                callables: callable_runs.finish(),
            },
            Vec::new(),
            Vec::new(),
            edited_pairs,
        ))
    }

    /// Fallback path for [`Self::compute_delta`] when files are not strictly sorted by `rel_path`.
    fn compute_delta_unsorted(
        old: &Workspace,
        new: &Workspace,
        edited_paths: &FxHashSet<String>,
    ) -> DeltaRemap {
        let remap = Self::compute(old, new);
        let mut deleted = Vec::new();
        let mut added = Vec::new();
        let mut edited = Vec::new();
        for (old_idx, file) in old.files.iter().enumerate() {
            if let Some(new_raw) = remap
                .files
                .map_old(u32::try_from(old_idx).unwrap_or(u32::MAX))
            {
                if edited_paths.contains(&file.rel_path)
                    && let Ok(new_idx) = usize::try_from(new_raw)
                {
                    edited.push((old_idx, new_idx));
                }
            } else {
                deleted.push(old_idx);
            }
        }
        for (new_idx, _) in new.files.iter().enumerate() {
            if remap
                .files
                .map_new(u32::try_from(new_idx).unwrap_or(u32::MAX))
                .is_none()
            {
                added.push(new_idx);
            }
        }
        (remap, deleted, added, edited)
    }

    /// Delta-accelerated [`WorkspaceRemap`] using a 2-pointer merge over path-sorted `files`
    /// and O(1) contiguous shift-run coalescing for untouched files (zero per-item hashing and
    /// zero full-workspace remap allocations for small edits).
    ///
    /// Returns `(remap, deleted_old_fidxs, added_new_fidxs, edited_old_new_fidx_pairs)`.
    /// Falls back to [`Self::compute`] if files are not strictly sorted by `rel_path`.
    #[must_use]
    #[expect(
        clippy::cognitive_complexity,
        clippy::too_many_lines,
        clippy::iter_over_hash_type,
        reason = "2-pointer merge across files, types, and callables in one pass; edited_old_indices is sorted"
    )]
    pub fn compute_delta(
        old: &Workspace,
        new: &Workspace,
        edited_paths: &FxHashSet<String>,
    ) -> DeltaRemap {
        // Pre-resolve edited paths into sorted `old.files` indices via binary search (O(E log F)
        // instead of hashing all F file paths). If `old.files` is not strictly sorted, the
        // 2-pointer pass below detects it and falls back to `compute_delta_unsorted`.
        let mut edited_old_indices: Vec<usize> = Vec::with_capacity(edited_paths.len());
        for path in edited_paths {
            if let Ok(idx) = old
                .files
                .binary_search_by(|file| file.rel_path.as_str().cmp(path.as_str()))
            {
                edited_old_indices.push(idx);
            }
        }
        edited_old_indices.sort_unstable();
        edited_old_indices.dedup();
        if let Some(fast) = Self::compute_delta_same_files(old, new, &edited_old_indices) {
            return fast;
        }
        let mut edited_cursor = 0_usize;

        let mut file_runs = RunBuilder::new(
            u32::try_from(old.files.len()).unwrap_or(u32::MAX),
            u32::try_from(new.files.len()).unwrap_or(u32::MAX),
        );
        let mut type_runs = RunBuilder::new(
            u32::try_from(old.types.len()).unwrap_or(u32::MAX),
            u32::try_from(new.types.len()).unwrap_or(u32::MAX),
        );
        let mut callable_runs = RunBuilder::new(
            u32::try_from(old.callables.len()).unwrap_or(u32::MAX),
            u32::try_from(new.callables.len()).unwrap_or(u32::MAX),
        );

        let mut deleted_files = Vec::new();
        let mut added_files = Vec::new();
        let mut edited_pairs = Vec::new();

        let mut prev_old_path: Option<&str> = None;
        let mut prev_new_path: Option<&str> = None;
        let (mut old_i, mut new_j) = (0_usize, 0_usize);
        while old_i < old.files.len() && new_j < new.files.len() {
            let Some(of) = old.files.get(old_i) else {
                break;
            };
            let Some(nf) = new.files.get(new_j) else {
                break;
            };
            if prev_old_path.is_some_and(|prev| prev >= of.rel_path.as_str())
                || prev_new_path.is_some_and(|prev| prev >= nf.rel_path.as_str())
            {
                return Self::compute_delta_unsorted(old, new, edited_paths);
            }
            match of.rel_path.cmp(&nf.rel_path) {
                Ordering::Equal => {
                    prev_old_path = Some(of.rel_path.as_str());
                    prev_new_path = Some(nf.rel_path.as_str());
                    let old_u32 = u32::try_from(old_i).unwrap_or(u32::MAX);
                    let new_u32 = u32::try_from(new_j).unwrap_or(u32::MAX);
                    file_runs.push_range(old_u32, 1, new_u32);

                    while edited_old_indices
                        .get(edited_cursor)
                        .is_some_and(|&idx| idx < old_i)
                    {
                        edited_cursor = edited_cursor.saturating_add(1);
                    }
                    let is_edited = edited_old_indices.get(edited_cursor) == Some(&old_i);
                    if is_edited {
                        edited_cursor = edited_cursor.saturating_add(1);
                        edited_pairs.push((old_i, new_j));
                    }

                    let old_types = old.types_by_file.get(old_i).map_or(&[][..], Vec::as_slice);
                    let new_types = new.types_by_file.get(new_j).map_or(&[][..], Vec::as_slice);
                    if !is_edited && old_types.len() == new_types.len() {
                        if let (Some(&o_first), Some(&o_last), Some(&n_first), Some(&n_last)) = (
                            old_types.first(),
                            old_types.last(),
                            new_types.first(),
                            new_types.last(),
                        ) {
                            let len_u32 = u32::try_from(old_types.len()).unwrap_or(u32::MAX);
                            if o_last.0 >= o_first.0
                                && n_last.0 >= n_first.0
                                && o_last.0.saturating_sub(o_first.0).saturating_add(1) == len_u32
                                && n_last.0.saturating_sub(n_first.0).saturating_add(1) == len_u32
                            {
                                type_runs.push_range(o_first.0, len_u32, n_first.0);
                            } else {
                                for (&ot, &nt) in old_types.iter().zip(new_types) {
                                    type_runs.push_range(ot.0, 1, nt.0);
                                }
                            }
                        }
                    } else {
                        let mut counts: FxHashMap<&str, u32> = FxHashMap::default();
                        let mut new_map: FxHashMap<(&str, u32), u32> = FxHashMap::default();
                        for &nt in new_types {
                            if let Some(decl) = new.types.get(nt.idx()) {
                                let count = counts.entry(decl.name.as_str()).or_insert(0);
                                let disamb = *count;
                                *count = count.saturating_add(1);
                                let _: Option<u32> =
                                    new_map.insert((decl.name.as_str(), disamb), nt.0);
                            }
                        }
                        counts.clear();
                        for &ot in old_types {
                            if let Some(decl) = old.types.get(ot.idx()) {
                                let count = counts.entry(decl.name.as_str()).or_insert(0);
                                let disamb = *count;
                                *count = count.saturating_add(1);
                                if let Some(&nt_raw) = new_map.get(&(decl.name.as_str(), disamb)) {
                                    type_runs.push_range(ot.0, 1, nt_raw);
                                }
                            }
                        }
                    }

                    let old_callables = old
                        .callables_by_file
                        .get(old_i)
                        .map_or(&[][..], Vec::as_slice);
                    let new_callables = new
                        .callables_by_file
                        .get(new_j)
                        .map_or(&[][..], Vec::as_slice);
                    if !is_edited && old_callables.len() == new_callables.len() {
                        if let (Some(&o_first), Some(&o_last), Some(&n_first), Some(&n_last)) = (
                            old_callables.first(),
                            old_callables.last(),
                            new_callables.first(),
                            new_callables.last(),
                        ) {
                            let len_u32 = u32::try_from(old_callables.len()).unwrap_or(u32::MAX);
                            if o_last.0 >= o_first.0
                                && n_last.0 >= n_first.0
                                && o_last.0.saturating_sub(o_first.0).saturating_add(1) == len_u32
                                && n_last.0.saturating_sub(n_first.0).saturating_add(1) == len_u32
                            {
                                callable_runs.push_range(o_first.0, len_u32, n_first.0);
                            } else {
                                for (&oc, &nc) in old_callables.iter().zip(new_callables) {
                                    callable_runs.push_range(oc.0, 1, nc.0);
                                }
                            }
                        }
                    } else {
                        let mut counts: FxHashMap<(&str, &str), u32> = FxHashMap::default();
                        let mut new_map: FxHashMap<(&str, &str, u32), u32> = FxHashMap::default();
                        for &nc in new_callables {
                            if let Some(callable) = new.callables.get(nc.idx()) {
                                let owner = callable.owner_type.as_deref().unwrap_or("");
                                let count =
                                    counts.entry((owner, callable.name.as_str())).or_insert(0);
                                let disamb = *count;
                                *count = count.saturating_add(1);
                                let _: Option<u32> =
                                    new_map.insert((owner, callable.name.as_str(), disamb), nc.0);
                            }
                        }
                        counts.clear();
                        for &oc in old_callables {
                            if let Some(callable) = old.callables.get(oc.idx()) {
                                let owner = callable.owner_type.as_deref().unwrap_or("");
                                let count =
                                    counts.entry((owner, callable.name.as_str())).or_insert(0);
                                let disamb = *count;
                                *count = count.saturating_add(1);
                                if let Some(&nc_raw) =
                                    new_map.get(&(owner, callable.name.as_str(), disamb))
                                {
                                    callable_runs.push_range(oc.0, 1, nc_raw);
                                }
                            }
                        }
                    }

                    old_i = old_i.saturating_add(1);
                    new_j = new_j.saturating_add(1);
                }
                Ordering::Less => {
                    prev_old_path = Some(of.rel_path.as_str());
                    deleted_files.push(old_i);
                    old_i = old_i.saturating_add(1);
                }
                Ordering::Greater => {
                    prev_new_path = Some(nf.rel_path.as_str());
                    added_files.push(new_j);
                    new_j = new_j.saturating_add(1);
                }
            }
        }
        while old_i < old.files.len() {
            if let Some(of) = old.files.get(old_i) {
                if prev_old_path.is_some_and(|prev| prev >= of.rel_path.as_str()) {
                    return Self::compute_delta_unsorted(old, new, edited_paths);
                }
                prev_old_path = Some(of.rel_path.as_str());
            }
            deleted_files.push(old_i);
            old_i = old_i.saturating_add(1);
        }
        while new_j < new.files.len() {
            if let Some(nf) = new.files.get(new_j) {
                if prev_new_path.is_some_and(|prev| prev >= nf.rel_path.as_str()) {
                    return Self::compute_delta_unsorted(old, new, edited_paths);
                }
                prev_new_path = Some(nf.rel_path.as_str());
            }
            added_files.push(new_j);
            new_j = new_j.saturating_add(1);
        }

        (
            Self {
                files: file_runs.finish(),
                types: type_runs.finish(),
                callables: callable_runs.finish(),
            },
            deleted_files,
            added_files,
            edited_pairs,
        )
    }
}

/// Cycle-safe S3 worklist propagating type-hierarchy invalidations across `subtypes`,
/// `type_bases`, and `interface_impl_ids` in `ws`.
#[must_use]
pub fn propagate_type_hierarchy_dirty(ws: &Workspace, seeds: &[TypeId]) -> FxHashSet<TypeId> {
    let mut visited: FxHashSet<TypeId> = FxHashSet::default();
    let mut queue: Vec<TypeId> = Vec::with_capacity(seeds.len());
    for &tid in seeds {
        if visited.insert(tid) {
            queue.push(tid);
        }
    }
    let mut head = 0_usize;
    loop {
        while let Some(&cur) = queue.get(head) {
            head = head.saturating_add(1);
            if let Some(subs) = ws.subtypes.get(&cur) {
                for &sub in subs {
                    if visited.insert(sub) {
                        queue.push(sub);
                    }
                }
            }
            if let Some(impls) = ws.interface_impl_ids.get(&cur) {
                for &imp in impls {
                    if visited.insert(imp) {
                        queue.push(imp);
                    }
                }
            }
            if let Some(bases) = ws.type_bases.get(cur.idx()) {
                for entry in bases {
                    if let TypeBaseEntry::Workspace(base_ids) = entry {
                        for &base in base_ids {
                            if visited.insert(base) {
                                queue.push(base);
                            }
                        }
                    }
                }
            }
        }
        // Reverse `interface_impl_ids` step: if a concrete type in `visited` structurally or
        // nominally implements an interface `iface` not yet in `visited`, enqueue `iface` so
        // its `InterfaceImplIds` deps and override edges are invalidated too.
        let prev_len = queue.len();
        #[expect(
            clippy::iter_over_hash_type,
            reason = "BFS reachability set is order-independent"
        )]
        for (&iface, impls) in &ws.interface_impl_ids {
            if !visited.contains(&iface) && impls.iter().any(|imp| visited.contains(imp)) {
                let _: bool = visited.insert(iface);
                queue.push(iface);
            }
        }
        if queue.len() == prev_len {
            break;
        }
    }
    visited
}

/// Computes the set of [`DepKey`]s (in `old`'s ID space for ID-keyed tags, and by string for
/// string-keyed tags) that changed between `old` and `new`.
#[must_use]
#[expect(
    clippy::cognitive_complexity,
    clippy::too_many_lines,
    reason = "diffs all tracked Workspace entity and lookup tables in one pass"
)]
pub fn diff_workspace_dep_keys(
    old: &Workspace,
    new: &Workspace,
    remap: &WorkspaceRemap,
) -> FxHashSet<DepKey> {
    let mut changed: FxHashSet<DepKey> = FxHashSet::default();

    // 1. Diff files (deleted, modified, added).
    for old_file in &old.files {
        let old_fid = old_file.id.0;
        let Some(new_fid) = remap.files.map_old(old_fid) else {
            let _: bool = changed.insert(DepKey::from_u32(TableTag::File, old_fid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::ImportTarget, old_fid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::TypesByFile, old_fid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::CallablesByFile, old_fid));
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::FilesByPath, &old_file.rel_path));
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::FilesByDir, &old_file.dir_path));
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::TypesByDir, &old_file.dir_path));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::CallablesByDir,
                &old_file.dir_path,
            ));
            if old_file.language_id == "swift" {
                for imp in &old_file.imports {
                    let _: bool =
                        changed.insert(DepKey::from_str(TableTag::SwiftModuleImporters, &imp.path));
                }
            }
            continue;
        };
        let Ok(new_fidx) = usize::try_from(new_fid) else {
            continue;
        };
        let Some(new_file) = new.files.get(new_fidx) else {
            continue;
        };
        let imports_changed = old_file.imports.len() != new_file.imports.len()
            || old_file
                .imports
                .iter()
                .zip(&new_file.imports)
                .any(|(left, right)| {
                    left.path != right.path
                        || left.symbol != right.symbol
                        || left.alias != right.alias
                        || left.is_glob != right.is_glob
                });
        if imports_changed
            || old_file.os_tags != new_file.os_tags
            || old_file.package != new_file.package
            || old_file.module != new_file.module
            || old_file.is_test != new_file.is_test
        {
            let _: bool = changed.insert(DepKey::from_u32(TableTag::File, old_fid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::ImportTarget, old_fid));
            if old_file.language_id == "swift" {
                for imp in old_file.imports.iter().chain(&new_file.imports) {
                    let _: bool =
                        changed.insert(DepKey::from_str(TableTag::SwiftModuleImporters, &imp.path));
                }
            }
        }
    }
    for new_file in &new.files {
        if remap.files.map_new(new_file.id.0).is_none() {
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::FilesByPath, &new_file.rel_path));
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::FilesByDir, &new_file.dir_path));
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::TypesByDir, &new_file.dir_path));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::CallablesByDir,
                &new_file.dir_path,
            ));
            if new_file.language_id == "swift" {
                for imp in &new_file.imports {
                    let _: bool =
                        changed.insert(DepKey::from_str(TableTag::SwiftModuleImporters, &imp.path));
                }
            }
        }
    }

    // 2. Diff types (deleted, modified, added).
    for old_ty in &old.types {
        let old_tid = old_ty.id.0;
        let old_dir = old
            .files
            .get(old_ty.file_id.idx())
            .map_or("", |file| file.dir_path.as_str());
        let Some(new_tid) = remap.types.map_old(old_tid) else {
            let _: bool = changed.insert(DepKey::from_u32(TableTag::Type, old_tid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::TypeBases, old_tid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::InterfaceMethodSet, old_tid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::TypesByFile, old_ty.file_id.0));
            let _: bool = changed.insert(DepKey::from_str(TableTag::TypesByDir, old_dir));
            let _: bool = changed.insert(DepKey::from_str(TableTag::TypesByName, &old_ty.name));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::TypesByShortName,
                short_type_name(&old_ty.name),
            ));
            continue;
        };
        let Ok(new_tidx) = usize::try_from(new_tid) else {
            continue;
        };
        let Some(new_ty) = new.types.get(new_tidx) else {
            continue;
        };
        let fields_changed = old_ty.fields.len() != new_ty.fields.len()
            || old_ty
                .fields
                .iter()
                .zip(&new_ty.fields)
                .any(|(left, right)| left.name != right.name || left.type_name != right.type_name);
        if fields_changed
            || old_ty.kind != new_ty.kind
            || old_ty.type_params != new_ty.type_params
            || old_ty.methods != new_ty.methods
            || old_ty.alias_target != new_ty.alias_target
            || old_ty.is_test != new_ty.is_test
            || old_ty.namespace != new_ty.namespace
        {
            let _: bool = changed.insert(DepKey::from_u32(TableTag::Type, old_tid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::TypeBases, old_tid));
            let _: bool = changed.insert(DepKey::from_u32(TableTag::InterfaceMethodSet, old_tid));
            let _: bool = changed.insert(DepKey::from_str(TableTag::TypesByName, &old_ty.name));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::TypesByShortName,
                short_type_name(&old_ty.name),
            ));
        }
    }
    for new_ty in &new.types {
        if remap.types.map_new(new_ty.id.0).is_none() {
            let new_dir = new
                .files
                .get(new_ty.file_id.idx())
                .map_or("", |file| file.dir_path.as_str());
            if let Some(old_fid) = remap.files.map_new(new_ty.file_id.0) {
                let _: bool = changed.insert(DepKey::from_u32(TableTag::TypesByFile, old_fid));
            }
            let _: bool = changed.insert(DepKey::from_str(TableTag::TypesByDir, new_dir));
            let _: bool = changed.insert(DepKey::from_str(TableTag::TypesByName, &new_ty.name));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::TypesByShortName,
                short_type_name(&new_ty.name),
            ));
        }
    }

    // 3. Diff callables (deleted, signature-changed, added).
    for old_c in &old.callables {
        let old_cid = old_c.id.0;
        let Some(new_cid) = remap.callables.map_old(old_cid) else {
            let _: bool = changed.insert(DepKey::from_u32(TableTag::Callable, old_cid));
            let _: bool =
                changed.insert(DepKey::from_u32(TableTag::CallablesByFile, old_c.file_id.0));
            let _: bool = changed.insert(DepKey::from_str(TableTag::CallablesByName, &old_c.name));
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::DefaultMethodNames, &old_c.name));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::WorkspaceTraitMethods,
                &old_c.name,
            ));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::ExternalExtensionMethods,
                &old_c.name,
            ));
            if let Some(owner) = old_c.owner_type.as_deref() {
                let _: bool = changed.insert(DepKey::from_str_pair(
                    TableTag::CallablesByOwnerMethod,
                    owner,
                    &old_c.name,
                ));
                for &tid in old.types_named(owner).unwrap_or(&[]) {
                    let _: bool = changed.insert(DepKey::from_u32_str(
                        TableTag::TypeMethods,
                        tid.0,
                        &old_c.name,
                    ));
                }
            }
            continue;
        };
        let Ok(new_cidx) = usize::try_from(new_cid) else {
            continue;
        };
        let Some(new_c) = new.callables.get(new_cidx) else {
            continue;
        };
        let sig_changed = old_c.kind != new_c.kind
            || old_c.owner_type != new_c.owner_type
            || old_c.type_params != new_c.type_params
            || old_c.param_types != new_c.param_types
            || old_c.return_types != new_c.return_types
            || old_c.is_test != new_c.is_test
            || old_c.is_property != new_c.is_property
            || old_c.is_static != new_c.is_static
            || old_c.consumes_self != new_c.consumes_self
            || old_c.owner_is_ref != new_c.owner_is_ref
            || old_c.is_c_exported != new_c.is_c_exported
            || old_c.c_abi_export != new_c.c_abi_export
            || old_c.visibility != new_c.visibility
            || old_c.is_variadic != new_c.is_variadic
            || old_c.optional_params != new_c.optional_params
            || old_c.param_labels != new_c.param_labels
            || old_c.is_final != new_c.is_final
            || old_c.is_virtual != new_c.is_virtual
            || old_c.has_body != new_c.has_body
            || old_c.is_declaration != new_c.is_declaration
            || old_c.implements != new_c.implements;
        if sig_changed {
            let _: bool = changed.insert(DepKey::from_u32(TableTag::Callable, old_cid));
            let _: bool = changed.insert(DepKey::from_str(TableTag::CallablesByName, &old_c.name));
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::DefaultMethodNames, &old_c.name));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::WorkspaceTraitMethods,
                &old_c.name,
            ));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::ExternalExtensionMethods,
                &old_c.name,
            ));
            if let Some(owner) = old_c.owner_type.as_deref() {
                let _: bool = changed.insert(DepKey::from_str_pair(
                    TableTag::CallablesByOwnerMethod,
                    owner,
                    &old_c.name,
                ));
                for &tid in old.types_named(owner).unwrap_or(&[]) {
                    let _: bool = changed.insert(DepKey::from_u32_str(
                        TableTag::TypeMethods,
                        tid.0,
                        &old_c.name,
                    ));
                }
            }
        }
    }
    for new_c in &new.callables {
        if remap.callables.map_new(new_c.id.0).is_none() {
            if let Some(old_fid) = remap.files.map_new(new_c.file_id.0) {
                let _: bool = changed.insert(DepKey::from_u32(TableTag::CallablesByFile, old_fid));
            }
            let _: bool = changed.insert(DepKey::from_str(TableTag::CallablesByName, &new_c.name));
            let _: bool =
                changed.insert(DepKey::from_str(TableTag::DefaultMethodNames, &new_c.name));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::WorkspaceTraitMethods,
                &new_c.name,
            ));
            let _: bool = changed.insert(DepKey::from_str(
                TableTag::ExternalExtensionMethods,
                &new_c.name,
            ));
            if let Some(owner) = new_c.owner_type.as_deref() {
                let _: bool = changed.insert(DepKey::from_str_pair(
                    TableTag::CallablesByOwnerMethod,
                    owner,
                    &new_c.name,
                ));
                for &new_tid in new.types_named(owner).unwrap_or(&[]) {
                    if let Some(old_tid) = remap.types.map_new(new_tid.0) {
                        let _: bool = changed.insert(DepKey::from_u32_str(
                            TableTag::TypeMethods,
                            old_tid,
                            &new_c.name,
                        ));
                    }
                }
            }
        }
    }

    // 4. Diff global bindings (by name).
    let mut old_globals: FxHashMap<&str, Vec<(&str, &BindingSource)>> = FxHashMap::default();
    for binding in &old.bindings {
        if binding.enclosing_callable.is_none() {
            let path = old
                .files
                .get(binding.file_id.idx())
                .map_or("", |file| file.rel_path.as_str());
            old_globals
                .entry(binding.name.as_str())
                .or_default()
                .push((path, &binding.source));
        }
    }
    let mut new_globals: FxHashMap<&str, Vec<(&str, &BindingSource)>> = FxHashMap::default();
    for binding in &new.bindings {
        if binding.enclosing_callable.is_none() {
            let path = new
                .files
                .get(binding.file_id.idx())
                .map_or("", |file| file.rel_path.as_str());
            new_globals
                .entry(binding.name.as_str())
                .or_default()
                .push((path, &binding.source));
        }
    }
    #[expect(
        clippy::iter_over_hash_type,
        reason = "inserting into FxHashSet<DepKey> is order-independent"
    )]
    for (&name, old_list) in &old_globals {
        if new_globals.get(name) != Some(old_list) {
            let _: bool = changed.insert(DepKey::from_str(TableTag::GlobalsByName, name));
        }
    }
    #[expect(
        clippy::iter_over_hash_type,
        reason = "inserting into FxHashSet<DepKey> is order-independent"
    )]
    for &name in new_globals.keys() {
        if !old_globals.contains_key(name) {
            let _: bool = changed.insert(DepKey::from_str(TableTag::GlobalsByName, name));
        }
    }

    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keyed_index_preserves_source_order_and_early_cutoffs() {
        let mut idx: KeyedIndex<String, String> = KeyedIndex::new(TableTag::CallablesByName);
        let d1 = idx.replace_file(
            "b.go",
            vec![
                ("run".to_owned(), 0, "b::run0".to_owned()),
                ("run".to_owned(), 1, "b::run1".to_owned()),
            ],
        );
        assert_eq!(d1.len(), 1);
        let d2 = idx.replace_file("a.go", vec![("run".to_owned(), 0, "a::run0".to_owned())]);
        assert_eq!(d2.len(), 1);

        let (vals, deps) = record_scope(|| idx.get("run"));
        assert_eq!(vals, vec!["a::run0", "b::run0", "b::run1"]);
        assert_eq!(
            deps,
            vec![DepKey::from_str(TableTag::CallablesByName, "run")]
        );

        let d_noop = idx.replace_file("a.go", vec![("run".to_owned(), 0, "a::run0".to_owned())]);
        assert!(d_noop.is_empty(), "unchanged bucket must early-cutoff");

        let d_del = idx.remove_file("a.go");
        assert_eq!(
            d_del,
            vec![DepKey::from_str(TableTag::CallablesByName, "run")]
        );
        assert_eq!(idx.get("run"), vec!["b::run0", "b::run1"]);
    }

    #[test]
    fn id_remap_handles_identity_insert_and_delete() {
        let old = vec!["a.go", "b.go", "c.go"];
        let same = IdRemap::compute(&old, &old);
        assert!(same.is_identity());
        assert_eq!(same.map_old(1), Some(1));

        let with_insert = vec!["0.go", "a.go", "b.go", "c.go"];
        let ins = IdRemap::compute(&old, &with_insert);
        assert!(!ins.is_identity());
        assert_eq!(ins.map_old(0), Some(1));
        assert_eq!(ins.map_old(2), Some(3));
        assert_eq!(ins.map_new(0), None);
        assert_eq!(ins.map_new(2), Some(1));

        let with_delete = vec!["a.go", "c.go"];
        let del = IdRemap::compute(&old, &with_delete);
        assert_eq!(del.map_old(0), Some(0));
        assert_eq!(del.map_old(1), None);
        assert_eq!(del.map_old(2), Some(1));
    }
}
