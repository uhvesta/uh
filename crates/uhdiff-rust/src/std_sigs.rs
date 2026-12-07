//! Generic-aware signatures of the standard library: the type a method call yields given the
//! full type of its receiver (`HashMap<K, Vec<T>>::get` -> `Option<Vec<T>>`), and the types
//! of the parameters of a closure passed to it (`Option<T>::map(|x| ..)` -> `x: T`).
//!
//! Every row states the real signature. A method this table does not know yields
//! [`RTy::Unknown`]: the caller then falls back to the name-keyed chain model.

#![expect(
    clippy::field_scoped_visibility_modifiers,
    reason = "crate-private parts of a type shared by the extractor modules"
)]

use alloc::sync::Arc;

use crate::defer::Op;
use crate::extract::Ty;

/// The type of a Rust value, references erased (`&T`, `&mut T` are `T`).
#[derive(Debug, Clone, Default)]
pub(crate) enum RTy {
    /// Not known.
    #[default]
    Unknown,
    /// `!`: the expression diverges.
    Never,
    /// `()`.
    Unit,
    /// A standard-library type by its canonical name, with its type arguments: `Vec<T>`,
    /// `HashMap<K, V>`, `usize`, `str`; `slice` is `[T]`, `Iterator` any iterator yielding
    /// its argument.
    Std(&'static str, Vec<Self>),
    /// A type of the workspace or of a third-party crate.
    Ws(Box<WsTy>),
    /// A tuple.
    Tuple(Vec<Self>),
    /// A callable returning the boxed type.
    Func(Box<Self>),
    /// A type only the whole workspace can finish: an operation on a value whose type is
    /// declared in another file ([`crate::defer`]).
    Later(Arc<Op>),
}

/// A non-std type: what the type lowering made of its source spelling.
#[derive(Debug, Clone)]
pub(crate) struct WsTy {
    /// The lowered type.
    pub(crate) ty: Ty,
    /// The name of the file-level declaration of this file it names, if it names one.
    pub(crate) local: Option<String>,
    /// The std type whose methods it has (`FxHashMap<K, V>` -> `HashMap<K, V>`), if any.
    pub(crate) view: RTy,
    /// The file whose scope the lowered type is spelled in, as the core numbers it; `None`
    /// for the file being lowered.
    pub(crate) scope: Option<u32>,
    /// The type arguments it is written with (`Wrapper<Entry>` -> `[Entry]`), which stand
    /// for the type parameters in the signatures of its declaration ([`crate::defer`]).
    pub(crate) args: Vec<RTy>,
}

/// What a signature needs to know about the call it types.
#[derive(Debug, Clone)]
pub(crate) enum Ask {
    /// The type of the argument at this index.
    Arg(usize),
    /// The type the callable argument at this index returns when called with these types.
    Ret(usize, Vec<RTy>),
    /// The type argument at this index of the call's turbofish.
    Turbofish(usize),
    /// Whether the argument at this index is a range expression (`v.get(1..)`).
    IsRange(usize),
}

/// Answers an [`Ask`] about the call being typed.
pub(crate) type Asker<'ask> = &'ask mut dyn FnMut(Ask) -> RTy;

impl RTy {
    /// The std type `name` with `args`.
    pub(crate) const fn std(name: &'static str, args: Vec<Self>) -> Self {
        Self::Std(name, args)
    }

    /// A std type without type arguments.
    pub(crate) const fn prim(name: &'static str) -> Self {
        Self::Std(name, Vec::new())
    }

    /// `Option<inner>`.
    pub(crate) fn opt(inner: Self) -> Self {
        Self::Std("Option", vec![inner])
    }

    /// `Result<ok, err>`.
    pub(crate) fn res(ok: Self, err: Self) -> Self {
        Self::Std("Result", vec![ok, err])
    }

    /// An iterator yielding `item`.
    pub(crate) fn iter(item: Self) -> Self {
        Self::Std("Iterator", vec![item])
    }

    /// `[elem]`.
    pub(crate) fn slice(elem: Self) -> Self {
        Self::Std("slice", vec![elem])
    }

    /// `Vec<elem>`.
    pub(crate) fn vec(elem: Self) -> Self {
        Self::Std("Vec", vec![elem])
    }

    /// The canonical std name of the type, seen through a non-std type's std view.
    pub(crate) fn head(&self) -> Option<&'static str> {
        match self {
            Self::Std(name, _) => Some(name),
            Self::Ws(ws) => ws.view.head(),
            Self::Unknown
            | Self::Never
            | Self::Unit
            | Self::Tuple(_)
            | Self::Func(_)
            | Self::Later(_) => None,
        }
    }

    /// The type argument at `idx`, [`RTy::Unknown`] when absent.
    pub(crate) fn arg(&self, idx: usize) -> Self {
        match self {
            Self::Std(_, args) | Self::Tuple(args) => args.get(idx).cloned().unwrap_or_default(),
            Self::Ws(ws) => ws.view.arg(idx),
            Self::Unknown | Self::Never | Self::Unit | Self::Func(_) | Self::Later(_) => {
                Self::Unknown
            }
        }
    }

    /// Whether the type is not known at all.
    pub(crate) const fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown)
    }

    /// Whether every part of the type is known (the error of a `Result` aside).
    pub(crate) fn is_full(&self) -> bool {
        match self {
            Self::Unknown | Self::Never | Self::Unit | Self::Func(_) | Self::Later(_) => false,
            Self::Std("Result", args) => args.first().is_some_and(Self::is_full_or_unit),
            Self::Std(head, args) => {
                args.len() >= arity(head) && args.iter().all(Self::is_full_or_unit)
            }
            Self::Tuple(args) => args.iter().all(Self::is_full),
            Self::Ws(_) => true,
        }
    }

    /// [`Self::is_full`], counting `()` as known.
    fn is_full_or_unit(&self) -> bool {
        matches!(self, Self::Unit) || self.is_full()
    }

    /// Whether some part of the type is left to the whole workspace ([`Self::Later`]).
    pub(crate) fn has_later(&self) -> bool {
        match self {
            Self::Later(_) => true,
            Self::Std(_, args) | Self::Tuple(args) => args.iter().any(Self::has_later),
            Self::Func(ret) => ret.has_later(),
            Self::Ws(_) | Self::Unknown | Self::Never | Self::Unit => false,
        }
    }

    /// Whether the type says whose methods a value of it has, whatever is known of its
    /// arguments: a smart pointer or guard has its pointee's.
    pub(crate) fn names_receiver(&self) -> bool {
        match self {
            Self::Later(_) | Self::Ws(_) => true,
            Self::Std(head, args) => match *head {
                "Box" | "Rc" | "Arc" | "Pin" | "Cow" | "Ref" | "RefMut" | "MutexGuard"
                | "RwLockReadGuard" | "RwLockWriteGuard" | "LazyLock" => {
                    args.first().is_some_and(Self::names_receiver)
                }
                "Future" => false,
                _ => true,
            },
            Self::Unknown | Self::Never | Self::Unit | Self::Tuple(_) | Self::Func(_) => false,
        }
    }

    /// [`Self::is_full`], counting a part left to the whole workspace as known.
    pub(crate) fn is_full_or_later(&self) -> bool {
        match self {
            Self::Unknown | Self::Never | Self::Unit | Self::Func(_) => false,
            Self::Later(_) | Self::Ws(_) => true,
            Self::Std("Result", args) => args
                .first()
                .is_some_and(|ok| matches!(ok, Self::Unit) || ok.is_full_or_later()),
            Self::Std(head, args) => {
                args.len() >= arity(head)
                    && args
                        .iter()
                        .all(|arg| matches!(arg, Self::Unit) || arg.is_full_or_later())
            }
            Self::Tuple(args) => args.iter().all(Self::is_full_or_later),
        }
    }
}

/// Methods every value may have through a std trait (`Clone`, `Into`, `PartialOrd`,
/// `ToString`, `Borrow`, ..): never evidence that a receiver was typed wrongly.
const UNIVERSAL_METHODS: &[&str] = &[
    "as_mut",
    "as_ref",
    "borrow",
    "borrow_mut",
    "clamp",
    "clone",
    "clone_from",
    "clone_into",
    "cmp",
    "default",
    "eq",
    "fmt",
    "from",
    "ge",
    "gt",
    "hash",
    "into",
    "le",
    "lt",
    "max",
    "min",
    "ne",
    "partial_cmp",
    "to_owned",
    "to_string",
    "try_from",
    "try_into",
    "type_id",
];

/// The methods of a slice (and of what derefs to one).
const SLICE_METHODS: &[&str] = &[
    "align_to",
    "as_array",
    "as_chunks",
    "as_chunks_mut",
    "as_mut_ptr",
    "as_mut_slice",
    "as_ptr",
    "as_ptr_range",
    "as_rchunks",
    "as_slice",
    "binary_search",
    "binary_search_by",
    "binary_search_by_key",
    "chunk_by",
    "chunk_by_mut",
    "chunks",
    "chunks_exact",
    "chunks_exact_mut",
    "chunks_mut",
    "clone_from_slice",
    "concat",
    "contains",
    "copy_from_slice",
    "copy_within",
    "ends_with",
    "eq_ignore_ascii_case",
    "escape_ascii",
    "fill",
    "fill_with",
    "first",
    "first_chunk",
    "first_mut",
    "from_mut",
    "from_raw_parts",
    "from_raw_parts_mut",
    "from_ref",
    "get",
    "get_mut",
    "get_unchecked",
    "get_unchecked_mut",
    "into_iter",
    "into_vec",
    "is_ascii",
    "is_empty",
    "is_sorted",
    "is_sorted_by",
    "is_sorted_by_key",
    "iter",
    "iter_mut",
    "join",
    "last",
    "last_chunk",
    "last_mut",
    "len",
    "make_ascii_lowercase",
    "make_ascii_uppercase",
    "partition_point",
    "rchunks",
    "rchunks_exact",
    "rchunks_mut",
    "repeat",
    "reverse",
    "rotate_left",
    "rotate_right",
    "rsplit",
    "rsplit_mut",
    "rsplitn",
    "select_nth_unstable",
    "select_nth_unstable_by",
    "select_nth_unstable_by_key",
    "sort",
    "sort_by",
    "sort_by_cached_key",
    "sort_by_key",
    "sort_unstable",
    "sort_unstable_by",
    "sort_unstable_by_key",
    "split",
    "split_at",
    "split_at_checked",
    "split_at_mut",
    "split_at_mut_checked",
    "split_first",
    "split_first_chunk",
    "split_first_mut",
    "split_inclusive",
    "split_last",
    "split_last_chunk",
    "split_last_mut",
    "split_mut",
    "splitn",
    "starts_with",
    "strip_prefix",
    "strip_suffix",
    "swap",
    "swap_with_slice",
    "to_ascii_lowercase",
    "to_ascii_uppercase",
    "to_vec",
    "trim_ascii",
    "trim_ascii_end",
    "trim_ascii_start",
    "utf8_chunks",
    "windows",
];

/// The methods of `Vec` itself (its slice's are [`SLICE_METHODS`]).
const VEC_METHODS: &[&str] = &[
    "append",
    "capacity",
    "clear",
    "dedup",
    "dedup_by",
    "dedup_by_key",
    "drain",
    "extend",
    "extend_from_slice",
    "extend_from_within",
    "extract_if",
    "from_iter",
    "insert",
    "into_boxed_slice",
    "into_raw_parts",
    "leak",
    "new",
    "pop",
    "pop_if",
    "push",
    "remove",
    "reserve",
    "reserve_exact",
    "resize",
    "resize_with",
    "retain",
    "retain_mut",
    "set_len",
    "shrink_to",
    "shrink_to_fit",
    "spare_capacity_mut",
    "splice",
    "split_off",
    "swap_remove",
    "truncate",
    "try_reserve",
    "try_reserve_exact",
    "with_capacity",
];

/// The methods of `str` (and of what derefs to one).
const STR_METHODS: &[&str] = &[
    "as_bytes",
    "as_bytes_mut",
    "as_mut_ptr",
    "as_ptr",
    "as_str",
    "bytes",
    "char_indices",
    "chars",
    "contains",
    "encode_utf16",
    "ends_with",
    "eq_ignore_ascii_case",
    "escape_debug",
    "escape_default",
    "escape_unicode",
    "find",
    "floor_char_boundary",
    "from_utf8",
    "from_utf8_unchecked",
    "get",
    "get_mut",
    "get_unchecked",
    "into_boxed_str",
    "into_bytes",
    "into_string",
    "is_ascii",
    "is_char_boundary",
    "is_empty",
    "len",
    "lines",
    "make_ascii_lowercase",
    "make_ascii_uppercase",
    "match_indices",
    "matches",
    "parse",
    "repeat",
    "replace",
    "replacen",
    "rfind",
    "rmatch_indices",
    "rmatches",
    "rsplit",
    "rsplit_once",
    "rsplit_terminator",
    "rsplitn",
    "split",
    "split_ascii_whitespace",
    "split_at",
    "split_at_checked",
    "split_at_mut",
    "split_inclusive",
    "split_once",
    "split_terminator",
    "split_whitespace",
    "splitn",
    "starts_with",
    "strip_prefix",
    "strip_suffix",
    "to_ascii_lowercase",
    "to_ascii_uppercase",
    "to_lowercase",
    "to_socket_addrs",
    "to_uppercase",
    "trim",
    "trim_ascii",
    "trim_ascii_end",
    "trim_ascii_start",
    "trim_end",
    "trim_end_matches",
    "trim_matches",
    "trim_start",
    "trim_start_matches",
];

/// The methods of `String` itself (its `str`'s are [`STR_METHODS`]).
const STRING_METHODS: &[&str] = &[
    "as_mut_str",
    "as_mut_vec",
    "capacity",
    "clear",
    "drain",
    "extend",
    "extend_from_within",
    "from_iter",
    "from_raw_parts",
    "from_str",
    "from_utf16",
    "from_utf16_lossy",
    "from_utf8_lossy",
    "insert",
    "insert_str",
    "into_boxed_str",
    "into_bytes",
    "into_iter",
    "leak",
    "new",
    "pop",
    "push",
    "push_str",
    "remove",
    "replace_range",
    "reserve",
    "reserve_exact",
    "retain",
    "shrink_to",
    "shrink_to_fit",
    "split_off",
    "truncate",
    "try_reserve",
    "with_capacity",
    "write_char",
    "write_fmt",
    "write_str",
];

/// The methods of `Option`.
const OPTION_METHODS: &[&str] = &[
    "and",
    "and_then",
    "as_deref",
    "as_deref_mut",
    "as_mut_slice",
    "as_pin_mut",
    "as_pin_ref",
    "as_slice",
    "cloned",
    "copied",
    "expect",
    "filter",
    "flatten",
    "get_or_insert",
    "get_or_insert_default",
    "get_or_insert_with",
    "insert",
    "inspect",
    "into_iter",
    "is_none",
    "is_none_or",
    "is_some",
    "is_some_and",
    "iter",
    "iter_mut",
    "map",
    "map_or",
    "map_or_default",
    "map_or_else",
    "ok_or",
    "ok_or_else",
    "or",
    "or_else",
    "replace",
    "take",
    "take_if",
    "transpose",
    "unwrap",
    "unwrap_or",
    "unwrap_or_default",
    "unwrap_or_else",
    "unwrap_unchecked",
    "unzip",
    "xor",
    "zip",
    "zip_with",
];

/// The methods of `Result`.
const RESULT_METHODS: &[&str] = &[
    "and",
    "and_then",
    "as_deref",
    "as_deref_mut",
    "cloned",
    "copied",
    "err",
    "expect",
    "expect_err",
    "flatten",
    "inspect",
    "inspect_err",
    "into_err",
    "into_iter",
    "into_ok",
    "is_err",
    "is_err_and",
    "is_ok",
    "is_ok_and",
    "iter",
    "iter_mut",
    "map",
    "map_err",
    "map_or",
    "map_or_default",
    "map_or_else",
    "ok",
    "or",
    "or_else",
    "transpose",
    "unwrap",
    "unwrap_err",
    "unwrap_err_unchecked",
    "unwrap_or",
    "unwrap_or_default",
    "unwrap_or_else",
    "unwrap_unchecked",
];

/// Method-name prefixes and names only numbers have: on a string, a collection, an
/// `Option` or a `Result` they show the receiver was typed wrongly.
fn is_numeric_method(method: &str) -> bool {
    [
        "saturating_",
        "checked_",
        "wrapping_",
        "overflowing_",
        "leading_",
        "trailing_",
    ]
    .iter()
    .any(|prefix| method.starts_with(prefix))
        || matches!(
            method,
            "abs"
                | "abs_diff"
                | "pow"
                | "rem_euclid"
                | "div_ceil"
                | "is_power_of_two"
                | "next_power_of_two"
                | "count_ones"
                | "count_zeros"
                | "to_le_bytes"
                | "to_be_bytes"
                | "to_ne_bytes"
                | "is_multiple_of"
                | "signum"
        )
}

/// Whether the std boundary `target` (`alloc::vec.Vec.idx`, `core::slice.map`, `core.rev`)
/// names a method its type surely does not have: the type's whole method set is listed
/// here (deref targets and the traits every value may have included) and lacks it. A
/// method an extension trait of a dependency adds (`par_iter`, `context`) is not std's
/// either, so the boundary would not be std's.
pub(crate) fn lacks_member(target: &str) -> bool {
    let Some((head, method)) = target.rsplit_once('.') else {
        return false;
    };
    if method.ends_with('!') || !method.starts_with(|ch: char| ch.is_ascii_lowercase() || ch == '_')
    {
        return false;
    }
    let (module, ty) = head
        .rsplit_once('.')
        .map_or((head, None), |(module, ty)| (module, Some(ty)));
    if module.contains('.') {
        return false;
    }
    let listed = |lists: &[&[&str]]| lists.iter().any(|list| list.contains(&method));
    let known = match (module, ty) {
        // The crate roots declare modules, types and macros, never functions.
        ("core" | "alloc" | "std", None) => false,
        ("core::slice", None) => listed(&[SLICE_METHODS, UNIVERSAL_METHODS]),
        ("alloc::vec", Some("Vec")) => listed(&[VEC_METHODS, SLICE_METHODS, UNIVERSAL_METHODS]),
        ("alloc::string", Some("String")) => {
            listed(&[STRING_METHODS, STR_METHODS, UNIVERSAL_METHODS])
        }
        ("core::primitive", Some("str")) => listed(&[STR_METHODS, UNIVERSAL_METHODS]),
        ("core::option", Some("Option")) => listed(&[OPTION_METHODS, UNIVERSAL_METHODS]),
        ("core::result", Some("Result")) => listed(&[RESULT_METHODS, UNIVERSAL_METHODS]),
        ("core::primitive", Some(int)) if is_int(int) => {
            // The integers' own methods are many; only what a sequence or a string has
            // and no number does is surely not theirs.
            !matches!(
                method,
                "iter"
                    | "len"
                    | "is_empty"
                    | "get"
                    | "first"
                    | "last"
                    | "push"
                    | "as_str"
                    | "contains"
                    | "trim"
                    | "unwrap"
                    | "is_some"
                    | "is_none"
                    | "map"
            )
        }
        _ => return false,
    };
    !known || (!matches!(ty, Some(int) if is_int(int)) && ty.is_some() && is_numeric_method(method))
}

/// The number of type arguments the std type `head` is known by.
fn arity(head: &str) -> usize {
    match head {
        "HashMap" | "BTreeMap" | "Entry" | "OccupiedEntry" | "VacantEntry" | "Result" => 2,
        "Vec" | "VecDeque" | "Option" | "Box" | "Rc" | "Arc" | "Cow" | "Pin" | "Ref" | "RefMut"
        | "MutexGuard" | "RwLockReadGuard" | "RwLockWriteGuard" | "HashSet" | "BTreeSet"
        | "Mutex" | "RwLock" | "RefCell" | "Cell" | "OnceLock" | "OnceCell" | "LazyLock"
        | "Range" | "RangeInclusive" | "slice" | "Iterator" | "Peekable" | "Future" | "Sender"
        | "Receiver" | "JoinHandle" | "ScopedJoinHandle" | "LocalKey" | "pointer" => 1,
        _ => 0,
    }
}

/// Whether `name` is a primitive integer type.
pub(crate) fn is_int(name: &str) -> bool {
    matches!(
        name,
        "u8" | "u16"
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
    )
}

/// The canonical name of the primitive type spelled `name`.
pub(crate) fn primitive(name: &str) -> Option<&'static str> {
    Some(match name {
        "u8" => "u8",
        "u16" => "u16",
        "u32" => "u32",
        "u64" => "u64",
        "u128" => "u128",
        "usize" => "usize",
        "i8" => "i8",
        "i16" => "i16",
        "i32" => "i32",
        "i64" => "i64",
        "i128" => "i128",
        "isize" => "isize",
        "f32" => "f32",
        "f64" => "f64",
        "bool" => "bool",
        "char" => "char",
        "str" => "str",
        _ => return None,
    })
}

/// The canonical name of the std type declared as `name` (in whatever std module), when its
/// methods are modelled here.
pub(crate) fn canonical(name: &str) -> Option<&'static str> {
    Some(match name {
        "Vec" => "Vec",
        "VecDeque" => "VecDeque",
        "Option" => "Option",
        "Result" => "Result",
        "String" => "String",
        "Box" => "Box",
        "Rc" => "Rc",
        "Arc" => "Arc",
        "Cow" => "Cow",
        "Pin" => "Pin",
        "Ref" => "Ref",
        "RefMut" => "RefMut",
        "MutexGuard" => "MutexGuard",
        "RwLockReadGuard" => "RwLockReadGuard",
        "RwLockWriteGuard" => "RwLockWriteGuard",
        "HashMap" => "HashMap",
        "BTreeMap" => "BTreeMap",
        "HashSet" => "HashSet",
        "BTreeSet" => "BTreeSet",
        "Path" => "Path",
        "PathBuf" => "PathBuf",
        "OsStr" => "OsStr",
        "OsString" => "OsString",
        "Mutex" => "Mutex",
        "RwLock" => "RwLock",
        "RefCell" => "RefCell",
        "Cell" => "Cell",
        "OnceLock" => "OnceLock",
        "OnceCell" => "OnceCell",
        "LazyLock" => "LazyLock",
        "Entry" => "Entry",
        "OccupiedEntry" => "OccupiedEntry",
        "VacantEntry" => "VacantEntry",
        "Range" => "Range",
        "RangeInclusive" => "RangeInclusive",
        "Formatter" => "Formatter",
        "DebugStruct" => "DebugStruct",
        "DebugTuple" => "DebugTuple",
        "DebugList" => "DebugList",
        "DebugSet" => "DebugSet",
        "DebugMap" => "DebugMap",
        "Ordering" => "Ordering",
        "Duration" => "Duration",
        "Instant" => "Instant",
        "NonZeroUsize" => "NonZeroUsize",
        "NonZeroU32" => "NonZeroU32",
        "NonZeroU64" => "NonZeroU64",
        "Command" => "Command",
        "Child" => "Child",
        "ChildStdin" => "ChildStdin",
        "ChildStdout" => "ChildStdout",
        "ChildStderr" => "ChildStderr",
        "Output" => "Output",
        "ExitStatus" => "ExitStatus",
        "Peekable" => "Peekable",
        "File" => "File",
        "OpenOptions" => "OpenOptions",
        "Metadata" => "Metadata",
        "SystemTime" => "SystemTime",
        "SystemTimeError" => "SystemTimeError",
        "Sender" => "Sender",
        "Receiver" => "Receiver",
        "JoinHandle" => "JoinHandle",
        "Scope" => "Scope",
        "ScopedJoinHandle" => "ScopedJoinHandle",
        "LocalKey" => "LocalKey",
        "Condvar" => "Condvar",
        _ => return None,
    })
}

/// The name [`RTy::Std`] carries for the std type written `name` in a deferred type
/// expression ([`crate::defer`]): any primitive or [`canonical`] name, and the names this
/// module gives what has none of its own (`slice`, `Iterator`, `Future`, `Display`).
pub(crate) fn head_name(name: &str) -> Option<&'static str> {
    primitive(name).or_else(|| canonical(name)).or(match name {
        "slice" => Some("slice"),
        "pointer" => Some("pointer"),
        "Iterator" => Some("Iterator"),
        "Future" => Some("Future"),
        "Display" => Some("Display"),
        _ => None,
    })
}

/// What `*x` and method auto-deref see through: the pointee of a smart pointer or guard.
pub(crate) fn deref_target(ty: &RTy) -> Option<RTy> {
    match ty {
        RTy::Std(
            "Box" | "Rc" | "Arc" | "Cow" | "Pin" | "Ref" | "RefMut" | "MutexGuard"
            | "RwLockReadGuard" | "RwLockWriteGuard" | "LazyLock",
            args,
        ) => args.first().cloned(),
        RTy::Std(..)
        | RTy::Ws(_)
        | RTy::Unknown
        | RTy::Never
        | RTy::Unit
        | RTy::Tuple(_)
        | RTy::Func(_)
        | RTy::Later(_) => None,
    }
}

/// The type iterating a value of type `ty` yields.
pub(crate) fn item_of(ty: &RTy) -> RTy {
    match ty.head() {
        Some(
            "Iterator" | "Peekable" | "Vec" | "VecDeque" | "slice" | "HashSet" | "BTreeSet"
            | "Option" | "Result" | "Range" | "RangeInclusive",
        ) => ty.arg(0),
        Some("HashMap" | "BTreeMap") => RTy::Tuple(vec![ty.arg(0), ty.arg(1)]),
        Some("Box" | "Rc" | "Arc" | "Ref" | "RefMut" | "MutexGuard") => item_of(&ty.arg(0)),
        _ => RTy::Unknown,
    }
}

/// The type `Deref::deref` of `ty` yields (`String` -> `str`), `ty` itself when it has none.
fn as_deref(ty: &RTy) -> RTy {
    match ty.head() {
        Some("String") => RTy::prim("str"),
        Some("Vec") => RTy::slice(ty.arg(0)),
        Some("PathBuf") => RTy::prim("Path"),
        Some("OsString") => RTy::prim("OsStr"),
        Some("Box" | "Rc" | "Arc" | "Cow") => ty.arg(0),
        _ => ty.clone(),
    }
}

/// The owned form of `ty` (`str` -> `String`), `ty` itself when it is owned.
fn owned(ty: &RTy) -> RTy {
    match ty.head() {
        Some("str") => RTy::prim("String"),
        Some("slice") => RTy::vec(ty.arg(0)),
        Some("Path") => RTy::prim("PathBuf"),
        Some("OsStr") => RTy::prim("OsString"),
        Some("Cow") => owned(&ty.arg(0)),
        _ => ty.clone(),
    }
}

/// The `T` of an `Option<T>`, [`RTy::Unknown`] for any other type.
fn option_inner(ty: &RTy) -> RTy {
    if ty.head() == Some("Option") {
        ty.arg(0)
    } else {
        RTy::Unknown
    }
}

/// `first`, or `second` when `first` is not known. Both spell one type: a `first` known
/// only in part (`&[][..]`) gives way to a `second` known in full.
fn or_else(first: RTy, second: impl FnOnce() -> RTy) -> RTy {
    if first.is_unknown() {
        second()
    } else if first.is_full_or_later() || matches!(first, RTy::Unit | RTy::Never) {
        first
    } else {
        let other = second();
        if other.is_full_or_later() {
            other
        } else {
            first
        }
    }
}

/// The type of the public field `name` of a value of the std type `recv`.
pub(crate) fn field(recv: &RTy, name: &str) -> RTy {
    match (recv.head(), name) {
        (Some("Output"), "stdout" | "stderr") => RTy::vec(RTy::prim("u8")),
        (Some("Output"), "status") => RTy::prim("ExitStatus"),
        (Some("Child"), "stdin") => RTy::opt(RTy::prim("ChildStdin")),
        (Some("Child"), "stdout") => RTy::opt(RTy::prim("ChildStdout")),
        (Some("Child"), "stderr") => RTy::opt(RTy::prim("ChildStderr")),
        (Some("Range" | "RangeInclusive"), "start" | "end") => recv.arg(0),
        _ => RTy::Unknown,
    }
}

/// Fills the `_` holes of a `collect::<target>()` from the collected `item` type.
fn fill_collect(target: &RTy, item: &RTy) -> RTy {
    let hole = |arg: RTy, with: RTy| if arg.is_unknown() { with } else { arg };
    match target {
        RTy::Std(name @ ("Vec" | "VecDeque" | "HashSet" | "BTreeSet"), args) => RTy::std(
            name,
            vec![hole(
                args.first().cloned().unwrap_or_default(),
                item.clone(),
            )],
        ),
        RTy::Std(name @ ("HashMap" | "BTreeMap"), args) => RTy::std(
            name,
            vec![
                hole(args.first().cloned().unwrap_or_default(), item.arg(0)),
                hole(args.get(1).cloned().unwrap_or_default(), item.arg(1)),
            ],
        ),
        RTy::Std("Result", args) if item.head() == Some("Result") => RTy::res(
            fill_collect(&args.first().cloned().unwrap_or_default(), &item.arg(0)),
            hole(args.get(1).cloned().unwrap_or_default(), item.arg(1)),
        ),
        RTy::Std("Option", args) if item.head() == Some("Option") => RTy::opt(fill_collect(
            &args.first().cloned().unwrap_or_default(),
            &item.arg(0),
        )),
        RTy::Std(..)
        | RTy::Ws(_)
        | RTy::Unknown
        | RTy::Never
        | RTy::Unit
        | RTy::Tuple(_)
        | RTy::Func(_)
        | RTy::Later(_) => target.clone(),
    }
}

/// The type the method `name` yields on a receiver of type `recv`, looking through smart
/// pointers and guards the way method resolution does.
pub(crate) fn method(recv: &RTy, name: &str, ask: Asker<'_>) -> RTy {
    let mut current = recv.clone();
    for _ in 0_u8..4_u8 {
        let found = own_method(&current, name, ask);
        if !found.is_unknown() {
            return found;
        }
        match deref_target(&current) {
            Some(next) => current = next,
            None => break,
        }
    }
    RTy::Unknown
}

/// The type `name` yields on exactly `recv` (no auto-deref).
fn own_method(recv: &RTy, name: &str, ask: Asker<'_>) -> RTy {
    let Some(head) = recv.head() else {
        return RTy::Unknown;
    };
    let wrapper = deref_target(recv).is_some();
    if name == "clone" && matches!(recv, RTy::Std(..)) {
        return recv.clone();
    }
    if !wrapper {
        match name {
            "eq" | "ne" | "lt" | "le" | "gt" | "ge" => return RTy::prim("bool"),
            "cmp" if head != "Iterator" => return RTy::prim("Ordering"),
            "partial_cmp" if head != "Iterator" => return RTy::opt(RTy::prim("Ordering")),
            "to_owned" if matches!(recv, RTy::Std(..)) => return owned(recv),
            _ => {}
        }
    }
    if is_int(head) {
        return int_method(recv, head, name);
    }
    if matches!(name, "as_ptr" | "as_mut_ptr") {
        match head {
            "Vec" | "slice" => return RTy::std("pointer", vec![recv.arg(0)]),
            "String" | "str" => return RTy::std("pointer", vec![RTy::prim("u8")]),
            _ => {}
        }
    }
    match head {
        // A raw pointer (`*const T`): its own methods, never the pointee's.
        "pointer" => match name {
            "add" | "sub" | "offset" | "wrapping_add" | "wrapping_sub" | "wrapping_offset"
            | "byte_add" | "byte_sub" | "cast_mut" | "cast_const" => recv.clone(),
            "is_null" | "is_aligned" => RTy::prim("bool"),
            "offset_from" | "byte_offset_from" => RTy::prim("isize"),
            "read" | "read_unaligned" | "read_volatile" => recv.arg(0),
            "write" | "write_unaligned" | "write_volatile" | "write_bytes" => RTy::Unit,
            _ => RTy::Unknown,
        },
        "Option" => option_method(recv, name, ask),
        "Result" => result_method(recv, name, ask),
        "Vec" | "VecDeque" | "slice" => seq_method(recv, head, name, ask),
        "String" | "str" => str_method(head, name, ask),
        "HashMap" | "BTreeMap" => map_method(recv, name),
        "HashSet" | "BTreeSet" => set_method(recv, name),
        "Entry" | "OccupiedEntry" | "VacantEntry" => entry_method(recv, head, name),
        "Iterator" | "Peekable" | "Range" | "RangeInclusive" => iter_method(recv, head, name, ask),
        "Path" | "PathBuf" | "OsStr" | "OsString" => path_method(head, name),
        _ => misc_method(recv, head, name, ask),
    }
}

/// Methods of `Option<T>`.
fn option_method(recv: &RTy, name: &str, ask: Asker<'_>) -> RTy {
    let inner = recv.arg(0);
    match name {
        "is_some" | "is_none" | "is_some_and" | "is_none_or" => RTy::prim("bool"),
        "unwrap"
        | "expect"
        | "unwrap_or"
        | "unwrap_or_else"
        | "unwrap_or_default"
        | "unwrap_unchecked"
        | "get_or_insert_default" => inner,
        "get_or_insert_with" => or_else(inner, || ask(Ask::Ret(0, Vec::new()))),
        "get_or_insert" | "insert" => or_else(inner, || ask(Ask::Arg(0))),
        "map" => RTy::opt(ask(Ask::Ret(0, vec![inner]))),
        "and_then" => or_else(ask(Ask::Ret(0, vec![inner])), || RTy::opt(RTy::Unknown)),
        "filter" | "or" | "or_else" | "xor" | "take" | "replace" | "inspect" | "take_if"
        | "as_ref" | "as_mut" | "cloned" | "copied" => recv.clone(),
        "as_deref" | "as_deref_mut" => RTy::opt(as_deref(&inner)),
        "ok_or" => RTy::res(inner, ask(Ask::Arg(0))),
        "ok_or_else" => RTy::res(inner, ask(Ask::Ret(0, Vec::new()))),
        "map_or" => or_else(ask(Ask::Arg(0)), || ask(Ask::Ret(1, vec![inner]))),
        "map_or_else" => or_else(ask(Ask::Ret(1, vec![inner])), || {
            ask(Ask::Ret(0, Vec::new()))
        }),
        "map_or_default" => ask(Ask::Ret(0, vec![inner])),
        "zip" => RTy::opt(RTy::Tuple(vec![inner, option_inner(&ask(Ask::Arg(0)))])),
        "flatten" if inner.head() == Some("Option") => inner,
        "iter" | "iter_mut" | "into_iter" => RTy::iter(inner),
        "transpose" if inner.head() == Some("Result") => {
            RTy::res(RTy::opt(inner.arg(0)), inner.arg(1))
        }
        "and" => ask(Ask::Arg(0)),
        _ => RTy::Unknown,
    }
}

/// Methods of `Result<T, E>`.
fn result_method(recv: &RTy, name: &str, ask: Asker<'_>) -> RTy {
    let ok = recv.arg(0);
    let err = recv.arg(1);
    match name {
        "is_ok" | "is_err" | "is_ok_and" | "is_err_and" => RTy::prim("bool"),
        "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default"
        | "unwrap_unchecked" => ok,
        "unwrap_err" | "expect_err" => err,
        "ok" => RTy::opt(ok),
        "err" => RTy::opt(err),
        "map" => RTy::res(ask(Ask::Ret(0, vec![ok])), err),
        "map_err" => RTy::res(ok, ask(Ask::Ret(0, vec![err]))),
        "and_then" => or_else(ask(Ask::Ret(0, vec![ok])), || RTy::res(RTy::Unknown, err)),
        "or_else" => or_else(ask(Ask::Ret(0, vec![err])), || RTy::res(ok, RTy::Unknown)),
        "as_ref" | "as_mut" | "cloned" | "copied" | "inspect" | "inspect_err" => recv.clone(),
        "as_deref" | "as_deref_mut" => RTy::res(as_deref(&ok), err),
        "iter" | "iter_mut" | "into_iter" => RTy::iter(ok),
        "map_or" => or_else(ask(Ask::Arg(0)), || ask(Ask::Ret(1, vec![ok]))),
        "map_or_else" => or_else(ask(Ask::Ret(1, vec![ok])), || ask(Ask::Ret(0, vec![err]))),
        "map_or_default" => ask(Ask::Ret(0, vec![ok])),
        "transpose" if ok.head() == Some("Option") => RTy::opt(RTy::res(ok.arg(0), err)),
        "and" => ask(Ask::Arg(0)),
        _ => RTy::Unknown,
    }
}

/// Methods of `Vec<T>`, `VecDeque<T>` and `[T]`.
fn seq_method(recv: &RTy, head: &str, name: &str, ask: Asker<'_>) -> RTy {
    let elem = recv.arg(0);
    let by_range = |ask_range: Asker<'_>| !ask_range(Ask::IsRange(0)).is_unknown();
    match name {
        "len" | "capacity" | "partition_point" => RTy::prim("usize"),
        "is_empty" | "contains" | "starts_with" | "ends_with" | "is_sorted" => RTy::prim("bool"),
        "iter" | "iter_mut" | "into_iter" | "drain" => RTy::iter(elem),
        "get" | "get_mut" if by_range(ask) => RTy::opt(RTy::slice(elem)),
        "first" | "last" | "first_mut" | "last_mut" | "get" | "get_mut" | "front" | "back"
        | "front_mut" | "back_mut" | "pop_front" | "pop_back" => RTy::opt(elem),
        "pop" if head == "Vec" => RTy::opt(elem),
        "remove" if head == "VecDeque" => RTy::opt(elem),
        "remove" | "swap_remove" if head == "Vec" => elem,
        "push"
        | "push_back"
        | "push_front"
        | "insert"
        | "clear"
        | "truncate"
        | "extend"
        | "extend_from_slice"
        | "sort"
        | "sort_unstable"
        | "sort_by"
        | "sort_unstable_by"
        | "sort_by_key"
        | "sort_unstable_by_key"
        | "sort_by_cached_key"
        | "dedup"
        | "dedup_by"
        | "dedup_by_key"
        | "reverse"
        | "retain"
        | "retain_mut"
        | "reserve"
        | "shrink_to_fit"
        | "resize"
        | "fill"
        | "swap"
        | "append"
        | "copy_from_slice"
        | "clone_from_slice" => RTy::Unit,
        "as_slice" | "as_mut_slice" | "into_boxed_slice" | "leak" => RTy::slice(elem),
        "to_vec" | "into_vec" | "repeat" => RTy::vec(elem),
        "split_off" if head != "slice" => recv.clone(),
        "split_at" | "split_at_mut" => RTy::Tuple(vec![RTy::slice(elem.clone()), RTy::slice(elem)]),
        "split_first" | "split_last" | "split_first_mut" | "split_last_mut" => {
            RTy::opt(RTy::Tuple(vec![elem.clone(), RTy::slice(elem)]))
        }
        "chunks" | "chunks_exact" | "chunks_mut" | "rchunks" | "windows" | "split"
        | "split_mut" | "splitn" | "rsplit" | "rsplitn" | "chunk_by" => RTy::iter(RTy::slice(elem)),
        "concat" if matches!(elem.head(), Some("Vec" | "slice")) => RTy::vec(elem.arg(0)),
        "concat" | "join" if matches!(elem.head(), Some("String" | "str")) => RTy::prim("String"),
        "binary_search" | "binary_search_by" | "binary_search_by_key" => {
            RTy::res(RTy::prim("usize"), RTy::prim("usize"))
        }
        _ => RTy::Unknown,
    }
}

/// Methods of `str` and (its own, then through `Deref`) of `String`.
fn str_method(head: &str, name: &str, ask: Asker<'_>) -> RTy {
    let text = || RTy::prim("str");
    if head == "String" {
        match name {
            "push" | "push_str" | "clear" | "truncate" | "insert" | "insert_str" | "reserve"
            | "retain" | "shrink_to_fit" | "extend" => return RTy::Unit,
            "pop" => return RTy::opt(RTy::prim("char")),
            "remove" => return RTy::prim("char"),
            "capacity" => return RTy::prim("usize"),
            "into_bytes" => return RTy::vec(RTy::prim("u8")),
            "drain" => return RTy::iter(RTy::prim("char")),
            "as_str" | "as_mut_str" | "into_boxed_str" | "leak" => return text(),
            "split_off" => return RTy::prim("String"),
            _ => {}
        }
    }
    match name {
        "len" => RTy::prim("usize"),
        "is_empty"
        | "starts_with"
        | "ends_with"
        | "contains"
        | "is_char_boundary"
        | "eq_ignore_ascii_case"
        | "is_ascii" => RTy::prim("bool"),
        "trim" | "trim_start" | "trim_end" | "trim_matches" | "trim_start_matches"
        | "trim_end_matches" | "trim_ascii" | "trim_ascii_start" | "trim_ascii_end" => text(),
        "strip_prefix" | "strip_suffix" | "get" | "get_mut" => RTy::opt(text()),
        "split_once" | "rsplit_once" | "split_at_checked" => {
            RTy::opt(RTy::Tuple(vec![text(), text()]))
        }
        "split_at" => RTy::Tuple(vec![text(), text()]),
        "find" | "rfind" => RTy::opt(RTy::prim("usize")),
        "chars" => RTy::iter(RTy::prim("char")),
        "bytes" => RTy::iter(RTy::prim("u8")),
        "char_indices" => RTy::iter(RTy::Tuple(vec![RTy::prim("usize"), RTy::prim("char")])),
        "match_indices" | "rmatch_indices" => {
            RTy::iter(RTy::Tuple(vec![RTy::prim("usize"), text()]))
        }
        "split"
        | "rsplit"
        | "splitn"
        | "rsplitn"
        | "split_terminator"
        | "rsplit_terminator"
        | "split_inclusive"
        | "split_whitespace"
        | "split_ascii_whitespace"
        | "lines"
        | "matches"
        | "rmatches" => RTy::iter(text()),
        "to_string" | "to_lowercase" | "to_uppercase" | "to_ascii_lowercase"
        | "to_ascii_uppercase" | "replace" | "replacen" | "repeat" => RTy::prim("String"),
        "as_bytes" => RTy::slice(RTy::prim("u8")),
        "encode_utf16" => RTy::iter(RTy::prim("u16")),
        "parse" => RTy::res(ask(Ask::Turbofish(0)), RTy::Unknown),
        _ => RTy::Unknown,
    }
}

/// Methods of the primitive integer `head`.
fn int_method(recv: &RTy, head: &'static str, name: &str) -> RTy {
    if name.starts_with("saturating_") || name.starts_with("wrapping_") {
        return recv.clone();
    }
    if name.starts_with("checked_") {
        return RTy::opt(recv.clone());
    }
    if name.starts_with("overflowing_") {
        return RTy::Tuple(vec![recv.clone(), RTy::prim("bool")]);
    }
    match name {
        "pow" | "min" | "max" | "clamp" | "rem_euclid" | "div_euclid" | "signum"
        | "next_power_of_two" | "rotate_left" | "rotate_right" | "swap_bytes" | "reverse_bits"
        | "to_be" | "to_le" | "isqrt" | "div_ceil" | "next_multiple_of" | "midpoint" => {
            recv.clone()
        }
        "abs" if head.starts_with('i') => recv.clone(),
        "abs_diff" if head.starts_with('u') => recv.clone(),
        "to_ascii_lowercase" | "to_ascii_uppercase" if head == "u8" => recv.clone(),
        "count_ones" | "count_zeros" | "leading_zeros" | "trailing_zeros" | "leading_ones"
        | "trailing_ones" | "ilog2" | "ilog10" | "ilog" => RTy::prim("u32"),
        "is_power_of_two" if head.starts_with('u') => RTy::prim("bool"),
        "is_positive" | "is_negative" if head.starts_with('i') => RTy::prim("bool"),
        "is_ascii"
        | "is_ascii_alphabetic"
        | "is_ascii_digit"
        | "is_ascii_alphanumeric"
        | "is_ascii_whitespace"
        | "is_ascii_uppercase"
        | "is_ascii_lowercase"
        | "is_ascii_punctuation"
        | "is_ascii_hexdigit"
        | "is_ascii_graphic"
        | "is_ascii_control"
        | "eq_ignore_ascii_case"
            if head == "u8" =>
        {
            RTy::prim("bool")
        }
        "to_string" => RTy::prim("String"),
        "to_be_bytes" | "to_le_bytes" | "to_ne_bytes" => RTy::slice(RTy::prim("u8")),
        _ => RTy::Unknown,
    }
}

/// Methods of `HashMap<K, V>` and `BTreeMap<K, V>`.
fn map_method(recv: &RTy, name: &str) -> RTy {
    let key = recv.arg(0);
    let value = recv.arg(1);
    match name {
        "len" => RTy::prim("usize"),
        "is_empty" | "contains_key" => RTy::prim("bool"),
        "get" | "get_mut" | "remove" | "insert" => RTy::opt(value),
        "get_key_value" | "remove_entry" => RTy::opt(RTy::Tuple(vec![key, value])),
        "first_key_value" | "last_key_value" | "pop_first" | "pop_last"
            if recv.head() == Some("BTreeMap") =>
        {
            RTy::opt(RTy::Tuple(vec![key, value]))
        }
        "entry" => RTy::std("Entry", vec![key, value]),
        "keys" | "into_keys" => RTy::iter(key),
        "values" | "values_mut" | "into_values" => RTy::iter(value),
        "iter" | "iter_mut" | "into_iter" | "drain" => RTy::iter(RTy::Tuple(vec![key, value])),
        "range" | "range_mut" if recv.head() == Some("BTreeMap") => {
            RTy::iter(RTy::Tuple(vec![key, value]))
        }
        "clear" | "reserve" | "extend" | "retain" | "shrink_to_fit" => RTy::Unit,
        _ => RTy::Unknown,
    }
}

/// Methods of `HashSet<T>` and `BTreeSet<T>`.
fn set_method(recv: &RTy, name: &str) -> RTy {
    let elem = recv.arg(0);
    match name {
        "len" => RTy::prim("usize"),
        "is_empty" | "contains" | "insert" | "remove" | "is_subset" | "is_superset"
        | "is_disjoint" => RTy::prim("bool"),
        "get" | "take" | "replace" => RTy::opt(elem),
        "first" | "last" | "pop_first" | "pop_last" if recv.head() == Some("BTreeSet") => {
            RTy::opt(elem)
        }
        "iter"
        | "into_iter"
        | "drain"
        | "difference"
        | "union"
        | "intersection"
        | "symmetric_difference" => RTy::iter(elem),
        "range" if recv.head() == Some("BTreeSet") => RTy::iter(elem),
        "clear" | "reserve" | "extend" | "retain" | "shrink_to_fit" => RTy::Unit,
        _ => RTy::Unknown,
    }
}

/// Methods of the map entry types (`Entry<K, V>` and its two variants' payloads).
fn entry_method(recv: &RTy, head: &str, name: &str) -> RTy {
    match (head, name) {
        ("Entry", "or_insert" | "or_insert_with" | "or_default" | "or_insert_with_key")
        | ("OccupiedEntry", "get" | "get_mut" | "into_mut" | "insert" | "remove")
        | ("VacantEntry", "insert") => recv.arg(1),
        ("Entry", "and_modify") => recv.clone(),
        (_, "key") | ("VacantEntry", "into_key") => recv.arg(0),
        _ => RTy::Unknown,
    }
}

/// Methods of `Iterator` (any iterator yielding `recv`'s argument) and of the ranges.
fn iter_method(recv: &RTy, head: &str, name: &str, ask: Asker<'_>) -> RTy {
    let item = recv.arg(0);
    if head != "Iterator" && matches!(name, "contains" | "is_empty") {
        return RTy::prim("bool");
    }
    match name {
        "map" => RTy::iter(ask(Ask::Ret(0, vec![item]))),
        "filter" | "skip" | "take" | "skip_while" | "take_while" | "inspect" | "step_by"
        | "fuse" | "cycle" | "by_ref" | "rev" | "chain" | "cloned" | "copied" | "into_iter" => {
            RTy::iter(item)
        }
        "peekable" => RTy::std("Peekable", vec![item]),
        "filter_map" | "map_while" => RTy::iter(option_inner(&ask(Ask::Ret(0, vec![item])))),
        "scan" => RTy::iter(option_inner(&ask(Ask::Ret(1, vec![item])))),
        "flat_map" => RTy::iter(item_of(&ask(Ask::Ret(0, vec![item])))),
        "flatten" => RTy::iter(item_of(&item)),
        "enumerate" => RTy::iter(RTy::Tuple(vec![RTy::prim("usize"), item])),
        "zip" => RTy::iter(RTy::Tuple(vec![item, item_of(&ask(Ask::Arg(0)))])),
        "count" | "len" => RTy::prim("usize"),
        "any" | "all" | "is_sorted" | "eq" | "ne" => RTy::prim("bool"),
        "next" | "next_back" | "last" | "nth" | "nth_back" | "min" | "max" | "min_by"
        | "max_by" | "min_by_key" | "max_by_key" | "reduce" | "find" | "peek" | "peek_mut"
        | "next_if" | "next_if_eq" => RTy::opt(item),
        "find_map" => or_else(ask(Ask::Ret(0, vec![item])), || RTy::opt(RTy::Unknown)),
        "position" | "rposition" => RTy::opt(RTy::prim("usize")),
        "fold" => or_else(ask(Ask::Arg(0)), || {
            ask(Ask::Ret(1, vec![RTy::Unknown, item]))
        }),
        "sum" | "product" => ask(Ask::Turbofish(0)),
        "collect" => fill_collect(&ask(Ask::Turbofish(0)), &item),
        "for_each" => RTy::Unit,
        _ => RTy::Unknown,
    }
}

/// Methods of `Path`, `PathBuf`, `OsStr` and `OsString`.
fn path_method(head: &str, name: &str) -> RTy {
    let io_result = |ok: RTy| RTy::res(ok, RTy::Unknown);
    if matches!(head, "OsStr" | "OsString") {
        return match name {
            "to_str" => RTy::opt(RTy::prim("str")),
            "to_string_lossy" => RTy::std("Cow", vec![RTy::prim("str")]),
            "len" => RTy::prim("usize"),
            "is_empty" => RTy::prim("bool"),
            "to_os_string" => RTy::prim("OsString"),
            "as_os_str" => RTy::prim("OsStr"),
            "into_string" if head == "OsString" => {
                RTy::res(RTy::prim("String"), RTy::prim("OsString"))
            }
            _ => RTy::Unknown,
        };
    }
    match name {
        "push" | "set_file_name" if head == "PathBuf" => RTy::Unit,
        "pop" | "set_extension" if head == "PathBuf" => RTy::prim("bool"),
        "join" | "with_extension" | "with_file_name" | "to_path_buf" => RTy::prim("PathBuf"),
        "parent" => RTy::opt(RTy::prim("Path")),
        "file_name" | "extension" | "file_stem" => RTy::opt(RTy::prim("OsStr")),
        "to_str" => RTy::opt(RTy::prim("str")),
        "to_string_lossy" => RTy::std("Cow", vec![RTy::prim("str")]),
        // `std::path::Display`, whose one use is to be formatted: named by the trait.
        "display" => RTy::prim("Display"),
        "exists" | "is_file" | "is_dir" | "is_absolute" | "is_relative" | "starts_with"
        | "ends_with" | "has_root" | "is_symlink" => RTy::prim("bool"),
        "iter" => RTy::iter(RTy::prim("OsStr")),
        "ancestors" => RTy::iter(RTy::prim("Path")),
        "strip_prefix" => io_result(RTy::prim("Path")),
        "canonicalize" | "read_link" => io_result(RTy::prim("PathBuf")),
        "try_exists" => io_result(RTy::prim("bool")),
        "as_path" => RTy::prim("Path"),
        "as_os_str" => RTy::prim("OsStr"),
        "into_os_string" if head == "PathBuf" => RTy::prim("OsString"),
        _ => RTy::Unknown,
    }
}

/// Methods of the process, file, time, channel and thread types of `std`.
fn os_method(recv: &RTy, head: &str, name: &str, ask: Asker<'_>) -> RTy {
    let io = |ok: RTy| RTy::res(ok, RTy::Unknown);
    match (head, name) {
        (
            "Command",
            "arg" | "args" | "env" | "envs" | "env_remove" | "env_clear" | "current_dir" | "stdin"
            | "stdout" | "stderr",
        )
        | ("OpenOptions", "read" | "write" | "append" | "truncate" | "create" | "create_new") => {
            recv.clone()
        }
        ("Command", "output") | ("Child", "wait_with_output") => io(RTy::prim("Output")),
        ("Command", "status") | ("Child", "wait") => io(RTy::prim("ExitStatus")),
        ("Command", "spawn") => io(RTy::prim("Child")),
        ("Child", "kill") | ("File", "sync_all" | "sync_data" | "set_len") | ("Sender", "send") => {
            io(RTy::Unit)
        }
        ("Child", "id") => RTy::prim("u32"),
        ("ExitStatus", "success")
        | ("Metadata", "is_file" | "is_dir" | "is_symlink")
        | ("JoinHandle" | "ScopedJoinHandle", "is_finished") => RTy::prim("bool"),
        ("ExitStatus", "code") => RTy::opt(RTy::prim("i32")),
        ("OpenOptions", "open") | ("File", "try_clone") => io(RTy::prim("File")),
        ("File", "metadata") => io(RTy::prim("Metadata")),
        ("Metadata", "len") => RTy::prim("u64"),
        ("Metadata", "modified" | "created" | "accessed") => io(RTy::prim("SystemTime")),
        ("SystemTime", "duration_since" | "elapsed") => {
            RTy::res(RTy::prim("Duration"), RTy::prim("SystemTimeError"))
        }
        ("SystemTimeError", "duration") => RTy::prim("Duration"),
        ("Receiver", "recv" | "try_recv" | "recv_timeout")
        | ("JoinHandle" | "ScopedJoinHandle", "join") => io(recv.arg(0)),
        ("Scope", "spawn") => RTy::std("ScopedJoinHandle", vec![ask(Ask::Ret(0, Vec::new()))]),
        ("Receiver", "iter" | "try_iter" | "into_iter") => RTy::iter(recv.arg(0)),
        ("Condvar", "wait") => io(ask(Ask::Arg(0))),
        ("Condvar", "notify_one" | "notify_all") => RTy::Unit,
        _ => RTy::Unknown,
    }
}

/// Methods of the remaining modelled std types.
fn misc_method(recv: &RTy, head: &str, name: &str, ask: Asker<'_>) -> RTy {
    let fmt_result = || RTy::res(RTy::Unit, RTy::Unknown);
    let found = os_method(recv, head, name, ask);
    if !found.is_unknown() {
        return found;
    }
    match (head, name) {
        ("bool", "then") => RTy::opt(ask(Ask::Ret(0, Vec::new()))),
        ("bool", "then_some") => RTy::opt(ask(Ask::Arg(0))),
        ("bool", "not")
        | ("char", "eq_ignore_ascii_case")
        | ("Ordering", "is_eq" | "is_ne" | "is_lt" | "is_gt" | "is_le" | "is_ge")
        | ("Formatter", "alternate")
        | (
            "f32" | "f64",
            "is_nan" | "is_finite" | "is_infinite" | "is_sign_positive" | "is_sign_negative"
            | "is_normal",
        ) => RTy::prim("bool"),
        ("char", _) if name.starts_with("is_") => RTy::prim("bool"),
        ("char", "to_ascii_lowercase" | "to_ascii_uppercase")
        | ("Ordering", "then" | "then_with" | "reverse")
        | ("Entry", "and_modify")
        | ("DebugStruct" | "DebugTuple", "field")
        | ("DebugList" | "DebugSet", "entry" | "entries")
        | ("DebugMap", "entry" | "entries" | "key" | "value")
        | (
            "f32" | "f64",
            "abs" | "sqrt" | "floor" | "ceil" | "round" | "trunc" | "fract" | "min" | "max"
            | "clamp" | "powi" | "powf" | "exp" | "ln" | "log2" | "log10" | "signum" | "mul_add"
            | "recip",
        )
        | ("Duration", "saturating_add" | "saturating_sub" | "abs_diff" | "mul_f64" | "div_f64") => {
            recv.clone()
        }
        ("char", "to_lowercase" | "to_uppercase") => RTy::iter(RTy::prim("char")),
        ("char", "len_utf8" | "len_utf16") | ("NonZeroUsize", "get") => RTy::prim("usize"),
        ("char", "to_digit") => RTy::opt(RTy::prim("u32")),
        ("char" | "bool" | "f32" | "f64" | "Display", "to_string") => RTy::prim("String"),
        ("f32" | "f64", "total_cmp") => RTy::prim("Ordering"),
        ("Formatter", "write_str" | "write_fmt" | "pad")
        | ("DebugStruct", "finish" | "finish_non_exhaustive")
        | ("DebugTuple" | "DebugList" | "DebugSet" | "DebugMap", "finish") => fmt_result(),
        ("Formatter", "debug_struct") => RTy::prim("DebugStruct"),
        ("Formatter", "debug_tuple") => RTy::prim("DebugTuple"),
        ("Formatter", "debug_list") => RTy::prim("DebugList"),
        ("Formatter", "debug_set") => RTy::prim("DebugSet"),
        ("Formatter", "debug_map") => RTy::prim("DebugMap"),
        ("Formatter", "width" | "precision") => RTy::opt(RTy::prim("usize")),
        ("Mutex", "lock" | "try_lock" | "into_inner" | "get_mut")
        | ("RwLock", "read" | "write" | "try_read" | "try_write" | "into_inner" | "get_mut") => {
            RTy::res(recv.arg(0), RTy::Unknown)
        }
        ("LocalKey", "with") => ask(Ask::Ret(0, vec![recv.arg(0)])),
        ("LocalKey", "try_with") => RTy::res(ask(Ask::Ret(0, vec![recv.arg(0)])), RTy::Unknown),
        ("LocalKey", "with_borrow" | "with_borrow_mut") => {
            ask(Ask::Ret(0, vec![cell_inner(&recv.arg(0))]))
        }
        ("LocalKey", "take" | "replace") => cell_inner(&recv.arg(0)),
        ("LocalKey" | "Cell", "set") => RTy::Unit,
        ("RefCell", "borrow" | "borrow_mut" | "into_inner" | "take" | "replace" | "get_mut")
        | ("Cell", "get" | "take" | "replace" | "into_inner")
        | ("OnceLock" | "OnceCell", "get_or_init")
        | ("Rc" | "Arc" | "Box", "as_ref" | "as_mut")
        | ("Cow", "as_ref") => recv.arg(0),
        ("OnceLock" | "OnceCell", "get" | "get_mut" | "take" | "into_inner") => {
            RTy::opt(recv.arg(0))
        }
        ("Cow", "into_owned") => owned(&recv.arg(0)),
        ("Cow", "to_string") if recv.arg(0).head() == Some("str") => RTy::prim("String"),
        ("Instant", "elapsed" | "duration_since" | "saturating_duration_since") => {
            RTy::prim("Duration")
        }
        ("Duration", "as_secs") | ("NonZeroU64", "get") => RTy::prim("u64"),
        ("Duration", "as_millis" | "as_micros" | "as_nanos") => RTy::prim("u128"),
        ("Duration", "as_secs_f64") => RTy::prim("f64"),
        ("Duration", "as_secs_f32") => RTy::prim("f32"),
        ("Duration", "subsec_nanos" | "subsec_micros" | "subsec_millis")
        | ("NonZeroU32", "get") => RTy::prim("u32"),
        _ => RTy::Unknown,
    }
}

/// Unwraps `RefCell<U>` / `Cell<U>` to `U`, or leaves any other type unchanged.
fn cell_inner(ty: &RTy) -> RTy {
    if matches!(ty.head(), Some("RefCell" | "Cell")) {
        ty.arg(0)
    } else {
        ty.clone()
    }
}

/// The parameter types of the closure passed as argument `arg_idx` of method `name` on a
/// receiver of type `recv`; `None` when the method takes no closure there or is not known.
pub(crate) fn closure_params(
    recv: &RTy,
    name: &str,
    arg_idx: usize,
    ask: Asker<'_>,
) -> Option<Vec<RTy>> {
    let mut current = recv.clone();
    for _ in 0_u8..4_u8 {
        if let Some(found) = own_closure_params(&current, name, arg_idx, ask) {
            return Some(found);
        }
        current = deref_target(&current)?;
    }
    None
}

/// [`closure_params`] on exactly `recv` (no auto-deref).
fn own_closure_params(recv: &RTy, name: &str, arg_idx: usize, ask: Asker<'_>) -> Option<Vec<RTy>> {
    let first = recv.arg(0);
    let second = recv.arg(1);
    Some(match (recv.head()?, name, arg_idx) {
        (
            "Option",
            "map" | "and_then" | "filter" | "is_some_and" | "is_none_or" | "inspect" | "take_if"
            | "map_or_default",
            0,
        )
        | ("Option" | "Result", "map_or" | "map_or_else", 1)
        | ("Result", "map" | "and_then" | "is_ok_and" | "inspect" | "map_or_default", 0)
        | ("Entry", "or_insert_with_key", 0)
        | (
            "Iterator" | "Peekable" | "Range" | "RangeInclusive",
            "map" | "filter" | "filter_map" | "flat_map" | "for_each" | "any" | "all" | "find"
            | "find_map" | "position" | "rposition" | "skip_while" | "take_while" | "map_while"
            | "inspect" | "max_by_key" | "min_by_key" | "partition" | "try_for_each",
            0,
        )
        | (
            "Vec" | "VecDeque" | "slice",
            "sort_by_key"
            | "sort_unstable_by_key"
            | "sort_by_cached_key"
            | "retain"
            | "retain_mut"
            | "binary_search_by"
            | "partition_point"
            | "dedup_by_key"
            | "chunk_by"
            | "split"
            | "rsplit",
            0,
        )
        | ("Vec" | "VecDeque" | "slice", "binary_search_by_key", 1)
        | ("HashSet" | "BTreeSet", "retain", 0)
        | ("LocalKey", "with" | "try_with", 0) => vec![first],
        (
            "Result",
            "map_err" | "or_else" | "unwrap_or_else" | "is_err_and" | "inspect_err" | "map_or_else",
            0,
        )
        | ("Entry", "and_modify", 0) => vec![second],
        ("Iterator" | "Peekable" | "Range" | "RangeInclusive", "fold", 1) => {
            vec![ask(Ask::Arg(0)), first]
        }
        (
            "Iterator" | "Peekable" | "Range" | "RangeInclusive",
            "max_by" | "min_by" | "reduce",
            0,
        )
        | ("Vec" | "VecDeque" | "slice", "sort_by" | "sort_unstable_by" | "dedup_by", 0) => {
            vec![first.clone(), first]
        }
        ("HashMap" | "BTreeMap", "retain", 0) => vec![first, second],
        (
            "String" | "str",
            "find" | "rfind" | "split" | "rsplit" | "split_terminator" | "trim_matches"
            | "trim_start_matches" | "trim_end_matches" | "starts_with" | "ends_with" | "contains"
            | "matches" | "strip_prefix" | "strip_suffix" | "split_once" | "rsplit_once"
            | "split_inclusive",
            0,
        )
        | ("String" | "str", "splitn" | "rsplitn", 1)
        | ("String", "retain", 0) => vec![RTy::prim("char")],
        ("LocalKey", "with_borrow" | "with_borrow_mut", 0) => vec![cell_inner(&first)],
        ("Scope", "spawn", 0) | ("Option", "get_or_insert_with" | "unwrap_or_else", 0) => {
            Vec::new()
        }
        _ => return None,
    })
}

/// The type the associated function `name` of the std type `head` yields
/// (`String::from_utf8` -> `Result<String, _>`); `type_args` are the type's own arguments
/// when spelled (`Vec::<T>::new()`).
pub(crate) fn assoc_fn(head: &'static str, type_args: &[RTy], name: &str, ask: Asker<'_>) -> RTy {
    let own = || RTy::std(head, type_args.to_vec());
    match (head, name) {
        (
            "String" | "PathBuf" | "OsString" | "Vec" | "VecDeque" | "HashMap" | "BTreeMap"
            | "HashSet" | "BTreeSet",
            "new" | "with_capacity" | "default",
        )
        | ("HashMap" | "HashSet", "with_hasher" | "with_capacity_and_hasher")
        | ("String" | "PathBuf" | "OsString", "from")
        | ("Instant" | "SystemTime", "now")
        | ("Command" | "OpenOptions" | "Condvar", "new")
        | (
            "Duration",
            "from_secs" | "from_millis" | "from_micros" | "from_nanos" | "from_secs_f64",
        ) => own(),
        ("String", "from_utf8") => RTy::res(RTy::prim("String"), RTy::Unknown),
        ("String", "from_utf8_lossy") => RTy::std("Cow", vec![RTy::prim("str")]),
        ("str", "from_utf8") => RTy::res(RTy::prim("str"), RTy::Unknown),
        ("Path", "new") => RTy::prim("Path"),
        ("File", "open" | "create" | "create_new") => RTy::res(RTy::prim("File"), RTy::Unknown),
        ("File", "options") => RTy::prim("OpenOptions"),
        (
            "Box" | "Rc" | "Arc" | "Mutex" | "RwLock" | "RefCell" | "Cell" | "Some",
            "new" | "pin",
        ) => RTy::std(head, vec![ask(Ask::Arg(0))]),
        ("Rc" | "Arc", "clone") => ask(Ask::Arg(0)),
        ("char", "from_u32" | "from_digit") => RTy::opt(RTy::prim("char")),
        ("char", "from") => RTy::prim("char"),
        (_, "from") if is_int(head) || matches!(head, "f32" | "f64") => RTy::prim(head),
        (_, "from_le_bytes" | "from_be_bytes" | "from_ne_bytes")
            if is_int(head) || matches!(head, "f32" | "f64") =>
        {
            RTy::prim(head)
        }
        (_, "try_from" | "from_str_radix") if is_int(head) => {
            RTy::res(RTy::prim(head), RTy::Unknown)
        }
        (_, "MAX" | "MIN") if is_int(head) || matches!(head, "f32" | "f64" | "char") => {
            RTy::prim(head)
        }
        (_, "BITS") if is_int(head) => RTy::prim("u32"),
        _ => RTy::Unknown,
    }
}

/// The type the free function `name` of the std module whose last path segment is `module`
/// yields (`fs::read_to_string` -> `Result<String, _>`).
pub(crate) fn module_fn(module: &str, name: &str, ask: Asker<'_>) -> RTy {
    let io = |ok: RTy| RTy::res(ok, RTy::Unknown);
    match (module, name) {
        ("fs" | "io", "read_to_string") | ("env", "var") => io(RTy::prim("String")),
        ("fs", "read") => io(RTy::vec(RTy::prim("u8"))),
        ("fs", "canonicalize" | "read_link") | ("env", "current_dir" | "current_exe") => {
            io(RTy::prim("PathBuf"))
        }
        (
            "fs",
            "write" | "create_dir_all" | "create_dir" | "remove_file" | "remove_dir"
            | "remove_dir_all" | "rename",
        ) => io(RTy::Unit),
        ("fs", "copy") => io(RTy::prim("u64")),
        ("fs", "metadata" | "symlink_metadata") => io(RTy::prim("Metadata")),
        ("mpsc", "channel") => {
            let sent = ask(Ask::Turbofish(0));
            RTy::Tuple(vec![
                RTy::std("Sender", vec![sent.clone()]),
                RTy::std("Receiver", vec![sent]),
            ])
        }
        ("thread", "spawn") => RTy::std("JoinHandle", vec![ask(Ask::Ret(0, Vec::new()))]),
        ("thread", "scope") => ask(Ask::Ret(0, vec![RTy::std("Scope", Vec::new())])),
        ("env", "temp_dir") => RTy::prim("PathBuf"),
        ("env", "args") => RTy::iter(RTy::prim("String")),
        ("env", "var_os") => RTy::opt(RTy::prim("OsString")),
        ("str", "from_utf8") => RTy::res(RTy::prim("str"), RTy::Unknown),
        ("mem", "take" | "replace") | ("cmp", "min" | "max") | ("convert", "identity") => {
            ask(Ask::Arg(0))
        }
        ("mem", "size_of" | "align_of" | "size_of_val" | "align_of_val") => RTy::prim("usize"),
        ("mem", "swap" | "drop" | "forget") => RTy::Unit,
        ("iter", "once" | "repeat" | "repeat_n") => RTy::iter(ask(Ask::Arg(0))),
        ("iter", "from_fn") => RTy::iter(option_inner(&ask(Ask::Ret(0, Vec::new())))),
        ("iter", "zip") => RTy::iter(RTy::Tuple(vec![
            item_of(&ask(Ask::Arg(0))),
            item_of(&ask(Ask::Arg(1))),
        ])),
        ("char", "from_u32" | "from_digit") => RTy::opt(RTy::prim("char")),
        ("process", "id") => RTy::prim("u32"),
        ("thread", "available_parallelism") => io(RTy::prim("NonZeroUsize")),
        _ => RTy::Unknown,
    }
}

#[cfg(test)]
mod tests {
    use super::{Ask, RTy, closure_params, method};

    /// Types `name` on `recv`, answering closure returns with `ret` and nothing else.
    fn call(recv: &RTy, name: &str, ret: &RTy) -> RTy {
        method(recv, name, &mut |ask| match ask {
            Ask::Ret(..) => ret.clone(),
            Ask::Arg(_) | Ask::Turbofish(_) | Ask::IsRange(_) => RTy::Unknown,
        })
    }

    /// Renders a type for assertions.
    fn show(ty: &RTy) -> String {
        match ty {
            RTy::Unknown => "?".to_owned(),
            RTy::Never => "!".to_owned(),
            RTy::Unit => "()".to_owned(),
            RTy::Std(name, args) if args.is_empty() => (*name).to_owned(),
            RTy::Std(name, args) => format!(
                "{name}<{}>",
                args.iter().map(show).collect::<Vec<_>>().join(", ")
            ),
            RTy::Tuple(args) => {
                format!("({})", args.iter().map(show).collect::<Vec<_>>().join(", "))
            }
            RTy::Ws(ws) => ws.ty.text.clone(),
            RTy::Func(ret) => format!("fn -> {}", show(ret)),
            RTy::Later(_) => "later".to_owned(),
        }
    }

    #[test]
    fn nested_containers_keep_every_level() {
        let ids = RTy::vec(RTy::prim("u32"));
        let by_file = RTy::std("HashMap", vec![RTy::prim("String"), ids]);
        let got = call(&by_file, "get", &RTy::Unknown);
        assert_eq!(show(&got), "Option<Vec<u32>>");
        let flat = call(
            &call(&got, "into_iter", &RTy::Unknown),
            "flatten",
            &RTy::Unknown,
        );
        assert_eq!(show(&flat), "Iterator<u32>");
        let entry = call(&by_file, "entry", &RTy::Unknown);
        assert_eq!(show(&call(&entry, "or_default", &RTy::Unknown)), "Vec<u32>");
    }

    #[test]
    fn rows_follow_the_receiver_not_the_method_name() {
        let size = RTy::prim("usize");
        assert_eq!(show(&call(&size, "min", &RTy::Unknown)), "usize");
        assert_eq!(
            show(&call(&size, "checked_sub", &RTy::Unknown)),
            "Option<usize>"
        );
        let text = RTy::prim("String");
        assert_eq!(show(&call(&text, "find", &RTy::Unknown)), "Option<usize>");
        assert_eq!(
            show(&call(&text, "split_once", &RTy::Unknown)),
            "Option<(str, str)>"
        );
        let nested = RTy::res(RTy::opt(RTy::prim("char")), RTy::Unknown);
        assert_eq!(
            show(&call(&nested, "unwrap", &RTy::Unknown)),
            "Option<char>"
        );
        // A method the table does not know stays unknown.
        assert_eq!(show(&call(&text, "frobnicate", &RTy::Unknown)), "?");
        assert_eq!(show(&call(&RTy::vec(size), "idx", &RTy::Unknown)), "?");
    }

    #[test]
    fn closures_take_and_give_types() {
        let nums = RTy::iter(RTy::prim("u8"));
        assert_eq!(
            show(&call(&nums, "map", &RTy::prim("char"))),
            "Iterator<char>"
        );
        assert_eq!(
            show(&call(&nums, "filter_map", &RTy::opt(RTy::prim("bool")))),
            "Iterator<bool>"
        );
        let params = closure_params(
            &RTy::res(RTy::prim("u8"), RTy::prim("String")),
            "map_err",
            0,
            &mut |_| RTy::Unknown,
        );
        assert_eq!(
            params
                .as_deref()
                .map(|all| all.iter().map(show).collect::<Vec<_>>()),
            Some(vec!["String".to_owned()])
        );
        // Through a guard or smart pointer, as method resolution does.
        let shared = RTy::std("Arc", vec![RTy::vec(RTy::prim("u8"))]);
        assert_eq!(show(&call(&shared, "first", &RTy::Unknown)), "Option<u8>");
    }

    /// RUST3-R3 / RUST3-5: a boundary is refused only for a method the listed type surely
    /// lacks; real methods (own, through deref, of a universal trait), types that are not
    /// listed and dependency paths are never refused.
    #[test]
    fn only_methods_a_listed_std_type_lacks_are_refused() {
        for invented in [
            "alloc::vec.Vec.idx",
            "alloc::vec.Vec.saturating_add",
            "alloc::vec.Vec.as_str",
            "alloc::string.String.is_none",
            "alloc::string.String.saturating_add",
            "core::primitive.str.into_owned",
            "core::primitive.str.to_string_lossy",
            "core::option.Option.len",
            "core::option.Option.saturating_sub",
            "core::result.Result.into_owned",
            "core::primitive.usize.iter",
            "core::primitive.u32.get",
            "core::slice.map",
            "core.rev",
            "std.contains",
        ] {
            assert!(super::lacks_member(invented), "{invented}");
        }
        for real in [
            "alloc::vec.Vec.push",
            "alloc::vec.Vec.iter",
            "alloc::vec.Vec.sort_unstable_by_key",
            "alloc::vec.Vec.clone",
            "alloc::string.String.push_str",
            "alloc::string.String.trim",
            "alloc::string.String.from_utf8_lossy",
            "core::primitive.str.split_once",
            "core::primitive.str.to_owned",
            "core::option.Option.map_or",
            "core::option.Option.max",
            "core::result.Result.map_err",
            "core::primitive.usize.saturating_add",
            "core::primitive.usize.min",
            "core::primitive.u8.is_ascii_digit",
            "core::slice.windows",
            "core::slice.from_raw_parts",
            "core::iter.Iterator.as_str",
            "std::collections.HashMap.anything",
            "std::path.Path.join",
            "std.process.Command.new",
            "std.println!",
            "serde_json.to_string",
            "core::mem.take",
        ] {
            assert!(!super::lacks_member(real), "{real}");
        }
    }
}
