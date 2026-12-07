//! Result types of Rust library methods and functions that do not depend on the value's type
//! arguments, so the core keeps a chain through a library value typed
//! (`let mut out = Vec::new(); out.push(x)`, `(a.len() > b).then_some(c)`).
//!
//! Only results the library fixes are listed: `Vec::len` is a `usize` whatever the element,
//! but `Vec::pop` yields the element and `Iterator::collect` whatever the caller asks for, so
//! those stay unknown (the extractor tracks elements through its own `#elem` bindings).

#![expect(
    clippy::match_same_arms,
    reason = "lookup tables: arms are grouped by the owner they describe, not by result"
)]

use crate::context::is_primitive;

/// The type slot `slot` of a call of `member` on a value of the library type `owner` (or of
/// the function `member` of the library module `owner`) gives, in the extractor's return-slot
/// convention ([`crate::extract`]'s `lower_return_types`): 0 the value, 1 it with
/// `Option`/`Result` peeled, 2 the element it iterates, 4.. its tuple elements. A library type
/// name, or `"Self"` for `owner` itself. `is_stdlib` is whether `owner` is the standard
/// library's; another crate's type only has the results its standard trait implementations
/// fix (`clone`, `default`).
pub(crate) fn external_member_return(
    is_stdlib: bool,
    owner: &str,
    member: &str,
    slot: usize,
) -> Option<&'static str> {
    let owner_path = owner.strip_suffix("#ext").unwrap_or(owner);
    let tail = owner_path.rsplit(['.', ':']).next().unwrap_or(owner_path);
    let value = value_return(is_stdlib, owner_path, member)?;
    let fallible = matches!(value, "Option" | "Result" | "LockResult");
    match slot {
        0 => Some(value),
        1 if fallible => peeled_return(tail, member),
        1 => Some(value),
        2 => elem_return(tail, member),
        3 => None,
        _ => tuple_return(tail, member, slot.saturating_sub(4)),
    }
}

/// The value a call of `member` on `owner` returns (slot 0 of [`external_member_return`]).
fn value_return(is_stdlib: bool, owner: &str, member: &str) -> Option<&'static str> {
    let tail = owner.rsplit(['.', ':']).next().unwrap_or(owner);
    let is_type = tail.chars().next().is_some_and(char::is_uppercase)
        || is_primitive(tail)
        || matches!(tail, "slice" | "slice_u8");
    if let Some(ret) = trait_method_return(member) {
        return Some(ret);
    }
    if !is_stdlib {
        return None;
    }
    if !is_type {
        return module_fn_return(&owner.replace('.', "::"), member);
    }
    std_type_method_return(tail, member)
}

/// What `?` or `unwrap` yields from the `Option`/`Result` a call of `member` on `owner`
/// (a type, or the last segment of a module path) returns.
fn peeled_return(owner: &str, member: &str) -> Option<&'static str> {
    if is_integer(owner)
        && (member.starts_with("checked_") || matches!(member, "try_from" | "from_str_radix"))
    {
        return Some("Self");
    }
    Some(match (owner, member) {
        ("fs" | "io", "read_to_string") | ("env", "var") => "String",
        ("fs", "read") => "Vec",
        ("fs" | "Path" | "PathBuf" | "File" | "DirEntry", "metadata" | "symlink_metadata") => {
            "Metadata"
        }
        ("fs" | "Path" | "PathBuf", "read_dir") => "ReadDir",
        ("fs" | "Path" | "PathBuf", "canonicalize" | "read_link")
        | ("env", "current_dir" | "current_exe" | "home_dir") => "PathBuf",
        ("env", "var_os") => "OsString",
        ("thread", "available_parallelism") => "NonZeroUsize",
        ("str" | "String", "split_once" | "rsplit_once") => "tuple",
        ("str" | "String", "find" | "rfind") | ("Iterator", "position" | "rposition") => "usize",
        ("str" | "String", "strip_prefix" | "strip_suffix" | "get")
        | ("OsStr" | "OsString" | "Path" | "PathBuf", "to_str") => "str",
        ("str", "from_utf8")
        | ("String", "from_utf8" | "from_utf16")
        | ("OsString", "into_string") => "String",
        ("String", "pop") | ("char", "from_u32" | "from_digit") => "char",
        ("char", "to_digit") => "u32",
        (
            "Vec" | "VecDeque" | "slice" | "slice_u8",
            "binary_search" | "binary_search_by" | "binary_search_by_key",
        ) => "usize",
        ("Path" | "PathBuf", "parent" | "strip_prefix") => "Path",
        ("Path" | "PathBuf", "file_name" | "extension" | "file_stem" | "file_prefix") => "OsStr",
        ("Command", "output") | ("Child", "wait_with_output") => "Output",
        ("Command", "status") | ("Child", "wait") => "ExitStatus",
        ("Command", "spawn") => "Child",
        ("File", "open" | "create" | "create_new" | "try_clone") => "File",
        ("TcpStream", "connect" | "try_clone") => "TcpStream",
        ("TcpListener", "bind") => "TcpListener",
        ("Metadata", "modified" | "accessed" | "created") => "SystemTime",
        ("DirEntry", "file_type") => "FileType",
        ("SystemTime", "duration_since" | "elapsed")
        | ("Duration" | "Instant", "checked_add" | "checked_sub") => "Duration",
        ("ExitStatus", "code") => "i32",
        _ => return None,
    })
}

/// The element a `for` loop gets from the value a call of `member` on `owner` returns.
fn elem_return(owner: &str, member: &str) -> Option<&'static str> {
    Some(match (owner, member) {
        ("str" | "String", "chars") => "char",
        ("str" | "String", "bytes" | "as_bytes" | "into_bytes")
        | ("Vec" | "slice" | "slice_u8", "escape_ascii") => "u8",
        (
            "str" | "String",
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
            | "rmatches",
        )
        | ("BufReader" | "Stdin", "lines") => "str",
        ("str" | "String", "char_indices" | "match_indices" | "rmatch_indices") => "tuple",
        ("env", "args") => "String",
        ("env", "args_os") => "OsString",
        ("env", "vars") => "tuple",
        ("fs" | "Path" | "PathBuf", "read_dir") | ("ReadDir", "next") => "DirEntry",
        ("Path" | "PathBuf", "ancestors") => "Path",
        ("Vec" | "slice" | "slice_u8", "windows" | "chunks" | "chunks_exact" | "rchunks") => {
            "slice"
        }
        _ => return None,
    })
}

/// Element `index` of the tuple (or of each tuple element) a call of `member` on `owner`
/// returns: `split_once` gives two `str`s, `char_indices` yields `(usize, char)`.
fn tuple_return(owner: &str, member: &str, index: usize) -> Option<&'static str> {
    Some(match (owner, member, index) {
        ("str" | "String", "split_once" | "rsplit_once" | "split_at", 0 | 1)
        | ("str" | "String", "match_indices" | "rmatch_indices", 1) => "str",
        ("str" | "String", "char_indices" | "match_indices" | "rmatch_indices", 0) => "usize",
        ("str" | "String", "char_indices", 1) => "char",
        ("env", "vars", 0 | 1) => "String",
        ("Vec" | "slice" | "slice_u8", "split_at" | "split_at_mut", 0 | 1) => "slice",
        _ => return None,
    })
}

/// Results the standard traits fix for every type implementing them: `Clone::clone`,
/// `Default::default` and `From::from` give the type itself, `ToString::to_string` a `String`,
/// comparisons a `bool` or an `Ordering`.
fn trait_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "clone" | "default" | "from" => "Self",
        "to_string" => "String",
        "eq" | "ne" | "lt" | "le" | "gt" | "ge" => "bool",
        "cmp" => "Ordering",
        "partial_cmp" => "Option",
        _ => return None,
    })
}

/// Free functions of standard-library modules (`std::fs::read_to_string` -> `Result`).
fn module_fn_return(module_path: &str, member: &str) -> Option<&'static str> {
    let module = module_path
        .strip_prefix("std::")
        .or_else(|| module_path.strip_prefix("core::"))
        .or_else(|| module_path.strip_prefix("alloc::"))
        .unwrap_or(module_path);
    Some(match (module, member) {
        (
            "fs",
            "read_to_string" | "read" | "write" | "create_dir_all" | "create_dir" | "remove_file"
            | "remove_dir" | "remove_dir_all" | "rename" | "copy" | "metadata" | "symlink_metadata"
            | "canonicalize" | "read_link" | "hard_link" | "read_dir" | "set_permissions"
            | "exists",
        )
        | ("env", "var" | "current_dir" | "current_exe")
        | ("thread", "available_parallelism")
        | ("io", "read_to_string")
        | ("str", "from_utf8")
        | ("process", "Command") => "Result",
        ("env", "var_os" | "home_dir") | ("char", "from_u32" | "from_digit") => "Option",
        ("env", "args" | "args_os" | "vars" | "vars_os" | "split_paths")
        | (
            "iter",
            "once" | "once_with" | "repeat" | "repeat_n" | "repeat_with" | "empty" | "from_fn"
            | "successors" | "zip",
        ) => "Iterator",
        ("env", "temp_dir") => "PathBuf",
        ("thread", "spawn") => "JoinHandle",
        ("io", "stdin") => "Stdin",
        ("io", "stdout") => "Stdout",
        ("io", "stderr") => "Stderr",
        ("mem", "size_of" | "align_of" | "size_of_val" | "align_of_val") => "usize",
        ("process", "id") => "u32",
        _ => return None,
    })
}

/// Methods and associated functions of standard-library types.
fn std_type_method_return(ty: &str, member: &str) -> Option<&'static str> {
    if is_integer(ty) {
        return integer_method_return(ty, member);
    }
    match ty {
        "f32" | "f64" => float_method_return(member),
        "bool" => bool_method_return(member),
        "char" => char_method_return(member),
        "str" => str_method_return(member),
        "String" => string_method_return(member).or_else(|| str_method_return(member)),
        "Vec" | "VecDeque" | "slice" | "slice_u8" => sequence_method_return(ty, member),
        "HashMap" | "BTreeMap" => map_method_return(member),
        "HashSet" | "BTreeSet" => set_method_return(member),
        "Entry" => match member {
            "and_modify" => Some("Self"),
            _ => None,
        },
        "Option" => option_method_return(member),
        "Result" => result_method_return(member),
        "Iterator" | "Peekable" => iterator_method_return(member),
        // A range of integers is an iterator of them.
        "Range" | "RangeInclusive" => match member {
            "contains" | "is_empty" => Some("bool"),
            _ => iterator_method_return(member),
        },
        "Ordering" => match member {
            "is_eq" | "is_ne" | "is_lt" | "is_gt" | "is_le" | "is_ge" => Some("bool"),
            "then" | "then_with" | "reverse" => Some("Self"),
            _ => None,
        },
        "Path" | "PathBuf" => path_method_return(member),
        "OsStr" | "OsString" => match member {
            "to_str" => Some("Option"),
            "len" => Some("usize"),
            "is_empty" => Some("bool"),
            "to_os_string" | "new" => Some("OsString"),
            "into_string" => Some("Result"),
            _ => None,
        },
        _ => io_type_method_return(ty, member),
    }
}

/// Whether `ty` is a primitive integer type.
fn is_integer(ty: &str) -> bool {
    matches!(
        ty,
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

/// Methods of the primitive integer `ty`.
fn integer_method_return(ty: &str, member: &str) -> Option<&'static str> {
    if member.starts_with("saturating_") || member.starts_with("wrapping_") {
        return Some("Self");
    }
    if member.starts_with("checked_") {
        return Some("Option");
    }
    if member.starts_with("is_ascii") {
        return Some("bool");
    }
    Some(match member {
        "pow" | "abs" | "min" | "max" | "clamp" | "rem_euclid" | "div_euclid" | "signum"
        | "next_power_of_two" | "rotate_left" | "rotate_right" | "swap_bytes" | "reverse_bits"
        | "to_be" | "to_le" | "from_be" | "from_le" | "isqrt" | "ilog2" | "ilog10"
        | "to_ascii_lowercase" | "to_ascii_uppercase" | "div_ceil" | "next_multiple_of" => "Self",
        "abs_diff" if ty.starts_with('u') => "Self",
        "count_ones" | "count_zeros" | "leading_zeros" | "trailing_zeros" | "leading_ones"
        | "trailing_ones" => "u32",
        "is_power_of_two" | "is_positive" | "is_negative" | "eq_ignore_ascii_case" => "bool",
        "try_from" | "from_str_radix" => "Result",
        _ => return None,
    })
}

/// Methods of `f32` / `f64`.
fn float_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "abs" | "sqrt" | "floor" | "ceil" | "round" | "trunc" | "fract" | "min" | "max"
        | "clamp" | "powi" | "powf" | "exp" | "ln" | "log2" | "log10" | "signum" | "mul_add"
        | "recip" | "to_degrees" | "to_radians" | "hypot" | "sin" | "cos" | "tan" => "Self",
        "is_nan" | "is_finite" | "is_infinite" | "is_sign_positive" | "is_sign_negative"
        | "is_normal" => "bool",
        "total_cmp" => "Ordering",
        _ => return None,
    })
}

/// Methods of `bool`.
fn bool_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "then" | "then_some" => "Option",
        "not" => "bool",
        _ => return None,
    })
}

/// Methods of `char`.
fn char_method_return(member: &str) -> Option<&'static str> {
    if member.starts_with("is_") || member == "eq_ignore_ascii_case" {
        return Some("bool");
    }
    Some(match member {
        "to_ascii_lowercase" | "to_ascii_uppercase" => "Self",
        "to_lowercase" | "to_uppercase" | "escape_default" | "escape_debug" | "escape_unicode" => {
            "Iterator"
        }
        "len_utf8" | "len_utf16" => "usize",
        "to_digit" | "from_u32" | "from_digit" => "Option",
        _ => return None,
    })
}

/// Methods of `str` (and, through `Deref`, of `String`).
fn str_method_return(member: &str) -> Option<&'static str> {
    if member.starts_with("is_") || member.starts_with("eq_ignore") {
        return Some("bool");
    }
    if member.starts_with("trim") {
        return Some("str");
    }
    Some(match member {
        "len" => "usize",
        "starts_with" | "ends_with" | "contains" => "bool",
        "as_str" => "str",
        "to_owned" | "to_lowercase" | "to_uppercase" | "to_ascii_lowercase"
        | "to_ascii_uppercase" | "replace" | "replacen" | "repeat" => "String",
        "chars"
        | "bytes"
        | "char_indices"
        | "split"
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
        | "rmatches"
        | "match_indices"
        | "rmatch_indices"
        | "encode_utf16"
        | "escape_debug"
        | "escape_default"
        | "escape_unicode" => "Iterator",
        "find" | "rfind" | "strip_prefix" | "strip_suffix" | "split_once" | "rsplit_once"
        | "get" | "get_mut" => "Option",
        "parse" => "Result",
        "as_bytes" => "slice_u8",
        "split_at" => "tuple",
        "into_string" | "to_string" => "String",
        _ => return None,
    })
}

/// Methods and associated functions of `String` beyond those of `str`.
fn string_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "new" | "with_capacity" | "from" | "split_off" => "Self",
        "capacity" => "usize",
        "into_bytes" => "Vec",
        "pop" => "Option",
        "remove" => "char",
        "from_utf8" | "from_utf16" | "try_reserve" => "Result",
        "drain" => "Iterator",
        "as_mut_str" | "into_boxed_str" | "leak" => "str",
        _ => return None,
    })
}

/// Methods of `Vec`, `VecDeque` and slices that do not yield an element.
fn sequence_method_return(ty: &str, member: &str) -> Option<&'static str> {
    if member.starts_with("iter")
        || member.starts_with("chunks")
        || member.starts_with("rchunks")
        || member.starts_with("split")
            && !matches!(
                member,
                "split_off" | "split_at" | "split_at_mut" | "split_first" | "split_last"
            )
        || member.starts_with("rsplit")
    {
        return Some("Iterator");
    }
    Some(match member {
        "new" | "with_capacity" | "split_off" if ty != "slice" && ty != "slice_u8" => "Self",
        "len" | "capacity" => "usize",
        "is_empty" | "contains" | "starts_with" | "ends_with" | "is_sorted" | "is_ascii" => "bool",
        "into_iter" | "drain" | "windows" | "escape_ascii" | "range" | "range_mut" => "Iterator",
        "first" | "last" | "get" | "get_mut" | "first_mut" | "last_mut" | "pop" | "pop_front"
        | "pop_back" | "front" | "back" | "front_mut" | "back_mut" | "split_first"
        | "split_last" => "Option",
        "binary_search" | "binary_search_by" | "binary_search_by_key" | "try_reserve" => "Result",
        "as_slice" | "as_mut_slice" => "slice",
        "split_at" | "split_at_mut" => "tuple",
        "to_vec" | "into_vec" | "to_ascii_lowercase" | "to_ascii_uppercase" => "Vec",
        _ => return None,
    })
}

/// Methods and associated functions of `HashMap` / `BTreeMap`.
fn map_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "new" | "with_capacity" | "with_hasher" | "with_capacity_and_hasher" => "Self",
        "len" | "capacity" => "usize",
        "is_empty" | "contains_key" => "bool",
        "get" | "get_mut" | "remove" | "insert" | "get_key_value" | "remove_entry"
        | "first_key_value" | "last_key_value" | "pop_first" | "pop_last" => "Option",
        "entry" => "Entry",
        "keys" | "values" | "values_mut" | "iter" | "iter_mut" | "into_iter" | "drain"
        | "into_keys" | "into_values" | "range" | "range_mut" | "extract_if" => "Iterator",
        _ => return None,
    })
}

/// Methods and associated functions of `HashSet` / `BTreeSet`.
fn set_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "new" | "with_capacity" | "with_hasher" | "with_capacity_and_hasher" => "Self",
        "len" | "capacity" => "usize",
        "is_empty" | "contains" | "insert" | "remove" | "is_subset" | "is_superset"
        | "is_disjoint" => "bool",
        "get" | "take" | "replace" | "first" | "last" | "pop_first" | "pop_last" => "Option",
        "iter"
        | "into_iter"
        | "drain"
        | "difference"
        | "union"
        | "intersection"
        | "symmetric_difference"
        | "range"
        | "extract_if" => "Iterator",
        _ => return None,
    })
}

/// Methods of `Option` whose result is an `Option`, a `Result`, a `bool` or an iterator.
fn option_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "is_some" | "is_none" | "is_some_and" | "is_none_or" => "bool",
        "map" | "and_then" | "filter" | "or" | "or_else" | "xor" | "take" | "take_if"
        | "replace" | "zip" | "cloned" | "copied" | "as_ref" | "as_mut" | "as_deref"
        | "as_deref_mut" | "flatten" | "inspect" | "and" => "Option",
        "ok_or" | "ok_or_else" | "transpose" => "Result",
        "iter" | "iter_mut" | "into_iter" => "Iterator",
        _ => return None,
    })
}

/// Methods of `Result` whose result is a `Result`, an `Option`, a `bool` or an iterator.
fn result_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "is_ok" | "is_err" | "is_ok_and" | "is_err_and" => "bool",
        "ok" | "err" | "transpose" => "Option",
        "map" | "map_err" | "and_then" | "or_else" | "or" | "and" | "as_ref" | "as_mut"
        | "as_deref" | "as_deref_mut" | "inspect" | "inspect_err" | "copied" | "cloned" => "Result",
        "iter" | "iter_mut" | "into_iter" => "Iterator",
        _ => return None,
    })
}

/// Methods of `Iterator` (every std iterator type: `Iter`, `Chars`, `Map`, `Peekable`, ...).
fn iterator_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "map" | "filter" | "filter_map" | "flat_map" | "flatten" | "enumerate" | "zip"
        | "chain" | "skip" | "take" | "skip_while" | "take_while" | "map_while" | "rev"
        | "cloned" | "copied" | "inspect" | "step_by" | "fuse" | "scan" | "cycle" | "by_ref"
        | "into_iter" | "iter" | "dedup" => "Iterator",
        "peekable" => "Peekable",
        "count" | "len" => "usize",
        "any" | "all" | "is_sorted" | "is_sorted_by" | "is_sorted_by_key" | "is_empty" => "bool",
        "next" | "next_back" | "last" | "nth" | "nth_back" | "find" | "find_map" | "position"
        | "rposition" | "max" | "min" | "max_by" | "min_by" | "max_by_key" | "min_by_key"
        | "reduce" | "peek" | "peek_mut" | "next_if" | "next_if_eq" => "Option",
        _ => return None,
    })
}

/// Methods and associated functions of `Path` / `PathBuf`.
fn path_method_return(member: &str) -> Option<&'static str> {
    Some(match member {
        "join" | "with_extension" | "with_file_name" | "to_path_buf" | "into_path_buf" => "PathBuf",
        "new" | "from" => "Self",
        "parent" | "file_name" | "extension" | "file_stem" | "file_prefix" | "to_str" => "Option",
        "exists" | "is_file" | "is_dir" | "is_absolute" | "is_relative" | "starts_with"
        | "ends_with" | "has_root" | "is_symlink" | "set_extension" | "set_file_name" | "pop" => {
            "bool"
        }
        "components" | "iter" | "ancestors" | "read_dir" => "Iterator",
        "strip_prefix" | "canonicalize" | "metadata" | "symlink_metadata" | "read_link"
        | "try_exists" => "Result",
        "as_path" => "Path",
        "as_os_str" => "OsStr",
        "into_os_string" => "OsString",
        _ => return None,
    })
}

/// Methods and associated functions of the std I/O, process, time and sync types.
fn io_type_method_return(ty: &str, member: &str) -> Option<&'static str> {
    match (ty, member) {
        (
            "File" | "Stdin" | "Stdout" | "Stderr" | "StdinLock" | "StdoutLock" | "StderrLock"
            | "TcpStream" | "BufReader" | "BufWriter",
            "write_all" | "flush" | "write_fmt" | "read_to_string" | "read_to_end" | "read_line"
            | "read_exact" | "write" | "read" | "sync_all" | "sync_data" | "set_len" | "metadata"
            | "try_clone",
        )
        | ("File", "open" | "create" | "create_new")
        | ("TcpStream", "connect")
        | ("TcpListener", "bind" | "accept")
        | ("Command", "output" | "status" | "spawn")
        | ("Child", "wait" | "wait_with_output" | "kill" | "try_wait")
        | ("Metadata", "modified" | "accessed" | "created")
        | ("DirEntry", "file_type" | "metadata")
        | ("SystemTime", "duration_since" | "elapsed")
        | ("JoinHandle" | "ScopedJoinHandle", "join")
        | ("Mutex" | "RwLock", "try_lock" | "try_read" | "try_write")
        | ("Error", "downcast") => Some("Result"),
        (
            "Command",
            "new" | "arg" | "args" | "env" | "envs" | "env_remove" | "env_clear" | "current_dir"
            | "stdin" | "stdout" | "stderr",
        )
        | (
            "BufReader" | "BufWriter" | "Mutex" | "RwLock" | "Instant" | "SystemTime" | "File"
            | "AtomicBool" | "AtomicUsize" | "AtomicU64" | "AtomicU32" | "AtomicI64" | "AtomicI32"
            | "Error" | "Duration",
            "new",
        )
        | ("Instant" | "SystemTime", "now")
        | (
            "Duration",
            "from_secs" | "from_millis" | "from_micros" | "from_nanos" | "saturating_add"
            | "saturating_sub" | "mul_f64" | "div_f64" | "abs_diff",
        ) => Some("Self"),
        ("Scope", "spawn") => Some("ScopedJoinHandle"),
        ("JoinHandle" | "ScopedJoinHandle", "is_finished") => Some("bool"),
        ("Stdin", "lock") => Some("StdinLock"),
        ("Stdout", "lock") => Some("StdoutLock"),
        ("Stderr", "lock") => Some("StderrLock"),
        ("Mutex" | "RwLock", "lock" | "read" | "write" | "into_inner" | "get_mut") => {
            Some("LockResult")
        }
        ("Metadata" | "FileType", "is_file" | "is_dir" | "is_symlink")
        | ("ExitStatus", "success")
        | ("AtomicBool", "load" | "swap" | "fetch_or" | "fetch_and" | "fetch_xor") => Some("bool"),
        ("Metadata", "len") | ("AtomicU64", "load" | "fetch_add" | "fetch_sub" | "swap") => {
            Some("u64")
        }
        ("Metadata", "file_type") => Some("FileType"),
        ("DirEntry", "path") => Some("PathBuf"),
        ("DirEntry", "file_name") => Some("OsString"),
        ("ExitStatus", "code") | ("Duration" | "Instant", "checked_add" | "checked_sub") => {
            Some("Option")
        }
        ("Child", "id") | ("Duration", "subsec_nanos" | "subsec_micros" | "subsec_millis") => {
            Some("u32")
        }
        ("Instant", "elapsed" | "duration_since" | "saturating_duration_since") => Some("Duration"),
        ("Duration", "as_secs") => Some("u64"),
        ("Duration", "as_millis" | "as_micros" | "as_nanos") => Some("u128"),
        ("Duration", "as_secs_f64") => Some("f64"),
        ("Duration", "as_secs_f32") => Some("f32"),
        (
            "AtomicUsize",
            "load" | "fetch_add" | "fetch_sub" | "swap" | "fetch_max" | "fetch_min",
        ) => Some("usize"),
        ("AtomicU32", "load" | "fetch_add" | "fetch_sub" | "swap") => Some("u32"),
        ("ReadDir" | "Lines" | "Split" | "Chars" | "Args", _) => iterator_method_return(member),
        ("BufReader", "lines") => Some("Iterator"),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::external_member_return;

    #[test]
    fn knows_results_fixed_by_the_library() {
        assert_eq!(external_member_return(true, "Vec", "new", 0), Some("Self"));
        assert_eq!(external_member_return(true, "Vec", "len", 0), Some("usize"));
        assert_eq!(
            external_member_return(true, "Vec", "pop", 0),
            Some("Option")
        );
        assert_eq!(external_member_return(true, "Vec", "remove", 0), None);
        assert_eq!(
            external_member_return(true, "usize", "saturating_add", 0),
            Some("Self")
        );
        assert_eq!(
            external_member_return(true, "bool", "then_some", 0),
            Some("Option")
        );
        assert_eq!(external_member_return(true, "str", "trim", 0), Some("str"));
        assert_eq!(
            external_member_return(true, "String", "trim", 0),
            Some("str")
        );
        assert_eq!(
            external_member_return(true, "std::fs", "read_to_string", 0),
            Some("Result")
        );
        assert_eq!(external_member_return(true, "Iterator", "collect", 0), None);
        assert_eq!(external_member_return(true, "Option", "unwrap", 0), None);
        assert_eq!(
            external_member_return(true, "std::fs", "read_to_string", 1),
            Some("String")
        );
        assert_eq!(external_member_return(true, "str", "split", 2), Some("str"));
        assert_eq!(
            external_member_return(true, "str", "split_once", 5),
            Some("str")
        );
        assert_eq!(
            external_member_return(true, "u32", "try_from", 1),
            Some("Self")
        );
    }

    #[test]
    fn another_crates_type_has_only_its_trait_results() {
        assert_eq!(
            external_member_return(false, "FxHashMap", "default", 0),
            Some("Self")
        );
        assert_eq!(external_member_return(false, "Regex", "new", 0), None);
        assert_eq!(external_member_return(false, "Node", "len", 0), None);
    }
}
