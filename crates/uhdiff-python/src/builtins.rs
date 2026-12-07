//! Python's builtin types and their methods (the `builtins` module): what a call on a value
//! positively typed as one of them, or through `super()` into one, runs. None of it is
//! workspace code, and none of it is a library boundary.

use crate::PYTHON_EXCEPTIONS;

/// Builtin classes other than exceptions: a value of one has only the language's own methods.
const BUILTIN_TYPES: &[&str] = &[
    "bool",
    "bytearray",
    "bytes",
    "classmethod",
    "complex",
    "dict",
    "enumerate",
    "filter",
    "float",
    "frozenset",
    "int",
    "list",
    "map",
    "memoryview",
    "object",
    "property",
    "range",
    "reversed",
    "set",
    "slice",
    "staticmethod",
    "str",
    "tuple",
    "type",
    "zip",
];

/// Every public method of the builtin types (`str`, `bytes`, `bytearray`, `list`, `tuple`,
/// `dict`, `set`, `frozenset`, `int`, `float`, `complex`, `range`, `slice`, `memoryview`,
/// `type`, exceptions), `CPython` 3.10 through 3.14, sorted.
const BUILTIN_TYPE_METHODS: &[&str] = &[
    "add",
    "add_note",
    "append",
    "as_integer_ratio",
    "bit_count",
    "bit_length",
    "capitalize",
    "casefold",
    "cast",
    "center",
    "clear",
    "conjugate",
    "copy",
    "count",
    "decode",
    "difference",
    "difference_update",
    "discard",
    "encode",
    "endswith",
    "expandtabs",
    "extend",
    "find",
    "format",
    "format_map",
    "from_bytes",
    "fromhex",
    "fromkeys",
    "get",
    "hex",
    "index",
    "indices",
    "insert",
    "intersection",
    "intersection_update",
    "is_integer",
    "isalnum",
    "isalpha",
    "isascii",
    "isdecimal",
    "isdigit",
    "isdisjoint",
    "isidentifier",
    "islower",
    "isnumeric",
    "isprintable",
    "isspace",
    "issubset",
    "issuperset",
    "istitle",
    "isupper",
    "items",
    "join",
    "keys",
    "ljust",
    "lower",
    "lstrip",
    "maketrans",
    "mro",
    "partition",
    "pop",
    "popitem",
    "release",
    "remove",
    "removeprefix",
    "removesuffix",
    "replace",
    "reverse",
    "rfind",
    "rindex",
    "rjust",
    "rpartition",
    "rsplit",
    "rstrip",
    "setdefault",
    "sort",
    "split",
    "splitlines",
    "startswith",
    "strip",
    "swapcase",
    "symmetric_difference",
    "symmetric_difference_update",
    "title",
    "to_bytes",
    "tobytes",
    "tolist",
    "toreadonly",
    "translate",
    "union",
    "update",
    "upper",
    "values",
    "with_traceback",
    "zfill",
];

/// The methods `object` declares, which every class inherits (`super().__init__()` in a
/// class that lists no base reaches `object.__init__`).
const OBJECT_METHODS: &[&str] = &[
    "__delattr__",
    "__dir__",
    "__eq__",
    "__format__",
    "__ge__",
    "__getattribute__",
    "__getstate__",
    "__gt__",
    "__hash__",
    "__init__",
    "__init_subclass__",
    "__le__",
    "__lt__",
    "__ne__",
    "__new__",
    "__reduce__",
    "__reduce_ex__",
    "__repr__",
    "__setattr__",
    "__sizeof__",
    "__str__",
    "__subclasshook__",
];

/// Whether `name` is a builtin class (`dict`, `Exception`), written bare or as a member of
/// the `builtins` module (`builtins.dict`).
pub(crate) fn is_builtin_type_name(name: &str) -> bool {
    let bare = name.strip_prefix("builtins.").unwrap_or(name);
    BUILTIN_TYPES.contains(&bare) || PYTHON_EXCEPTIONS.contains(&bare)
}

/// Whether `object` declares `method` ([`OBJECT_METHODS`]).
pub(crate) fn is_object_method(method: &str) -> bool {
    OBJECT_METHODS.contains(&method)
}

/// Whether `method` is a method of some builtin type: one of [`BUILTIN_TYPE_METHODS`], or a
/// `__dunder__` protocol method (`object` declares `__init__`, `__new__`, `__repr__`,
/// `__eq__`, ..., and the containers the rest).
pub(crate) fn is_builtin_type_method(method: &str) -> bool {
    BUILTIN_TYPE_METHODS.binary_search(&method).is_ok()
        || (method.len() > 4 && method.starts_with("__") && method.ends_with("__"))
}

#[cfg(test)]
mod tests {
    use super::{BUILTIN_TYPE_METHODS, is_builtin_type_method, is_builtin_type_name};

    #[test]
    fn lists_builtin_types_and_methods() {
        assert!(BUILTIN_TYPE_METHODS.is_sorted());
        assert!(is_builtin_type_name("dict"));
        assert!(is_builtin_type_name("builtins.Exception"));
        assert!(is_builtin_type_name("ValueError"));
        assert!(!is_builtin_type_name("len"));
        assert!(!is_builtin_type_name("collections.OrderedDict"));
        assert!(is_builtin_type_method("zfill"));
        assert!(is_builtin_type_method("bit_length"));
        assert!(is_builtin_type_method("__init__"));
        assert!(!is_builtin_type_method("save"));
        assert!(!is_builtin_type_method("____"));
    }
}
