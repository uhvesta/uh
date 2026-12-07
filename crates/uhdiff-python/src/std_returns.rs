//! What common standard-library calls and attributes return, for
//! [`uhdiff_hir::language::Adapter::external_member_return`]: a method called on the result
//! keeps a typed boundary id (`re.compile("x").match` -> `ext::re.Pattern.match`) instead of
//! becoming unresolved. Only results the library fixes are listed; `json.loads` and the like
//! return whatever the data holds and are left out.

use uhdiff_hir::language::BUILTIN_RETURN;

/// `(owner, member, returned)`: `owner` is a module path (`"re"`, `"os.path"`) for its
/// functions and attributes, or a type's name (`"Pattern"`) for its methods and fields.
/// `returned` is a dotted library type, or [`BUILTIN_RETURN`] for `str`, `bytes`, `int`,
/// `bool`, `list`, `dict`, ... whose methods are Python's own.
const STD_RETURNS: &[(&str, &str, &str)] = &[
    // re
    ("re", "compile", "re.Pattern"),
    ("re", "match", "re.Match"),
    ("re", "fullmatch", "re.Match"),
    ("re", "search", "re.Match"),
    ("re", "sub", BUILTIN_RETURN),
    ("re", "subn", BUILTIN_RETURN),
    ("re", "split", BUILTIN_RETURN),
    ("re", "findall", BUILTIN_RETURN),
    ("re", "escape", BUILTIN_RETURN),
    ("Pattern", "match", "re.Match"),
    ("Pattern", "fullmatch", "re.Match"),
    ("Pattern", "search", "re.Match"),
    ("Pattern", "sub", BUILTIN_RETURN),
    ("Pattern", "subn", BUILTIN_RETURN),
    ("Pattern", "split", BUILTIN_RETURN),
    ("Pattern", "findall", BUILTIN_RETURN),
    ("Pattern", "pattern", BUILTIN_RETURN),
    ("Match", "group", BUILTIN_RETURN),
    ("Match", "groups", BUILTIN_RETURN),
    ("Match", "groupdict", BUILTIN_RETURN),
    ("Match", "string", BUILTIN_RETURN),
    // logging
    ("logging", "getLogger", "logging.Logger"),
    ("Logger", "getChild", "logging.Logger"),
    ("LoggerAdapter", "getChild", "logging.Logger"),
    // subprocess
    ("subprocess", "run", "subprocess.CompletedProcess"),
    ("subprocess", "check_output", BUILTIN_RETURN),
    ("CompletedProcess", "stdout", BUILTIN_RETURN),
    ("CompletedProcess", "stderr", BUILTIN_RETURN),
    // datetime: the module's lower-case classes, called, construct
    ("datetime", "datetime", "datetime.datetime"),
    ("datetime", "timedelta", "datetime.timedelta"),
    ("datetime", "timezone", "datetime.timezone"),
    ("datetime", "now", "datetime.datetime"),
    ("datetime", "utcnow", "datetime.datetime"),
    ("datetime", "today", "datetime.datetime"),
    ("datetime", "fromtimestamp", "datetime.datetime"),
    ("datetime", "utcfromtimestamp", "datetime.datetime"),
    ("datetime", "fromisoformat", "datetime.datetime"),
    ("datetime", "strptime", "datetime.datetime"),
    ("datetime", "combine", "datetime.datetime"),
    ("datetime", "replace", "datetime.datetime"),
    ("datetime", "astimezone", "datetime.datetime"),
    ("datetime", "date", "datetime.date"),
    ("datetime", "time", "datetime.time"),
    ("datetime", "isoformat", BUILTIN_RETURN),
    ("datetime", "strftime", BUILTIN_RETURN),
    ("datetime", "timestamp", BUILTIN_RETURN),
    ("date", "today", "datetime.date"),
    ("date", "fromisoformat", "datetime.date"),
    ("date", "fromtimestamp", "datetime.date"),
    ("date", "replace", "datetime.date"),
    ("date", "isoformat", BUILTIN_RETURN),
    ("date", "strftime", BUILTIN_RETURN),
    ("timedelta", "total_seconds", BUILTIN_RETURN),
    // collections: lower-case classes, called, construct
    ("collections", "defaultdict", "collections.defaultdict"),
    ("collections", "deque", "collections.deque"),
    // A `Counter` maps each element to its count.
    ("Counter", "__getitem__", BUILTIN_RETURN),
    // pathlib
    ("Path", "cwd", "pathlib.Path"),
    ("Path", "home", "pathlib.Path"),
    ("Path", "resolve", "pathlib.Path"),
    ("Path", "absolute", "pathlib.Path"),
    ("Path", "expanduser", "pathlib.Path"),
    ("Path", "joinpath", "pathlib.Path"),
    ("Path", "with_name", "pathlib.Path"),
    ("Path", "with_suffix", "pathlib.Path"),
    ("Path", "with_stem", "pathlib.Path"),
    ("Path", "relative_to", "pathlib.Path"),
    ("Path", "parent", "pathlib.Path"),
    ("Path", "read_text", BUILTIN_RETURN),
    ("Path", "read_bytes", BUILTIN_RETURN),
    ("Path", "as_posix", BUILTIN_RETURN),
    ("Path", "name", BUILTIN_RETURN),
    ("Path", "stem", BUILTIN_RETURN),
    ("Path", "suffix", BUILTIN_RETURN),
    ("Path", "exists", BUILTIN_RETURN),
    ("Path", "is_file", BUILTIN_RETURN),
    ("Path", "is_dir", BUILTIN_RETURN),
    // os
    ("os", "environ", BUILTIN_RETURN),
    ("os", "getcwd", BUILTIN_RETURN),
    ("os", "getenv", BUILTIN_RETURN),
    ("os", "listdir", BUILTIN_RETURN),
    ("os", "sep", BUILTIN_RETURN),
    ("os", "linesep", BUILTIN_RETURN),
    ("os", "altsep", BUILTIN_RETURN),
    ("os", "pathsep", BUILTIN_RETURN),
    ("os", "extsep", BUILTIN_RETURN),
    ("os", "name", BUILTIN_RETURN),
    ("os", "curdir", BUILTIN_RETURN),
    ("os", "pardir", BUILTIN_RETURN),
    ("os", "devnull", BUILTIN_RETURN),
    ("os.path", "join", BUILTIN_RETURN),
    ("os.path", "abspath", BUILTIN_RETURN),
    ("os.path", "basename", BUILTIN_RETURN),
    ("os.path", "dirname", BUILTIN_RETURN),
    ("os.path", "splitext", BUILTIN_RETURN),
    ("os.path", "realpath", BUILTIN_RETURN),
    ("os.path", "expanduser", BUILTIN_RETURN),
    ("os.path", "normpath", BUILTIN_RETURN),
    // sys
    ("sys", "argv", BUILTIN_RETURN),
    ("sys", "path", BUILTIN_RETURN),
    ("sys", "modules", BUILTIN_RETURN),
    ("sys", "platform", BUILTIN_RETURN),
    ("sys", "version", BUILTIN_RETURN),
    ("sys", "executable", BUILTIN_RETURN),
    ("sys", "byteorder", BUILTIN_RETURN),
    ("sys", "copyright", BUILTIN_RETURN),
    ("sys", "abiflags", BUILTIN_RETURN),
    ("sys", "ps1", BUILTIN_RETURN),
    ("sys", "ps2", BUILTIN_RETURN),
    ("sys", "maxsize", BUILTIN_RETURN),
    ("sys", "hexversion", BUILTIN_RETURN),
    ("sys", "api_version", BUILTIN_RETURN),
    ("sys", "stdout", "io.TextIOWrapper"),
    ("sys", "stderr", "io.TextIOWrapper"),
    ("sys", "stdin", "io.TextIOWrapper"),
    // string & math constants
    ("string", "ascii_letters", BUILTIN_RETURN),
    ("string", "ascii_lowercase", BUILTIN_RETURN),
    ("string", "ascii_uppercase", BUILTIN_RETURN),
    ("string", "digits", BUILTIN_RETURN),
    ("string", "hexdigits", BUILTIN_RETURN),
    ("string", "octdigits", BUILTIN_RETURN),
    ("string", "punctuation", BUILTIN_RETURN),
    ("string", "printable", BUILTIN_RETURN),
    ("string", "whitespace", BUILTIN_RETURN),
    ("math", "pi", BUILTIN_RETURN),
    ("math", "e", BUILTIN_RETURN),
    ("math", "tau", BUILTIN_RETURN),
    ("math", "inf", BUILTIN_RETURN),
    ("math", "nan", BUILTIN_RETURN),
    // json, uuid, argparse, time
    ("json", "dumps", BUILTIN_RETURN),
    ("uuid", "uuid4", "uuid.UUID"),
    ("uuid", "uuid1", "uuid.UUID"),
    ("UUID", "hex", BUILTIN_RETURN),
    ("ArgumentParser", "parse_args", "argparse.Namespace"),
    (
        "ArgumentParser",
        "add_argument_group",
        "argparse._ArgumentGroup",
    ),
    ("time", "time", BUILTIN_RETURN),
    ("time", "monotonic", BUILTIN_RETURN),
    ("time", "perf_counter", BUILTIN_RETURN),
];

/// What `member` of the standard-library module or type `owner` returns (a call's value, or
/// an attribute's), when [`STD_RETURNS`] lists it. `owner` may be spelled with its module
/// (`re.Pattern`) or by its name (`Pattern`).
pub(crate) fn std_return(owner: &str, member: &str) -> Option<&'static str> {
    let short = owner.rsplit('.').next().unwrap_or(owner);
    STD_RETURNS
        .iter()
        .find(|&&(known, name, _)| name == member && (known == owner || known == short))
        .map(|&(_, _, returned)| returned)
}
