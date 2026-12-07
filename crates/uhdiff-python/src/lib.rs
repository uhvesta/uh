//! Python language support for `uhdiff`.

extern crate alloc;

mod ast;
mod builtins;
pub mod extract;
mod fx;
mod redef;
mod std_returns;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

pub(crate) use crate::builtins::is_builtin_type_name;

/// The qualifier the extractor writes on a pytest fixture requested by parameter name
/// (`def test_x(db)` records the reference `__fixture__.db`), resolved through
/// [`Adapter::injected_definition_files`]. No source file binds the name.
pub(crate) const FIXTURE_MARKER: &str = "__fixture__";

/// Python standard library top-level modules: `CPython`'s `sys.stdlib_module_names` (3.10
/// through 3.14, private `_` modules included), plus the long-standing modules 3.12 and
/// 3.13 removed (`distutils`, `imp`, `asyncore`, `asynchat`, `smtpd`, `cgi`, ...) that real
/// code still imports. `test` is left out: it is a common first-party package name.
const PYTHON_STDLIB: &[&str] = &[
    "__future__",
    "_abc",
    "_aix_support",
    "_ast",
    "_asyncio",
    "_bisect",
    "_blake2",
    "_bz2",
    "_codecs",
    "_collections",
    "_collections_abc",
    "_compat_pickle",
    "_compression",
    "_contextvars",
    "_crypt",
    "_csv",
    "_ctypes",
    "_curses",
    "_curses_panel",
    "_datetime",
    "_dbm",
    "_decimal",
    "_elementtree",
    "_functools",
    "_gdbm",
    "_hashlib",
    "_heapq",
    "_imp",
    "_io",
    "_json",
    "_locale",
    "_lsprof",
    "_lzma",
    "_markupbase",
    "_md5",
    "_msi",
    "_multiprocessing",
    "_opcode",
    "_operator",
    "_osx_support",
    "_overlapped",
    "_pickle",
    "_posixshmem",
    "_posixsubprocess",
    "_py_abc",
    "_pydatetime",
    "_pydecimal",
    "_pyio",
    "_pylong",
    "_queue",
    "_random",
    "_scproxy",
    "_sha1",
    "_sha2",
    "_sha256",
    "_sha3",
    "_sha512",
    "_signal",
    "_sitebuiltins",
    "_socket",
    "_sqlite3",
    "_sre",
    "_ssl",
    "_stat",
    "_statistics",
    "_string",
    "_strptime",
    "_struct",
    "_symtable",
    "_thread",
    "_threading_local",
    "_tkinter",
    "_tokenize",
    "_tracemalloc",
    "_typing",
    "_uuid",
    "_warnings",
    "_weakref",
    "_weakrefset",
    "_winapi",
    "_zoneinfo",
    "abc",
    "aifc",
    "annotationlib",
    "antigravity",
    "argparse",
    "array",
    "ast",
    "asynchat",
    "asyncio",
    "asyncore",
    "atexit",
    "audioop",
    "base64",
    "bdb",
    "binascii",
    "bisect",
    "builtins",
    "bz2",
    "cProfile",
    "calendar",
    "cgi",
    "cgitb",
    "chunk",
    "cmath",
    "cmd",
    "code",
    "codecs",
    "codeop",
    "collections",
    "colorsys",
    "compileall",
    "compression",
    "concurrent",
    "configparser",
    "contextlib",
    "contextvars",
    "copy",
    "copyreg",
    "crypt",
    "csv",
    "ctypes",
    "curses",
    "dataclasses",
    "datetime",
    "dbm",
    "decimal",
    "difflib",
    "dis",
    "distutils",
    "doctest",
    "email",
    "encodings",
    "ensurepip",
    "enum",
    "errno",
    "faulthandler",
    "fcntl",
    "filecmp",
    "fileinput",
    "fnmatch",
    "fractions",
    "ftplib",
    "functools",
    "gc",
    "genericpath",
    "getopt",
    "getpass",
    "gettext",
    "glob",
    "graphlib",
    "grp",
    "gzip",
    "hashlib",
    "heapq",
    "hmac",
    "html",
    "http",
    "idlelib",
    "imaplib",
    "imghdr",
    "imp",
    "importlib",
    "inspect",
    "io",
    "ipaddress",
    "itertools",
    "json",
    "keyword",
    "lib2to3",
    "linecache",
    "locale",
    "logging",
    "lzma",
    "mailbox",
    "mailcap",
    "marshal",
    "math",
    "mimetypes",
    "mmap",
    "modulefinder",
    "msilib",
    "msvcrt",
    "multiprocessing",
    "netrc",
    "nis",
    "nntplib",
    "nt",
    "ntpath",
    "nturl2path",
    "numbers",
    "opcode",
    "operator",
    "optparse",
    "os",
    "ossaudiodev",
    "pathlib",
    "pdb",
    "pickle",
    "pickletools",
    "pipes",
    "pkgutil",
    "platform",
    "plistlib",
    "poplib",
    "posix",
    "posixpath",
    "pprint",
    "profile",
    "pstats",
    "pty",
    "pwd",
    "py_compile",
    "pyclbr",
    "pydoc",
    "pydoc_data",
    "pyexpat",
    "queue",
    "quopri",
    "random",
    "re",
    "readline",
    "reprlib",
    "resource",
    "rlcompleter",
    "runpy",
    "sched",
    "secrets",
    "select",
    "selectors",
    "shelve",
    "shlex",
    "shutil",
    "signal",
    "site",
    "smtpd",
    "smtplib",
    "sndhdr",
    "socket",
    "socketserver",
    "spwd",
    "sqlite3",
    "sre_compile",
    "sre_constants",
    "sre_parse",
    "ssl",
    "stat",
    "statistics",
    "string",
    "stringprep",
    "struct",
    "subprocess",
    "sunau",
    "symtable",
    "sys",
    "sysconfig",
    "syslog",
    "tabnanny",
    "tarfile",
    "telnetlib",
    "tempfile",
    "termios",
    "textwrap",
    "this",
    "threading",
    "time",
    "timeit",
    "tkinter",
    "token",
    "tokenize",
    "tomllib",
    "trace",
    "traceback",
    "tracemalloc",
    "tty",
    "turtle",
    "turtledemo",
    "types",
    "typing",
    "unicodedata",
    "unittest",
    "urllib",
    "uu",
    "uuid",
    "venv",
    "warnings",
    "wave",
    "weakref",
    "webbrowser",
    "winreg",
    "winsound",
    "wsgiref",
    "xdrlib",
    "xml",
    "xmlrpc",
    "zipapp",
    "zipfile",
    "zipimport",
    "zlib",
    "zoneinfo",
];

/// Standard library modules commonly referenced without a local import binding.
const PYTHON_STDLIB_QUALIFIERS: &[&str] = &[
    "abc",
    "argparse",
    "asyncio",
    "collections",
    "contextlib",
    "copy",
    "dataclasses",
    "datetime",
    "enum",
    "functools",
    "hashlib",
    "inspect",
    "io",
    "itertools",
    "json",
    "logging",
    "math",
    "os",
    "pathlib",
    "re",
    "shutil",
    "subprocess",
    "sys",
    "tempfile",
    "threading",
    "time",
    "typing",
    "unittest",
    "urllib",
    "uuid",
];

/// Python built-in functions and types.
const PYTHON_BUILTINS: &[&str] = &[
    "__import__",
    "abs",
    "aiter",
    "all",
    "anext",
    "any",
    "ascii",
    "bin",
    "bool",
    "breakpoint",
    "bytearray",
    "bytes",
    "callable",
    "chr",
    "classmethod",
    "compile",
    "complex",
    "delattr",
    "dict",
    "dir",
    "divmod",
    "enumerate",
    "eval",
    "exec",
    "filter",
    "float",
    "format",
    "frozenset",
    "getattr",
    "globals",
    "hasattr",
    "hash",
    "help",
    "hex",
    "id",
    "input",
    "int",
    "isinstance",
    "issubclass",
    "iter",
    "len",
    "list",
    "locals",
    "map",
    "max",
    "memoryview",
    "min",
    "next",
    "object",
    "oct",
    "open",
    "ord",
    "pow",
    "print",
    "property",
    "range",
    "repr",
    "reversed",
    "round",
    "set",
    "setattr",
    "slice",
    "sorted",
    "staticmethod",
    "str",
    "sum",
    "super",
    "tuple",
    "type",
    "vars",
    "zip",
];

/// Python built-in exception and warning classes.
const PYTHON_EXCEPTIONS: &[&str] = &[
    "ArithmeticError",
    "AssertionError",
    "AttributeError",
    "BaseException",
    "BaseExceptionGroup",
    "BlockingIOError",
    "BrokenPipeError",
    "BufferError",
    "BytesWarning",
    "ChildProcessError",
    "ConnectionAbortedError",
    "ConnectionError",
    "ConnectionRefusedError",
    "ConnectionResetError",
    "DeprecationWarning",
    "EOFError",
    "EncodingWarning",
    "EnvironmentError",
    "Exception",
    "ExceptionGroup",
    "FileExistsError",
    "FileNotFoundError",
    "FloatingPointError",
    "FutureWarning",
    "GeneratorExit",
    "IOError",
    "ImportError",
    "ImportWarning",
    "IndentationError",
    "IndexError",
    "InterruptedError",
    "IsADirectoryError",
    "KeyError",
    "KeyboardInterrupt",
    "LookupError",
    "MemoryError",
    "ModuleNotFoundError",
    "NameError",
    "NotADirectoryError",
    "NotImplementedError",
    "OSError",
    "OverflowError",
    "PendingDeprecationWarning",
    "PermissionError",
    "ProcessLookupError",
    "RecursionError",
    "ReferenceError",
    "ResourceWarning",
    "RuntimeError",
    "RuntimeWarning",
    "StopAsyncIteration",
    "StopIteration",
    "SyntaxError",
    "SyntaxWarning",
    "SystemError",
    "SystemExit",
    "TabError",
    "TimeoutError",
    "TypeError",
    "UnboundLocalError",
    "UnicodeDecodeError",
    "UnicodeEncodeError",
    "UnicodeError",
    "UnicodeTranslateError",
    "UnicodeWarning",
    "UserWarning",
    "ValueError",
    "Warning",
    "ZeroDivisionError",
];

/// Returns `true` if `name` is a Python built-in function, type, or exception class.
pub(crate) fn is_builtin_name(name: &str) -> bool {
    PYTHON_BUILTINS.contains(&name) || PYTHON_EXCEPTIONS.contains(&name)
}

/// Returns `true` if the root module of `name` is in the Python standard library.
pub(crate) fn is_stdlib_module(name: &str) -> bool {
    let root = name.split('.').next().unwrap_or(name);
    PYTHON_STDLIB.contains(&root)
}

/// Returns `true` if `name` is a known standard-library package or submodule (`os.path`,
/// `collections.abc`), preventing `from gettext import gettext as _` from being treated as a
/// submodule import.
pub(crate) fn is_stdlib_submodule(name: &str) -> bool {
    matches!(
        name,
        "asyncio.locks"
            | "asyncio.queues"
            | "asyncio.streams"
            | "asyncio.subprocess"
            | "asyncio.tasks"
            | "collections.abc"
            | "concurrent.futures"
            | "ctypes.util"
            | "ctypes.wintypes"
            | "distutils.util"
            | "email.header"
            | "email.message"
            | "email.mime"
            | "email.parser"
            | "email.policy"
            | "email.utils"
            | "html.entities"
            | "html.parser"
            | "http.client"
            | "http.cookiejar"
            | "http.cookies"
            | "http.server"
            | "importlib.abc"
            | "importlib.machinery"
            | "importlib.metadata"
            | "importlib.resources"
            | "importlib.util"
            | "logging.config"
            | "logging.handlers"
            | "multiprocessing.managers"
            | "multiprocessing.pool"
            | "multiprocessing.shared_memory"
            | "os.path"
            | "tkinter.filedialog"
            | "tkinter.messagebox"
            | "tkinter.ttk"
            | "typing.io"
            | "typing.re"
            | "unittest.mock"
            | "urllib.error"
            | "urllib.parse"
            | "urllib.request"
            | "urllib.response"
            | "urllib.robotparser"
            | "xml.dom"
            | "xml.etree"
            | "xml.etree.ElementTree"
            | "xml.sax"
    )
}

/// Returns the parent directory of a repo-relative path (`""` at the root).
fn parent_dir(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

/// Joins two repo-relative path fragments, skipping empty ones.
fn join_path(base: &str, rest: &str) -> String {
    match (base.is_empty(), rest.is_empty()) {
        (true, _) => rest.to_owned(),
        (false, true) => base.to_owned(),
        (false, false) => format!("{base}/{rest}"),
    }
}

/// Repo-relative paths a Python module import (`a.b`, `.a.b`, `..`) may bind, most preferred
/// first: the package `a/b/__init__.py`, the module file `a/b.py`, then the package directory.
///
/// Each source file is followed by its `.pyi` stub, which binds only when no source exists
/// (a stub-only module such as `_typing_compat.pyi`): the source is what runs, and it
/// declares the same classes the stub describes, so it serves both calls and types.
///
/// Relative imports start from the importer's package. Absolute imports are looked up under
/// the source roots that can hold the importer: an ancestor directory whose `<root>/a/`
/// contains the importer (the package it belongs to), the importer's own directory (script
/// imports, never for stdlib names), and the repo root.
pub(crate) fn import_candidates(importer: &str, raw_spec: &str, is_stdlib: bool) -> Vec<String> {
    let spec = raw_spec.trim();
    if spec.is_empty() || spec.contains('/') {
        return Vec::new();
    }
    if is_stdlib && !spec.starts_with('.') {
        // Absolute imports search `sys.path`, where the standard library shadows any
        // same-named package directory (`import json` inside `web/json/`).
        return Vec::new();
    }
    let importer_dir = parent_dir(importer);
    let dots = spec.chars().take_while(|ch| *ch == '.').count();
    let rest = spec.get(dots..).unwrap_or_default().replace('.', "/");
    let mut bases: Vec<String> = Vec::new();
    if dots > 0 {
        let mut dir = importer_dir;
        for _ in 1..dots {
            if dir.is_empty() {
                return Vec::new();
            }
            dir = parent_dir(dir);
        }
        bases.push(join_path(dir, &rest));
    } else {
        let first = rest.split('/').next().unwrap_or_default();
        let mut ancestors = vec![""];
        let mut dir = importer_dir;
        while !dir.is_empty() {
            ancestors.push(dir);
            dir = parent_dir(dir);
        }
        ancestors.sort_by_key(|ancestor| ancestor.len());
        for root in &ancestors {
            let package = join_path(root, first);
            if importer_dir == package || importer_dir.starts_with(&format!("{package}/")) {
                bases.push(join_path(root, &rest));
            }
        }
        // A script's own directory is on `sys.path` (`docs_src/app/main.py` importing `models`).
        bases.push(join_path(importer_dir, &rest));
        bases.push(rest.clone());
        // The `src/` layout keeps the project's packages under `src/`.
        bases.push(join_path("src", &rest));
    }
    let mut out: Vec<String> = Vec::new();
    for base in bases {
        // A package directory shadows a same-named module, matching Python's import rules.
        // path finder; a bare-dots spec names the package itself.
        let module = (!rest.is_empty()).then(|| format!("{base}.py"));
        let stub = (!rest.is_empty()).then(|| format!("{base}.pyi"));
        let options = [
            Some(join_path(&base, "__init__.py")),
            Some(join_path(&base, "__init__.pyi")),
            module,
            stub,
            Some(base.clone()),
        ];
        for option in options.into_iter().flatten() {
            if !out.contains(&option) {
                out.push(option);
            }
        }
    }
    out
}

/// [`Adapter`] implementation for Python.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct PythonAdapter;

impl Adapter for PythonAdapter {
    fn id(&self) -> &'static str {
        "python"
    }

    fn matches_path(&self, path: &Path) -> bool {
        matches!(
            path.extension().and_then(|ext| ext.to_str()),
            Some("py" | "pyi")
        )
    }

    fn is_test_path(&self, path: &Path) -> bool {
        let path_str = path.to_string_lossy();
        let in_tests_dir = path_str.contains("/tests/") || path_str.starts_with("tests/");
        let has_test_name = path
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.starts_with("test_") || name.ends_with("_test.py"));
        in_tests_dir || has_test_name
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        let root = import_path.split(['.', '/']).next().unwrap_or(import_path);
        PYTHON_STDLIB.contains(&root)
    }

    fn is_builtin(&self, name: &str) -> bool {
        is_builtin_name(name)
    }

    fn library_lambda_param(&self, target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
        let LambdaTarget::Functional { type_text } = target else {
            return None;
        };
        let rest = type_text.trim().strip_prefix("func(")?;
        let mut depth = 0_u32;
        let mut close_idx = None;
        for (idx, ch) in rest.char_indices() {
            match ch {
                '(' | '[' => depth = depth.saturating_add(1),
                ')' if depth == 0 => {
                    close_idx = Some(idx);
                    break;
                }
                ')' | ']' => depth = depth.saturating_sub(1),
                _ => {}
            }
        }
        let params_str = rest.get(..close_idx?)?.trim();
        if params_str.is_empty() || params_str == "..." {
            return None;
        }
        let mut parts = Vec::new();
        let mut start = 0_usize;
        let mut pdepth = 0_u32;
        for (idx, ch) in params_str.char_indices() {
            match ch {
                '(' | '[' => pdepth = pdepth.saturating_add(1),
                ')' | ']' => pdepth = pdepth.saturating_sub(1),
                ',' if pdepth == 0 => {
                    if let Some(piece) = params_str.get(start..idx) {
                        parts.push(piece.trim());
                    }
                    start = idx.saturating_add(1);
                }
                _ => {}
            }
        }
        if let Some(tail) = params_str.get(start..) {
            parts.push(tail.trim());
        }
        let chosen = *parts.get(usize::try_from(param_index).ok()?)?;
        (!chosen.is_empty() && chosen != "..." && chosen != "_").then(|| chosen.to_owned())
    }

    fn is_builtin_method(&self, name: &str) -> bool {
        matches!(
            name,
            "add"
                | "append"
                | "clear"
                | "close"
                | "copy"
                | "count"
                | "decode"
                | "discard"
                | "encode"
                | "endswith"
                | "extend"
                | "find"
                | "format"
                | "get"
                | "index"
                | "insert"
                | "isdigit"
                | "items"
                | "join"
                | "keys"
                | "lower"
                | "lstrip"
                | "partition"
                | "pop"
                | "read"
                | "readline"
                | "readlines"
                | "remove"
                | "replace"
                | "reverse"
                | "rfind"
                | "rpartition"
                | "rsplit"
                | "rstrip"
                | "seek"
                | "setdefault"
                | "sort"
                | "split"
                | "splitlines"
                | "startswith"
                | "strip"
                | "title"
                | "update"
                | "upper"
                | "values"
                | "write"
        )
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        PYTHON_STDLIB_QUALIFIERS.contains(&qualifier)
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        Vec::new()
    }

    fn file_module(&self, _rel_path: &str) -> Option<String> {
        None
    }

    fn resolve_import(&self, importer_rel_path: &str, spec: &str) -> Option<String> {
        self.resolve_import_candidates(importer_rel_path, spec)
            .into_iter()
            .next()
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        import_candidates(importer_rel_path, spec, self.is_stdlib_import(spec))
    }

    fn implicit_self_bare_calls(&self) -> bool {
        // A bare `m()` inside a method never means `self.m()`.
        false
    }

    fn package_function_values_reassignable(&self) -> bool {
        false
    }
    fn bare_call_dir_fallback(&self) -> bool {
        // Each file is its own module: other files' names need an import.
        false
    }

    fn bare_call_global_fallback(&self) -> bool {
        // A bare name is local, imported, or builtin; never a same-named function elsewhere.
        false
    }

    fn undeclared_bare_names_are_globals(&self) -> bool {
        // An undeclared name is a star import's or a dynamic one: not known to be external.
        false
    }

    fn is_global_object(&self, _name: &str) -> bool {
        false
    }

    fn self_calls_dispatch_to_overrides(&self) -> bool {
        // Every Python method is virtual.
        true
    }

    /// A method never records the class it overrides, so none is inherent-only.
    fn trait_members_record_implements(&self) -> bool {
        false
    }

    /// No out-of-line module declarations: nothing links a `mod` item to a file (the default).
    fn mod_file_candidates(&self, _declarer_rel_path: &str, _name: &str) -> Vec<String> {
        Vec::new()
    }
    fn subtyping(&self) -> Subtyping {
        Subtyping::Structural
    }

    fn overloading(&self) -> bool {
        // A later `def` of the same name replaces the earlier one.
        false
    }

    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }

    fn types_have_provided_methods(&self) -> bool {
        false
    }

    fn nested_types_match_simple_name(&self) -> bool {
        true
    }

    fn module_imports_scope_unknown_types(&self) -> bool {
        false
    }

    fn bare_calls_search_imported_files(&self) -> bool {
        false
    }

    fn stdlib_type_alias(&self, _module: &str, _ty: &str) -> Option<(&'static str, &'static str)> {
        None
    }
    fn stdlib_type_module(&self, _ty: &str) -> Option<&'static str> {
        None
    }
    /// What `with x as v` binds `v` to for an external context manager `x`
    /// (`x.__enter__()`): the manager itself, as for files, sessions, clients, connections,
    /// executors and archives, except for the standard-library managers known to hand out
    /// something else.
    fn external_base_member(&self, _base: &str, _method: &str) -> Option<bool> {
        // A library base class may declare any method.
        None
    }

    /// No standard-library method sets are modelled here: unknown (`false`), the default.
    fn lacks_stdlib_member(&self, _target: &str) -> bool {
        false
    }

    /// Standard-library container reads and callable/copy wrappers whose untyped return value
    /// flows from an input or receiver rather than being created by the library.
    fn stdlib_result_is_input(&self, target: &str) -> bool {
        matches!(
            target,
            "collections.OrderedDict.get"
                | "collections.OrderedDict.pop"
                | "collections.OrderedDict.popitem"
                | "collections.OrderedDict.setdefault"
                | "collections.defaultdict.get"
                | "collections.defaultdict.pop"
                | "collections.defaultdict.popitem"
                | "collections.defaultdict.setdefault"
                | "collections.ChainMap.get"
                | "collections.ChainMap.pop"
                | "collections.ChainMap.popitem"
                | "collections.ChainMap.setdefault"
                | "collections.UserDict.get"
                | "collections.UserDict.pop"
                | "collections.UserDict.popitem"
                | "collections.UserDict.setdefault"
                | "collections.abc.Mapping.get"
                | "collections.abc.MutableMapping.get"
                | "collections.abc.MutableMapping.pop"
                | "collections.abc.MutableMapping.popitem"
                | "collections.abc.MutableMapping.setdefault"
                | "collections.deque.pop"
                | "collections.deque.popleft"
                | "collections.UserList.pop"
                | "weakref.WeakKeyDictionary.get"
                | "weakref.WeakKeyDictionary.pop"
                | "weakref.WeakKeyDictionary.popitem"
                | "weakref.WeakKeyDictionary.setdefault"
                | "weakref.WeakValueDictionary.get"
                | "weakref.WeakValueDictionary.pop"
                | "weakref.WeakValueDictionary.popitem"
                | "weakref.WeakValueDictionary.setdefault"
                | "builtins.dict.get"
                | "builtins.dict.pop"
                | "builtins.dict.popitem"
                | "builtins.dict.setdefault"
                | "builtins.list.get"
                | "builtins.list.pop"
                | "builtins.list.popitem"
                | "builtins.list.setdefault"
                | "builtins.tuple.get"
                | "builtins.tuple.pop"
                | "builtins.tuple.popitem"
                | "builtins.tuple.setdefault"
                | "functools.partial"
                | "functools.wraps"
                | "copy.copy"
                | "copy.deepcopy"
                | "weakref.proxy"
                | "weakref.ref"
        )
    }

    /// Library subtyping is not modelled: unknown (`None`), the default.
    fn library_subtype(&self, _sub: &str, _base: &str) -> Option<bool> {
        None
    }

    /// Library member types by type argument are not modelled: `None`, the default.
    fn library_member_type(
        &self,
        _owner: &str,
        _receiver_type: &str,
        _step: &str,
        _arg_types: Option<&[Option<&str>]>,
    ) -> Option<String> {
        None
    }

    /// Library parameter types are not modelled: `None`, the default.
    fn library_param_type(&self, _call: LibraryCall<'_>, _arg_index: usize) -> Option<String> {
        None
    }

    /// The extractor writes no deferred type expressions: `None`, the default.
    fn finish_type(
        &self,
        _expr: &str,
        _callee: &str,
        _file: u32,
        _oracle: &mut dyn TypeOracle,
    ) -> Option<FinishedType> {
        None
    }

    /// A stub `x.pyi` describes the module `x.py` beside it.
    fn declaration_stub_for(&self, rel_path: &str) -> Vec<String> {
        rel_path
            .strip_suffix(".pyi")
            .map_or_else(Vec::new, |stem| vec![format!("{stem}.py")])
    }

    /// Type arguments are not inferred from a call's arguments: none, the default.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        _pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        vec![None; type_params.len()]
    }

    fn external_member_return(
        &self,
        is_stdlib: bool,
        owner: &str,
        member: &str,
        slot: usize,
    ) -> Option<&'static str> {
        // Only the call's own value (slot 0); other return slots stay unknown.
        if slot != 0 {
            return None;
        }
        if !matches!(member, "__enter__" | "__aenter__") {
            return is_stdlib
                .then(|| std_returns::std_return(owner, member))
                .flatten();
        }
        let ty = owner.rsplit('.').next().unwrap_or(owner);
        // A lock's `__enter__` returns `acquire()`'s flag, a temporary directory's its path,
        // and these others their argument (or `None`): no workspace type, so the value stays
        // untyped rather than taken for the manager.
        let hands_out_other = matches!(
            ty,
            "Lock"
                | "RLock"
                | "Semaphore"
                | "BoundedSemaphore"
                | "Condition"
                | "TemporaryDirectory"
                | "nullcontext"
                | "closing"
                | "aclosing"
                | "suppress"
                | "redirect_stdout"
                | "redirect_stderr"
                | "chdir"
        );
        if is_stdlib && hands_out_other {
            return None;
        }
        Some("Self")
    }
    fn provided_method_trait(&self, _method: &str) -> Option<&'static str> {
        None
    }
    fn enum_provided_method(&self, _method: &str) -> Option<(&'static str, bool)> {
        None
    }
    fn capitalized_calls_construct(&self) -> bool {
        true
    }
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }
    fn later_glob_imports_shadow(&self) -> bool {
        true
    }
    /// `from m import *` without `__all__` binds every top-level name not starting with an
    /// underscore (Python reference, "The import statement").
    fn glob_import_exports(&self, name: &str) -> bool {
        !name.starts_with('_')
    }
    /// A subscript reads what the value's declared type says it holds (`list[T]`,
    /// `dict[K, V]`, a class's `__getitem__`); a container alone never types its elements.
    fn index_reads_declared_element(&self) -> bool {
        true
    }
    fn is_builtin_type(&self, name: &str) -> bool {
        is_builtin_type_name(name)
    }
    fn is_builtin_type_method(&self, method: &str) -> bool {
        self.is_builtin_method(method) || builtins::is_builtin_type_method(method)
    }
    /// `pkg.sub.engine` is the submodule `pkg/sub/engine.py`, or whatever the module
    /// `pkg.sub` binds `engine` to (`from . import impl as engine` in its `__init__.py`).
    fn module_member_spec(&self, spec: &str) -> Option<(String, String)> {
        let dots = spec.chars().take_while(|ch| *ch == '.').count();
        let (prefix, rest) = spec.split_at_checked(dots)?;
        let (parent, name) = rest.rsplit_once('.').unwrap_or(("", rest));
        if name.is_empty() || (dots == 0 && parent.is_empty()) {
            return None;
        }
        Some((format!("{prefix}{parent}"), name.to_owned()))
    }
    /// A type is named by the module that declares it and its own name there, whatever the
    /// file calls either: `dt.datetime` under `import datetime as dt` and `DateTime` under
    /// `from datetime import datetime as DateTime` are both `datetime` + `datetime`, and
    /// `collections.abc.Mapping` is `collections.abc` + `Mapping`.
    fn external_type_identity(
        &self,
        written: &str,
        (path, symbol, alias): (&str, Option<&str>, Option<&str>),
    ) -> Option<(String, Option<String>)> {
        if path.starts_with('.') {
            return None;
        }
        let base = written.split(['[', '<']).next().unwrap_or(written).trim();
        // The dotted name `written` stands for: what the import binds, then the rest.
        let (mut full, rest): (Vec<&str>, &str) = match (symbol, alias) {
            (Some(sym), bound) => {
                let rest = base.strip_prefix(bound.unwrap_or(sym))?;
                let mut names: Vec<&str> = path.split('.').collect();
                names.push(sym);
                (names, rest)
            }
            (None, Some(bound)) => (path.split('.').collect(), base.strip_prefix(bound)?),
            (None, None) => (path.split('.').collect(), base.strip_prefix(path)?),
        };
        if !rest.is_empty() && !rest.starts_with('.') {
            return None;
        }
        full.extend(rest.split('.').filter(|name| !name.is_empty()));
        let (member, module) = full.split_last()?;
        // The module alone (`v: datetime` under `import datetime`) names no type in it.
        (!module.is_empty()).then(|| (module.join("."), Some((*member).to_owned())))
    }
    /// A pytest fixture requested by parameter name ([`FIXTURE_MARKER`]) is one of the
    /// requesting file, else of the `conftest.py` of its directory, else of the nearest one
    /// above it.
    fn injected_definition_files(&self, file_path: &str, marker: &str) -> Vec<String> {
        if marker != FIXTURE_MARKER {
            return Vec::new();
        }
        let mut files = vec![file_path.to_owned()];
        let mut dir = file_path.rsplit_once('/').map(|(parent, _)| parent);
        while let Some(parent) = dir {
            files.push(format!("{parent}/conftest.py"));
            dir = parent.rsplit_once('/').map(|(above, _)| above);
        }
        files.push("conftest.py".to_owned());
        files.dedup();
        files
    }
    /// A comprehension's targets are declared from its start, so no use reads a later local;
    /// one declared after a use hides outer bindings of its name there (the core's Python rule).
    fn locals_type_uses_before_them(&self) -> bool {
        false
    }
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
    }

    /// Returns [`hir::FIXTURE_DEF_PREFIX`] so pytest fixture definitions are resolved only
    /// from `@pytest.fixture` / `@pytest_asyncio.fixture` / `@fixture` bindings rather than
    /// arbitrary `conftest.py` helper functions.
    ///
    /// Note: `autouse=True` fixtures do not emit automatic per-test `function_ref` edges when
    /// unrequested, avoiding `O(tests * autouse_fixtures)` edges without call-site source
    /// evidence; explicit parameter requests, `@pytest.mark.usefixtures`, and
    /// `request.getfixturevalue(...)` still resolve them.
    fn injected_binding_prefix(&self) -> Option<&'static str> {
        Some(hir::FIXTURE_DEF_PREFIX)
    }

    fn library_functional_arity(&self, _type_name: &str) -> Option<usize> {
        None
    }

    fn universal_object_method_origin(&self, _method: &str) -> Option<&'static str> {
        None
    }
}

/// Returns the Tree-sitter [`Language`] grammar for Python.
#[must_use]
pub fn language() -> Language {
    tree_sitter_python::LANGUAGE.into()
}

/// Creates a reusable [`SourceParser`] configured for Python source files.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the `tree-sitter-python` grammar ABI
/// does not match the linked `tree-sitter` runtime.
pub fn new_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language())
}

#[cfg(test)]
mod tests {
    use uhdiff_hir::language::Adapter as _;

    use super::{PythonAdapter, import_candidates, new_parser};

    #[test]
    fn resolves_relative_and_absolute_imports() {
        assert_eq!(
            import_candidates("src/pkg/sub/mod.py", "..util", false),
            [
                "src/pkg/util/__init__.py",
                "src/pkg/util/__init__.pyi",
                "src/pkg/util.py",
                "src/pkg/util.pyi",
                "src/pkg/util"
            ]
        );
        assert_eq!(
            import_candidates("pkg/a.py", ".", false),
            ["pkg/__init__.py", "pkg/__init__.pyi", "pkg"]
        );
        assert_eq!(
            import_candidates("src/pkg/a.py", "pkg.b", false),
            [
                "src/pkg/b/__init__.py",
                "src/pkg/b/__init__.pyi",
                "src/pkg/b.py",
                "src/pkg/b.pyi",
                "src/pkg/b",
                "src/pkg/pkg/b/__init__.py",
                "src/pkg/pkg/b/__init__.pyi",
                "src/pkg/pkg/b.py",
                "src/pkg/pkg/b.pyi",
                "src/pkg/pkg/b",
                "pkg/b/__init__.py",
                "pkg/b/__init__.pyi",
                "pkg/b.py",
                "pkg/b.pyi",
                "pkg/b",
            ]
        );
        assert_eq!(
            import_candidates("examples/app.py", "web", false),
            [
                "examples/web/__init__.py",
                "examples/web/__init__.pyi",
                "examples/web.py",
                "examples/web.pyi",
                "examples/web",
                "web/__init__.py",
                "web/__init__.pyi",
                "web.py",
                "web.pyi",
                "web",
                "src/web/__init__.py",
                "src/web/__init__.pyi",
                "src/web.py",
                "src/web.pyi",
                "src/web",
            ]
        );
        assert_eq!(
            import_candidates("src/web/json/provider.py", "json", true),
            Vec::<String>::new()
        );
    }

    #[test]
    fn parses_valid_python_source() {
        let source = "def main():\n    print('hi')\n";
        let mut parser = new_parser().expect("Python grammar should load");
        let tree = parser.parse(source).expect("valid Python should parse");
        assert_eq!(tree.root_node().kind(), "module");
        assert!(!tree.root_node().has_error());
    }

    /// `object` is a builtin class, not a library module: a call through it
    /// (`object.__setattr__(self, ..)`) is the language's own, like one through `dict`.
    #[test]
    fn object_is_a_builtin_type_not_a_stdlib_qualifier() {
        assert!(!PythonAdapter.is_stdlib_qualifier("object"));
        assert!(PythonAdapter.is_builtin_type("object"));
        assert!(PythonAdapter.is_builtin_type("Exception"));
        assert!(PythonAdapter.is_builtin_type_method("__init__"));
        assert!(!PythonAdapter.is_builtin_type("collections.OrderedDict"));
    }

    #[test]
    fn splits_a_module_path_into_parent_and_member() {
        let split = |spec: &str| PythonAdapter.module_member_spec(spec);
        assert_eq!(
            split("pkg.sub.engine"),
            Some(("pkg.sub".to_owned(), "engine".to_owned()))
        );
        assert_eq!(
            split(".sub.engine"),
            Some((".sub".to_owned(), "engine".to_owned()))
        );
        assert_eq!(
            split(".engine"),
            Some((".".to_owned(), "engine".to_owned()))
        );
        assert_eq!(
            split("..engine"),
            Some(("..".to_owned(), "engine".to_owned()))
        );
        assert_eq!(split("pkg"), None);
        assert_eq!(split("."), None);
    }

    #[test]
    fn exposes_fixture_injected_binding_prefix() {
        assert_eq!(
            PythonAdapter.injected_binding_prefix(),
            Some(super::hir::FIXTURE_DEF_PREFIX)
        );
        assert_eq!(
            PythonAdapter.library_functional_arity("Callable[[int], str]"),
            None
        );
        assert_eq!(
            PythonAdapter.universal_object_method_origin("toString"),
            None
        );
    }
}
