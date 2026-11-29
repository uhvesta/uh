//! Python language support for `uhdiff`.

extern crate alloc;

mod ast;
pub mod extract;
mod fx;

use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{Adapter, LambdaTarget, Subtyping};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// Python standard library top-level modules.
const PYTHON_STDLIB: &[&str] = &[
    "__future__",
    "abc",
    "argparse",
    "array",
    "ast",
    "asyncio",
    "atexit",
    "base64",
    "binascii",
    "bisect",
    "builtins",
    "bz2",
    "calendar",
    "cgi",
    "cmd",
    "codecs",
    "collections",
    "colorsys",
    "concurrent",
    "configparser",
    "contextlib",
    "contextvars",
    "copy",
    "copyreg",
    "csv",
    "ctypes",
    "dataclasses",
    "datetime",
    "decimal",
    "difflib",
    "dis",
    "email",
    "encodings",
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
    "getpass",
    "gettext",
    "glob",
    "graphlib",
    "gzip",
    "hashlib",
    "heapq",
    "hmac",
    "html",
    "http",
    "imaplib",
    "importlib",
    "inspect",
    "io",
    "ipaddress",
    "itertools",
    "json",
    "keyword",
    "linecache",
    "locale",
    "logging",
    "lzma",
    "mailbox",
    "marshal",
    "math",
    "mimetypes",
    "mmap",
    "multiprocessing",
    "netrc",
    "numbers",
    "operator",
    "os",
    "pathlib",
    "pdb",
    "pickle",
    "pkgutil",
    "platform",
    "plistlib",
    "poplib",
    "posixpath",
    "pprint",
    "profile",
    "pstats",
    "pty",
    "pwd",
    "queue",
    "quopri",
    "random",
    "re",
    "reprlib",
    "resource",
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
    "smtplib",
    "socket",
    "socketserver",
    "sqlite3",
    "ssl",
    "stat",
    "statistics",
    "string",
    "stringprep",
    "struct",
    "subprocess",
    "symtable",
    "sys",
    "sysconfig",
    "syslog",
    "tarfile",
    "tempfile",
    "termios",
    "textwrap",
    "threading",
    "time",
    "timeit",
    "token",
    "tokenize",
    "tomllib",
    "trace",
    "traceback",
    "tracemalloc",
    "tty",
    "types",
    "typing",
    "unicodedata",
    "unittest",
    "urllib",
    "uuid",
    "venv",
    "warnings",
    "wave",
    "weakref",
    "webbrowser",
    "wsgiref",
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
    "object",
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

    fn later_glob_imports_shadow(&self) -> bool {
        true
    }
    /// A comprehension's targets are declared from its start, so no use reads a later local;
    /// one declared after a use hides outer bindings of its name there (the core's Python rule).
    fn locals_type_uses_before_them(&self) -> bool {
        false
    }
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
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

    #[test]
    fn recognizes_object_as_stdlib_qualifier() {
        assert!(PythonAdapter.is_stdlib_qualifier("object"));
    }
}
