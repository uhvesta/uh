//! C and C++ language support for `uhdiff`.

extern crate alloc;

mod ast;
pub mod extract;
mod fx;
mod macros;
mod types;

use core::iter::successors;
use std::path::Path;

use tree_sitter::Language;
use uhdiff_hir::hir;
use uhdiff_hir::language::{
    Adapter, FinishedType, LambdaTarget, LibraryCall, Subtyping, TypeOracle,
};
use uhdiff_hir::parse::treesitter::{ParseError, SourceParser};

/// Common C/C++ standard library headers.
const CPP_STDLIB_HEADERS: &[&str] = &[
    "algorithm",
    "array",
    "atomic",
    "cassert",
    "cmath",
    "cstdint",
    "cstdio",
    "cstdlib",
    "cstring",
    "deque",
    "filesystem",
    "functional",
    "iostream",
    "map",
    "memory",
    "mutex",
    "optional",
    "set",
    "span",
    "sstream",
    "stdint.h",
    "stdio.h",
    "stdlib.h",
    "string",
    "string.h",
    "string_view",
    "thread",
    "tuple",
    "unordered_map",
    "unordered_set",
    "utility",
    "variant",
    "vector",
];

/// ISO C standard library functions (`<stdio.h>`, `<stdlib.h>`, `<string.h>`, `<ctype.h>`,
/// `<math.h>`, `<time.h>`, ...), callable unqualified from C and C++. Sorted.
const C_STDLIB_FUNCTIONS: &[&str] = &[
    "abort",
    "abs",
    "assert",
    "atof",
    "atoi",
    "atol",
    "atoll",
    "bsearch",
    "calloc",
    "ceil",
    "clock",
    "difftime",
    "exit",
    "fabs",
    "fclose",
    "feof",
    "ferror",
    "fflush",
    "fgetc",
    "fgets",
    "floor",
    "fopen",
    "fprintf",
    "fputc",
    "fputs",
    "fread",
    "free",
    "freopen",
    "fscanf",
    "fseek",
    "ftell",
    "fwrite",
    "getc",
    "getchar",
    "getenv",
    "gmtime",
    "isalnum",
    "isalpha",
    "isdigit",
    "islower",
    "isprint",
    "isspace",
    "isupper",
    "isxdigit",
    "localtime",
    "log",
    "malloc",
    "memchr",
    "memcmp",
    "memcpy",
    "memmove",
    "memset",
    "mktime",
    "perror",
    "pow",
    "printf",
    "putc",
    "putchar",
    "puts",
    "qsort",
    "rand",
    "realloc",
    "remove",
    "rename",
    "round",
    "scanf",
    "setvbuf",
    "snprintf",
    "sprintf",
    "sqrt",
    "srand",
    "sscanf",
    "strchr",
    "strcmp",
    "strcpy",
    "strerror",
    "strftime",
    "strlen",
    "strncmp",
    "strncpy",
    "strrchr",
    "strstr",
    "strtod",
    "strtol",
    "strtoul",
    "system",
    "time",
    "tolower",
    "toupper",
    "ungetc",
    "vfprintf",
    "vprintf",
    "vsnprintf",
    "wcslen",
];

/// POSIX, Win32 and compiler-intrinsic system APIs (declared by platform headers such as
/// `<unistd.h>`, `<sys/socket.h>`, `<pthread.h>`, `<windows.h>`, `<intrin.h>`). Sorted.
const SYSTEM_API_FUNCTIONS: &[&str] = &[
    "CloseHandle",
    "CreateFileW",
    "FlushFileBuffers",
    "FormatMessageA",
    "FormatMessageW",
    "FreeLibrary",
    "GetCurrentProcessId",
    "GetCurrentThreadId",
    "GetLastError",
    "GetLengthSid",
    "GetProcAddress",
    "GetStdHandle",
    "GetTokenInformation",
    "InetPtonA",
    "IsDebuggerPresent",
    "IsValidSid",
    "LoadLibraryW",
    "LocalFree",
    "MAKELANGID",
    "MAKEWORD",
    "MultiByteToWideChar",
    "OutputDebugStringA",
    "OutputDebugStringW",
    "SetConsoleTextAttribute",
    "SetHandleInformation",
    "SetLastError",
    "Sleep",
    "WSACleanup",
    "WSAGetLastError",
    "WSASetLastError",
    "WSAStartup",
    "WideCharToMultiByte",
    "WriteConsoleW",
    "WriteFile",
    "ZeroMemory",
    "_BitScanForward",
    "_BitScanForward64",
    "_BitScanReverse",
    "_BitScanReverse64",
    "__tsan_acquire",
    "__tsan_release",
    "__umulh",
    "_addcarry_u64",
    "_fgetc_nolock",
    "_filelength",
    "_filelengthi64",
    "_fileno",
    "_fsopen",
    "_fwrite_nolock",
    "_get_osfhandle",
    "_isatty",
    "_lock_file",
    "_lwp_self",
    "_mkdir",
    "_mkgmtime",
    "_stat",
    "_umul128",
    "_unlock_file",
    "_wfsopen",
    "_wmkdir",
    "_wremove",
    "_wrename",
    "_wstat",
    "accept",
    "access",
    "bind",
    "clock_gettime",
    "close",
    "closelog",
    "closesocket",
    "connect",
    "dlclose",
    "dlopen",
    "dlsym",
    "dup",
    "dup2",
    "execv",
    "execve",
    "execvp",
    "fcntl",
    "fdopen",
    "fflush_unlocked",
    "fileno",
    "fork",
    "freeaddrinfo",
    "fstat",
    "fstat64",
    "fsync",
    "ftruncate",
    "fwrite_unlocked",
    "gai_strerror",
    "getaddrinfo",
    "getcwd",
    "getpagesize",
    "getpid",
    "getppid",
    "getsockopt",
    "getthrid",
    "gettimeofday",
    "getuid",
    "gmtime_r",
    "gmtime_s",
    "htonl",
    "htons",
    "inet_aton",
    "inet_ntop",
    "inet_pton",
    "ioctl",
    "ioctlsocket",
    "isatty",
    "kill",
    "listen",
    "localtime_r",
    "localtime_s",
    "lseek",
    "lstat",
    "mkdir",
    "mmap",
    "munmap",
    "nanosleep",
    "ntohl",
    "ntohs",
    "open",
    "openlog",
    "pipe",
    "poll",
    "pthread_create",
    "pthread_getthrds_np",
    "pthread_getthreadid_np",
    "pthread_join",
    "pthread_mach_thread_np",
    "pthread_self",
    "pthread_threadid_np",
    "putc_unlocked",
    "read",
    "readlink",
    "recv",
    "recvfrom",
    "rmdir",
    "select",
    "send",
    "sendto",
    "setenv",
    "setsockopt",
    "shutdown",
    "sigaction",
    "signal",
    "socket",
    "stat",
    "strerror_r",
    "symlink",
    "syscall",
    "sysconf",
    "syslog",
    "thr_self",
    "umask",
    "uname",
    "unlink",
    "unsetenv",
    "usleep",
    "waitpid",
    "write",
];

/// [`Adapter`] implementation for C and C++.
#[derive(Debug, Clone, Copy, Default)]
#[non_exhaustive]
pub struct CppAdapter;

impl Adapter for CppAdapter {
    fn id(&self) -> &'static str {
        "cpp"
    }

    /// C/C++ namespaces nest (`std::chrono::steady_clock::now`), so a member of an external
    /// namespace may itself be a namespace: the default `true`.
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }

    /// A capitalized C/C++ call names a function as often as a type, so it is not taken as a
    /// construction: the default `false`.
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// The method sets of external C++ base classes are not modelled: unknown (`None`).
    fn external_base_member(&self, _base: &str, _method: &str) -> Option<bool> {
        None
    }

    /// No standard-library method sets are modelled: unknown (`false`), the default.
    fn lacks_stdlib_member(&self, _target: &str) -> bool {
        false
    }

    /// No standard-library signatures are modelled: unknown (`false`), the default.
    fn stdlib_result_is_input(&self, _target: &str) -> bool {
        false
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

    /// A header declares what its sources define, but both are indexed (a header's inline
    /// definitions are its own): no file is a stub of another, the default.
    fn declaration_stub_for(&self, _rel_path: &str) -> Vec<String> {
        Vec::new()
    }

    /// Type arguments are not inferred from a call's arguments: none, the default.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        _pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        vec![None; type_params.len()]
    }

    fn matches_path(&self, path: &Path) -> bool {
        matches!(
            path.extension().and_then(|ext| ext.to_str()),
            Some("c" | "h" | "cc" | "cpp" | "cxx" | "hh" | "hpp" | "hxx")
        )
    }

    fn is_test_path(&self, path: &Path) -> bool {
        let path_str = path.to_string_lossy();
        let in_tests_dir = path_str.contains("/tests/")
            || path_str.starts_with("tests/")
            || path_str.contains("/test/")
            || path_str.starts_with("test/");
        let has_test_name = path
            .file_stem()
            .and_then(|stem| stem.to_str())
            .is_some_and(|stem| stem.ends_with("_test") || stem.starts_with("test_"));
        in_tests_dir || has_test_name
    }

    fn extract(&self, source: &str) -> Result<hir::File, ParseError> {
        extract::file(source)
    }

    fn is_stdlib_import(&self, import_path: &str) -> bool {
        CPP_STDLIB_HEADERS.contains(&import_path)
    }

    fn is_builtin(&self, name: &str) -> bool {
        name.starts_with("__builtin_")
            || matches!(
                name,
                "const_cast"
                    | "dynamic_cast"
                    | "reinterpret_cast"
                    | "sizeof"
                    | "static_cast"
                    | "typeid"
                    | "alignof"
                    | "decltype"
                    | "noexcept"
            )
            || C_STDLIB_FUNCTIONS.binary_search(&name).is_ok()
            || SYSTEM_API_FUNCTIONS.binary_search(&name).is_ok()
    }

    fn library_lambda_param(&self, _target: LambdaTarget<'_>, _param_index: u32) -> Option<String> {
        None
    }

    fn is_builtin_method(&self, name: &str) -> bool {
        matches!(
            name,
            "append"
                | "assign"
                | "at"
                | "back"
                | "begin"
                | "c_str"
                | "capacity"
                | "cbegin"
                | "cend"
                | "clear"
                | "compare_exchange_strong"
                | "compare_exchange_weak"
                | "count"
                | "data"
                | "emplace"
                | "emplace_back"
                | "empty"
                | "end"
                | "erase"
                | "exchange"
                | "fetch_add"
                | "fetch_and"
                | "fetch_or"
                | "fetch_sub"
                | "fetch_xor"
                | "find"
                | "front"
                | "get"
                | "insert"
                | "load"
                | "lock"
                | "pop"
                | "pop_back"
                | "push"
                | "push_back"
                | "release"
                | "reserve"
                | "reset"
                | "resize"
                | "size"
                | "store"
                | "str"
                | "substr"
                | "swap"
                | "unlock"
        )
    }

    fn is_stdlib_qualifier(&self, qualifier: &str) -> bool {
        qualifier == "std"
    }

    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    fn file_os_tags(&self, rel_path: &str, _source: &str) -> Vec<String> {
        platform_tags(rel_path)
            .iter()
            .map(|&tag| tag.to_owned())
            .collect()
    }

    fn resolve_import(&self, importer_rel_path: &str, spec: &str) -> Option<String> {
        // `#include "x.h"` searches the includer's directory first; anything else (or a
        // miss) falls back to the core's repo-relative path lookup.
        let dir = importer_rel_path
            .rsplit_once('/')
            .map_or("", |(dir, _file)| dir);
        normalize_path(dir, spec)
    }

    fn file_module(&self, _rel_path: &str) -> Option<String> {
        // C/C++ has no module-level access control; file-local linkage is `Visibility::File`.
        None
    }

    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        if let Some(hdr) = spec.strip_suffix("#impl") {
            return companion_impl_candidates(*self, importer_rel_path, hdr);
        }
        // Search order of a typical `-iquote . -I include` build: the includer's directory,
        // the repo root, then an `include/` root of the includer's nearest enclosing dirs.
        let mut out: Vec<String> = self
            .resolve_import(importer_rel_path, spec)
            .into_iter()
            .collect();
        if let Some(rooted) = normalize_path("", spec) {
            out.push(rooted);
        }
        let dir = importer_rel_path
            .rsplit_once('/')
            .map_or("", |(dir, _file)| dir);
        let ancestors = successors(Some(dir), |current| {
            (!current.is_empty()).then(|| current.rsplit_once('/').map_or("", |(parent, _)| parent))
        });
        for ancestor in ancestors {
            if !ancestor.is_empty()
                && let Some(candidate) = normalize_path(ancestor, spec)
                && !out.contains(&candidate)
            {
                out.push(candidate);
            }
            let root = if ancestor.is_empty() {
                "include".to_owned()
            } else {
                format!("{ancestor}/include")
            };
            if let Some(candidate) = normalize_path(&root, spec)
                && !out.contains(&candidate)
            {
                out.push(candidate);
            }
        }
        out.dedup();
        out
    }

    fn implicit_self_bare_calls(&self) -> bool {
        // A bare `m()` inside a member function is `this->m()`.
        true
    }

    fn package_function_values_reassignable(&self) -> bool {
        false
    }
    fn bare_call_dir_fallback(&self) -> bool {
        // A header's declarations are commonly defined in a sibling source file.
        true
    }

    fn bare_call_global_fallback(&self) -> bool {
        // Free functions have external linkage; a unique workspace definition is the callee.
        true
    }

    fn undeclared_bare_names_are_globals(&self) -> bool {
        // An undeclared name is a header's that did not resolve, or a macro: not known external.
        false
    }

    fn is_global_object(&self, _name: &str) -> bool {
        false
    }

    fn self_calls_dispatch_to_overrides(&self) -> bool {
        // Member functions are non-virtual unless declared `virtual`; dispatching every
        // self-call to same-named subclass methods would invent CRTP edges (fmt's
        // `unsupported()`), so this waits for a per-callable virtual flag in core.
        false
    }
    fn subtyping(&self) -> Subtyping {
        Subtyping::Structural
    }

    fn overloading(&self) -> bool {
        true
    }

    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }

    fn types_have_provided_methods(&self) -> bool {
        false
    }

    fn nested_types_match_simple_name(&self) -> bool {
        // Nested type names (member aliases `buffer.iterator`, nested records `SkipList.Node`)
        // are qualified by the adapter in their owner's scope. A bare `type` / `view` /
        // `Iterator` must not bind to every class's member of that name.
        false
    }

    fn module_imports_scope_unknown_types(&self) -> bool {
        false
    }

    /// Members do not record the trait or interface they implement (the default).
    fn trait_members_record_implements(&self) -> bool {
        false
    }

    /// No out-of-line module declarations: nothing links a `mod` item to a file (the default).
    fn mod_file_candidates(&self, _declarer_rel_path: &str, _name: &str) -> Vec<String> {
        Vec::new()
    }

    /// Two globs bringing in one name are ambiguous here; neither shadows the other.
    fn stdlib_type_alias(&self, _module: &str, _ty: &str) -> Option<(&'static str, &'static str)> {
        None
    }
    fn stdlib_type_module(&self, _ty: &str) -> Option<&'static str> {
        None
    }
    fn external_member_return(
        &self,
        _is_stdlib: bool,
        _owner: &str,
        _member: &str,
        _slot: usize,
    ) -> Option<&'static str> {
        None
    }
    fn provided_method_trait(&self, _method: &str) -> Option<&'static str> {
        None
    }
    fn enum_provided_method(&self, _method: &str) -> Option<(&'static str, bool)> {
        None
    }
    fn later_glob_imports_shadow(&self) -> bool {
        false
    }
    fn glob_import_exports(&self, name: &str) -> bool {
        !name.is_empty()
    }
    fn index_reads_declared_element(&self) -> bool {
        false
    }
    fn is_builtin_type(&self, _name: &str) -> bool {
        false
    }
    fn is_builtin_type_method(&self, method: &str) -> bool {
        self.is_builtin_method(method)
    }
    fn module_member_spec(&self, _spec: &str) -> Option<(String, String)> {
        None
    }
    fn external_type_identity(
        &self,
        _written: &str,
        _import: (&str, Option<&str>, Option<&str>),
    ) -> Option<(String, Option<String>)> {
        None
    }
    fn injected_definition_files(&self, _file_path: &str, _marker: &str) -> Vec<String> {
        Vec::new()
    }
    fn locals_type_uses_before_them(&self) -> bool {
        false
    }
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
    }

    fn bare_calls_search_imported_files(&self) -> bool {
        // A bare call binds to a function the file sees through its (transitive) `#include`s.
        true
    }

    fn injected_binding_prefix(&self) -> Option<&'static str> {
        None
    }

    fn library_functional_arity(&self, _type_name: &str) -> Option<usize> {
        None
    }

    fn universal_object_method_origin(&self, _method: &str) -> Option<&'static str> {
        None
    }
}

/// Generates companion implementation-file candidates (`foo.cc`, `foo.cpp`, `foo.c`) for an
/// included header (`foo.h` / `foo.hpp`) so free functions declared in a header link to their
/// out-of-line definitions in the companion source file.
fn companion_impl_candidates(
    adapter: CppAdapter,
    importer_rel_path: &str,
    hdr: &str,
) -> Vec<String> {
    let (stem, exts): (&str, &[&str]) = if let Some(stem) = hdr.strip_suffix(".h") {
        (stem, &[".cc", ".cpp", ".c"])
    } else if let Some(stem) = hdr.strip_suffix(".hpp") {
        (stem, &[".cpp", ".cc"])
    } else if let Some(stem) = hdr.strip_suffix(".hh") {
        (stem, &[".cc", ".cpp"])
    } else if let Some(stem) = hdr.strip_suffix(".hxx") {
        (stem, &[".cxx", ".cpp", ".cc"])
    } else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for ext in exts {
        let impl_spec = format!("{stem}{ext}");
        if let Some(rel) = adapter.resolve_import(importer_rel_path, &impl_spec)
            && !out.contains(&rel)
        {
            out.push(rel);
        }
        if let Some(rooted) = normalize_path("", &impl_spec)
            && !out.contains(&rooted)
        {
            out.push(rooted);
        }
        let dir = importer_rel_path
            .rsplit_once('/')
            .map_or("", |(dir, _file)| dir);
        let ancestors = successors(Some(dir), |current| {
            (!current.is_empty()).then(|| current.rsplit_once('/').map_or("", |(parent, _)| parent))
        });
        for ancestor in ancestors {
            if !ancestor.is_empty()
                && let Some(candidate) = normalize_path(ancestor, &impl_spec)
                && !out.contains(&candidate)
            {
                out.push(candidate);
            }
        }
    }
    out
}

/// Joins `spec` onto the repo-relative directory `dir`, folding `.` and `..` segments.
/// Returns `None` if `..` climbs above the repo root.
fn normalize_path(dir: &str, spec: &str) -> Option<String> {
    let mut parts: Vec<&str> = dir.split('/').filter(|part| !part.is_empty()).collect();
    for part in spec.split('/') {
        match part {
            "" | "." => {}
            ".." if parts.is_empty() => return None,
            ".." => parts.truncate(parts.len().saturating_sub(1)),
            _ => parts.push(part),
        }
    }
    Some(parts.join("/"))
}

/// Concrete OS names a POSIX-only source file builds on.
const POSIX_OSES: &[&str] = &["darwin", "freebsd", "linux", "netbsd", "openbsd"];

/// Infers the operating systems a platform-variant file builds on from its name
/// (`file_windows.cc`, `win32_port.h`, `tcp_client-windows.h`, `blaze_util_posix.cc`) or from a
/// platform directory (`windows/`, `posix/`), so `foo_posix.cc` and `foo_windows.cc` never link
/// to each other.
fn platform_tags(rel_path: &str) -> &'static [&'static str] {
    let (dir, file) = rel_path.rsplit_once('/').unwrap_or(("", rel_path));
    let stem = file.split_once('.').map_or(file, |(stem, _ext)| stem);
    let suffix = stem
        .rsplit(['_', '-'])
        .next()
        .filter(|suffix| suffix.len() < stem.len())
        .map(str::to_ascii_lowercase);
    let prefix = stem
        .split(['_', '-'])
        .next()
        .filter(|prefix| prefix.len() < stem.len())
        .map(str::to_ascii_lowercase);
    match suffix.as_deref() {
        Some("windows" | "win32" | "win") => &["windows"],
        Some("posix" | "unix") => POSIX_OSES,
        Some("linux") => &["linux"],
        Some("darwin" | "macos" | "mac" | "osx") => &["darwin"],
        Some("freebsd") => &["freebsd"],
        Some("openbsd") => &["openbsd"],
        _ => match prefix.as_deref() {
            Some("windows" | "win32") => &["windows"],
            Some("posix") => POSIX_OSES,
            Some("linux") => &["linux"],
            Some("darwin") => &["darwin"],
            Some("freebsd") => &["freebsd"],
            Some("openbsd") => &["openbsd"],
            _ if dir.split('/').any(|seg| seg == "windows") => &["windows"],
            _ if dir.split('/').any(|seg| seg == "posix") => POSIX_OSES,
            _ if dir.split('/').any(|seg| seg == "linux") => &["linux"],
            _ if dir.split('/').any(|seg| seg == "darwin") => &["darwin"],
            _ => &[],
        },
    }
}

/// Returns the Tree-sitter [`Language`] grammar for C/C++.
#[must_use]
pub fn language() -> Language {
    tree_sitter_cpp::LANGUAGE.into()
}

/// Returns `true` if `name` is a known C/C++ builtin, ISO C stdlib, or POSIX/Win32 API function.
pub(crate) fn is_builtin_function(name: &str) -> bool {
    CppAdapter.is_builtin(name)
}

/// Creates a reusable [`SourceParser`] configured for C/C++ source files.
///
/// # Errors
///
/// Returns [`ParseError::LanguageVersionMismatch`] if the `tree-sitter-cpp` grammar ABI
/// does not match the linked `tree-sitter` runtime.
pub fn new_parser() -> Result<SourceParser, ParseError> {
    SourceParser::new(&language())
}

#[cfg(test)]
mod tests {
    use super::{CppAdapter, new_parser, platform_tags};
    use uhdiff_hir::language::Adapter as _;

    #[test]
    fn resolves_includes_relative_to_the_includer() {
        let adapter = CppAdapter;
        assert_eq!(
            adapter
                .resolve_import("src/main/cpp/blaze.cc", "util/file.h")
                .as_deref(),
            Some("src/main/cpp/util/file.h")
        );
        assert_eq!(
            adapter
                .resolve_import("include/sample/sinks/a.h", "../common.h")
                .as_deref(),
            Some("include/sample/common.h")
        );
        assert_eq!(adapter.resolve_import("a.cc", "../x.h"), None);
        assert_eq!(
            adapter.resolve_import_candidates("example/a/b.cpp", "sample/x.h"),
            vec![
                "example/a/sample/x.h".to_owned(),
                "sample/x.h".to_owned(),
                "example/a/include/sample/x.h".to_owned(),
                "example/sample/x.h".to_owned(),
                "example/include/sample/x.h".to_owned(),
                "include/sample/x.h".to_owned(),
            ]
        );
    }

    #[test]
    fn infers_platform_tags_from_file_names() {
        assert_eq!(
            platform_tags("src/main/cpp/util/file_windows.cc"),
            &["windows"]
        );
        assert_eq!(
            platform_tags("include/sample/details/tcp_client-windows.h"),
            &["windows"]
        );
        assert_eq!(
            platform_tags("src/main/cpp/blaze_util_linux.cc"),
            &["linux"]
        );
        assert!(platform_tags("src/main/cpp/util/path_posix.cc").contains(&"darwin"));
        assert_eq!(
            platform_tags("src/main/native/windows/util.cc"),
            &["windows"]
        );
        assert_eq!(platform_tags("src/main/cpp/util/file.cc").len(), 0);
        assert_eq!(platform_tags("windows.h").len(), 0);
    }

    #[test]
    fn builtin_tables_are_sorted() {
        for table in [super::C_STDLIB_FUNCTIONS, super::SYSTEM_API_FUNCTIONS] {
            assert!(table.is_sorted(), "{table:?}");
        }
    }

    #[test]
    fn recognizes_atomic_methods_and_getpagesize_as_builtins() {
        let adapter = CppAdapter;
        assert!(adapter.is_builtin("getpagesize"));
        for method in [
            "load",
            "store",
            "exchange",
            "fetch_add",
            "fetch_sub",
            "fetch_and",
            "fetch_or",
            "fetch_xor",
            "compare_exchange_weak",
            "compare_exchange_strong",
        ] {
            assert!(adapter.is_builtin_method(method), "{method}");
        }
    }

    #[test]
    fn parses_valid_cpp_source() {
        let source = "int main() { return 0; }\n";
        let mut parser = new_parser().expect("C++ grammar should load");
        let tree = parser.parse(source).expect("valid C++ should parse");
        assert_eq!(tree.root_node().kind(), "translation_unit");
        assert!(!tree.root_node().has_error());
    }
}
