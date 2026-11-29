//! Language-agnostic adapter trait and registry so `uhdiff-core` never depends on
//! any concrete language crate.

#![expect(
    clippy::exhaustive_enums,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use core::fmt;
use std::path::Path;

use crate::hir;
use crate::parse::treesitter::ParseError;

/// How a language decides that a type implements an interface ([`Adapter::subtyping`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Subtyping {
    /// By matching method sets (TypeScript), whose parameter types are compared by name.
    #[default]
    Structural,
    /// By matching method sets whose parameter and result types must be identical (Go
    /// interfaces): a method naming a different declared type than the interface's
    /// (`b.Span` for `a.Span`) does not satisfy it.
    StructuralIdentical,
    /// By declaration only (`implements`, `extends`, conformance lists).
    Nominal,
}

/// Where a lambda goes, for [`Adapter::library_lambda_param`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LambdaTarget<'target> {
    /// A value of the library functional interface type `type_text`
    /// (`BiFunction<OptionFormatter, Boolean, String>`).
    Functional {
        /// The declared type text.
        type_text: &'target str,
    },
    /// Argument `arg_index` of the library method `method`, called with `arg_count`
    /// arguments on the value reached from one of declared type `receiver_type` through the
    /// library calls `steps` (`["stream()"]` in `getOptions().stream().map(o -> ..)`, where
    /// `getOptions()` is declared to return `Collection<Option>`).
    LibraryCall {
        /// The declared type text the chain starts from.
        receiver_type: &'target str,
        /// The library steps from that value to the receiver, in order.
        steps: &'target [&'target str],
        /// The method the lambda is passed to.
        method: &'target str,
        /// How many arguments the call passes.
        arg_count: u32,
        /// The 0-based position of the lambda among them.
        arg_index: u32,
    },
}

/// Implemented by each language crate (`uhdiff-go`, `uhdiff-rust`, etc.) to plug
/// into `uhdiff-core`'s multi-file DAG pipeline.
pub trait Adapter: Send + Sync {
    /// Short identifier for this language (e.g. `"go"`, `"rust"`, `"python"`).
    fn id(&self) -> &'static str;

    /// Returns `true` if this adapter handles the given file path.
    fn matches_path(&self, path: &Path) -> bool;

    /// Returns `true` if the entire file is a test file (e.g. `foo_test.go`).
    fn is_test_path(&self, path: &Path) -> bool;

    /// Parses and lowers `source` into the language-agnostic [`hir::File`].
    ///
    /// # Errors
    ///
    /// Returns [`ParseError`] if the underlying parser fails internally.
    fn extract(&self, source: &str) -> Result<hir::File, ParseError>;

    /// Returns `true` if `import_path` belongs to the language's standard library.
    fn is_stdlib_import(&self, import_path: &str) -> bool;

    /// Returns `true` if `name` is a language builtin function (e.g. `len`, `make`, `print`).
    fn is_builtin(&self, name: &str) -> bool;

    /// The declared type text of parameter `param_index` of a lambda bound for a library
    /// functional interface or method ([`LambdaTarget`]): `Option` for parameter 0 of
    /// `Consumer<? super Option>`. `None` when the library's signature is not known exactly.
    /// Default `None`.
    fn library_lambda_param(&self, _target: LambdaTarget<'_>, _param_index: u32) -> Option<String> {
        None
    }

    /// Returns `true` if `name` is a ubiquitous stdlib/primitive method (e.g. Rust `unwrap`,
    /// Python `split`/`append`, Java `toString`/`equals`, Starlark `pop`) that should not be
    /// flagged as unresolved when invoked on an untyped receiver.
    fn is_builtin_method(&self, _name: &str) -> bool {
        false
    }

    /// Returns `true` if `qualifier` is an implicitly available stdlib namespace/type
    /// (e.g. C++ `std`, Starlark `native`, Java `System`/`Objects`, Rust `std`/`PathBuf`).
    fn is_stdlib_qualifier(&self, _qualifier: &str) -> bool {
        false
    }

    /// Standard-library protocols or supertypes that the standard-library type `ty` conforms
    /// to (e.g. Swift `"String"` -> `&["StringProtocol", "Collection", "Sequence"]`), so
    /// workspace extension methods declared on those stdlib protocols resolve on receivers of
    /// type `ty`. Default `&[]`.
    fn stdlib_supertypes(&self, _ty: &str) -> &'static [&'static str] {
        &[]
    }

    /// Returns the operating-system build-constraint tags of a file (e.g. `["windows"]` for
    /// `foo_windows.go`, or `["linux", "darwin", "freebsd"]` for `//go:build unix`), so the core
    /// never links two files whose constraints are mutually exclusive. Group tags such as
    /// `unix` must be expanded by the adapter into the concrete OS names they cover. An empty
    /// list (the default) means the file builds everywhere.
    fn file_os_tags(&self, _rel_path: &str, _source: &str) -> Vec<String> {
        Vec::new()
    }

    /// Returns the module (compilation unit) a file belongs to, for
    /// [`crate::hir::Visibility::Module`] checks (e.g. `"Sources/CliParser"` for a `SwiftPM`
    /// target, a Cargo crate dir, a Java package). `None` (the default) falls back to the
    /// file's declared package, else its directory.
    fn file_module(&self, _rel_path: &str) -> Option<String> {
        None
    }

    /// Resolves the import `spec` (the [`hir::Import::path`] this adapter emitted) declared in
    /// `importer_rel_path` to the repo-relative file or directory it binds (e.g. Starlark
    /// `"//lib:paths.bzl"` to `"lib/paths.bzl"`, proto `"a/b.proto"`, JS `"./util"` to
    /// `"src/util.ts"`). Return `None` (the default) to let the core resolve it.
    fn resolve_import(&self, _importer_rel_path: &str, _spec: &str) -> Option<String> {
        None
    }

    /// Whether a bare call inside a method may bind to a method of the enclosing type (an
    /// implicit `this.m()`, as in Java/C++/Swift). Python must return `false`: a bare `m()`
    /// there never means `self.m()`. Default `true`.
    fn implicit_self_bare_calls(&self) -> bool {
        true
    }

    /// Whether a package-level function value (`var ShowVersion = DefaultPrintVersion`) may be
    /// reassigned at run time, so calls through it reach the bound function only possibly. Go
    /// returns `true` (function values are always `var`s). Default `false`.
    fn package_function_values_reassignable(&self) -> bool {
        false
    }

    /// Whether a bare call may bind to a free function of another file in the same directory
    /// (Go packages). Languages whose files are separate modules (Rust, Python) return `false`.
    /// Default `true`.
    fn bare_call_dir_fallback(&self) -> bool {
        true
    }

    /// Whether an otherwise unresolved bare call may bind to the workspace's only free function
    /// of that name (same language first, then any language). Java returns `false`.
    /// Default `true`.
    fn bare_call_global_fallback(&self) -> bool {
        true
    }

    /// Whether every member of a trait implementation records its trait
    /// ([`crate::hir::Callable::implements`]), so a method without one is inherent and never
    /// runs through a receiver typed only by a trait (Rust: `b.into_inner()` on `B: Buf` never
    /// reaches an implementor's inherent `into_inner`). Default `false`.
    fn trait_members_record_implements(&self) -> bool {
        false
    }

    /// Whether methods are virtual, so `self.m()` (or an implicit `m()`) inside a base class
    /// also dispatches to overrides in workspace subclasses. Python, Java, Kotlin, Swift and
    /// TypeScript return `true`; Go embedding, Rust, Zig and C do not override. Default `false`.
    fn self_calls_dispatch_to_overrides(&self) -> bool {
        false
    }

    /// Whether types can gain methods the HIR does not list: trait default methods, derives,
    /// blanket impls (Rust `#[derive(Clone)]` -> `.clone()`, `impl<T: Display> ToString for T`),
    /// protocol extensions. When `true`, a method missing on a resolved workspace receiver
    /// becomes an external `provided` boundary instead of unresolved. Default `false`.
    fn types_have_provided_methods(&self) -> bool {
        false
    }

    /// How types implement interfaces. [`Subtyping::Nominal`] languages (Java) list only the
    /// interfaces a type declares, and bodyless requirement methods
    /// ([`crate::hir::Callable::has_body`]) dispatch to the implementations in declared
    /// subtypes; [`Subtyping::Structural`] languages (TypeScript) and
    /// [`Subtyping::StructuralIdentical`] ones (Go) match method sets. Default
    /// [`Subtyping::Structural`].
    fn subtyping(&self) -> Subtyping {
        Subtyping::Structural
    }

    /// Whether a type may declare several methods of one name (overloads). Without
    /// overloading (Python) a subclass method overrides the base method of its name whatever
    /// its parameters. Default `true`.
    fn overloading(&self) -> bool {
        true
    }

    /// Whether a local binding may type a use of its name written before its declaration in
    /// the same callable. A declaration scopes only what follows it in most languages, so a
    /// use before it never reads it (Java `json.getAsInt()` in a lambda never reads a later
    /// `String json`). In a Python or Starlark file a local declared after a use also hides
    /// any outer binding of its name there. Default `false`.
    fn locals_type_uses_before_them(&self) -> bool {
        false
    }

    /// Whether a subclass overload leaves the base class's other overloads of its name callable
    /// on the subclass (Java JLS 8.4.9 / 15.12.2.1: overloads accumulate across the
    /// hierarchy; only an override-equivalent signature replaces the inherited one). `false`
    /// where a member name hides every inherited one (C++) or overloads do not cross types.
    /// Default `false`.
    fn overloads_accumulate_across_bases(&self) -> bool {
        false
    }

    /// Whether a simple type name may refer to a nested type by its last segment (`Inner` ->
    /// `Outer.Inner`, Java `Outer$Inner`). Languages that require the qualified spelling outside
    /// the enclosing type (Swift, whose adapter qualifies in-scope references itself) return
    /// `false`. Default `true`.
    fn nested_types_match_simple_name(&self) -> bool {
        true
    }

    /// Whether whole-module imports put unqualified names in scope (Swift `import SwiftUI`,
    /// Kotlin `import foo.*`). When `true`, an unresolved call whose root is a capitalized name
    /// that is neither a workspace type, callable, nor local (`Text("hi")`, `Color.red.opacity()`,
    /// `JSONDecoder().decode()`) becomes an external boundary of the file's whole-module imports
    /// that the workspace does not provide. Default `false`.
    fn module_imports_scope_unknown_types(&self) -> bool {
        false
    }

    /// Whether a bare call may bind to a free function declared in a file this file imports,
    /// directly or transitively (C/C++ `#include`). Nearest include level wins. Default `false`.
    fn bare_calls_search_imported_files(&self) -> bool {
        false
    }

    /// Whether a later glob import rebinds the names an earlier one bound, so that of two globs
    /// declaring a called name, the last one before the call wins (Python `from m import *`).
    /// Elsewhere two globs bringing in one name are ambiguous. Default `false`.
    fn later_glob_imports_shadow(&self) -> bool {
        false
    }

    /// The methods an anonymous interface type `literal` lists (Go
    /// `interface{ Token() (json.Token, error) }`), or `None` when it is no interface literal,
    /// lists none, or embeds another interface. Default `None`: such a type stays builtin.
    fn interface_literal_methods(&self, _literal: &str) -> Option<Vec<hir::MethodSig>> {
        None
    }

    /// Like [`Self::resolve_import`], but returns every repo-relative path the import may bind,
    /// most preferred first (Rust `mod x` is either `x.rs` or `x/mod.rs`). The core binds the
    /// first candidate that names an indexed file or directory. Defaults to
    /// [`Self::resolve_import`]'s single answer.
    fn resolve_import_candidates(&self, importer_rel_path: &str, spec: &str) -> Vec<String> {
        self.resolve_import(importer_rel_path, spec)
            .into_iter()
            .collect()
    }

    /// The repo-relative paths that may hold the out-of-line module `name` declared in
    /// `declarer_rel_path` ([`crate::hir::ModDecl`]: Rust `mod de;` in `src/lib.rs` is
    /// `src/de.rs` or `src/de/mod.rs`). The core links the module only when exactly one of
    /// them is an indexed file. Defaults to none.
    fn mod_file_candidates(&self, _declarer_rel_path: &str, _name: &str) -> Vec<String> {
        Vec::new()
    }
}

/// Collection of registered [`Adapter`] implementations.
#[derive(Default)]
pub struct Registry {
    /// Adapters checked in registration order.
    adapters: Vec<Box<dyn Adapter>>,
}

impl fmt::Debug for Registry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ids: Vec<&str> = self.adapters.iter().map(|adapter| adapter.id()).collect();
        f.debug_struct("Registry").field("adapters", &ids).finish()
    }
}

impl Registry {
    /// Creates an empty [`Registry`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            adapters: Vec::new(),
        }
    }

    /// Registers a language adapter.
    pub fn register<A>(&mut self, adapter: A)
    where
        A: Adapter + 'static,
    {
        self.adapters.push(Box::new(adapter));
    }

    /// Returns the first registered adapter matching `path`, if any.
    #[must_use]
    pub fn adapter_for(&self, path: &Path) -> Option<&dyn Adapter> {
        self.adapters
            .iter()
            .find(|adapter| adapter.matches_path(path))
            .map(AsRef::as_ref)
    }

    /// Returns the registered adapter with the given `id`, if any.
    #[must_use]
    pub fn by_id(&self, id: &str) -> Option<&dyn Adapter> {
        self.adapters
            .iter()
            .find(|adapter| adapter.id() == id)
            .map(AsRef::as_ref)
    }
}
