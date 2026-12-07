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

/// A call of a library method, for [`Adapter::library_param_type`].
///
/// Argument types are spelled as [`hir::CallSite::arg_types`] spells them, after the core has
/// typed what the adapter left to it: an `#expr:` chain is replaced by its type (or `None`),
/// and a lambda or method reference whose result is known is written `<lambda>->Type`
/// ([`hir::LAMBDA_ARG`], [`LAMBDA_RESULT`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::exhaustive_structs,
    reason = "a plain argument record the core builds and an adapter reads field by field"
)]
pub struct LibraryCall<'call> {
    /// The dotted path the receiver's library type resolves to (`java.util.stream.Stream`).
    pub owner: &'call str,
    /// The receiver's declared type text, with its type arguments
    /// (`java/util/stream/Stream<com/acme/Pet>`), or the type itself for a static call.
    pub receiver_type: &'call str,
    /// The method called.
    pub method: &'call str,
    /// One entry per argument; `None` for one of unknown type.
    pub arg_types: &'call [Option<&'call str>],
    /// The type the call's result must have where it is written (the parameter it is passed
    /// for: `Collector<Pet, ?, ?>` for `Collectors.toMap(..)` inside `pets.stream().collect(..)`),
    /// when known.
    pub expected: Option<&'call str>,
}

/// What follows [`hir::LAMBDA_ARG`] in an argument type the core hands an adapter, before the
/// type the lambda or method reference returns (`<lambda>->com/acme/Pet`).
pub const LAMBDA_RESULT: &str = "->";

/// What the core answers an adapter that finishes the type of an expression with what other
/// files declare ([`Adapter::finish_type`]).
///
/// A file is named by the number the core gives it; the adapter only hands numbers back.
pub trait TypeOracle {
    /// The signature ([`hir::signature_binding`]) of `member` of the workspace type that the
    /// type text `ty` names in the scope of `file`, with the file that declares the type
    /// (the signature is spelled in that file's scope). `None` when `ty` names no single
    /// workspace declaration there, or that declaration states no such signature.
    fn member_signature(&mut self, file: u32, ty: &str, member: &str) -> Option<(u32, String)>;

    /// The signature of the workspace callable that the call of `callee` at bytes
    /// `start..end` of the file being resolved surely runs: its [`hir::signature_binding`]
    /// `name()` followed by `part` (empty for what the call returns). `None` when the call
    /// site is unknown, runs no single workspace callable, or that callable states no such
    /// signature.
    fn call_signature(
        &mut self,
        start: u32,
        end: u32,
        callee: &str,
        part: &str,
    ) -> Option<CallSignature>;
}

/// A callable's signature, for [`TypeOracle::call_signature`].
#[derive(Debug, Clone, PartialEq, Eq)]
#[expect(
    clippy::exhaustive_structs,
    reason = "internal workspace data type constructed across uhdiff crates"
)]
pub struct CallSignature {
    /// The file that declares the callable: the signature is spelled in its scope.
    pub file: u32,
    /// The signature text.
    pub text: String,
    /// The callable's [`hir::Callable::owner_type`], as that file spells it.
    pub owner: Option<String>,
}

/// The type [`Adapter::finish_type`] arrives at.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FinishedType {
    /// A type named by `text` (as the adapter's extractor writes types) in the scope of
    /// the file numbered `file`.
    Named {
        /// The file whose scope `text` is written in.
        file: u32,
        /// The type text.
        text: String,
    },
    /// A type of the standard library, by the name [`Adapter::stdlib_type_module`] places.
    Library(String),
}

/// What [`Adapter::external_member_return`] answers for a value of a builtin type, whose
/// methods are the language's own (Python `str`, `bytes`, `dict`).
pub const BUILTIN_RETURN: &str = "<builtin>";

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

    /// The standard-library module that declares `ty`, a type the language makes available
    /// without an import (Rust prelude `"Vec"` -> `"alloc::vec"`, `"Option"` ->
    /// `"core::option"`), so its external boundary ids name the same module as when the type
    /// is imported (`ext::alloc::vec.Vec.push`). `None` (the default) for any other name.
    fn stdlib_type_module(&self, _ty: &str) -> Option<&'static str> {
        None
    }

    /// The module and name that declare the standard-library type `module`.`ty` when that is
    /// an alias another library module declares (Go `"os"` + `"FileInfo"` ->
    /// `("io/fs", "FileInfo")`, as `type FileInfo = fs.FileInfo`), so one type has one
    /// external boundary id and one set of member types, whichever name it is written by.
    /// `None` (the default) for a type declared where it is named.
    fn stdlib_type_alias(&self, _module: &str, _ty: &str) -> Option<(&'static str, &'static str)> {
        None
    }

    /// The type that calling `member` on a value of the external type `owner` (or the
    /// function `member` of the external module `owner`) returns, when the language's
    /// library fixes it whatever the value's type arguments are (Rust `"Vec"` + `"len"` ->
    /// `"usize"`, `"str"` + `"trim"` -> `"str"`, `"std::fs"` + `"read_to_string"` ->
    /// `"Result"`), so a chain through an external value stays typed. `slot` is the
    /// [`hir::BindingSource::CallReturn`] `return_index` asked for (0 for the call's value;
    /// the adapter's extractor defines the others). The result names a library type
    /// ([`Self::stdlib_type_module`] places it), or is `"Self"` for `owner` itself.
    /// `is_stdlib` says whether `owner` is the standard library's. `None` (the default):
    /// unknown, and the chain stops being typed there. The same question is asked for a
    /// field or package variable `member` read without a call (Go `"Request"` + `"URL"` ->
    /// `"net/url.URL"`, `"os"` + `"Stdout"` -> `"os.File"`). [`BUILTIN_RETURN`] says the
    /// value is of a builtin type whose methods are the language's own (Python `str`).
    fn external_member_return(
        &self,
        _is_stdlib: bool,
        _owner: &str,
        _member: &str,
        _slot: usize,
    ) -> Option<&'static str> {
        None
    }

    /// Whether a member of an external module that is read without a call may itself be a
    /// module, so a call on it is named by that path (Python `os.path.join` ->
    /// `ext::os.path.join`). `false` where a module's members are only functions, types,
    /// constants and variables (Go): a call on a package variable whose type the adapter does
    /// not know ([`Self::external_member_return`]) is then unresolved. Default `true`.
    fn external_module_members_are_namespaces(&self) -> bool {
        true
    }

    /// Whether calling a capitalized name constructs an instance of the class it names
    /// (Python `Path("a")`, `requests.Session()`), so a call on the result of such a call on
    /// an external module is a method of that class. `false` (the default) where capitalized
    /// names are also functions (Go's exported functions).
    fn capitalized_calls_construct(&self) -> bool {
        false
    }

    /// Whether the external base type `base` (the dotted import path a workspace type's
    /// supertype resolves to, or the supertype as written when it has none) has a method
    /// named `method`, declared or inherited, when the language's library fixes its whole
    /// method set: `Some(true)` it does (Java `java.util.TimerTask` + `cancel`), `Some(false)`
    /// it surely does not (`java.lang.Comparable` has only `compareTo` and `Object`'s), so a
    /// bare call of `method` in a subclass is not the base's. `None` (the default): unknown,
    /// the base may declare any name.
    fn external_base_member(&self, _base: &str, _method: &str) -> Option<bool> {
        None
    }

    /// Whether the standard-library boundary `target` (`alloc::vec.Vec.idx`: module, type and
    /// method, as an external id spells them after `ext::`) names a method the type surely
    /// does not have, from the adapter's data on its standard library. Such a call's
    /// receiver was typed wrongly, and naming the boundary would invent an API, so it is
    /// reported unresolved instead. Default `false`: unknown, any name may exist.
    fn lacks_stdlib_member(&self, _target: &str) -> bool {
        false
    }

    /// Whether a value the standard-library boundary `target` (module, type and method, as
    /// an external id spells them after `ext::`) hands back, when the type layer could not
    /// type it, is one that flowed into the call or its receiver rather than a value of the
    /// library's own making: the adapter's data describes the member in full, so all it
    /// leaves untyped is a type argument (Java `java.util.Optional.get` returns the `T` its
    /// receiver holds, `java.util.stream.Stream.map` a stream of what its function returns).
    /// A call on such a value is a call on a workspace value whenever a workspace type (or
    /// anything the core could not inspect) flowed in, so it is no step of an opaque
    /// external chain: it stays an unresolved call, or possibly a flowed-in type's method.
    /// Default `false`: unknown, the value is taken for the library's own.
    fn stdlib_result_is_input(&self, _target: &str) -> bool {
        false
    }

    /// Whether the library type `sub` is `base` or a subtype of it, from the adapter's data
    /// on its standard library: `Some(false)` only when that data holds the whole supertype
    /// chain of `sub` and `base` is not on it (Java `java.util.ArrayList` is a
    /// `java.util.List`, never a `java.lang.String`). Both are named by the dotted import
    /// path the type resolves to, or as written (type arguments are ignored). An empty `sub`
    /// asks about a workspace declaration that names no supertype at all: `Some(false)` when
    /// no such declaration is a `base` (in Java the root class is above it, and what an enum,
    /// a record or an annotation type is by itself, which stays unknown). An adapter that
    /// answers the empty `sub` at all says its language's subtyping is declared, so a type's
    /// members are those of its declared supertypes. `None` (the default): unknown.
    fn library_subtype(&self, _sub: &str, _base: &str) -> Option<bool> {
        None
    }

    /// The type, as the adapter writes types, of the member `step` (`get()`, `stream()`, a
    /// field name) of a library value of type `receiver_type` (its type arguments as
    /// declared, `java/util/Map<java/lang/String, com/acme/Pet>`), or of the library type
    /// itself for a static member; `owner` is the dotted path that type resolves to.
    /// `arg_types` holds one entry per argument of the call, as
    /// [`hir::CallSite::arg_types`] spells them (`None` when the call site is not known). Unlike
    /// [`Self::external_member_return`] the answer keeps what the type arguments say
    /// (`java/util/Optional<com/acme/Pet>` + `get()` -> `com/acme/Pet`). A library type in
    /// the answer is named by the path [`Self::is_stdlib_import`] accepts
    /// (`java.util.stream.Stream<com/acme/Pet>`), since no file need import it. `None` (the
    /// default): unknown.
    fn library_member_type(
        &self,
        _owner: &str,
        _receiver_type: &str,
        _step: &str,
        _arg_types: Option<&[Option<&str>]>,
    ) -> Option<String> {
        None
    }

    /// The declared type, as the adapter writes types, of the parameter that argument
    /// `arg_index` of the library call `call` is passed for, seen from the receiver's type
    /// arguments, the other arguments and the call's expected type: `Function<Pet, ?>` for
    /// the argument of `map(..)` on a `Stream<Pet>`. A type parameter nothing fixes is `?`.
    /// The core reads a lambda's parameter types off it ([`LambdaTarget::Functional`]) and
    /// hands it on as the expected type of a call written as that argument. `None` (the
    /// default) when the library's signatures are unknown or the overloads the call may bind
    /// to disagree.
    fn library_param_type(&self, _call: LibraryCall<'_>, _arg_index: usize) -> Option<String> {
        None
    }

    /// Evaluates the deferred type expression `expr` this adapter's extractor wrote into a
    /// [`hir::receiver_type_binding`] of the file numbered `file`: the type of the receiver
    /// of a call of `callee`, with every part another file declares looked up through
    /// `oracle`. `None` (the default) when the adapter writes no such expressions, or the
    /// type stays unknown.
    fn finish_type(
        &self,
        _expr: &str,
        _callee: &str,
        _file: u32,
        _oracle: &mut dyn TypeOracle,
    ) -> Option<FinishedType> {
        None
    }

    /// The implementation files the file at `rel_path` (repo-relative) is a declaration stub
    /// for, most likely first: a Python `x.pyi` for `x.py`, a TypeScript `x.d.ts` for
    /// `x.ts` / `x.js`. When the workspace holds one of them, the stub only describes it:
    /// its callables are no nodes of their own (the index hides them). Empty (the default)
    /// for a file that is no stub.
    fn declaration_stub_for(&self, _rel_path: &str) -> Vec<String> {
        Vec::new()
    }

    /// The type arguments a call infers for the type parameters `type_params` of a generic
    /// workspace callable, one per parameter in order: `pairs` holds, for each argument of
    /// known type, the declared type of the parameter it is passed for and the argument's
    /// type (spelled as [`LibraryCall`] spells argument types), so `("Supplier<T>",
    /// "<lambda>->com/acme/Pet")` binds `T` to `com/acme/Pet`. `None` for a parameter no
    /// argument fixes, or that two arguments fix differently (its type is then their least
    /// upper bound, which the adapter does not compute). The default infers nothing.
    fn infer_type_arguments(
        &self,
        type_params: &[&str],
        _pairs: &[(&str, &str)],
    ) -> Vec<Option<String>> {
        vec![None; type_params.len()]
    }

    /// The standard-library trait whose method `method` is when a workspace type has it only
    /// through a derive or a blanket impl the HIR cannot list (Rust `"default"` ->
    /// `"Default"`, `"to_string"` -> `"ToString"`), so its boundary names that trait
    /// ([`Self::stdlib_type_module`]) rather than whatever else the type implements. `None`
    /// (the default) for any other method.
    fn provided_method_trait(&self, _method: &str) -> Option<&'static str> {
        None
    }

    /// The standard-library type that gives every workspace enum the method `method` the HIR
    /// does not list (Java `"valueOf"` -> `"java.lang.Enum"`), and whether the method returns
    /// the enum itself (`Color.valueOf(s)` is a `Color`), so a call on its result resolves.
    /// `None` (the default) for any other method.
    fn enum_provided_method(&self, _method: &str) -> Option<(&'static str, bool)> {
        None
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

    /// Whether a bare name that nothing in the workspace declares, binds or imports names a
    /// global the language's runtime or a test framework provides (JS/TS `describe`, `it`,
    /// `expect`): a call of one runs external code no module can be named for, so it is the
    /// head of an opaque external chain, not an unresolved call. Languages whose every name
    /// is declared or imported return `false`.
    /// Default `false`.
    fn undeclared_bare_names_are_globals(&self) -> bool {
        false
    }

    /// Whether `name` is the runtime's global object (JS `window`, `globalThis`), whose
    /// properties are the global names themselves: a property of it is a runtime global or a
    /// value the workspace stored there, so a chain through one names no boundary
    /// (`window.Model.build()` is never `ext::window.Model.build`).
    /// Default `false`.
    fn is_global_object(&self, _name: &str) -> bool {
        false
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

    /// Whether a glob import of a workspace module (`from m import *`, `use m::*`) brings in
    /// the module's top-level name `name`. Python's leaves out `_private` names. Default:
    /// every (non-empty) name the module declares at top level.
    fn glob_import_exports(&self, name: &str) -> bool {
        !name.is_empty()
    }

    /// Whether an index into a value (`xs[0]`, `table[k]`, `load()[i]`) is typed only by what
    /// the value's declared type says it holds (Python `list[T]` -> `T`, `dict[K, V]` -> `V`,
    /// a class's `__getitem__`), and has no type when nothing says: never the container's
    /// own. `false` (the default) where a container type expression already resolves to its
    /// element type (Go `[]T`, `map[K]V`), so an indexed value keeps the type it resolved to.
    fn index_reads_declared_element(&self) -> bool {
        false
    }

    /// Whether `name` (as written, with or without the module the language declares it in:
    /// Python `Exception`, `builtins.dict`) is a builtin type that no import brings in: its
    /// methods are the language's own, so a call on a value of it, or through a subclass's
    /// `super()`, runs no workspace code and is no library boundary. Default `false`.
    fn is_builtin_type(&self, _name: &str) -> bool {
        false
    }

    /// Whether `method` is a method of some builtin type of the language (every method of
    /// Python's `str`, `dict`, `list`, exceptions, ..., their `__dunder__` protocol methods
    /// included), so a call of it on a receiver positively typed as a builtin value is the
    /// language's own. Unlike [`Self::is_builtin_method`], it is never asked about an untyped
    /// receiver, so it may list every such name. Default: [`Self::is_builtin_method`].
    fn is_builtin_type_method(&self, method: &str) -> bool {
        self.is_builtin_method(method)
    }

    /// Splits the module import `spec` (an [`hir::Import::path`] this adapter emitted) into
    /// the module that holds its last segment and that segment, where the language lets a
    /// module path name what its parent module binds as well as a submodule (Python
    /// `pkg.sub.engine` -> `("pkg.sub", "engine")`, `.engine` -> `(".", "engine")`: `engine`
    /// may be `pkg/sub/engine.py` or a name `pkg/sub/__init__.py` binds, such as
    /// `from . import impl as engine`). `None` (the default) where a module path names only
    /// modules, and for a path with no parent.
    fn module_member_spec(&self, _spec: &str) -> Option<(String, String)> {
        None
    }

    /// The external module and the type in it that the type text `written` names, given the
    /// import that binds the name `written` starts with: its `(path, symbol, alias)`, as in
    /// [`hir::Import`]. Lets a language name the type as its library declares it, never by a
    /// local alias, and keep a type named like its module (Python `import datetime as dt` +
    /// `dt.datetime` -> `("datetime", Some("datetime"))`, `from datetime import datetime as
    /// DateTime` + `DateTime` -> the same). `None` (the default) keeps the import's path and
    /// the written name.
    fn external_type_identity(
        &self,
        _written: &str,
        _import: (&str, Option<&str>, Option<&str>),
    ) -> Option<(String, Option<String>)> {
        None
    }

    /// The files, nearest first, whose top-level functions code in `file_path` names without
    /// importing them when it qualifies the name with `marker`, the qualifier this adapter's
    /// extractor writes for a name the language's tooling injects (a pytest fixture a test
    /// requests by parameter name is defined in the test's file or in a `conftest.py` of its
    /// directory or of one above it). The first listed file that defines the name wins.
    /// Default empty: nothing is injected by name, and `marker` is an ordinary qualifier.
    fn injected_definition_files(&self, _file_path: &str, _marker: &str) -> Vec<String> {
        Vec::new()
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

    /// Binding name prefix used by this adapter for injected definitions (such as Python
    /// [`crate::hir::FIXTURE_DEF_PREFIX`] for `@pytest.fixture` definitions) instead of
    /// matching every top-level function in [`Self::injected_definition_files`]. `None` (the
    /// default) matches ordinary top-level functions.
    fn injected_binding_prefix(&self) -> Option<&'static str> {
        None
    }

    /// Parameter count of the library functional interface `type_name`'s single abstract
    /// method (e.g. `1` for `java.util.function.Function<A, R>`, `2` for `BiFunction`), used
    /// to filter overloaded calls passed a lambda argument by arity. `None` (the default) when
    /// unknown or not a functional interface.
    fn library_functional_arity(&self, _type_name: &str) -> Option<usize> {
        None
    }

    /// External origin of a universal root-class method available on every untyped reference
    /// value (e.g. Java `"toString"` / `"hashCode"` / `"getClass"` ->
    /// `Some("java.lang.Object")`). Distinct from [`Self::provided_method_trait`], which
    /// covers traits and blanket impls on known workspace types. `None` (the default).
    fn universal_object_method_origin(&self, _method: &str) -> Option<&'static str> {
        None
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

    /// Returns the first registered adapter for one explicitly named file, judged by its file
    /// name alone: unlike [`Self::adapter_for`], the directories on the way to it (a Go
    /// `testdata/` or `_build/` directory, which workspace discovery skips) never reject it,
    /// and a file name an adapter skips by convention (Go's `_x.go`, `.x.go`) still selects
    /// the adapter that owns its extension.
    #[must_use]
    pub fn adapter_for_file(&self, path: &Path) -> Option<&dyn Adapter> {
        let name = path.file_name().map_or(path, Path::new);
        self.adapter_for(name).or_else(|| {
            let ext = name.extension()?;
            self.adapter_for(&Path::new("file").with_extension(ext))
        })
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
