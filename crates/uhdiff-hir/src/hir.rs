//! Language-agnostic High-level Intermediate Representation (HIR) for a single source file.

#![expect(
    clippy::exhaustive_enums,
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use serde::Serialize;

use crate::edge::PossibleReason;
use crate::parse::treesitter::Span;

/// All language-agnostic facts extracted from one source file.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct File {
    /// The file's declared package or module name, if any.
    pub package: Option<String>,
    /// All imports declared in the file.
    pub imports: Vec<Import>,
    /// All type declarations (structs, interfaces, aliases) in the file.
    pub types: Vec<TypeDecl>,
    /// All callables (functions and methods) declared in the file.
    pub callables: Vec<Callable>,
    /// All local and package-level variable bindings in the file.
    pub bindings: Vec<Binding>,
    /// All call sites found in the file.
    pub calls: Vec<CallSite>,
    /// Names that code generators emit for this file's declarations in other languages
    /// (a `.proto` file's messages, enums and services as seen from Java, Go, Python, ...).
    /// Empty for ordinary source files.
    pub generated: Vec<GeneratedName>,
    /// Places where a value of a concrete type is used as an interface type
    /// ([`ImplementsEvidence`]). Structural dispatch to an implementer is certain only with
    /// such evidence; without it the edge is possible (`dispatch-no-evidence`).
    pub implementations: Vec<ImplementsEvidence>,
    /// Nominal supertype declarations made away from the type they are on ([`TraitImpl`]).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub trait_impls: Vec<TraitImpl>,
    /// Trait names with an unconstrained blanket implementation (`impl<T> Trait for T {}`)
    /// declared in this file, resolved in this file's scope during indexing.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub unconstrained_blanket_traits: Vec<String>,
    /// `(stdlib_bound, trait_name)` pairs for blanket trait implementations bounded by a stdlib
    /// trait (e.g. `impl<T: Iterator> IterExt for T {}` -> `("Iterator", "IterExt")`).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub stdlib_blanket_traits: Vec<(String, String)>,
    /// Whether the file is an ES module (has an `import` or `export`): its top-level names
    /// are its own, and it sees another file's types only through an import. A TypeScript or
    /// JavaScript script (a global `.d.ts`) shares its names with every file.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub is_module: bool,
    /// The file's `mod` items ([`ModDecl`]): where a Rust `macro_rules!` is in textual scope.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub mod_decls: Vec<ModDecl>,
    /// The entries of the file's default-exported object literal, in source order
    /// ([`ExportMember`]): `export default { findKey, hasOwnProp: hasOwnProperty }`. A
    /// default import of the file reads its members (`utils.findKey()`). Empty when the file
    /// default-exports no object literal.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub default_export_members: Vec<ExportMember>,
    /// The names a glob import of this file brings in, when the file states them (Python's
    /// `__all__ = [...]`, a list or tuple of string literals, extended by `+=`,
    /// `.extend([...])` and `.append(...)`). Listed names are exported even when they start
    /// with `_`, and so are names the file only imports (a package `__init__.py` re-exporting
    /// `from .impl import f`). `None` when the file states no list or computes it, in which
    /// case the language default applies ([`crate::language::Adapter::glob_import_exports`]).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub glob_exports: Option<Vec<String>>,
}

/// One entry of a default-exported object literal ([`File::default_export_members`]).
///
/// A later entry with the same key replaces an earlier one, and a spread (`...utils`) may
/// replace any key before it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExportMember {
    /// The entry's key (`findKey`, `hasOwnProp`), or `None` for a spread or computed key,
    /// which may define any key.
    pub key: Option<String>,
    /// The identifier the entry's value names (`findKey` for the shorthand `findKey`,
    /// `hasOwnProperty` for `hasOwnProp: hasOwnProperty`), or `None` when the value is
    /// any other expression.
    pub value: Option<String>,
}

impl ExportMember {
    /// An entry `key: value`; `None` key for a spread or computed key, `None` value for a
    /// value that is not an identifier.
    #[must_use]
    pub const fn new(key: Option<String>, value: Option<String>) -> Self {
        Self { key, value }
    }
}

/// A Rust `mod name;` or `mod name { .. }` item.
///
/// A `macro_rules!` macro is in textual scope from its definition to the end of the module
/// that holds it, child modules declared after it included; it reaches the parent module only
/// through a `#[macro_use]` module. An out-of-line module's file is the adapter's
/// [`crate::language::Adapter::mod_file_candidates`] for `name`. An out-of-line `mod` inside
/// an inline one, or one with a `#[path]` attribute, is not recorded.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ModDecl {
    /// The module's name.
    pub name: String,
    /// Whether the module's body is in this file (`mod name { .. }`).
    pub inline: bool,
    /// Whether the module carries `#[macro_use]`: its macros stay in scope after it.
    pub macro_use: bool,
    /// Source span of the whole item (the body included, for an inline module).
    pub span: Span,
    /// The proto package (`"user.v1"`) whose prost/tonic code an inline module's body
    /// includes (`mod pb { tonic::include_proto!("user.v1"); }`, or
    /// `include!(concat!(env!("OUT_DIR"), "/user.v1.rs"))`): the generated names of that
    /// package are reachable as `<this module's path>::<name>`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub include_proto: Option<String>,
    /// Whether the module is compiled for tests only (`#[cfg(test)] mod name;`): everything
    /// in an out-of-line module's file, and in the files of the modules it declares, is
    /// test code.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub cfg_test: bool,
}

impl ModDecl {
    /// Creates a new [`ModDecl`].
    #[must_use]
    pub const fn new(name: String, inline: bool, macro_use: bool, span: Span) -> Self {
        Self {
            name,
            inline,
            macro_use,
            span,
            include_proto: None,
            cfg_test: false,
        }
    }

    /// Sets [`Self::cfg_test`].
    #[must_use]
    pub const fn with_cfg_test(mut self, cfg_test: bool) -> Self {
        self.cfg_test = cfg_test;
        self
    }

    /// Sets [`Self::include_proto`].
    #[must_use]
    pub fn with_include_proto(mut self, package: Option<String>) -> Self {
        self.include_proto = package;
        self
    }
}

/// An `impl Trait for Type` in a file that does not declare `Type`.
///
/// `Type` has `Trait` as a supertype, as an embedded [`Field`] of its declaration would say
/// (`impl ModeratePathCache for ExtendedFloat` in `cached.rs`, with
/// `ExtendedFloat` in `float.rs`).
///
/// Both names are type expressions resolved in this file's scope. The core adds the
/// supertype only when this file names each, by scope rather than a workspace-wide
/// fallback, as exactly one workspace type; blanket impls
/// (`impl<T: Bound> Trait for T`) and impls on foreign types are not recorded.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TraitImpl {
    /// The implementing type (e.g. `"ExtendedFloat"`, `"error.Error<(I, usize)>"`).
    pub owner: String,
    /// The implemented trait (e.g. `"ModeratePathCache"`).
    pub supertype: String,
    /// Source span of the trait in the impl header.
    pub span: Span,
}

impl TraitImpl {
    /// Creates a new [`TraitImpl`].
    #[must_use]
    pub const fn new(owner: String, supertype: String, span: Span) -> Self {
        Self {
            owner,
            supertype,
            span,
        }
    }
}

/// Evidence that a value of [`Self::type_name`] is used as [`Self::interface`].
///
/// Sources: Go's `var _ I = (*T)(nil)`, a typed initializer `var x I = &T{}`, or (when an
/// adapter tracks it) a return or argument. Both names are type expressions resolved in the
/// declaring file's scope.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ImplementsEvidence {
    /// The concrete type (e.g. `"Server"`; pointer and reference markers are ignored).
    pub type_name: String,
    /// The interface type the value is used as (e.g. `"io.Reader"`).
    pub interface: String,
}

impl ImplementsEvidence {
    /// Creates a new [`ImplementsEvidence`].
    #[must_use]
    pub const fn new(type_name: String, interface: String) -> Self {
        Self {
            type_name,
            interface,
        }
    }
}

/// One name a code generator emits, in a target language, for a type declared in this file
/// (e.g. protoc's Java class `com/acme/remote/v2/Digest` for the proto message
/// `Digest`).
///
/// A reference in a file of [`Self::language`] matches this entry only exactly, never by short
/// name:
/// - with [`Self::module`] `None`, when the referenced type path equals [`Self::name`]
///   (a fully qualified name: Java key `pkg/path/Outer$Inner`, C++ `pkg::Msg`, Swift
///   `Pkg_Msg`);
/// - with [`Self::module`] `Some(m)`, when the reference is `q.Name` (or `q::Name`) with `q`
///   an import of the referring file whose path (or path plus imported symbol, for
///   `from pkg import foo_pb2`) is `m`, or an unqualified name the import of `m` binds,
///   and `Name` equals [`Self::name`] (Go `remoteexecution.Digest`, Python
///   `remote_execution_pb2.Digest`).
///
/// Module paths compare with `.`, `::` and `/` treated alike; names with `$`, `::` and `.`
/// treated alike.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GeneratedName {
    /// Adapter id of the target language (`"java"`, `"go"`, `"python"`, `"cpp"`, ...).
    pub language: String,
    /// Import key a referring file uses for the generated module, or `None` when
    /// [`Self::name`] is fully qualified on its own.
    pub module: Option<String>,
    /// Generated type name (fully qualified when [`Self::module`] is `None`, else relative to
    /// the module).
    pub name: String,
    /// The [`TypeDecl::name`] in this file that the generated name stands for (a message,
    /// enum, or service).
    pub declared: String,
    /// Generated methods that invoke one of this file's rpcs (gRPC stub and service-base
    /// methods): `(generated method name, rpc callable name)`. The rpc is the callable of
    /// this file owned by [`Self::declared`] with that name.
    pub rpcs: Vec<(String, String)>,
    /// What the generated name is to the code that refers to it.
    pub role: GeneratedRole,
    /// What members of this name return, where the generator fixes it: `(member, shape)`,
    /// the shape in the [`GENERATED_SHAPE_GRAMMAR`]. The member [`GENERATED_SELF_MEMBER`]
    /// gives the shape of a value of this name itself (Go `Chat_ListServer` is a
    /// `grpc.ServerStreamingServer[Msg]`), [`GENERATED_CALL_MEMBER`] the result of calling
    /// the name (a [`GeneratedRole::Function`]). A member without an entry keeps the default
    /// (an accessor has its field's type, any other member the generated type itself).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub returns: Vec<(String, String)>,
    /// For a [`GeneratedRole::Registrar`], the 0-based position of the argument that is the
    /// service implementation (`1` in Go `RegisterFooServer(s, impl)`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub impl_arg: Option<u32>,
}

/// The grammar of a [`GeneratedName::returns`] shape: what a generated member returns.
///
/// ```text
/// shape  := slot (';' slot)*          one slot per return index (Go `(*Resp, error)`)
/// slot   := layer* target
/// layer  := '[' '?'? '!'? origin '|' type '|' yields ']'
/// yields := (member '+'? (',' member '+'?)*)?
/// target := ''  |  '~'  |  '=' proto-type  |  '@' generated-name
/// ```
///
/// A `layer` is a type of the generator's runtime library that wraps the rest of the slot
/// (`[google.golang.org/grpc|ServerStreamingClient|Recv+]=Msg`, `[!java.util|Iterator|next]=Msg`,
/// `!` marking the language's standard library): a call on the value is an external boundary
/// `ext::<origin>.<type>.<member>`, and the members listed in `yields` return the rest of the
/// slot (with `+`, their other return slots are builtins: Go `Recv() (*Msg, error)`). A layer marked
/// `?` is see-through: a member it does not yield is a member of the rest of the slot (a
/// Rust `Result<_, _>`, which `?` and `.await` peel without a call). The `target` is nothing
/// the workspace types (`''`: `void`, or a value the runtime owns), a builtin of the language
/// (`~`: Go `error`), a message or enum (`=`: proto type text, resolved in the `.proto`
/// file's scope), or a value of another generated name of the same file and language (`@`:
/// its last name segment, `@FooBlockingStub`).
pub const GENERATED_SHAPE_GRAMMAR: &str = "slot (';' slot)*";

/// Placeholder in a [`GeneratedName::module`] for the stem of the declaring file's name.
///
/// The stem is `user` for `proto/user.proto`; the adapter does not see it (Python's
/// `{stem}_pb2`). The index fills it in, and matches such a module by the trailing segments of an import
/// path (the generated module's directory need not be the `.proto` file's).
pub const GENERATED_STEM: &str = "{stem}";

/// Prefix of the [`GeneratedName::declared`] of a *module binding*.
///
/// A module binding is an entry of a build file (not of the `.proto` file) saying that the generated code of the proto file at the path
/// after the prefix, relative to the build file's directory, is imported as
/// [`GeneratedName::module`] in [`GeneratedName::language`] (a Bazel `go_proto_library`'s
/// `importpath`). Such an entry names no type; [`GeneratedName::name`] is empty.
pub const GENERATED_MODULE_BINDING: &str = "#proto:";

/// The [`GeneratedName::declared`] of a *repository binding*.
///
/// A repository binding is an entry of a Bazel root file (`MODULE.bazel`, `WORKSPACE`) saying that labels of the repository
/// [`GeneratedName::name`] (`@name//pkg:file`), written below that file's directory, name
/// files of the directory [`GeneratedName::module`], relative to the file's own (`""` for
/// the repository's names for itself: `module(name =, repo_name =)`, `workspace(name =)`;
/// a path for `local_path_override` and `local_repository`). Such an entry names no type.
pub const GENERATED_REPO_BINDING: &str = "#repo";

/// The [`GeneratedName::returns`] member naming the shape of a value of the name itself.
pub const GENERATED_SELF_MEMBER: &str = "#self";

/// The [`GeneratedName::returns`] member naming the result of calling the name itself.
pub const GENERATED_CALL_MEMBER: &str = "#call";

/// The suffix of the [`GeneratedName::returns`] member naming the shape of a member read
/// without being called.
///
/// For example `Get#value`: Python `stub.Get` is a `grpc.UnaryUnaryMultiCallable`,
/// with its own `future` and `with_call`). A generated method read without being called and
/// without such a shape has no known type.
pub const GENERATED_VALUE_SUFFIX: &str = "#value";

/// The part a [`GeneratedName`] plays for the code that refers to it.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum GeneratedRole {
    /// A message or enum, or a class that only holds other generated names (Java `FooGrpc`).
    #[default]
    Type,
    /// A gRPC client stub (Go `FooClient`, Java `FooBlockingStub`, Rust `FooClient`, C++
    /// `Stub`): a call of one of its [`GeneratedName::rpcs`] methods invokes the rpc.
    Client,
    /// A gRPC server base (Go `UnimplementedFooServer` / `UnsafeFooServer`, Java
    /// `FooImplBase` / `AsyncService`, Rust `foo_server::Foo`, C++ `Service`): a workspace
    /// type extending or embedding it implements the rpcs.
    Server,
    /// A gRPC server interface (Go `FooServer`): a workspace type implementing or
    /// embedding it implements the rpcs, and calls on a value of its type dispatch to the
    /// server implementations rather than over the wire.
    ServerInterface,
    /// A generated free function (Go `NewFooClient`): a call of it returns a value of
    /// [`GeneratedName::declared`]'s generated client.
    Function,
    /// A generated function that registers an implementation of
    /// [`GeneratedName::declared`] with a server (Go `RegisterFooServer(s, impl)`, Python
    /// `add_FooServicer_to_server(impl, server)`): the type of the argument at
    /// [`GeneratedName::impl_arg`] implements the service's rpcs.
    Registrar,
    /// A generated value that describes [`GeneratedName::declared`] to a generic
    /// registration call (Go `Foo_ServiceDesc` in `s.RegisterService(&pb.Foo_ServiceDesc,
    /// impl)`): the argument after it implements the service's rpcs.
    Descriptor,
}

impl GeneratedRole {
    /// Returns `true` when this role is a generated server base or server interface
    /// ([`Self::Server`] or [`Self::ServerInterface`]).
    #[must_use]
    pub const fn is_server_or_interface(self) -> bool {
        matches!(self, Self::Server | Self::ServerInterface)
    }
}

impl GeneratedName {
    /// Creates a [`GeneratedName`] with no rpc methods and the [`GeneratedRole::Type`] role.
    #[must_use]
    pub const fn new(
        language: String,
        module: Option<String>,
        name: String,
        declared: String,
    ) -> Self {
        Self {
            language,
            module,
            name,
            declared,
            rpcs: Vec::new(),
            role: GeneratedRole::Type,
            returns: Vec::new(),
            impl_arg: None,
        }
    }

    /// Attaches member result shapes ([`Self::returns`]).
    #[must_use]
    pub fn with_returns(mut self, returns: Vec<(String, String)>) -> Self {
        self.returns = returns;
        self
    }

    /// Makes the name a [`GeneratedRole::Registrar`] taking the implementation as argument
    /// `impl_arg`.
    #[must_use]
    pub const fn with_registrar(mut self, impl_arg: u32) -> Self {
        self.role = GeneratedRole::Registrar;
        self.impl_arg = Some(impl_arg);
        self
    }

    /// Attaches generated rpc methods (`(generated method, rpc name)`).
    #[must_use]
    pub fn with_rpcs(mut self, rpcs: Vec<(String, String)>) -> Self {
        self.rpcs = rpcs;
        self
    }

    /// Sets the [`GeneratedRole`].
    #[must_use]
    pub const fn with_role(mut self, role: GeneratedRole) -> Self {
        self.role = role;
        self
    }
}

/// An import statement extracted from a source file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Import {
    /// Raw imported package or module path (e.g. `"fmt"` or `"os.path"`).
    pub path: String,
    /// Optional imported symbol name (e.g. `"Path"` in `from pathlib import Path`).
    pub symbol: Option<String>,
    /// Optional local alias (e.g. `"f"` in `import f "fmt"`).
    pub alias: Option<String>,
    /// Whether this is a wildcard / glob import (e.g. `import com.acme.*` or `use foo::*`).
    pub is_glob: bool,
    /// Whether the import binds its name only inside its own module, so another module never
    /// reaches the name through it, by path or by glob: a Rust `use` without `pub`. `false`
    /// where the language re-exports every import (`from .a import B` in a Python package).
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub is_private: bool,
    /// Whether a type of the importing file's own package named like the import's alias takes
    /// precedence over the import: the name reached the file through an on-demand import or
    /// an implicit one (Java's `import java.util.*;` and `java.lang.*`, JLS 6.4.1), which a
    /// declaration of the package shadows. `false` for an import that binds its name
    /// outright (`import java.util.Optional;`).
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub yields_to_package: bool,
    /// Source span of the import specification.
    pub span: Span,
}

impl Import {
    /// Creates a new [`Import`].
    #[must_use]
    pub const fn new(
        path: String,
        symbol: Option<String>,
        alias: Option<String>,
        is_glob: bool,
        span: Span,
    ) -> Self {
        Self {
            path,
            symbol,
            alias,
            is_glob,
            is_private: false,
            yields_to_package: false,
            span,
        }
    }

    /// Marks the import as one a type of the importing file's own package shadows
    /// ([`Self::yields_to_package`]).
    #[must_use]
    pub const fn with_yielding(mut self, yields_to_package: bool) -> Self {
        self.yields_to_package = yields_to_package;
        self
    }

    /// Marks the import private to its module ([`Self::is_private`]).
    #[must_use]
    pub const fn with_private(mut self, is_private: bool) -> Self {
        self.is_private = is_private;
        self
    }
}

/// Kind of declared type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum TypeKind {
    /// A struct / record / message type.
    Struct,
    /// A class type (Java, Python, TypeScript, C++).
    Class,
    /// An interface / trait / protocol / service type.
    Interface,
    /// An enum / tagged union type.
    Enum,
    /// A type alias or named defined type (e.g. `type ID = string`).
    Alias,
}

impl TypeKind {
    /// Returns a short lowercase label for this type kind.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Struct => "struct",
            Self::Class => "class",
            Self::Interface => "interface",
            Self::Enum => "enum",
            Self::Alias => "alias",
        }
    }
}

/// A method signature declared on an interface or trait.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MethodSig {
    /// Method name (e.g. `"Run"`).
    pub name: String,
    /// Parameter type expressions in declaration order.
    pub param_types: Vec<String>,
    /// Return type expressions in declaration order (empty when unknown or void).
    pub return_types: Vec<String>,
}

impl MethodSig {
    /// Creates a new [`MethodSig`] without return types.
    #[must_use]
    pub const fn new(name: String, param_types: Vec<String>) -> Self {
        Self {
            name,
            param_types,
            return_types: Vec::new(),
        }
    }

    /// Attaches return type expressions (e.g. `["time.Time"]`) so calls made through
    /// this interface method produce a typed result for chaining.
    #[must_use]
    pub fn with_return_types(mut self, return_types: Vec<String>) -> Self {
        self.return_types = return_types;
        self
    }
}

/// A declared type (struct, interface, or alias) extracted from a source file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TypeDecl {
    /// Declared type name (e.g. `"Server"`).
    pub name: String,
    /// Whether this is a struct, class, interface, enum, or alias.
    pub kind: TypeKind,
    /// Generic type parameter names (e.g. `["T"]` for `type Set[T any] struct`).
    ///
    /// An entry may also carry its constraint after the name, separated by whitespace or
    /// `:` (e.g. `"T Item"` or `"T: Item"`); the core then types receivers of type `T`
    /// as the constraint.
    pub type_params: Vec<String>,
    /// Struct fields or embedded types (`name == None` for embedded types).
    pub fields: Vec<Field>,
    /// Method names required by an interface (empty for structs/aliases).
    pub methods: Vec<String>,
    /// Optional detailed method signatures for interface satisfaction precision.
    pub method_sigs: Vec<MethodSig>,
    /// Underlying target type text for aliases (e.g. `"string"` in `type ID = string`).
    pub alias_target: Option<String>,
    /// Source span covering the type specification.
    pub span: Span,
    /// Optional human-readable name for output (`"Outer.Inner"` for the key
    /// `"pkg/Outer$Inner"`). Lookups always use [`Self::name`]; node ids are unchanged.
    pub display_name: Option<String>,
    /// Enclosing namespace path when it differs per declaration within one file (C++
    /// `sample::level` for `level_enum` in a file whose package is `sample`). A qualifier in a
    /// reference (`level::level_enum`) may name any of its segments. Node ids are unchanged.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub namespace: Option<String>,
}

impl TypeDecl {
    /// Creates a new [`TypeDecl`].
    #[must_use]
    pub const fn new(
        name: String,
        kind: TypeKind,
        type_params: Vec<String>,
        fields: Vec<Field>,
        methods: Vec<String>,
        alias_target: Option<String>,
        span: Span,
    ) -> Self {
        Self {
            name,
            kind,
            type_params,
            fields,
            methods,
            method_sigs: Vec::new(),
            alias_target,
            span,
            display_name: None,
            namespace: None,
        }
    }

    /// Attaches the declaration's enclosing namespace path ([`Self::namespace`]).
    #[must_use]
    pub fn with_namespace(mut self, namespace: String) -> Self {
        self.namespace = Some(namespace);
        self
    }

    /// Attaches a display name used in output in place of the type key.
    #[must_use]
    pub fn with_display_name(mut self, display_name: String) -> Self {
        self.display_name = Some(display_name);
        self
    }

    /// Attaches detailed interface method signatures to this [`TypeDecl`].
    #[must_use]
    pub fn with_method_sigs(mut self, method_sigs: Vec<MethodSig>) -> Self {
        self.method_sigs = method_sigs;
        self
    }
}

/// Name of the marker [`Field`] of a transparent [`TypeKind::Alias`].
///
/// A transparent alias (Go `type ID = string`) denotes its target type itself, not a new type
/// defined from it (Go `type ID string`). The marker has an empty type. Type identity expands
/// such an alias before comparing; a defined type stays distinct.
pub const TRANSPARENT_ALIAS_FIELD: &str = "#alias";

/// Name prefix of the module-level [`Binding`] recording a global a file defines.
///
/// A property of the runtime's global object (TS/JS `window.Store = store`,
/// `globalThis.api = ..`, a UMD wrapper's `root.Model = factory()`): the binding
/// `globalThis.<name>` says that `<name>`, bare or through any global-object name, is a
/// workspace value from this file. Its source is a [`BindingSource::Alias`] naming the module-level value assigned, or
/// [`GLOBAL_OBJECT_MODULE`] when the value is the module's own exports (a UMD factory's
/// result). No identifier contains the `.`, so the binding never shadows a name.
pub const GLOBAL_OBJECT_BINDING_PREFIX: &str = "globalThis.";

/// The [`BindingSource::Alias`] target of a [`GLOBAL_OBJECT_BINDING_PREFIX`] binding whose
/// global is the declaring module's exports themselves.
pub const GLOBAL_OBJECT_MODULE: &str = "*";

/// Name prefix of a package-level [`Binding`] emitted when a function assigns to a package
/// variable (`X = rhs` or `pkg.X = rhs`).
pub const GO_PKG_VAR_SET_PREFIX: &str = "{set}";

/// Companion [`Binding`] name prefix emitted alongside [`GO_PKG_VAR_SET_PREFIX`] when the
/// assignment target is package-qualified (`pkg.X = rhs`), carrying the qualifier alias.
pub const GO_PKG_VAR_SET_IN_PREFIX: &str = "{set-in}";

/// Name prefix of marker [`Field`]s recording `Annotated[Base, Depends(...)]` / `Security(...)`
/// dependencies on a Python type alias.
pub const ANNOTATED_DEP_PREFIX: &str = "#dep:";

/// Name prefix of module- or class-scoped [`Binding`]s recording pytest fixture definitions.
pub const FIXTURE_DEF_PREFIX: &str = "__fixture_def__.";

/// A field or embedded type inside a struct or interface declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Field {
    /// Field name, or `None` for an embedded struct/interface.
    pub name: Option<String>,
    /// Raw type expression text (e.g. `"*Store"` or `"Base"`).
    pub type_name: String,
    /// Source span of the field declaration.
    pub span: Span,
    /// The value assigned to an unannotated field, when its type is that value's (e.g.
    /// `self.console = get_console()`, a [`BindingSource::CallReturn`] resolved in the
    /// declaring file); `type_name` is then empty.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<BindingSource>,
}

impl Field {
    /// Creates a new [`Field`].
    #[must_use]
    pub const fn new(name: Option<String>, type_name: String, span: Span) -> Self {
        Self {
            name,
            type_name,
            span,
            value: None,
        }
    }

    /// Creates a named field typed by the `value` assigned to it.
    #[must_use]
    pub const fn from_value(name: String, value: BindingSource, span: Span) -> Self {
        Self {
            name: Some(name),
            type_name: String::new(),
            span,
            value: Some(value),
        }
    }
}

/// Declared access level of a callable or type.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Visibility {
    /// Not tracked by the adapter (no restriction is applied).
    #[default]
    Unknown,
    /// Visible only inside its own file (Swift `private`/`fileprivate`).
    File,
    /// Visible only inside its own module (Swift `internal`, Java package-private, Rust
    /// `pub(crate)`); see [`crate::language::Adapter::file_module`].
    Module,
    /// Visible everywhere.
    Public,
}

/// Kind of callable declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum CallableKind {
    /// A free / top-level function.
    Function,
    /// A method bound to a receiver / owner type.
    Method,
    /// A constructor (Java, TypeScript, C++).
    Constructor,
    /// A macro definition (Rust `macro_rules!`), invoked only by sites marked
    /// [`CallSite::macro_invocation`]: macros and functions are separate namespaces.
    Macro,
}

/// A parameter in a callable signature.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Param {
    /// Parameter name, if named (Go allows unnamed parameters like `func(int)`).
    pub name: Option<String>,
    /// Raw parameter type text (e.g. `"*Server"` or `"...string"`).
    pub type_name: String,
    /// Every trait bound of a parameter typed by a type parameter, in source order, when it
    /// has several (`T: Read + Write` gives `["Read", "Write"]`; external bounds keep the
    /// adapter's external spelling). [`Self::type_name`] is the first; empty with one bound.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bounds: Vec<String>,
}

impl Param {
    /// Creates a new [`Param`].
    #[must_use]
    pub const fn new(name: Option<String>, type_name: String) -> Self {
        Self {
            name,
            type_name,
            bounds: Vec::new(),
        }
    }

    /// Sets [`Self::bounds`].
    #[must_use]
    pub fn with_bounds(mut self, bounds: Vec<String>) -> Self {
        self.bounds = bounds;
        self
    }
}

/// A callable declaration (function or method) extracted from a source file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent declaration flags, not a state machine"
)]
pub struct Callable {
    /// Declared name of the function or method.
    pub name: String,
    /// Whether this is a free function, method, or constructor.
    pub kind: CallableKind,
    /// Normalized owner type name for methods (e.g. `"Server"` for `func (s *Server) Start()`).
    pub owner_type: Option<String>,
    /// Generic type parameter names (e.g. `["T"]` for `func NewSet[T any]()`).
    ///
    /// An entry may also carry its constraint (`"T Item"` / `"T: Item"`), see
    /// [`TypeDecl::type_params`].
    pub type_params: Vec<String>,
    /// Parameter list in declaration order.
    pub params: Vec<Param>,
    /// Return type expressions in declaration order.
    pub return_types: Vec<String>,
    /// Whether this callable is inline test code (e.g. Rust `#[test]` or inside `#[cfg(test)]`).
    pub is_test: bool,
    /// Whether this callable is a computed property / accessor read as `obj.prop` (no parens).
    pub is_property: bool,
    /// Whether this is a static / class-level method (`static func`, `@staticmethod`,
    /// Java `static`). Statics are never dynamic-dispatch candidates.
    pub is_static: bool,
    /// Whether this method takes its receiver by value (`self` / `mut self` in Rust), so
    /// auto-deref (`&T` / `&mut T` via `Deref`) cannot dispatch to it.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub consumes_self: bool,
    /// Whether the owner type of a Rust `impl` is a reference (`impl Add for &V` vs
    /// `impl Add for V`), used by non-auto-ref operator dispatch while preserving auto-ref
    /// on ordinary method calls.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub owner_is_ref: bool,
    /// Whether this callable is exported over the C ABI (e.g. Rust `#[no_mangle]` /
    /// `#[export_name = "..."]`, Zig `export fn`), making it reachable by bare C/C++/Zig calls.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub is_c_exported: bool,
    /// Optional C-ABI symbol name when exported under a symbol different from [`Self::name`]
    /// (e.g. Rust `#[export_name = "sym"]`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub c_abi_export: Option<String>,
    /// Declared access level.
    pub visibility: Visibility,
    /// Whether the last parameter accepts any number of arguments (`...T`, `*args`, `T...`).
    pub is_variadic: bool,
    /// How many trailing parameters have default values (may be omitted at a call site).
    pub optional_params: u32,
    /// External argument labels per parameter (`None` entry = unlabelled, Swift `_`), when
    /// the language has call-site labels. `None` = the adapter does not track labels.
    pub param_labels: Option<Vec<Option<String>>>,
    /// Whether the declaration forbids overriding (Java/Swift `final`, C++ `final`): a call
    /// bound to it never dispatches to a subtype.
    pub is_final: bool,
    /// Whether a call bound to this method dispatches to subtype overrides: `Some(true)` for a
    /// C++ `virtual`/`override` member, `Some(false)` for a known non-virtual one, `None` for
    /// the language default ([`crate::language::Adapter::self_calls_dispatch_to_overrides`]).
    pub is_virtual: Option<bool>,
    /// Whether the declaration has a body. A bodyless method (an interface, abstract,
    /// protocol, trait or pure virtual requirement) is a declaration node: calls bound to it
    /// reach it, and it dispatches to the implementations in its subtypes.
    pub has_body: bool,
    /// Whether the bodyless declaration only states one signature of a sibling definition
    /// that runs instead (Python `@typing.overload`): neither a call target nor a node.
    pub is_overload_signature: bool,
    /// The trait or interface this method implements a member of, as written where the
    /// method is declared (`Offset` for `impl Offset for str`). The core uses it for an owner
    /// that is no workspace type: the method then overrides the trait's same-named member.
    pub implements: Option<String>,
    /// The values its `return` statements return, when one of them may be a function
    /// (Python `return inner`); empty when the adapter records none. A call through a local
    /// bound to a call of it reaches the function returned.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub returned_values: Vec<ReturnedValue>,
    /// Whether this is a synthetic *initializer callable*: no declaration in the source, it
    /// stands for code the runtime runs when a module, package or class is initialized, so
    /// that the calls in that code have a caller.
    ///
    /// # The initializer-callable convention
    ///
    /// Every call site and function reference an extractor records must have an enclosing
    /// callable. Code outside any function (a Go package-level `var x = New()`, the body of a
    /// func literal stored in a package var, Python module-level statements and
    /// `if __name__ == "__main__": main()`, Python class-body statements, Starlark BUILD
    /// targets and `.bzl` top-level calls, TS/JS module bodies, Java field initializers) is
    /// attributed to an initializer callable instead:
    ///
    /// - The module-level one is named [`MODULE_INIT`] (`module-init`, which is no identifier
    ///   in any language, so that no declaration of the file can share its name or its node
    ///   id): [`CallableKind::Function`], no owner,
    ///   [`Visibility::File`], `has_body = true`. It is emitted only when the file has at
    ///   least one module-level call site or function reference, and spans the first
    ///   through the last module-level statement that contains one. Bindings declared at
    ///   module level stay module-scoped (`enclosing_callable = None`); only call sites and
    ///   function references take the initializer as their enclosing callable.
    /// - A class-level one (Java `static_init` / `instance_init`) is a method of its class,
    ///   with the same visibility and span rules.
    ///
    /// The resolver never binds a call to an initializer by name (user code calling a
    /// function that happens to be named `static_init` does not reach it), never offers it
    /// as a same-named fallback candidate, and never treats it as an override or dispatch
    /// target. Only a call site marked [`CallSite::runs_initializer`] (Java's synthetic
    /// call from each constructor to its class's `instance_init`) reaches one.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub is_initializer: bool,
    /// The start line of a later definition that unconditionally rebinds this one's name in
    /// the same scope (Python `def f(): ...` followed by another `def f(): ...` in the same
    /// block, or in a block enclosing this one's), or `None` when nothing replaces it. The
    /// callable is still real code and still a node, but a name lookup never binds to it,
    /// except from a statement of the same scope that runs between the two definitions
    /// (a module-level call, attributed to the module initializer, written between them).
    /// Definitions in mutually exclusive arms (`if`/`else`, `try`/`except`) and decorated
    /// definitions (a decorator may register the function before the name is rebound:
    /// `@app.route`, `@f.register`, `@x.setter`) are never superseded.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub superseded_at: Option<u32>,
    /// Source span covering the entire declaration.
    pub span: Span,
}

/// Name of the module-level initializer callable ([`Callable::is_initializer`]).
///
/// The hyphen keeps it apart from every name a source file can declare: a user function
/// `module_init` is `m.py::module_init`, the initializer `m.py::module-init`.
pub const MODULE_INIT: &str = "module-init";

/// A value a `return` statement of a [`Callable`] returns.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ReturnedValue {
    /// The receiver or module path of a returned member (`self` in `self.handler`), or
    /// `None` for a bare name.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub qualifier: Option<String>,
    /// The name returned, written as a call site's callee would be (`inner`, `handler`),
    /// resolved like a function value at the `return`; `None` for any other value (a call
    /// result, a lambda, a literal), which may be a function the workspace does not declare.
    pub name: Option<String>,
    /// Tuple slot index when the `return` statement returns a tuple (`return f, g` records
    /// `f` at `Some(0)` and `g` at `Some(1)`). `None` for a single return value (slot 0).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub return_index: Option<u32>,
    /// Source span of the returned expression.
    pub span: Span,
}

impl ReturnedValue {
    /// Creates a new [`ReturnedValue`] for a bare name (or an unknown value).
    #[must_use]
    pub const fn new(name: Option<String>, span: Span) -> Self {
        Self {
            qualifier: None,
            name,
            return_index: None,
            span,
        }
    }

    /// Sets the receiver or module path of the returned member.
    #[must_use]
    pub fn with_qualifier(mut self, qualifier: Option<String>) -> Self {
        self.qualifier = qualifier;
        self
    }

    /// Sets the tuple slot index of this returned value.
    #[must_use]
    pub const fn with_return_index(mut self, return_index: Option<u32>) -> Self {
        self.return_index = return_index;
        self
    }
}

impl Callable {
    /// Creates a new non-test [`Callable`].
    #[must_use]
    pub const fn new(
        name: String,
        kind: CallableKind,
        owner_type: Option<String>,
        type_params: Vec<String>,
        params: Vec<Param>,
        return_types: Vec<String>,
        span: Span,
    ) -> Self {
        Self {
            name,
            kind,
            owner_type,
            type_params,
            params,
            return_types,
            is_test: false,
            is_property: false,
            is_static: false,
            consumes_self: false,
            owner_is_ref: false,
            is_c_exported: false,
            c_abi_export: None,
            visibility: Visibility::Unknown,
            is_variadic: false,
            optional_params: 0,
            param_labels: None,
            is_final: false,
            is_virtual: None,
            has_body: true,
            is_overload_signature: false,
            implements: None,
            returned_values: Vec::new(),
            is_initializer: false,
            superseded_at: None,
            span,
        }
    }

    /// Creates the module-level initializer callable `module_init` spanning `span`, following
    /// the convention documented on [`Self::is_initializer`].
    #[must_use]
    pub fn module_init(span: Span) -> Self {
        Self::new(
            MODULE_INIT.to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span,
        )
        .with_visibility(Visibility::File)
        .with_initializer(true)
    }

    /// Marks a synthetic initializer callable ([`Self::is_initializer`]).
    #[must_use]
    pub const fn with_initializer(mut self, is_initializer: bool) -> Self {
        self.is_initializer = is_initializer;
        self
    }

    /// Marks a method that consumes its receiver by value ([`Self::consumes_self`]).
    #[must_use]
    pub const fn with_consumes_self(mut self, consumes_self: bool) -> Self {
        self.consumes_self = consumes_self;
        self
    }

    /// Marks an `impl` method whose owner type is a reference ([`Self::owner_is_ref`]).
    #[must_use]
    pub const fn with_owner_is_ref(mut self, owner_is_ref: bool) -> Self {
        self.owner_is_ref = owner_is_ref;
        self
    }

    /// Marks a callable exported over the C ABI ([`Self::is_c_exported`]).
    #[must_use]
    pub const fn with_c_exported(mut self, is_c_exported: bool) -> Self {
        self.is_c_exported = is_c_exported;
        self
    }

    /// Sets the explicit C-ABI exported symbol name ([`Self::c_abi_export`]).
    #[must_use]
    pub fn with_c_abi_export(mut self, c_abi_export: Option<String>) -> Self {
        self.c_abi_export = c_abi_export;
        self
    }

    /// Marks a bodyless overload signature ([`Self::is_overload_signature`]).
    #[must_use]
    pub const fn with_overload_signature(mut self, is_overload_signature: bool) -> Self {
        self.is_overload_signature = is_overload_signature;
        self
    }

    /// Sets the trait or interface the method implements a member of ([`Self::implements`]).
    #[must_use]
    pub fn with_implements(mut self, implements: Option<String>) -> Self {
        self.implements = implements;
        self
    }

    /// Marks whether the declaration has a body (`false` for an abstract requirement).
    #[must_use]
    pub const fn with_body(mut self, has_body: bool) -> Self {
        self.has_body = has_body;
        self
    }

    /// Marks whether the declaration forbids overriding (`final`).
    #[must_use]
    pub const fn with_final(mut self, is_final: bool) -> Self {
        self.is_final = is_final;
        self
    }

    /// Records whether calls bound to this method dispatch to overrides (`None` = the
    /// language default).
    #[must_use]
    pub const fn with_virtual(mut self, is_virtual: Option<bool>) -> Self {
        self.is_virtual = is_virtual;
        self
    }

    /// Marks whether this callable is inline test code.
    #[must_use]
    pub const fn with_test(mut self, is_test: bool) -> Self {
        self.is_test = is_test;
        self
    }

    /// Records the arity shape: a variadic last parameter and the number of trailing
    /// parameters with defaults. Used to pick overloads by call-site argument count.
    #[must_use]
    pub const fn with_arity(mut self, is_variadic: bool, optional_params: u32) -> Self {
        self.is_variadic = is_variadic;
        self.optional_params = optional_params;
        self
    }

    /// Records the external argument label of each parameter (`None` entry = unlabelled).
    #[must_use]
    pub fn with_param_labels(mut self, labels: Vec<Option<String>>) -> Self {
        self.param_labels = Some(labels);
        self
    }

    /// Sets the declared access level.
    #[must_use]
    pub const fn with_visibility(mut self, visibility: Visibility) -> Self {
        self.visibility = visibility;
        self
    }

    /// Marks this callable as static / class-level.
    #[must_use]
    pub const fn with_static(mut self, is_static: bool) -> Self {
        self.is_static = is_static;
        self
    }

    /// Marks this callable as a computed property / accessor (`var x: T { get }`, `@property`).
    #[must_use]
    pub const fn with_property(mut self, is_property: bool) -> Self {
        self.is_property = is_property;
        self
    }
}

/// How a variable binding's type is determined.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BindingSource {
    /// Directly known type (explicit `var` type, receiver, param, composite literal, `new`/`make`, type assertion).
    ExplicitType {
        /// Raw type expression text (e.g. `"*Server"` or `"[]Item"`).
        type_name: String,
    },
    /// Return value from a call expression (e.g. `v, err := fetch()`).
    CallReturn {
        /// Raw call expression text (e.g. `"NewServer()"` or `"NewSet[int]()"`).
        expr: String,
        /// 0-based position in multi-return assignments.
        return_index: u32,
    },
    /// Value read from a field access expression (e.g. `st := s.store`).
    FieldAccess {
        /// Raw selector expression text (e.g. `"s.store"`).
        expr: String,
    },
    /// Element produced by iterating over a collection (e.g. `for _, item := range items`).
    CollectionElem {
        /// Raw collection expression text (e.g. `"items"`).
        collection: String,
    },
    /// Key produced by iterating over a collection (e.g. `for key := range table`): the map's
    /// key type; a slice index or string offset has no workspace type.
    CollectionKey {
        /// Raw collection expression text (e.g. `"table"`).
        collection: String,
    },
    /// Alias of another identifier (e.g. `x := y`).
    Alias {
        /// Referenced variable name (e.g. `"y"`).
        target: String,
    },
    /// Object/namespace formed by merging multiple sources in order (later sources override
    /// earlier ones, e.g. JS/TS `{ ..._schemas, ..._checks }`).
    Merged {
        /// Spread target expressions/identifiers in source order.
        targets: Vec<String>,
    },
    /// A function value, closure, or function-table reference (e.g. `fn := handleReq`).
    FunctionValue {
        /// Referenced callable name or `"<closure>"` for anonymous function literals.
        target: String,
    },
    /// A value or its fallback (Python `self.console = console or get_console()`): either
    /// one at run time. Certain only when both have the same type.
    OrFallback {
        /// Declared type of the first operand (`"Console"` for a `console: Console | None`
        /// parameter), or `None` when it has none.
        declared: Option<String>,
        /// The fallback the value takes when the first operand is falsy.
        fallback: Box<Self>,
    },
    /// A parameter of a lambda the adapter cannot type by itself (Java
    /// `getOptions().forEach(option -> ..)`), typed from the functional interface the lambda
    /// is passed as or declared as: the parameter `param_index` of its single abstract method.
    LambdaParam {
        /// Span of the call (a [`CallSite`] span) the lambda is argument `arg_index` of, or
        /// `None` when the lambda is the value of a declaration of type `declared`.
        #[serde(skip_serializing_if = "Option::is_none")]
        call: Option<Span>,
        /// 0-based position of the lambda among the call's arguments.
        arg_index: u32,
        /// 0-based position of the parameter within the lambda.
        param_index: u32,
        /// The declared functional interface type when the lambda is not a call argument
        /// (`BiFunction<OptionFormatter, Boolean, String>`).
        #[serde(skip_serializing_if = "Option::is_none")]
        declared: Option<String>,
    },
}

/// A local or package-level variable binding extracted from a source file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Binding {
    /// Bound variable name (e.g. `"srv"`).
    pub name: String,
    /// How this binding's type or target is determined.
    pub source: BindingSource,
    /// Index into [`File::callables`] for local bindings, or `None` for package-level globals.
    pub enclosing_callable: Option<usize>,
    /// Source span of the lexical scope where this binding is visible.
    pub scope_span: Span,
    /// Source span of the binding declaration itself.
    pub span: Span,
    /// Why a call through this binding only possibly reaches its target (`None` = it does
    /// whenever this binding is the one reaching the call).
    pub possible: Option<PossibleReason>,
    /// Spans of the branches that exclude this binding's (the other arms of the `if` it is
    /// bound in): code there never runs after it, so it never types a use there.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub exclusive_with: Vec<Span>,
    /// The conditional arm the binding is made in, when narrower than [`Self::scope_span`]
    /// (the `if`/`elif`/`else` branch, `try` body or `except` handler of a Python
    /// assignment): a use after the arm may see an earlier binding of the name instead (the
    /// arm did not run, or a sibling arm did), so the value is one of them. `None` for a
    /// binding every path to the rest of its scope makes.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub arm: Option<Span>,
    /// Every trait bound of the binding's type when it is a type parameter with several
    /// (`io: T` with `T: Read + Write` gives `["Read", "Write"]`), in source order; external
    /// bounds keep the adapter's external spelling. Empty with one bound.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub bounds: Vec<String>,
}

impl Binding {
    /// Creates a new [`Binding`].
    #[must_use]
    pub const fn new(
        name: String,
        source: BindingSource,
        enclosing_callable: Option<usize>,
        scope_span: Span,
        span: Span,
    ) -> Self {
        Self {
            name,
            source,
            enclosing_callable,
            scope_span,
            span,
            possible: None,
            exclusive_with: Vec::new(),
            arm: None,
            bounds: Vec::new(),
        }
    }

    /// Sets [`Self::possible`].
    #[must_use]
    pub const fn with_possible(mut self, possible: Option<PossibleReason>) -> Self {
        self.possible = possible;
        self
    }

    /// Sets [`Self::bounds`].
    #[must_use]
    pub fn with_bounds(mut self, bounds: Vec<String>) -> Self {
        self.bounds = bounds;
        self
    }
}

/// The [`CallSite::arg_types`] entry of a lambda or method reference argument: it passes
/// only to a functional interface parameter, and what it returns is bound under
/// [`lambda_result_binding`].
pub const LAMBDA_ARG: &str = "<lambda>";

/// The name of the [`Binding`]s that hold what the lambda or method reference passed as
/// argument `arg_index` of the call site at `call` returns.
///
/// There is one binding per returned expression (`x -> x.name()` has one, a block body one
/// per `return`), each typed by its [`BindingSource`] where the expression is written
/// ([`Binding::span`]). The name is one no source identifier can spell, so no lookup by name
/// ever finds it. An adapter that cannot type a returned expression binds it to the unknown
/// type `?`, so the returns never agree.
#[must_use]
pub fn lambda_result_binding(call: Span, arg_index: u32) -> String {
    format!("<lambda:{}:{}:{arg_index}>", call.start_byte, call.end_byte)
}

/// The name of the module-level [`Binding`] holding the *signature* of `member` of `owner`.
///
/// A signature is the declared type of a field (`member` is the field name, `Variant#0` for
/// an enum variant's payload), of what a function or method returns (`name()`), of the
/// parameters of the closure it takes as argument `i` (`name()i`), of a constant (`NAME`)
/// or of what a type alias names (`=`), written in full, type arguments included, in a
/// grammar only the adapter that emitted it reads
/// ([`crate::language::Adapter::finish_type`]). `owner` is the [`TypeDecl::name`] or
/// [`Callable::owner_type`] the member belongs to, `None` for a free function or a
/// module-level constant.
///
/// The other fields of the HIR keep one type per value; an adapter whose language needs the
/// whole generic type to follow a value through its library (`HashMap<K, Vec<T>>::get`)
/// states it here, where the core can hand it to the file that uses the declaration. Like
/// [`lambda_result_binding`], the name is one no source identifier can spell, so no lookup
/// by name ever finds it, and being module-level it is part of what a file exports: a
/// change to it re-resolves the files that read it.
#[must_use]
pub fn signature_binding(owner: Option<&str>, member: &str) -> String {
    owner.map_or_else(
        || format!("<sig:{member}>"),
        |ty| format!("<sig:{ty}.{member}>"),
    )
}

/// The name of the [`Binding`] holding the deferred receiver type of the method call `call`.
///
/// `call` is a [`CallSite::span`]; the binding's type is an expression only the whole
/// workspace can evaluate ([`crate::language::Adapter::finish_type`]): the adapter typed the
/// receiver as far as its own file goes and left what other files declare symbolic. The
/// core asks for it when the receiver chain itself has no type.
#[must_use]
pub fn receiver_type_binding(call: Span) -> String {
    format!("<recv:{}:{}>", call.start_byte, call.end_byte)
}

/// Contextual receiver of an implicit member expression passed as a call argument.
///
/// Used when the expected type is only known workspace-wide from the enclosing call's callee
/// parameter type (e.g. Swift `ArgumentDefinition(kind: .name(...))`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ContextualArg {
    /// Source span of the enclosing [`CallSite`].
    pub call_span: Span,
    /// 0-based position of this argument in the enclosing call.
    pub arg_index: u32,
    /// Whether the expression sits inside an array/collection literal passed as that argument
    /// (`foo([.bar()])`), so the enclosing parameter's collection element type is unwrapped.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub unwrap_element: bool,
}

impl ContextualArg {
    /// Creates a new [`ContextualArg`].
    #[must_use]
    pub const fn new(call_span: Span, arg_index: u32, unwrap_element: bool) -> Self {
        Self {
            call_span,
            arg_index,
            unwrap_element,
        }
    }
}

/// A call expression extracted from inside a callable or top-level scope.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent call-site flags, not a state machine"
)]
pub struct CallSite {
    /// Optional package qualifier or receiver text (e.g. `"fmt"` in `fmt.Println()`).
    pub qualifier: Option<String>,
    /// Name of the called function or method (e.g. `"Println"` in `fmt.Println()`).
    pub callee: String,
    /// Explicit generic type arguments at the call site (e.g. `["int"]` in `NewSet[int]()`).
    pub type_args: Vec<String>,
    /// Bare identifier arguments that may reference higher-order callback functions.
    pub callback_args: Vec<String>,
    /// Index into [`File::callables`] for the enclosing function, if any.
    pub enclosing_callable: Option<usize>,
    /// Whether this site is a member read without a call (`obj.prop`), not `obj.prop()`.
    ///
    /// Such sites only link to callables marked [`Callable::is_property`]; when nothing
    /// matches they are dropped silently (a plain field read is not a call).
    pub is_property_access: bool,
    /// Number of arguments at the call site, when the adapter counted them. A spread /
    /// splat argument (`f(*xs)`, `f(xs...)`) should leave this `None`.
    pub arg_count: Option<u32>,
    /// Whether `qualifier` is a path (`module::f()`, `Type::new()`, C++ `ns::f()`), never a
    /// value: a local variable of the same name does not shadow it.
    pub qualifier_is_path: bool,
    /// Argument labels in call order (`None` entry = positional), when the language has
    /// call-site labels (`f(x, at: 1)` -> `[None, Some("at")]`).
    pub arg_labels: Option<Vec<Option<String>>>,
    /// Inferred argument type expressions in call order (`None` = unknown), used to narrow
    /// same-arity overloads (e.g. Java `write(int)` vs `write(byte[])`).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub arg_types: Vec<Option<String>>,
    /// Whether the call names its target statically and never dispatches to overrides
    /// (Python `super().m()` and `Base.m(self)`, Java `super.m()`, C++ `Base::m()`).
    pub non_virtual: bool,
    /// For an unqualified call bound to an implicit `this` inside a nested class, the classes
    /// lexically enclosing it, innermost first (Java `Outer` for a bare `m()` in an anonymous
    /// class): one of them runs the call when the receiver's own type has no such method.
    pub outer_receivers: Vec<String>,
    /// Whether the site is a macro invocation (Rust `name!(..)`): it runs a
    /// [`CallableKind::Macro`] callable, never a function of the same name.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub macro_invocation: bool,
    /// Whether the site constructs the class `this` holds in a static method (TS/JS
    /// `new this()`). The callee names the method's own class. A subclass through which
    /// the static method is called (`Sub.create()`) constructs itself instead.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub constructs_this_class: bool,
    /// Whether the site names a function or method as a value without calling it (Go
    /// `time.AfterFunc(d, w.tick)`, `Args: NoArgs`, `cb = pkg.F`). It is resolved like a
    /// call, but links only to a workspace callable the name resolves to; a stored field, an
    /// external value or a name that resolves to nothing is dropped silently (no external
    /// node, no unresolved count), and so is a name match found only by fallback.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub function_reference: bool,
    /// Whether the site is an extractor-synthesized call that runs an initializer callable
    /// ([`Callable::is_initializer`]), such as Java's call from each constructor to its
    /// class's `instance_init`. Only such a site reaches an initializer.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub runs_initializer: bool,
    /// Enclosing call argument that provides the receiver type for an implicit member call
    /// (`.foo(...)`) whose contextual type is only known workspace-wide.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contextual_arg: Option<ContextualArg>,
    /// The trait a fully qualified call names (Rust `<Page as Render>::render(p)` ->
    /// `Render`), as written: of the qualifier type's methods called `callee`, only the
    /// one implementing that trait runs, never an inherent method of the same name.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via_trait: Option<String>,
    /// Whether the receiver / LHS operand at an operator call site is known to be a reference
    /// (`Some(true)`), a value (`Some(false)`), or unknown (`None`), used to select
    /// non-auto-ref operator implementations (`impl Add for &V` vs `impl Add for V`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub receiver_is_ref: Option<bool>,
    /// Whether the call syntax forces a field/function-value read rather than a method call
    /// (e.g. Rust `(self.run)(x)`), so resolution checks fields before inherent methods.
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub is_field_call: bool,
    /// Source span of the call expression.
    pub span: Span,
}

impl CallSite {
    /// Creates a new [`CallSite`].
    #[must_use]
    pub const fn new(
        callee: String,
        qualifier: Option<String>,
        type_args: Vec<String>,
        enclosing_callable: Option<usize>,
        span: Span,
    ) -> Self {
        Self {
            qualifier,
            callee,
            type_args,
            callback_args: Vec::new(),
            enclosing_callable,
            is_property_access: false,
            arg_count: None,
            qualifier_is_path: false,
            arg_labels: None,
            arg_types: Vec::new(),
            non_virtual: false,
            outer_receivers: Vec::new(),
            macro_invocation: false,
            constructs_this_class: false,
            function_reference: false,
            runs_initializer: false,
            contextual_arg: None,
            via_trait: None,
            receiver_is_ref: None,
            is_field_call: false,
            span,
        }
    }

    /// Records the trait a fully qualified call names ([`Self::via_trait`]).
    #[must_use]
    pub fn with_via_trait(mut self, via_trait: Option<String>) -> Self {
        self.via_trait = via_trait;
        self
    }

    /// Records whether the operator receiver / LHS operand is a reference
    /// ([`Self::receiver_is_ref`]).
    #[must_use]
    pub const fn with_receiver_is_ref(mut self, receiver_is_ref: Option<bool>) -> Self {
        self.receiver_is_ref = receiver_is_ref;
        self
    }

    /// Marks the site as a parenthesized field call ([`Self::is_field_call`]).
    #[must_use]
    pub const fn with_field_call(mut self, is_field_call: bool) -> Self {
        self.is_field_call = is_field_call;
        self
    }

    /// Marks the site as a synthesized call running an initializer
    /// ([`Self::runs_initializer`]).
    #[must_use]
    pub const fn with_runs_initializer(mut self, runs_initializer: bool) -> Self {
        self.runs_initializer = runs_initializer;
        self
    }

    /// Records the enclosing call argument that provides this implicit member call's receiver
    /// type ([`Self::contextual_arg`]).
    #[must_use]
    pub const fn with_contextual_arg(mut self, contextual_arg: ContextualArg) -> Self {
        self.contextual_arg = Some(contextual_arg);
        self
    }

    /// Marks the site as a function value that is not called ([`Self::function_reference`]).
    #[must_use]
    pub const fn with_function_reference(mut self, function_reference: bool) -> Self {
        self.function_reference = function_reference;
        self
    }

    /// Marks the site as `new this()` in a static method ([`Self::constructs_this_class`]).
    #[must_use]
    pub const fn with_constructs_this_class(mut self, constructs_this_class: bool) -> Self {
        self.constructs_this_class = constructs_this_class;
        self
    }

    /// Marks the site as a macro invocation ([`Self::macro_invocation`]).
    #[must_use]
    pub const fn with_macro_invocation(mut self, macro_invocation: bool) -> Self {
        self.macro_invocation = macro_invocation;
        self
    }

    /// Marks the call as statically bound: it reaches its target but no override.
    #[must_use]
    pub const fn with_non_virtual(mut self, non_virtual: bool) -> Self {
        self.non_virtual = non_virtual;
        self
    }

    /// Marks the qualifier as a `::` path rather than a value expression.
    #[must_use]
    pub const fn with_path_qualifier(mut self, qualifier_is_path: bool) -> Self {
        self.qualifier_is_path = qualifier_is_path;
        self
    }

    /// Records the argument labels at this call site (also sets the argument count).
    #[must_use]
    pub fn with_arg_labels(mut self, labels: Vec<Option<String>>) -> Self {
        self.arg_count = u32::try_from(labels.len()).ok();
        self.arg_labels = Some(labels);
        self
    }

    /// Records the inferred argument types at this call site (`None` for unknown arguments).
    #[must_use]
    pub fn with_arg_types(mut self, arg_types: Vec<Option<String>>) -> Self {
        self.arg_types = arg_types;
        self
    }

    /// Records the number of arguments passed at this call site.
    #[must_use]
    pub const fn with_arg_count(mut self, arg_count: u32) -> Self {
        self.arg_count = Some(arg_count);
        self
    }

    /// Marks this site as a member read without a call (`obj.prop`).
    #[must_use]
    pub const fn with_property_access(mut self, is_property_access: bool) -> Self {
        self.is_property_access = is_property_access;
        self
    }

    /// Attaches potential callback-function identifier arguments to this call site.
    #[must_use]
    pub fn with_callback_args(mut self, callback_args: Vec<String>) -> Self {
        self.callback_args = callback_args;
        self
    }
}
