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
        }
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
}

impl GeneratedName {
    /// Creates a [`GeneratedName`] with no rpc methods.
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
        }
    }

    /// Attaches generated rpc methods (`(generated method, rpc name)`).
    #[must_use]
    pub fn with_rpcs(mut self, rpcs: Vec<(String, String)>) -> Self {
        self.rpcs = rpcs;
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
            span,
        }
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
    /// Source span covering the entire declaration.
    pub span: Span,
}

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
            span,
        }
    }

    /// Marks a method that consumes its receiver by value ([`Self::consumes_self`]).
    #[must_use]
    pub const fn with_consumes_self(mut self, consumes_self: bool) -> Self {
        self.consumes_self = consumes_self;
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
    /// Enclosing call argument that provides the receiver type for an implicit member call
    /// (`.foo(...)`) whose contextual type is only known workspace-wide.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub contextual_arg: Option<ContextualArg>,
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
            contextual_arg: None,
            span,
        }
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
