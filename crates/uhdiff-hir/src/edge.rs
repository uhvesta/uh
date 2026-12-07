//! Shared graph edge classification, confidence, external boundary, and unresolved-call types.

#![expect(
    clippy::exhaustive_enums,
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use serde::Serialize;

/// Edge dispatch / relationship kind in call DAGs, type DAGs, and diff DAGs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DispatchKind {
    /// Static/direct call to a concrete function or method.
    Direct,
    /// Interface / trait / virtual dynamic dispatch from a caller to implementing concrete
    /// types, when the bound declaration is not a workspace node (a third-party interface),
    /// or when the receiver, a subinterface of it, admits only some of its implementations.
    DynamicDispatch,
    /// A call statically bound past overrides (`super.m()`, `Base.m(self)`): only the named
    /// method runs. It is left out of SCCs, since the named method's override edges lead back
    /// to the caller (`Sub.m` calling `super.m()`) without the caller ever running again.
    NonVirtual,
    /// Not a call: an overridable method or bodyless declaration to an override or
    /// implementation that a call bound to it may run instead. Calls reach the declaration,
    /// and the declaration reaches its implementations.
    Override,
    /// Synthesized transitive bridge edge across unchanged intermediates in diff mode.
    Bridge,
    /// Type DAG: struct/class field references another type.
    StructField,
    /// Type DAG: struct/class embeds or extends another type.
    Embeds,
    /// Type DAG: struct/class implements an interface/trait.
    Implements,
    /// Type DAG: type alias points to its underlying target type.
    TypeAlias,
    /// Call through generated code: a gRPC stub method to the proto rpc it invokes, or a
    /// proto rpc to the workspace server method implementing it.
    Generated,
    /// Indirect function-value reference: callback argument, higher-order function value,
    /// handler registration, or vtable/dispatch-table entry.
    FunctionRef,
}

/// Whether an external boundary is standard library or third-party dependency.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ExternalKind {
    /// Language standard library package (e.g. Go `fmt`, Rust `std`).
    Stdlib,
    /// Third-party / external dependency not inside the workspace.
    Dependency,
    /// Abstract workspace interface method with no workspace implementation
    /// (`ext::iface::<file>::<Iface>.<method>`).
    Interface,
    /// Generated member of a workspace declaration seen through a code generator (a proto
    /// message accessor or builder method: `ext::generated::<proto type>.<member>`).
    Generated,
}

/// Whether an edge is proven or only a candidate the resolver could not rule out.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Confidence {
    /// The call provably reaches the target.
    #[default]
    Certain,
    /// The call may reach the target ([`PossibleReason`] says why it is not proven).
    Possible,
}

impl Confidence {
    /// Whether this is [`Confidence::Certain`] (omitted from JSON output).
    #[must_use]
    pub const fn is_certain(&self) -> bool {
        matches!(self, Self::Certain)
    }
}

/// Why an edge is [`Confidence::Possible`] rather than certain.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum PossibleReason {
    /// Several overloads fit the call and none is preferred.
    AmbiguousOverload,
    /// An interface implementer with no evidence that the receiver can hold it.
    DispatchNoEvidence,
    /// The target was found by name outside the call's scope (unique global or same dir).
    FallbackNameMatch,
    /// The target is declared in a header whose include did not resolve.
    UnresolvedInclude,
    /// Several definitions share the target's owner, name and signature (alternative
    /// platform or `ImportError` branches, comptime alternatives); which one runs is not known.
    AlternativeDefinition,
    /// Called through a function value that may be reassigned: a package-level one, or one
    /// of several bindings reaching the call.
    ReassignableBinding,
    /// Called through a function wrapped by a non-marker decorator; the wrapper may or may not
    /// invoke the body.
    DecoratorWrapped,
    /// A bare call bound to an enclosing class's method, which a method of the same name on
    /// a supertype of the inner class the workspace cannot list would shadow.
    ExternalShadowing,
    /// A receiver annotated as a union of types (`A | B`) whose members reach different
    /// targets; which member the value holds is not known.
    UnionMember,
    /// The receiver is a value external code returned, whose type nothing supplies, and a
    /// workspace type that went into that code declares the called method.
    ///
    /// The type went in as a call argument, a type argument or class literal, or a type
    /// argument of the declared type the value was reached through:
    /// `verify(repo).findByName()`, `page.getContent().get(0).feed()` for a `Page<Pet>`.
    /// Whether the external code hands that type back is not known.
    ExternalPassthrough,
}

/// A chain of member calls on a value external code produced, whose type nothing supplies.
///
/// Neither the workspace nor the language adapter's tables type the value
/// (`assertThat(x).isEqualTo(y).isNotNull()`, `logger := klog.FromContext(ctx);
/// logger.Info(..)`).
/// Such a call runs library code on a library object: it is not an unresolved workspace call,
/// and no boundary id can name it (the receiver's type is unknown). The call that produced the
/// value keeps its own boundary edge ([`Self::head`]). A call on such a value that a workspace
/// type flowed into gets a [`PossibleReason::ExternalPassthrough`] edge instead of an entry
/// here.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct OpaqueChain {
    /// Relative path of the file containing the chain.
    pub file: String,
    /// 1-based line number of the chain's calls.
    pub line: u32,
    /// The chain's longest call expression, as an unresolved call's is written.
    pub expression: String,
    /// The last known step the opaque value came from: the boundary id of the external call
    /// that returned it (`ext::com.google.common.truth.Truth.assertThat`), or of the external
    /// field or package variable it was read from (`ext::os.Stdout`).
    pub head: String,
    /// Whether [`Self::head`] is standard-library code ([`ExternalKind::Stdlib`]: the adapter's
    /// return-type table has a gap there) or third-party code ([`ExternalKind::Dependency`]).
    pub kind: ExternalKind,
    /// Number of call sites on the opaque value the entry stands for (the chain's steps after
    /// [`Self::head`]).
    pub calls: u32,
}

/// A call site that could not be resolved to either an internal callable or an external boundary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UnresolvedCall {
    /// Relative path of the file containing the call.
    pub file: String,
    /// 1-based line number of the call.
    pub line: u32,
    /// Raw call expression text.
    pub expression: String,
    /// Human-readable reason why resolution failed.
    pub reason: String,
}
