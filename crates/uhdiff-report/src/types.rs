//! Serializable output report types for the condensed call DAG.

#![expect(
    clippy::exhaustive_enums,
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use alloc::borrow::Cow;

use serde::Serialize;

use uhdiff_hir::edge::{
    Confidence, DispatchKind, ExternalKind, OpaqueChain, PossibleReason, UnresolvedCall,
};
use uhdiff_hir::hir::TypeKind;
use uhdiff_hir::parse::discover::SkippedSource;

/// Kind of node in the condensed DAG.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DagNodeKind {
    /// A single workspace callable.
    Callable,
    /// Two or more mutually recursive callables condensed into one SCC node.
    RecursiveGroup,
    /// A bodyless method declaration (interface, abstract, protocol or trait requirement):
    /// calls bound to it reach it, and its `override` edges reach the implementations.
    Declaration,
}

/// Serde helper: skips a `false` flag.
#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde skip_serializing_if passes the field by reference"
)]
const fn is_false(flag: &bool) -> bool {
    !*flag
}

/// Packs a type graph node's [`TypeKind`] into 3 bits for the binary and cache encodings
/// (`0` when absent, else `1..=5`).
#[must_use]
pub const fn type_kind_code(kind: Option<TypeKind>) -> u8 {
    match kind {
        None => 0,
        Some(TypeKind::Struct) => 1,
        Some(TypeKind::Class) => 2,
        Some(TypeKind::Interface) => 3,
        Some(TypeKind::Enum) => 4,
        Some(TypeKind::Alias) => 5,
    }
}

/// Unpacks [`type_kind_code`] from the low 3 bits of `bits`.
#[must_use]
pub const fn type_kind_from_code(bits: u8) -> Option<TypeKind> {
    match bits & 0b111 {
        1 => Some(TypeKind::Struct),
        2 => Some(TypeKind::Class),
        3 => Some(TypeKind::Interface),
        4 => Some(TypeKind::Enum),
        5 => Some(TypeKind::Alias),
        _ => None,
    }
}

/// One member of a recursive group, located on its own (see [`DagNode::member_spans`]).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DagMember {
    /// The member's qualified name (as listed in [`DagNode::members`]).
    pub id: String,
    /// [`DagNodeKind::Callable`] or [`DagNodeKind::Declaration`].
    pub kind: DagNodeKind,
    /// The member's file relative path.
    pub file: String,
    /// The member's 1-based start line.
    pub start_line: u32,
    /// The member's 1-based end line.
    pub end_line: u32,
    /// Whether the member is a synthetic initializer (omitted if `false`).
    #[serde(skip_serializing_if = "is_false")]
    pub is_initializer: bool,
    /// What kind of type a member of a type group declares (omitted on the call graph).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub type_kind: Option<TypeKind>,
}

/// A single node in [`DagReport::nodes`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DagNode {
    /// Stable unique node identifier (qualified name, or `"scc::<representative member>"`).
    pub id: String,
    /// Single callable or recursive SCC group.
    pub kind: DagNodeKind,
    /// Short display name.
    pub name: String,
    /// Qualified display name.
    pub qualified_name: String,
    /// Declaring file relative path (a group's representative member's file).
    pub file: String,
    /// 1-based start line (a group's representative member's).
    pub start_line: u32,
    /// 1-based end line (a group's representative member's).
    pub end_line: u32,
    /// Bottom-up topological layer (`0` for leaves, `1 + max(callee.topo_layer)` for callers).
    pub topo_layer: u32,
    /// Whether this node represents test code (from a test file or inline test block).
    pub is_test: bool,
    /// Whether this node was modified in the active diff (`--base`/`--head` or `--diff`).
    pub changed: bool,
    /// Member qualified names (1 element for `Callable`, >= 2 for `RecursiveGroup`).
    pub members: Vec<String>,
    /// Whether this node is a synthetic initializer: module, package or class initialization
    /// code whose span runs from its first to its last statement (omitted if `false`).
    #[serde(skip_serializing_if = "is_false")]
    pub is_initializer: bool,
    /// Every member of a `RecursiveGroup` with its own file, lines and kind, in [`Self::members`]
    /// order (omitted, and empty, for single-callable nodes).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub member_spans: Vec<DagMember>,
    /// What kind of type a node of the type graph (`--layer types`/`both`) declares: `struct`,
    /// `class`, `interface`, `enum` or `alias` (omitted on the call graph, and on type groups).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub type_kind: Option<TypeKind>,
}

/// A directed edge in [`DagReport::edges`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DagEdge {
    /// Caller node ID.
    pub from: String,
    /// Callee node ID (either a workspace node or an external boundary ID).
    pub to: String,
    /// Direct or dynamic dispatch.
    pub dispatch: DispatchKind,
    /// Sorted, deduplicated 1-based call-site line numbers.
    pub call_lines: Vec<u32>,
    /// Certain unless every call site behind the edge is only possible (omitted if certain).
    #[serde(skip_serializing_if = "Confidence::is_certain")]
    pub confidence: Confidence,
    /// Why a possible edge is not certain (omitted if certain).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<PossibleReason>,
    /// The calling member when `from` is a multi-member SCC (omitted otherwise).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from_member: Option<String>,
    /// The called member when `to` is a multi-member SCC (omitted otherwise).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub to_member: Option<String>,
}

impl DagEdge {
    /// A certain edge.
    #[must_use]
    pub const fn new(
        from: String,
        to: String,
        dispatch: DispatchKind,
        call_lines: Vec<u32>,
    ) -> Self {
        Self {
            from,
            to,
            dispatch,
            call_lines,
            confidence: Confidence::Certain,
            reason: None,
            from_member: None,
            to_member: None,
        }
    }

    /// Names the members behind an edge into or out of an SCC (`None` for a lone callable).
    #[must_use]
    pub fn with_members(mut self, from_member: Option<String>, to_member: Option<String>) -> Self {
        self.from_member = from_member;
        self.to_member = to_member;
        self
    }

    /// Marks the edge possible for `reason` (`None` keeps it certain).
    #[must_use]
    pub const fn with_possible(mut self, reason: Option<PossibleReason>) -> Self {
        if let Some(why) = reason {
            self.confidence = Confidence::Possible;
            self.reason = Some(why);
        }
        self
    }
}

/// An external boundary leaf node (`topo_layer = 0`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ExternalBoundary {
    /// Stable external boundary node ID (e.g. `"ext::fmt.Println"`).
    pub id: String,
    /// Stdlib or third-party.
    pub kind: ExternalKind,
    /// Package or library origin (e.g. `"fmt"`).
    pub origin: String,
    /// Target symbol expression (e.g. `"fmt.Println"`).
    pub target: String,
    /// Always `0` (leaf layer).
    pub topo_layer: u32,
}

/// Summary counters for a [`DagReport`].
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct DagStats {
    /// Number of files indexed.
    pub files_indexed: usize,
    /// Number of callables indexed.
    pub callables: usize,
    /// Number of condensed DAG edges.
    pub edges: usize,
    /// Number of unresolved internal calls.
    pub unresolved: usize,
    /// Number of call sites on values third-party code produced, whose type is unknown
    /// ([`Dag::opaque_external_chains`] entries of kind `dependency`, each counted with its
    /// `calls`). Not part of [`Self::unresolved`].
    pub opaque_external: usize,
    /// Number of call sites on values standard-library code produced, whose type the language
    /// adapter's return-type table does not supply ([`Dag::opaque_external_chains`] entries
    /// of kind `stdlib`): a gap in that table. Not part of [`Self::unresolved`].
    pub untyped_stdlib: usize,
    /// Number of source files that matched a language and are not in the graph
    /// ([`Dag::skipped_files`]). Written only when it is not zero.
    #[serde(skip_serializing_if = "is_zero")]
    pub skipped_files: usize,
}

/// Whether `count` is zero (a counter the JSON form leaves out then).
#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "the signature serde's `skip_serializing_if` calls"
)]
const fn is_zero(count: &usize) -> bool {
    *count == 0
}

impl DagStats {
    /// Sets [`Self::opaque_external`] and [`Self::untyped_stdlib`] from `chains`.
    #[must_use]
    pub fn with_opaque_chains(mut self, chains: &[OpaqueChain]) -> Self {
        self.opaque_external = 0;
        self.untyped_stdlib = 0;
        for chain in chains {
            let calls = usize::try_from(chain.calls).unwrap_or(usize::MAX);
            if chain.kind == ExternalKind::Stdlib {
                self.untyped_stdlib = self.untyped_stdlib.saturating_add(calls);
            } else {
                self.opaque_external = self.opaque_external.saturating_add(calls);
            }
        }
        self
    }
}

/// Final condensed, topologically layered DAG report.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct Dag {
    /// Condensed workspace nodes (single callables and recursive SCC groups).
    pub nodes: Vec<DagNode>,
    /// Directed acyclic edges between nodes (and from nodes to external boundaries).
    pub edges: Vec<DagEdge>,
    /// External stdlib and third-party boundary leaves.
    pub external_boundaries: Vec<ExternalBoundary>,
    /// Member-level edges inside one SCC node, including direct self-recursion.
    ///
    /// `from`/`to` are member qualified names. These are kept out of [`Self::edges`] so
    /// that the condensed graph stays acyclic.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub intra_scc_edges: Vec<DagEdge>,
    /// Unresolved internal call sites.
    pub unresolved_internal: Vec<UnresolvedCall>,
    /// Chains of calls on values external code produced, whose type is unknown: library calls
    /// on library objects, kept apart from [`Self::unresolved_internal`]. Sorted by
    /// `(file, line, expression)`.
    pub opaque_external_chains: Vec<OpaqueChain>,
    /// Source files that matched a language and are not in the graph, with the reason
    /// (unreadable, too large, binary content, parse failed), sorted by path. The graph is
    /// incomplete by exactly these files. Left out of the JSON form when empty; the binary
    /// form does not carry it.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub skipped_files: Vec<SkippedSource>,
    /// Summary statistics.
    pub stats: DagStats,
    /// Companion type/schema DAG populated when `--layer both` is requested.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub companion_types_dag: Option<Box<Self>>,
}

/// Call-site line list for [`BorrowedDagEdge`], storing single-line edges inline without heap
/// allocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(untagged)]
pub enum BorrowedLines {
    /// Single call-site line (the common case, zero heap allocation).
    One([u32; 1]),
    /// Multiple sorted, deduplicated call-site lines.
    Many(Vec<u32>),
}

/// Borrowed member list for [`BorrowedDagNode`], storing single-member nodes inline without heap
/// allocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(untagged)]
pub enum BorrowedMembers<'dag> {
    /// Single-member callable or declaration node (zero heap allocation).
    Single([&'dag str; 1]),
    /// Multi-member recursive group (or empty fallback).
    Many(Vec<&'dag str>),
}

/// Zero-copy borrowed serialization view of [`DagMember`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BorrowedDagMember<'dag> {
    /// The member's qualified name.
    pub id: &'dag str,
    /// [`DagNodeKind::Callable`] or [`DagNodeKind::Declaration`].
    pub kind: DagNodeKind,
    /// The member's file relative path.
    pub file: &'dag str,
    /// The member's 1-based start line.
    pub start_line: u32,
    /// The member's 1-based end line.
    pub end_line: u32,
    /// Whether the member is a synthetic initializer (omitted if `false`).
    #[serde(skip_serializing_if = "is_false")]
    pub is_initializer: bool,
    /// What kind of type a member of a type group declares (omitted on the call graph).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub type_kind: Option<TypeKind>,
}

/// Zero-copy borrowed serialization view of [`DagNode`].
///
/// Field names, order, and serialization attributes match [`DagNode`] identically so
/// `serde_json` produces byte-for-byte identical output.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BorrowedDagNode<'dag> {
    /// Stable unique node identifier (qualified name, or `"scc::<representative member>"`).
    pub id: &'dag str,
    /// Single callable or recursive SCC group.
    pub kind: DagNodeKind,
    /// Short display name.
    pub name: Cow<'dag, str>,
    /// Qualified display name.
    pub qualified_name: Cow<'dag, str>,
    /// Declaring file relative path.
    pub file: &'dag str,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// Bottom-up topological layer (`0` for leaves, `1 + max(callee.topo_layer)` for callers).
    pub topo_layer: u32,
    /// Whether this node represents test code (from a test file or inline test block).
    pub is_test: bool,
    /// Whether this node was modified in the active diff (`--base`/`--head` or `--diff`).
    pub changed: bool,
    /// Member qualified names (1 element for `Callable`, >= 2 for `RecursiveGroup`).
    pub members: BorrowedMembers<'dag>,
    /// Whether this node is a synthetic initializer (omitted if `false`).
    #[serde(skip_serializing_if = "is_false")]
    pub is_initializer: bool,
    /// Every member of a `RecursiveGroup`, located on its own (omitted when empty).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub member_spans: Vec<BorrowedDagMember<'dag>>,
    /// What kind of type a node of the type graph (`--layer types`/`both`) declares: `struct`,
    /// `class`, `interface`, `enum` or `alias` (omitted on the call graph, and on type groups).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub type_kind: Option<TypeKind>,
}

/// Zero-copy borrowed serialization view of [`DagEdge`].
///
/// Field names, order, and serialization attributes match [`DagEdge`] identically so
/// `serde_json` produces byte-for-byte identical output.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BorrowedDagEdge<'dag> {
    /// Caller node ID.
    pub from: &'dag str,
    /// Callee node ID (either a workspace node or an external boundary ID).
    pub to: &'dag str,
    /// Direct or dynamic dispatch.
    pub dispatch: DispatchKind,
    /// Sorted, deduplicated 1-based call-site line numbers.
    pub call_lines: BorrowedLines,
    /// Certain unless every call site behind the edge is only possible (omitted if certain).
    #[serde(skip_serializing_if = "Confidence::is_certain")]
    pub confidence: Confidence,
    /// Why a possible edge is not certain (omitted if certain).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<PossibleReason>,
    /// The calling member when `from` is a multi-member SCC (omitted otherwise).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from_member: Option<&'dag str>,
    /// The called member when `to` is a multi-member SCC (omitted otherwise).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub to_member: Option<&'dag str>,
}

impl<'dag> BorrowedDagEdge<'dag> {
    /// A certain borrowed edge.
    #[must_use]
    pub const fn new(
        from: &'dag str,
        to: &'dag str,
        dispatch: DispatchKind,
        call_lines: BorrowedLines,
    ) -> Self {
        Self {
            from,
            to,
            dispatch,
            call_lines,
            confidence: Confidence::Certain,
            reason: None,
            from_member: None,
            to_member: None,
        }
    }

    /// Names the members behind an edge into or out of an SCC (`None` for a lone callable).
    #[must_use]
    pub const fn with_members(
        mut self,
        from_member: Option<&'dag str>,
        to_member: Option<&'dag str>,
    ) -> Self {
        self.from_member = from_member;
        self.to_member = to_member;
        self
    }

    /// Marks the edge possible for `reason` (`None` keeps it certain).
    #[must_use]
    pub const fn with_possible(mut self, reason: Option<PossibleReason>) -> Self {
        if let Some(why) = reason {
            self.confidence = Confidence::Possible;
            self.reason = Some(why);
        }
        self
    }
}

/// Zero-copy borrowed serialization view of [`ExternalBoundary`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BorrowedExternalBoundary<'dag> {
    /// Stable external boundary node ID (e.g. `"ext::fmt.Println"`).
    pub id: &'dag str,
    /// Stdlib or third-party.
    pub kind: ExternalKind,
    /// Package or library origin (e.g. `"fmt"`).
    pub origin: &'dag str,
    /// Target symbol expression (e.g. `"fmt.Println"`).
    pub target: &'dag str,
    /// Always `0` (leaf layer).
    pub topo_layer: u32,
}

/// Zero-copy borrowed serialization view of [`Dag`].
///
/// Field names, order, and serialization attributes match [`Dag`] identically so
/// `serde_json` produces byte-for-byte identical output without allocating owned `String`s
/// for every node and edge.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BorrowedDag<'dag> {
    /// Condensed workspace nodes (single callables and recursive SCC groups).
    pub nodes: Vec<BorrowedDagNode<'dag>>,
    /// Directed acyclic edges between nodes (and from nodes to external boundaries).
    pub edges: Vec<BorrowedDagEdge<'dag>>,
    /// External stdlib and third-party boundary leaves.
    pub external_boundaries: Vec<BorrowedExternalBoundary<'dag>>,
    /// Member-level edges inside one SCC node, including direct self-recursion.
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub intra_scc_edges: Vec<BorrowedDagEdge<'dag>>,
    /// Unresolved internal call sites.
    pub unresolved_internal: &'dag [UnresolvedCall],
    /// Chains of calls on values external code produced, whose type is unknown.
    pub opaque_external_chains: &'dag [OpaqueChain],
    /// Source files that are not in the graph ([`Dag::skipped_files`]).
    #[serde(skip_serializing_if = "<[SkippedSource]>::is_empty")]
    pub skipped_files: &'dag [SkippedSource],
    /// Summary statistics.
    pub stats: DagStats,
    /// Companion type/schema DAG populated when `--layer both` is requested.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub companion_types_dag: Option<&'dag Dag>,
}

impl<'dag> BorrowedDag<'dag> {
    /// Constructs a [`BorrowedDag`] borrowing all string data from an owned [`Dag`].
    #[must_use]
    pub fn from_owned(dag: &'dag Dag) -> Self {
        let borrow_edge = |edge: &'dag DagEdge| BorrowedDagEdge {
            from: edge.from.as_str(),
            to: edge.to.as_str(),
            dispatch: edge.dispatch,
            call_lines: match edge.call_lines.as_slice() {
                [single] => BorrowedLines::One([*single]),
                many => BorrowedLines::Many(many.to_vec()),
            },
            confidence: edge.confidence,
            reason: edge.reason,
            from_member: edge.from_member.as_deref(),
            to_member: edge.to_member.as_deref(),
        };

        let nodes = dag
            .nodes
            .iter()
            .map(|node| BorrowedDagNode {
                id: node.id.as_str(),
                kind: node.kind,
                name: Cow::Borrowed(node.name.as_str()),
                qualified_name: Cow::Borrowed(node.qualified_name.as_str()),
                file: node.file.as_str(),
                start_line: node.start_line,
                end_line: node.end_line,
                topo_layer: node.topo_layer,
                is_test: node.is_test,
                changed: node.changed,
                members: match node.members.as_slice() {
                    [single] => BorrowedMembers::Single([single.as_str()]),
                    many => BorrowedMembers::Many(many.iter().map(String::as_str).collect()),
                },
                is_initializer: node.is_initializer,
                member_spans: node
                    .member_spans
                    .iter()
                    .map(|member| BorrowedDagMember {
                        id: member.id.as_str(),
                        kind: member.kind,
                        file: member.file.as_str(),
                        start_line: member.start_line,
                        end_line: member.end_line,
                        is_initializer: member.is_initializer,
                        type_kind: member.type_kind,
                    })
                    .collect(),
                type_kind: node.type_kind,
            })
            .collect();

        let edges = dag.edges.iter().map(borrow_edge).collect();
        let external_boundaries = dag
            .external_boundaries
            .iter()
            .map(|boundary| BorrowedExternalBoundary {
                id: boundary.id.as_str(),
                kind: boundary.kind,
                origin: boundary.origin.as_str(),
                target: boundary.target.as_str(),
                topo_layer: boundary.topo_layer,
            })
            .collect();
        let intra_scc_edges = dag.intra_scc_edges.iter().map(borrow_edge).collect();

        Self {
            nodes,
            edges,
            external_boundaries,
            intra_scc_edges,
            unresolved_internal: dag.unresolved_internal.as_slice(),
            opaque_external_chains: dag.opaque_external_chains.as_slice(),
            skipped_files: dag.skipped_files.as_slice(),
            stats: dag.stats.clone(),
            companion_types_dag: dag.companion_types_dag.as_deref(),
        }
    }
}
