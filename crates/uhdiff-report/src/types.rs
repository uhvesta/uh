//! Serializable output report types for the condensed call DAG.

#![expect(
    clippy::exhaustive_enums,
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use alloc::borrow::Cow;

use serde::Serialize;

use uhdiff_hir::edge::{Confidence, DispatchKind, ExternalKind, PossibleReason, UnresolvedCall};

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

/// A single node in [`DagReport::nodes`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DagNode {
    /// Stable unique node identifier (qualified name or `"scc::<first_member>"`).
    pub id: String,
    /// Single callable or recursive SCC group.
    pub kind: DagNodeKind,
    /// Short display name.
    pub name: String,
    /// Qualified display name.
    pub qualified_name: String,
    /// Declaring file relative path.
    pub file: String,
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
    pub members: Vec<String>,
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

/// Zero-copy borrowed serialization view of [`DagNode`].
///
/// Field names, order, and serialization attributes match [`DagNode`] identically so
/// `serde_json` produces byte-for-byte identical output.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BorrowedDagNode<'dag> {
    /// Stable unique node identifier (qualified name or `"scc::<first_member>"`).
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
            stats: dag.stats.clone(),
            companion_types_dag: dag.companion_types_dag.as_deref(),
        }
    }
}
