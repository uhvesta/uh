//! Serializable output report types and compact JSON serializer for the condensed call DAG.

#![expect(
    clippy::pub_use,
    reason = "re-export report types at the crate root to keep definitions modular"
)]

extern crate alloc;

mod binary;
mod json;
mod types;

pub use self::types::{
    BorrowedDag, BorrowedDagEdge, BorrowedDagMember, BorrowedDagNode, BorrowedExternalBoundary,
    BorrowedLines, BorrowedMembers, Dag, DagEdge, DagMember, DagNode, DagNodeKind, DagStats,
    ExternalBoundary, type_kind_code, type_kind_from_code,
};
