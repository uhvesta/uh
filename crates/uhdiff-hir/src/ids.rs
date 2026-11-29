//! Compile-time-distinct `u32` handle types for graph entities.

#![expect(
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use serde::Serialize;

/// Index of a discovered source file in [`crate::index::Workspace`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct FileId(pub u32);

impl FileId {
    /// Converts this ID to a `usize` slice index.
    #[must_use]
    pub fn idx(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}

/// Index of a callable declaration across the workspace.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct CallableId(pub u32);

impl CallableId {
    /// Converts this ID to a `usize` slice index.
    #[must_use]
    pub fn idx(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}

/// Index of a type declaration across the workspace.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct TypeId(pub u32);

impl TypeId {
    /// Converts this ID to a `usize` slice index.
    #[must_use]
    pub fn idx(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}

/// Index of a condensed DAG node (single callable or recursive SCC group).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct NodeId(pub u32);

impl NodeId {
    /// Converts this ID to a `usize` slice index.
    #[must_use]
    pub fn idx(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}
