//! End-to-end static analysis pipeline: incremental parse cache, Tarjan SCC condensation,
//! diff slicing, and DAG construction entry points.

#![expect(
    clippy::pub_use,
    reason = "re-export bridge filter and git batch helpers at crate root"
)]

extern crate alloc;

pub mod cache;
pub mod diff;
pub mod mmap_cache;
pub mod pipeline;
pub mod scc;

pub use diff::{BridgeFilter, BridgeRule, GitCatFileBatch};

#[cfg(test)]
mod tests;
