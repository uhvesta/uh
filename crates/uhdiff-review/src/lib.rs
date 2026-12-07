//! Inline DAG diff review and codebase explore web UI, local HTTP server,
//! unified global configuration, and stderr CLI progress bar.

extern crate alloc;

pub mod cli;
pub(crate) mod compare;
#[cfg(test)]
mod compare_tests;
pub mod config;
pub(crate) mod fn_refs;
pub(crate) mod forge;
pub(crate) mod git_diff;
pub(crate) mod github;
pub(crate) mod graph_extract;
pub(crate) mod model;
pub(crate) mod patch;
pub mod progress;
pub(crate) mod queue;
pub mod queue_cli;
pub(crate) mod repo_cache;
pub(crate) mod server;
pub(crate) mod settings;
