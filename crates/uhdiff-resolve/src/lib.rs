//! Static analysis resolution stages: local type propagation, call resolution,
//! CSR graph / Tarjan SCC primitives, and the type/schema DAG builder.

extern crate alloc;

pub mod calls;
pub mod csr;
mod deferred;
mod generated;
pub mod incremental;
pub mod type_dag;
pub mod types;

#[cfg(test)]
mod calls_tests;
#[cfg(test)]
mod types_tests;
