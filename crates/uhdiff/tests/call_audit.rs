//! Call-site outcome audit over real directories (diagnostic, run on demand).
//!
//! Every call site the extractors record must end as an edge, an external boundary, an
//! unresolved entry, or a named suppression. This prints the tally per directory:
//!
//! ```sh
//! UH_AUDIT_DIRS="$PWD/crates:$PWD/examples/demo/go" \
//!     cargo test -p uhdiff --test call_audit -- --ignored --nocapture
//! ```
//!
//! `UH_AUDIT_DIRS` is a `:`-separated list of directories. Give absolute paths: the test
//! runs in `crates/uhdiff`, so relative paths resolve from there.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone integration test crate"
)]

use std::env;
use std::path::PathBuf;

use uhdiff_cpp::CppAdapter;
use uhdiff_go::GoAdapter;
use uhdiff_hir::language::Registry;
use uhdiff_java::JavaAdapter;
use uhdiff_proto::ProtoAdapter;
use uhdiff_python::PythonAdapter;
use uhdiff_rust::RustAdapter;
use uhdiff_starlark::StarlarkAdapter;
use uhdiff_swift::SwiftAdapter;
use uhdiff_test_harness::{assert_no_silent_calls, audit_dir};
use uhdiff_ts::{TsAdapter, TsxAdapter};
use uhdiff_zig::ZigAdapter;

/// The full registry the `uh` binary uses.
fn registry() -> Registry {
    let mut registry = Registry::new();
    registry.register(GoAdapter::default());
    registry.register(RustAdapter::default());
    registry.register(PythonAdapter::default());
    registry.register(JavaAdapter::default());
    registry.register(TsAdapter::default());
    registry.register(TsxAdapter::default());
    registry.register(TsAdapter::javascript());
    registry.register(TsxAdapter::javascript());
    registry.register(CppAdapter::default());
    registry.register(StarlarkAdapter::default());
    registry.register(ProtoAdapter::default());
    registry.register(SwiftAdapter::default());
    registry.register(ZigAdapter::default());
    registry
}

#[test]
#[ignore = "diagnostic over UH_AUDIT_DIRS; run with --ignored --nocapture"]
#[expect(clippy::print_stdout, clippy::use_debug, reason = "diagnostic report")]
fn audit_call_outcomes_of_dirs() {
    let registry = registry();
    let dirs = env::var("UH_AUDIT_DIRS").unwrap_or_default();
    for dir in dirs.split(':').filter(|dir| !dir.is_empty()) {
        let root = PathBuf::from(dir);
        let Ok(audit) = audit_dir(&root, &registry) else {
            println!("{dir}: unreadable");
            continue;
        };
        println!(
            "== {dir}: {} calls, {} with edge, {} external, {} opaque external, {} untyped stdlib, {} unresolved, {} suppressed, {} silent",
            audit.calls,
            audit.with_edge,
            audit.with_external,
            audit.opaque_external,
            audit.untyped_stdlib,
            audit.unresolved_total(),
            audit.suppressed_total(),
            audit.silent.len()
        );
        for (reason, count) in &audit.suppressed {
            println!("   suppressed {:<34} {count}", reason.as_str());
        }
        for (reason, count) in &audit.unresolved {
            println!("   unresolved {reason:<70} {count}");
            if env::var_os("UH_AUDIT_SAMPLES").is_some() {
                for sample in audit.unresolved_samples.get(reason).into_iter().flatten() {
                    println!("      {sample}");
                }
            }
        }
        for silent in audit.silent.iter().take(20) {
            println!("   silent {silent:?}");
        }
        assert_no_silent_calls(&audit);
    }
}
