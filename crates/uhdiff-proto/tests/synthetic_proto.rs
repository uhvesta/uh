//! Synthetic proto end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_hir::language::Registry;
use uhdiff_proto::ProtoAdapter;
use uhdiff_report::Dag;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(ProtoAdapter::default());
    reg
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

/// Two declarations in the qualified proto package are possible alternatives rather than giving no type or certain edges.
#[test]
fn other_proto_package_alternative_definitions() {
    let dag = build_types_dag(
        "other_proto_package_alternative_definitions",
        &[
            (
                "d/one.proto",
                "syntax = \"proto3\";\npackage d;\nmessage Twice {}\n",
            ),
            (
                "d/two.proto",
                "syntax = \"proto3\";\npackage d;\nmessage Twice {}\n",
            ),
            (
                "e/e.proto",
                "syntax = \"proto3\";\npackage e;\nmessage Uses {\n  d.Twice t = 1;\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "e/e.proto::e.Uses", "d/one.proto::d.Twice");
    assert_no_certain_edge(&dag, "e/e.proto::e.Uses", "d/two.proto::d.Twice");
}

/// Verifies that a package-qualified proto reference (e.g. beta.Config from package alpha) correctly resolves to the target package's declaration.
#[test]
fn other_proto_package_qualified_reference() {
    let dag = build_types_dag(
        "other_proto_package_qualified_reference",
        &[
            (
                "alpha/alpha.proto",
                "syntax = \"proto3\";\npackage alpha;\n\nmessage Config {}\nmessage Holder {\n  beta.Config field = 1;\n}\n",
            ),
            (
                "beta/beta.proto",
                "syntax = \"proto3\";\npackage beta;\n\nmessage Config {}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "alpha/alpha.proto::alpha.Holder",
        "beta/beta.proto::beta.Config",
    );
}

/// Verifies that two declarations of the same type name within the winning package result in no certain type edge (ambiguity protection).
#[test]
fn other_proto_duplicate_package_ambiguity() {
    let dag = build_types_dag(
        "other_proto_duplicate_package_ambiguity",
        &[
            (
                "gamma/one.proto",
                "syntax = \"proto3\";\npackage gamma;\n\nmessage Twice {}\n",
            ),
            (
                "gamma/two.proto",
                "syntax = \"proto3\";\npackage gamma;\n\nmessage Twice {}\n",
            ),
            (
                "delta/delta.proto",
                "syntax = \"proto3\";\npackage delta;\n\nmessage Uses {\n  gamma.Twice t = 1;\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(
        &dag,
        "delta/delta.proto::delta.Uses",
        "gamma/one.proto::gamma.Twice",
    );
}
