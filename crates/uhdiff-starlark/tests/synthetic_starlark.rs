//! Synthetic starlark end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_hir::language::Registry;
use uhdiff_report::Dag;
use uhdiff_starlark::StarlarkAdapter;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(StarlarkAdapter::default());
    reg
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

/// Starlark higher-order functions passing rules and callable rule classes.
#[test]
fn other_starlark_higher_order_rule_call() {
    let dag = build_calls_dag(
        "other_starlark_higher_order_rule_call",
        &[
            (
                "library.bzl",
                "load(\"//checkstyle.bzl\", \"checkstyle_test\")\nload(\"//pmd.bzl\", \"pmd_test\")\nload(\"//spotbugs.bzl\", \"spotbugs_test\")\n\ndef maybe(rule_class, name, **kwargs):\n    rule_class(name = name, **kwargs)\n\ndef create_lint_tests():\n    maybe(checkstyle_test, \"checkstyle\")\n    maybe(pmd_test, \"pmd\")\n    maybe(spotbugs_test, \"spotbugs\")\n",
            ),
            (
                "checkstyle.bzl",
                "def checkstyle_test(name, **kwargs):\n    pass\n",
            ),
            ("pmd.bzl", "def pmd_test(name, **kwargs):\n    pass\n"),
            (
                "spotbugs.bzl",
                "def spotbugs_test(name, **kwargs):\n    pass\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "library.bzl::create_lint_tests",
        "checkstyle.bzl::checkstyle_test",
    );
    assert_edge(&dag, "library.bzl::create_lint_tests", "pmd.bzl::pmd_test");
    assert_edge(
        &dag,
        "library.bzl::create_lint_tests",
        "spotbugs.bzl::spotbugs_test",
    );
}

/// Starlark local declared after use does not type earlier use and hides outer binding.
#[test]
fn other_starlark_local_order() {
    let dag = build_calls_dag(
        "other_starlark_local_order",
        &[(
            "app.bzl",
            "def helper():\n    pass\n\ndef run():\n    helper()\n    helper = 1\n",
        )],
    );
    assert_no_certain_edge(&dag, "app.bzl::run", "app.bzl::helper");
}
