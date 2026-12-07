//! Synthetic starlark end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_hir::edge::{Confidence, DispatchKind};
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

/// STAR-3: a loaded public alias of a function or rule (`my_macro = _macro_impl`) calls its
/// target; a lambda alias stays unresolved rather than guessed.
#[test]
fn starlark_loaded_public_alias_calls_its_target() {
    let dag = build_calls_dag(
        "starlark_loaded_public_alias_calls_its_target",
        &[
            ("MODULE.bazel", ""),
            ("a/BUILD", ""),
            (
                "a/a.bzl",
                "def _macro_impl(name):\n    pass\n\ndef _rule_impl(ctx):\n    pass\n\n_my_rule = rule(implementation = _rule_impl)\n\nmy_macro = _macro_impl\nmy_rule = _my_rule\n",
            ),
            ("b/BUILD", ""),
            (
                "b/b.bzl",
                "load(\"//a:a.bzl\", \"my_macro\", \"my_rule\")\n\ndef use():\n    my_macro(name = \"x\")\n    my_rule(name = \"y\")\n",
            ),
        ],
    );
    assert_edge(&dag, "b/b.bzl::use", "a/a.bzl::_macro_impl");
    assert_edge(&dag, "b/b.bzl::use", "a/a.bzl::_my_rule");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "b/b.bzl::use", "a/a.bzl::_rule_impl");
}

/// STAR-7: methods of different structs loaded from one file have distinct boundary ids
/// (`truth.bzl.matching.contains`, `truth.bzl.subjects.contains`), apart from the file's own
/// function (`truth.bzl.contains`).
#[test]
fn starlark_loaded_struct_methods_have_distinct_boundary_ids() {
    let dag = build_calls_dag(
        "starlark_loaded_struct_methods_have_distinct_boundary_ids",
        &[
            ("MODULE.bazel", ""),
            ("BUILD", ""),
            (
                "t.bzl",
                "load(\"@rules_testing//lib:truth.bzl\", \"matching\", \"subjects\", \"contains\")\n\ndef check(env):\n    matching.contains(\"a\")\n    subjects.contains(\"b\")\n    contains(\"c\")\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "t.bzl::check",
        "ext::@rules_testing//lib:truth.bzl.matching.contains",
    );
    assert_edge(
        &dag,
        "t.bzl::check",
        "ext::@rules_testing//lib:truth.bzl.subjects.contains",
    );
    assert_edge(
        &dag,
        "t.bzl::check",
        "ext::@rules_testing//lib:truth.bzl.contains",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "t.bzl::check",
        "ext::@rules_testing//lib:truth.bzl.contains.contains",
    );
}

/// STAR-1: module-level calls belong to the file's `module_init` initializer. A BUILD target
/// reaches the loaded macro and the loaded rule (and through it the implementation); a
/// native rule is `ext::native.<rule>`; a rule loaded from another repository is that
/// repository's boundary; a `.bzl` initializer and a `MODULE.bazel` `use_extension` link too.
#[test]
fn starlark_module_level_calls_belong_to_module_init() {
    let dag = build_calls_dag(
        "starlark_module_level_calls_belong_to_module_init",
        &[
            (
                "MODULE.bazel",
                "module(name = \"demo\")\nbazel_dep(name = \"rules_rust\", version = \"1\")\next = use_extension(\"//tools:deps.bzl\", \"deps_ext\")\nuse_repo(ext, \"x\")\nrr = use_extension(\"@rules_rust//rust:extensions.bzl\", \"rust\")\n",
            ),
            ("tools/BUILD.bazel", ""),
            (
                "tools/deps.bzl",
                "def _ext_impl(mctx):\n    pass\n\ndeps_ext = module_extension(implementation = _ext_impl)\n",
            ),
            (
                "tools/macros.bzl",
                "def _compute_default():\n    return \"x\"\n\nDEFAULT = _compute_default()\n\ndef _impl(ctx):\n    pass\n\nmy_rule = rule(implementation = _impl)\n\ndef app_binary(name, **kwargs):\n    native.genrule(name = name, outs = [name + \".out\"], cmd = \"true\", **kwargs)\n",
            ),
            (
                "app/BUILD.bazel",
                "load(\"//tools:macros.bzl\", \"app_binary\", \"my_rule\")\nload(\"@rules_rust//rust:defs.bzl\", \"rust_library\")\n\npackage(default_visibility = [\"//visibility:public\"])\n\napp_binary(name = \"app\")\n\n[app_binary(name = n) for n in [\"a\", \"b\"]]\n\nmy_rule(name = \"r\")\n\ncc_library(name = \"c\", srcs = glob([\"*.cc\"]))\n\ngenrule(name = \"g\", outs = [\"g.txt\"], cmd = \"true\")\n\nrust_library(name = \"lib\")\n",
            ),
        ],
    );
    let init = uhdiff_test_harness::node(&dag, "app/BUILD.bazel::module-init");
    assert!(init.is_initializer, "{init:?}");
    assert_edge(
        &dag,
        "app/BUILD.bazel::module-init",
        "tools/macros.bzl::app_binary",
    );
    assert_edge(
        &dag,
        "app/BUILD.bazel::module-init",
        "tools/macros.bzl::my_rule",
    );
    assert_edge(&dag, "tools/macros.bzl::my_rule", "tools/macros.bzl::_impl");
    assert_edge(
        &dag,
        "app/BUILD.bazel::module-init",
        "ext::native.cc_library",
    );
    assert_edge(&dag, "app/BUILD.bazel::module-init", "ext::native.genrule");
    assert_edge(
        &dag,
        "app/BUILD.bazel::module-init",
        "ext::@rules_rust//rust:defs.bzl.rust_library",
    );
    // Global functions are builtins, not rules.
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app/BUILD.bazel::module-init",
        "ext::native.glob",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app/BUILD.bazel::module-init",
        "ext::native.package",
    );
    assert_edge(
        &dag,
        "tools/macros.bzl::module-init",
        "tools/macros.bzl::_compute_default",
    );
    assert_edge(
        &dag,
        "MODULE.bazel::module-init",
        "tools/deps.bzl::deps_ext",
    );
    assert_edge(
        &dag,
        "tools/deps.bzl::deps_ext",
        "tools/deps.bzl::_ext_impl",
    );
    assert_edge(
        &dag,
        "MODULE.bazel::module-init",
        "ext::@rules_rust//rust:extensions.bzl.rust",
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// STAR-1: no module-level call vanishes, and a file with none gets no `module_init`.
#[test]
fn starlark_module_level_calls_are_accounted_for() {
    let files: &[(&str, &str)] = &[
        ("MODULE.bazel", "module(name = \"demo\")\n"),
        (
            "BUILD.bazel",
            "load(\"//:defs.bzl\", \"m\")\nexports_files([\"a\"])\nm(name = \"x\")\nfoo_library(name = \"y\", deps = select({\"//c\": [\":z\"]}))\n",
        ),
        ("defs.bzl", "def m(name):\n    pass\n"),
    ];
    let audit = uhdiff_test_harness::audit_calls(
        "starlark_module_level_calls_are_accounted_for",
        &registry(),
        files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
    let dag = build_calls_dag("starlark_module_level_calls_are_accounted_for", files);
    assert_edge(&dag, "BUILD.bazel::module-init", "defs.bzl::m");
    assert_edge(&dag, "BUILD.bazel::module-init", "ext::native.foo_library");
    assert!(
        !dag.nodes
            .iter()
            .any(|node| node.id.starts_with("defs.bzl::module-init")),
        "a file without module-level calls has no module_init"
    );
}

/// STAR-1: the skylib test idiom `x_test = unittest.make(_impl)` makes `x_test` a callable
/// that calls the factory and its implementation; passing or calling `x_test` reaches it.
#[test]
fn starlark_rule_factory_results_are_callables() {
    let dag = build_calls_dag(
        "starlark_rule_factory_results_are_callables",
        &[
            ("MODULE.bazel", ""),
            ("lib/BUILD", ""),
            (
                "lib/unittest.bzl",
                "def _make(impl, attrs = {}):\n    return rule(implementation = impl, attrs = attrs, test = True)\n\ndef _suite(name, *test_rules):\n    for r in test_rules:\n        r(name = name)\n\nunittest = struct(make = _make, suite = _suite)\n",
            ),
            (
                "check/BUILD",
                "load(\":math_checks.bzl\", \"add_test\")\nadd_test(name = \"t\")\n",
            ),
            (
                "check/math_checks.bzl",
                "load(\"//lib:unittest.bzl\", \"unittest\")\n\ndef _add_test_impl(ctx):\n    pass\n\nadd_test = unittest.make(_add_test_impl)\n\ndef math_test_suite(name):\n    unittest.suite(name, add_test)\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "check/math_checks.bzl::add_test",
        "lib/unittest.bzl::unittest.make",
    );
    assert_edge(
        &dag,
        "check/math_checks.bzl::add_test",
        "check/math_checks.bzl::_add_test_impl",
    );
    assert_edge(
        &dag,
        "check/math_checks.bzl::math_test_suite",
        "check/math_checks.bzl::add_test",
    );
    assert_edge(
        &dag,
        "check/BUILD::module-init",
        "check/math_checks.bzl::add_test",
    );
}

/// STAR-2: a parameter or local that shadows a loaded name is not the loaded symbol.
#[test]
fn starlark_param_and_local_shadow_loaded_names() {
    let dag = build_calls_dag(
        "starlark_param_and_local_shadow_loaded_names",
        &[
            ("MODULE.bazel", ""),
            ("lib/BUILD", ""),
            (
                "lib/tools.bzl",
                "def _compile(x):\n    pass\n\ntools = struct(compile = _compile)\n\ndef helper():\n    pass\n",
            ),
            ("app/BUILD", ""),
            (
                "app/use.bzl",
                "load(\"//lib:tools.bzl\", \"tools\", \"helper\")\n\ndef use_param(tools):\n    tools.compile(1)\n\ndef use_local(ctx):\n    tools = ctx.toolchains[\"//x:t\"]\n    tools.compile(1)\n\ndef use_loop(all):\n    for tools in all:\n        tools.compile(1)\n\ndef use_helper_param(helper):\n    helper()\n\ndef use_loaded():\n    tools.compile(1)\n",
            ),
        ],
    );
    for caller in ["use_param", "use_local", "use_loop"] {
        uhdiff_test_harness::assert_no_edge_any_confidence(
            &dag,
            &format!("app/use.bzl::{caller}"),
            "lib/tools.bzl::tools.compile",
        );
    }
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app/use.bzl::use_helper_param",
        "lib/tools.bzl::helper",
    );
    assert_edge(
        &dag,
        "app/use.bzl::use_loaded",
        "lib/tools.bzl::tools.compile",
    );
    uhdiff_test_harness::assert_unresolved_call(&dag, "app/use.bzl", "tools.compile()");
}

/// STAR-4: a package-relative label names a file of the loading file's package (the nearest
/// directory with a BUILD file), not of its BUILD-less subdirectory.
#[test]
fn starlark_relative_label_resolves_in_package() {
    let dag = build_calls_dag(
        "starlark_relative_label_resolves_in_package",
        &[
            ("MODULE.bazel", ""),
            ("pkg/BUILD.bazel", ""),
            (
                "pkg/private/impl.bzl",
                "load(\":utils.bzl\", \"helper\")\nload(\":private/more.bzl\", \"more\")\n\ndef impl():\n    helper()\n    more()\n",
            ),
            ("pkg/private/utils.bzl", "def helper():\n    pass\n"),
            ("pkg/private/more.bzl", "def more():\n    pass\n"),
            ("pkg/utils.bzl", "def helper():\n    pass\n"),
        ],
    );
    assert_edge(&dag, "pkg/private/impl.bzl::impl", "pkg/utils.bzl::helper");
    assert_edge(
        &dag,
        "pkg/private/impl.bzl::impl",
        "pkg/private/more.bzl::more",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "pkg/private/impl.bzl::impl",
        "pkg/private/utils.bzl::helper",
    );
}

/// STAR-5: a rule's transition, subrules and attribute aspects/transitions are run for it.
#[test]
fn starlark_rule_cfg_aspects_and_subrules_are_edges() {
    let dag = build_calls_dag(
        "starlark_rule_cfg_aspects_and_subrules_are_edges",
        &[
            ("MODULE.bazel", ""),
            ("BUILD", ""),
            (
                "r.bzl",
                "def _aspect_impl(target, ctx):\n    return []\n\nmy_aspect = aspect(implementation = _aspect_impl)\nother_aspect = aspect(implementation = _aspect_impl)\n\ndef _tr_impl(settings, attr):\n    return {}\n\nmy_transition = transition(implementation = _tr_impl, inputs = [], outputs = [])\n\ndef _sub_impl(ctx):\n    return None\n\nmy_subrule = subrule(implementation = _sub_impl)\n\ndef _impl(ctx):\n    return []\n\nmy_rule = rule(\n    implementation = _impl,\n    cfg = my_transition,\n    subrules = [my_subrule],\n    attrs = {\n        \"deps\": attr.label_list(aspects = [my_aspect] + [other_aspect]),\n    },\n)\n",
            ),
        ],
    );
    assert_edge(&dag, "r.bzl::my_rule", "r.bzl::my_transition");
    assert_edge(&dag, "r.bzl::my_rule", "r.bzl::my_subrule");
    assert_edge(&dag, "r.bzl::my_rule", "r.bzl::my_aspect");
    assert_edge(&dag, "r.bzl::my_rule", "r.bzl::other_aspect");
}

/// STAR-6: a comprehension's loop variable does not hide a same-named function outside it.
#[test]
fn starlark_comprehension_variable_is_local_to_it() {
    let dag = build_calls_dag(
        "starlark_comprehension_variable_is_local_to_it",
        &[
            ("MODULE.bazel", ""),
            ("BUILD", ""),
            (
                "c.bzl",
                "def name(t):\n    return t\n\ndef collect(targets):\n    names = [name.upper() for name in targets]\n    return name(names)\n\ndef shadowed(fns):\n    return [name() for name in fns]\n",
            ),
        ],
    );
    assert_edge(&dag, "c.bzl::collect", "c.bzl::name");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "c.bzl::shadowed", "c.bzl::name");
}

/// STAR-8: calls on Bazel's context objects are `ext::bazel.<type>...` boundaries whatever
/// the parameter is called (a repository rule's `ctx` is a `repository_ctx`); values read
/// from the context are user data, never boundaries named after the context.
#[test]
fn starlark_context_object_calls_are_bazel_api_boundaries() {
    let dag = build_calls_dag(
        "starlark_context_object_calls_are_bazel_api_boundaries",
        &[
            ("MODULE.bazel", ""),
            ("BUILD", ""),
            (
                "r.bzl",
                "def _repo_impl(rctx):\n    rctx.execute([\"uname\"])\n    rctx.os.environ.get(\"X\")\n\ndef _repo_impl2(ctx):\n    ctx.file(\"BUILD\", \"\")\n\nmy_repo = repository_rule(implementation = _repo_impl)\nmy_repo2 = repository_rule(implementation = _repo_impl2)\n\ndef _ext_impl(mctx):\n    return mctx.extension_metadata()\n\ndef _impl(ctx):\n    info = ctx.toolchains[\"//t:type\"].info\n    ctx.actions.run_shell(outputs = [], command = \"\")\n    ctx.attr.dep[OutputGroupInfo].foo.to_list()\n    info.compiler.path.startswith(\"/\")\n    return ctx.runfiles()\n\nmy_rule = rule(implementation = _impl)\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "r.bzl::_repo_impl",
        "ext::bazel.repository_ctx.execute",
    );
    assert_edge(&dag, "r.bzl::_repo_impl2", "ext::bazel.repository_ctx.file");
    assert_edge(
        &dag,
        "r.bzl::_ext_impl",
        "ext::bazel.module_ctx.extension_metadata",
    );
    assert_edge(&dag, "r.bzl::_impl", "ext::bazel.ctx.actions.run_shell");
    assert_edge(&dag, "r.bzl::_impl", "ext::bazel.ctx.runfiles");
    assert!(
        !dag.edges.iter().any(|edge| edge.to.starts_with("ext::ctx.")
            || edge.to.contains("to_list")
            || edge.to.contains("startswith")),
        "{:?}",
        dag.edges
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// STAR-9: a re-export through an attribute (`mjoin = paths.mjoin`) and a nested struct
/// namespace (`lib.paths.mjoin()`) reach the member.
#[test]
fn starlark_attribute_reexports_and_nested_namespaces_resolve() {
    let dag = build_calls_dag(
        "starlark_attribute_reexports_and_nested_namespaces_resolve",
        &[
            ("MODULE.bazel", ""),
            ("a/BUILD", ""),
            (
                "a/a.bzl",
                "def _g():\n    pass\n\ndef _j():\n    pass\n\npaths = struct(mjoin = _g, join = _j)\n",
            ),
            ("b/BUILD", ""),
            (
                "b/b.bzl",
                "load(\"//a:a.bzl\", \"paths\")\n\nmjoin = paths.mjoin\njoin = paths.join\nlib = struct(paths = paths)\n",
            ),
            ("d/BUILD", ""),
            (
                "d/d.bzl",
                "load(\"//b:b.bzl\", \"mjoin\", \"join\", \"lib\")\n\ndef use():\n    mjoin()\n    join()\n    lib.paths.mjoin()\n",
            ),
        ],
    );
    assert_edge(&dag, "d/d.bzl::use", "b/b.bzl::mjoin");
    assert_edge(&dag, "b/b.bzl::mjoin", "a/a.bzl::paths.mjoin");
    assert_edge(&dag, "d/d.bzl::use", "b/b.bzl::join");
    assert_edge(&dag, "b/b.bzl::join", "a/a.bzl::paths.join");
    assert_edge(&dag, "d/d.bzl::use", "a/a.bzl::paths.mjoin");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// STAR-10: calling a provider with `init` runs the initializer; its raw constructor and a
/// plain provider construct an instance without running workspace code.
#[test]
fn starlark_provider_init_is_called_by_construction() {
    let files: &[(&str, &str)] = &[
        ("MODULE.bazel", ""),
        ("BUILD", ""),
        (
            "p.bzl",
            "def _foo_init(value):\n    return {\"value\": value}\n\nFooInfo, _new_foo = provider(fields = [\"value\"], init = _foo_init)\nBarInfo = provider(fields = [\"x\"])\n\ndef _impl(ctx):\n    return [FooInfo(value = 1), _new_foo(value = 2), BarInfo(x = 3)]\n\nmy_rule = rule(implementation = _impl, provides = [FooInfo])\n",
        ),
    ];
    let dag = build_calls_dag("starlark_provider_init_is_called_by_construction", files);
    assert_edge(&dag, "p.bzl::_impl", "p.bzl::FooInfo");
    assert_edge(&dag, "p.bzl::FooInfo", "p.bzl::_foo_init");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "p.bzl::_impl", "p.bzl::_foo_init");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    let audit = uhdiff_test_harness::audit_calls(
        "starlark_provider_init_is_called_by_construction",
        &registry(),
        files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// Methods of literal values (`"/".join(x)`, `s = "a"; s.join(x)`, `{}.get`, `**kwargs`)
/// never reach a workspace struct member of that name, and are never dropped silently. (The
/// resolver does not yet type a literal receiver as builtin, so with a same-named workspace
/// member they are reported rather than suppressed.)
#[test]
fn starlark_builtin_receivers_are_builtin() {
    let files: &[(&str, &str)] = &[
        ("MODULE.bazel", ""),
        ("BUILD", ""),
        (
            "a.bzl",
            "def _j(a):\n    pass\n\ndef _g(a):\n    pass\n\npaths = struct(join = _j, get = _g)\n\ndef f(x, *args, **kwargs):\n    s = \"a\"\n    d = {}\n    s.join(x)\n    d.get(x)\n    kwargs.get(\"a\")\n    \"/\".join(x)\n    [1, 2].index(1)\n    paths.join(x)\n",
        ),
    ];
    let dag = build_calls_dag("starlark_builtin_receivers_are_builtin", files);
    assert_edge(&dag, "a.bzl::f", "a.bzl::_j");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a.bzl::f", "a.bzl::_g");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a.bzl::f", "a.bzl::paths.get");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a.bzl::f", "a.bzl::paths.join");
    let audit = uhdiff_test_harness::audit_calls(
        "starlark_builtin_receivers_are_builtin",
        &registry(),
        files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// The dispatch kind of the edge `from -> to`, if there is one.
fn dispatch_of(dag: &Dag, from: &str, to: &str) -> Option<DispatchKind> {
    dag.edges
        .iter()
        .chain(&dag.intra_scc_edges)
        .find(|edge| edge.from == from && edge.to == to)
        .map(|edge| edge.dispatch)
}

/// STAR3-1: a `//` label is relative to the repository its file is in, the nearest directory
/// holding a `MODULE.bazel` or `WORKSPACE` file (a ruleset's `examples/demo/`), never to the
/// scan root; `local_path_override` names the outer repository from the nested one; and a
/// main-repository label that names no file is unresolved, never an `ext::` dependency.
#[test]
fn starlark_nested_workspace_labels_resolve_in_their_repository() {
    let dag = build_calls_dag(
        "starlark_nested_workspace_labels_resolve_in_their_repository",
        &[
            ("MODULE.bazel", "module(name = \"rules_x\")\n"),
            ("BUILD", ""),
            ("defs.bzl", "def helper():\n    pass\n"),
            ("local/BUILD", ""),
            ("local/tc.bzl", "def register():\n    pass\n"),
            (
                "examples/demo/MODULE.bazel",
                "module(name = \"demo\")\nlocal_path_override(module_name = \"rules_x\", path = \"../..\")\n",
            ),
            ("examples/demo/defs.bzl", "def helper():\n    pass\n"),
            ("examples/demo/local/BUILD", ""),
            ("examples/demo/local/tc.bzl", "def register():\n    pass\n"),
            (
                "examples/demo/BUILD",
                "load(\"//:defs.bzl\", \"helper\")\nload(\"//local:tc.bzl\", \"register\")\nload(\"//missing:gone.bzl\", \"gone\")\nload(\"@rules_x//:defs.bzl\", root_helper = \"helper\")\nload(\"@elsewhere//:defs.bzl\", far = \"helper\")\nload(\"@//local:tc.bzl\", main_register = \"register\")\nload(\"@//:outer_only.bzl\", \"outer_only\")\n\nhelper()\nregister()\ngone()\nroot_helper()\nfar()\nmain_register()\nouter_only()\n",
            ),
            ("outer_only.bzl", "def outer_only():\n    pass\n"),
            (
                "BUILD.bazel",
                "load(\"//:defs.bzl\", \"helper\")\nload(\"//local:tc.bzl\", \"register\")\n\nhelper()\nregister()\n",
            ),
        ],
    );
    let nested = "examples/demo/BUILD::module-init";
    assert_edge(&dag, nested, "examples/demo/defs.bzl::helper");
    assert_edge(&dag, nested, "examples/demo/local/tc.bzl::register");
    // `@rules_x` is the outer repository, by the nested module's override.
    assert_edge(&dag, nested, "defs.bzl::helper");
    // (Compared exactly: the nested file's id ends with the outer one's.)
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.from == nested && edge.to == "local/tc.bzl::register"),
        "{:?}",
        dag.edges
    );
    uhdiff_test_harness::assert_unresolved_reason(
        &dag,
        "examples/demo/BUILD",
        "gone()",
        "label of the workspace's own repository not found",
    );
    // `@//` is the main repository: the nested one when it holds the file, else the
    // repository around it, which uses the nested one as a dependency.
    assert_edge(&dag, nested, "outer_only.bzl::outer_only");
    // Another repository stays a dependency boundary.
    assert_edge(&dag, nested, "ext::@elsewhere//:defs.bzl.helper");
    assert!(
        !dag.edges.iter().any(|edge| edge.to.starts_with("ext:://")),
        "{:?}",
        dag.edges
    );
    // The outer repository's own labels are unchanged.
    assert_edge(&dag, "BUILD.bazel::module-init", "defs.bzl::helper");
    assert_edge(&dag, "BUILD.bazel::module-init", "local/tc.bzl::register");
}

/// STAR3-5: the main repository's names for itself (`module(name =, repo_name =)`, a
/// `WORKSPACE` file's `workspace(name =)`) are the main repository; any other repository
/// name is external.
#[test]
fn starlark_main_repository_names_are_internal() {
    let dag = build_calls_dag(
        "starlark_main_repository_names_are_internal",
        &[
            (
                "MODULE.bazel",
                "module(name = \"my_mod\", repo_name = \"short\")\n",
            ),
            ("WORKSPACE", "workspace(name = \"wsname\")\n"),
            ("pkg/BUILD", ""),
            ("pkg/utils.bzl", "def u():\n    pass\n"),
            (
                "app/BUILD",
                "load(\"@short//pkg:utils.bzl\", a = \"u\")\nload(\"@wsname//pkg:utils.bzl\", b = \"u\")\nload(\"@my_mod//pkg:utils.bzl\", c = \"u\")\nload(\"@other//pkg:utils.bzl\", d = \"u\")\n\na()\nb()\nc()\nd()\n",
            ),
        ],
    );
    let init = "app/BUILD::module-init";
    let lines: Vec<u32> = dag
        .edges
        .iter()
        .filter(|edge| edge.from == init && edge.to == "pkg/utils.bzl::u")
        .flat_map(|edge| edge.call_lines.clone())
        .collect();
    assert_eq!(lines, vec![6, 7, 8], "{:?}", dag.edges);
    assert_edge(&dag, init, "ext::@other//pkg:utils.bzl.u");
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.contains("@short") || edge.to.contains("@wsname")),
        "{:?}",
        dag.edges
    );
}

/// STAR3-2: a function named as a value (`sorted(xs, key = _key)`, `apply(_cb, xs)`,
/// `partial.make(_cb)`) is a `function_ref`, not a call. What Bazel or a rule factory runs
/// stays a call: a rule's `implementation`, an attribute's `cfg`, `unittest.make(_impl)`.
#[test]
fn starlark_function_values_are_references() {
    let dag = build_calls_dag(
        "starlark_function_values_are_references",
        &[
            ("BUILD", ""),
            (
                "f.bzl",
                "load(\"@bazel_skylib//lib:partial.bzl\", \"partial\")\nload(\"@bazel_skylib//lib:unittest.bzl\", \"unittest\")\n\ndef _key(x):\n    return x\n\ndef _cb(x):\n    return x\n\ndef apply_it(f, xs):\n    return [f(x) for x in xs]\n\ndef sort_them(xs):\n    return sorted(xs, key = _key)\n\ndef user(xs):\n    apply_it(_cb, xs)\n    return partial.make(_cb)\n\ndef called(xs):\n    return _key(xs)\n\ndef _impl(ctx):\n    pass\n\ndef _transition_impl(settings, attr):\n    return {}\n\n_t = transition(implementation = _transition_impl, inputs = [], outputs = [])\n\nmy_rule = rule(implementation = _impl, attrs = {\"dep\": attr.label(cfg = _t)})\n\ndef _test_impl(ctx):\n    pass\n\nmy_test = unittest.make(_test_impl)\n",
            ),
        ],
    );
    assert_eq!(
        dispatch_of(&dag, "f.bzl::sort_them", "f.bzl::_key"),
        Some(DispatchKind::FunctionRef)
    );
    assert_eq!(
        dispatch_of(&dag, "f.bzl::user", "f.bzl::_cb"),
        Some(DispatchKind::FunctionRef)
    );
    assert_eq!(
        dispatch_of(&dag, "f.bzl::user", "f.bzl::apply_it"),
        Some(DispatchKind::Direct)
    );
    assert_eq!(
        dispatch_of(&dag, "f.bzl::called", "f.bzl::_key"),
        Some(DispatchKind::Direct)
    );
    assert_eq!(
        dispatch_of(&dag, "f.bzl::my_rule", "f.bzl::_impl"),
        Some(DispatchKind::Direct)
    );
    assert_eq!(
        dispatch_of(&dag, "f.bzl::my_rule", "f.bzl::_t"),
        Some(DispatchKind::Direct)
    );
    assert_eq!(
        dispatch_of(&dag, "f.bzl::_t", "f.bzl::_transition_impl"),
        Some(DispatchKind::Direct)
    );
    assert_eq!(
        dispatch_of(&dag, "f.bzl::my_test", "f.bzl::_test_impl"),
        Some(DispatchKind::Direct)
    );
}

/// STAR3-3: a call through a module-level dispatch table (`_HANDLERS[k]()`) possibly calls
/// each function the table holds, and the table references them; a call through any other
/// subscript is reported, never dropped.
#[test]
fn starlark_dispatch_table_calls_reach_every_entry() {
    use uhdiff_hir::edge::PossibleReason;

    let files: &[(&str, &str)] = &[
        ("BUILD", ""),
        (
            "t.bzl",
            "def _a():\n    pass\n\ndef _b():\n    pass\n\ndef _only():\n    pass\n\n_HANDLERS = {\"one\": _a, \"two\": _b}\n_SINGLE = [_only]\n\ndef dispatch(k):\n    _HANDLERS[k]()\n\ndef single():\n    _SINGLE[0]()\n\ndef unknown(table, k):\n    table[k]()\n",
        ),
    ];
    let dag = build_calls_dag("starlark_dispatch_table_calls_reach_every_entry", files);
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        "t.bzl::dispatch",
        "t.bzl::_a",
        PossibleReason::ReassignableBinding,
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        "t.bzl::dispatch",
        "t.bzl::_b",
        PossibleReason::ReassignableBinding,
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "t.bzl::single",
        "t.bzl::_only",
        Confidence::Certain,
    );
    assert_eq!(
        dispatch_of(&dag, "t.bzl::module-init", "t.bzl::_b"),
        Some(DispatchKind::FunctionRef)
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "t.bzl::unknown", "t.bzl::_a");
    assert_eq!(
        dag.unresolved_internal
            .iter()
            .filter(|call| call.file == "t.bzl" && call.line == 20)
            .count(),
        1,
        "{:?}",
        dag.unresolved_internal
    );
    let audit = uhdiff_test_harness::audit_calls(
        "starlark_dispatch_table_calls_reach_every_entry_audit",
        &registry(),
        files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// STAR3-4: a `def`'s default values are evaluated once, when the `def` statement runs: at
/// load time (`module_init`) for a top-level function, never by the function itself.
#[test]
fn starlark_default_arguments_run_at_load_time() {
    let dag = build_calls_dag(
        "starlark_default_arguments_run_at_load_time",
        &[
            ("BUILD", ""),
            (
                "d.bzl",
                "def _key(x):\n    return x\n\ndef defaults(x = _key(\"d\")):\n    return x\n\ndef outer():\n    def inner(y = _key(\"i\")):\n        return y\n    return inner\n",
            ),
        ],
    );
    assert_edge(&dag, "d.bzl::module-init", "d.bzl::_key");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "d.bzl::defaults", "d.bzl::_key");
    // A nested `def` is run by its enclosing function.
    assert_edge(&dag, "d.bzl::outer", "d.bzl::_key");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "d.bzl::outer.inner", "d.bzl::_key");
}

/// STAR3-6: a build file written for another repository (`third_party/zlib.BUILD`, the
/// `build_file` of a repository rule) is Starlark; it reaches the workspace through the main
/// repository's name, while its `//` and package-relative labels name the other repository's
/// files, never the workspace's.
#[test]
fn starlark_build_file_overlays_are_indexed() {
    use std::path::Path;
    use uhdiff_hir::language::Adapter as _;

    let adapter = StarlarkAdapter::default();
    for name in [
        "third_party/zlib.BUILD",
        "third_party/zlib.BUILD.bazel",
        "third_party/BUILD.zlib.bazel",
        "deps.MODULE.bazel",
        "WORKSPACE.bzlmod",
        "REPO.bazel",
    ] {
        assert!(adapter.matches_path(Path::new(name)), "{name}");
    }
    // STAR4-1: a bare `BUILD.<suffix>` is test data or a golden file (gazelle's
    // `BUILD.in` / `BUILD.out`), a template or another tool's file, never a build file.
    for name in [
        "BUILD.md",
        "BUILD.gn",
        "BUILD.tpl",
        "BUILDING",
        "x.BUILD.txt",
        "third_party/BUILD.zlib",
        "gazelle/bzl/testdata/simple/BUILD.in",
        "gazelle/bzl/testdata/simple/BUILD.out",
        "testdata/BUILD.want",
        "testdata/BUILD.golden",
        "testdata/BUILD.old",
        "testdata/BUILD.bazel.out",
        "BUILD..bazel",
        ".BUILD",
        ".MODULE.bazel",
    ] {
        assert!(!adapter.matches_path(Path::new(name)), "{name}");
    }

    let dag = build_calls_dag(
        "starlark_build_file_overlays_are_indexed",
        &[
            ("MODULE.bazel", "module(name = \"demo\")\n"),
            ("BUILD", ""),
            ("defs.bzl", "def at_root():\n    pass\n"),
            ("pkg/BUILD", ""),
            ("pkg/defs.bzl", "def copts_for(name):\n    return []\n"),
            ("third_party/BUILD", ""),
            ("third_party/local.bzl", "def beside():\n    pass\n"),
            (
                "third_party/zlib.BUILD",
                "load(\"@demo//pkg:defs.bzl\", \"copts_for\")\nload(\"//:defs.bzl\", \"at_root\")\nload(\":local.bzl\", \"beside\")\n\ncc_library(name = \"zlib\", copts = copts_for(\"zlib\"))\nat_root()\nbeside()\n",
            ),
        ],
    );
    let init = "third_party/zlib.BUILD::module-init";
    assert_edge(&dag, init, "pkg/defs.bzl::copts_for");
    assert_edge(&dag, init, "ext::native.cc_library");
    // The overlay's own repository is not the workspace.
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, init, "defs.bzl::at_root");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, init, "third_party/local.bzl::beside");
}

/// STAR3-7: only functions Bazel's API has on a context object are `ext::bazel.` boundaries
/// (`ctx.actions.run`, `ctx.fragments.cpp.<member>`); any other member of a value that is a
/// context by its name alone is a call on a value of unknown type, never an invented id.
#[test]
fn starlark_context_boundaries_are_real_api_members() {
    let dag = build_calls_dag(
        "starlark_context_boundaries_are_real_api_members",
        &[
            ("BUILD", ""),
            (
                "c.bzl",
                "def _impl(ctx):\n    ctx.actions.run(outputs = [], executable = \"x\")\n    ctx.fragments.cpp.minimum_os_version()\n    ctx.label.relative(\":x\")\n    ctx.helper_that_does_not_exist()\n    ctx.actions.not_an_action()\n\nmy_rule = rule(implementation = _impl)\n\ndef not_a_rule(ctx):\n    ctx.compile(1)\n\ndef _repo_impl(rctx):\n    rctx.execute([\"true\"])\n    rctx.helper()\n\nmy_repo = repository_rule(implementation = _repo_impl)\n",
            ),
        ],
    );
    assert_edge(&dag, "c.bzl::_impl", "ext::bazel.ctx.actions.run");
    assert_edge(
        &dag,
        "c.bzl::_impl",
        "ext::bazel.ctx.fragments.cpp.minimum_os_version",
    );
    assert_edge(&dag, "c.bzl::_impl", "ext::bazel.ctx.label.relative");
    assert_edge(
        &dag,
        "c.bzl::_repo_impl",
        "ext::bazel.repository_ctx.execute",
    );
    for invented in [
        "helper_that_does_not_exist",
        "not_an_action",
        "compile",
        "helper",
    ] {
        assert!(
            !dag.edges.iter().any(|edge| edge.to.ends_with(invented)),
            "{invented}: {:?}",
            dag.edges
        );
    }
    for (line, expression) in [
        (5, "ctx.helper_that_does_not_exist()"),
        (6, "ctx.actions.not_an_action()"),
        (11, "ctx.compile()"),
        (15, "rctx.helper()"),
    ] {
        assert!(
            dag.unresolved_internal
                .iter()
                .any(|call| call.file == "c.bzl" && call.line == line),
            "{expression}: {:?}",
            dag.unresolved_internal
        );
    }
}

/// XL4-1 (recursive groups): a cycle that test code joins still holds production code, so
/// the group is test code only when every member is.
#[test]
fn recursive_group_is_test_only_when_every_member_is() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "recursive_group_is_test_only_when_every_member_is",
        &registry(),
        &[
            ("MODULE.bazel", "module(name = \"demo\")\n"),
            ("lib/BUILD", ""),
            (
                "lib/a.bzl",
                "load(\"//tests:b.bzl\", \"b\")\n\ndef a(n):\n    b(n)\n",
            ),
            ("tests/BUILD", ""),
            (
                "tests/b.bzl",
                "load(\"//lib:a.bzl\", \"a\")\n\ndef b(n):\n    a(n)\n",
            ),
            (
                "tests/c.bzl",
                "def c(n):\n    d(n)\n\ndef d(n):\n    c(n)\n",
            ),
        ],
    );
    let group_of = |member: &str| {
        dag.nodes
            .iter()
            .find(|node| {
                node.members.len() > 1 && node.members.iter().any(|id| id.ends_with(member))
            })
            .unwrap_or_else(|| panic!("no recursive group with {member}: {:?}", dag.nodes))
    };
    assert!(
        !group_of("lib/a.bzl::a").is_test,
        "mixed group is production"
    );
    assert!(group_of("tests/c.bzl::c").is_test, "all-test group is test");
}
