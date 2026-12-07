//! Unit tests for the candidate-selection rungs of [`crate::calls`], built from hand-written
//! HIR so they do not depend on any language adapter.

use crate::calls;
use uhdiff_hir::edge::{DispatchKind, PossibleReason};
use uhdiff_hir::hir::{
    self, Binding, BindingSource, Callable, CallableKind, Field, Import, ModDecl, Param, TypeDecl,
    TypeKind, Visibility,
};
use uhdiff_hir::language::Registry;
use uhdiff_hir::parse::discover::WorkspaceMeta;
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::{ExtractedFile, Workspace};

/// A span covering lines `start..=end` (bytes are line numbers times 100).
fn span(start: u32, end: u32) -> Span {
    Span::new(
        start,
        end,
        start.saturating_mul(100),
        end.saturating_mul(100).saturating_add(99),
    )
}

/// A class `name` declared at `line`.
fn class(name: &str, line: u32) -> TypeDecl {
    TypeDecl::new(
        name.to_owned(),
        TypeKind::Struct,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        None,
        span(line, line.saturating_add(1)),
    )
}

/// A callable `name` (a method of `owner`, else a free function) at `line`.
fn callable(
    name: &str,
    owner: Option<&str>,
    params: &[&str],
    returns: &[&str],
    line: u32,
) -> Callable {
    Callable::new(
        name.to_owned(),
        if owner.is_some() {
            CallableKind::Method
        } else {
            CallableKind::Function
        },
        owner.map(str::to_owned),
        Vec::new(),
        params
            .iter()
            .map(|param| Param::new(Some("p".to_owned()), (*param).to_owned()))
            .collect(),
        returns.iter().map(|ret| (*ret).to_owned()).collect(),
        span(line, line.saturating_add(2)),
    )
}

/// JAVA-4: an argument recorded as `#expr:<chain>` (`add(Spec.of(n))`) is typed by the
/// resolver like a receiver chain, so it picks the overload taking the chain's type
/// (`add(Spec)`) instead of every overload of the arity.
#[test]
fn expression_argument_is_typed_for_overload_narrowing() {
    let hir = hir::File {
        types: vec![class("Spec", 1), class("Name", 4)],
        callables: vec![
            callable("add", None, &["Spec"], &[], 10),
            callable("add", None, &["Name"], &[], 20),
            callable("of", Some("Spec"), &["Name"], &["Spec"], 30).with_static(true),
            callable("run", None, &["Name"], &[], 40),
        ],
        calls: vec![
            hir::CallSite::new("add".to_owned(), None, Vec::new(), Some(3), span(41, 41))
                .with_arg_count(1)
                .with_arg_types(vec![Some("#expr:Spec.of()".to_owned())]),
        ],
        ..hir::File::default()
    };
    let file = ExtractedFile::new(
        "app/app.go".to_owned(),
        "go",
        false,
        hir::File {
            package: Some("app".to_owned()),
            ..hir
        },
    );
    let meta = WorkspaceMeta {
        go_modules: vec!["example.com/app".to_owned()],
        ..WorkspaceMeta::default()
    };
    let index = Workspace::build(vec![file], meta, false);
    let resolved = calls::resolve_all(&index, &Registry::new());
    let targets: Vec<(&str, Option<&str>)> = resolved
        .edges
        .iter()
        .filter_map(|edge| {
            let target = index.callables.get(edge.to.idx())?;
            (target.name == "add").then(|| {
                (
                    target.name.as_str(),
                    target.param_types.first().map(String::as_str),
                )
            })
        })
        .collect();
    assert_eq!(targets, vec![("add", Some("Spec"))]);
}

/// T4 (`RUST4-4`): crate-tree `Visibility::Public` macros reached through `use pkg::ensure`
/// resolve across `#[cfg]` alternatives even when a private module shares the name, while
/// unexported `Visibility::Module` macros stay unresolved.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end crate-tree macro visibility fixture setup and assertions"
)]
fn t4_crate_tree_public_macros_resolve_across_cfgs_and_hide_private_macros() {
    let lib_hir = hir::File {
        mod_decls: vec![
            ModDecl::new("ensure".to_owned(), false, false, span(1, 1)),
            ModDecl::new("macros".to_owned(), false, false, span(2, 2)),
        ],
        ..hir::File::default()
    };
    let ensure_mod_hir = hir::File::default();
    let macros_hir = hir::File {
        callables: vec![
            Callable::new(
                "ensure".to_owned(),
                CallableKind::Macro,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(1, 3),
            )
            .with_visibility(Visibility::Public),
            Callable::new(
                "ensure".to_owned(),
                CallableKind::Macro,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(5, 7),
            )
            .with_visibility(Visibility::Public),
            Callable::new(
                "hidden".to_owned(),
                CallableKind::Macro,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(9, 11),
            )
            .with_visibility(Visibility::Module),
        ],
        ..hir::File::default()
    };
    let user_hir = hir::File {
        imports: vec![
            Import::new(
                "pkg".to_owned(),
                Some("ensure".to_owned()),
                None,
                false,
                span(1, 1),
            ),
            Import::new(
                "pkg".to_owned(),
                Some("hidden".to_owned()),
                None,
                false,
                span(2, 2),
            ),
        ],
        callables: vec![callable("check", None, &[], &[], 5)],
        calls: vec![
            hir::CallSite::new("ensure!".to_owned(), None, Vec::new(), Some(0), span(6, 6))
                .with_macro_invocation(true),
            hir::CallSite::new("hidden!".to_owned(), None, Vec::new(), Some(0), span(7, 7))
                .with_macro_invocation(true),
        ],
        ..hir::File::default()
    };
    let mut lib_file = ExtractedFile::new("src/lib.rs".to_owned(), "rust", false, lib_hir);
    lib_file.mod_candidates = vec![
        vec!["src/ensure.rs".to_owned()],
        vec!["src/macros.rs".to_owned()],
    ];
    let index = Workspace::build(
        vec![
            lib_file,
            ExtractedFile::new("src/ensure.rs".to_owned(), "rust", false, ensure_mod_hir),
            ExtractedFile::new("src/macros.rs".to_owned(), "rust", false, macros_hir),
            ExtractedFile::new("tests/use_macro.rs".to_owned(), "rust", true, user_hir)
                .with_import_resolutions(vec![
                    Some("src/ensure.rs".to_owned()),
                    Some("src/lib.rs".to_owned()),
                ]),
        ],
        WorkspaceMeta::default(),
        true,
    );
    let resolved = calls::resolve_all(&index, &Registry::new());
    let macro_edges: Vec<(&str, Option<PossibleReason>)> = resolved
        .edges
        .iter()
        .filter_map(|edge| {
            let target = index.callables.get(edge.to.idx())?;
            (edge.line == 6).then_some((target.qualified_name.as_str(), edge.possible))
        })
        .collect();
    assert_eq!(
        macro_edges,
        vec![
            (
                "src/macros.rs::ensure#1",
                Some(PossibleReason::AlternativeDefinition)
            ),
            (
                "src/macros.rs::ensure#5",
                Some(PossibleReason::AlternativeDefinition)
            ),
        ]
    );
    assert!(
        resolved
            .unresolved
            .iter()
            .any(|unres| unres.line == 7 && unres.reason == "unresolved macro"),
        "expected unresolved hidden!(): {:?}",
        resolved.unresolved
    );
}

/// T6 (`RUST3-8`) & T8: operator calls filter `owner_is_ref` against `receiver_is_ref` while
/// `PartialEq` (`#eq`) and `.m()` keep auto-ref, `call.is_field_call` prefers function-typed
/// fields over same-named methods, and missing methods report `"method not found on receiver
/// type"` without an `ext::provided.*` fallback.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "single synthetic Rust HIR fixture exercising T6 refness and T8 field/missing-method calls"
)]
fn t6_and_t8_operator_ref_field_call_and_missing_method() {
    let hir = hir::File {
        types: vec![TypeDecl::new(
            "Vec2".to_owned(),
            TypeKind::Struct,
            Vec::new(),
            vec![Field::new(
                Some("run".to_owned()),
                "func()".to_owned(),
                span(2, 2),
            )],
            Vec::new(),
            None,
            span(1, 3),
        )],
        callables: vec![
            callable("add", Some("Vec2"), &["Vec2"], &["Vec2"], 5)
                .with_implements(Some("Add".to_owned()))
                .with_owner_is_ref(false),
            callable("add", Some("Vec2"), &["Vec2"], &["Vec2"], 10)
                .with_implements(Some("Add".to_owned()))
                .with_owner_is_ref(true),
            callable("eq", Some("Vec2"), &["Vec2"], &["bool"], 15)
                .with_implements(Some("PartialEq".to_owned()))
                .with_owner_is_ref(false),
            callable("run", Some("Vec2"), &[], &[], 20),
            callable("tag", Some("Vec2"), &[], &[], 25)
                .with_implements(Some("Tagger".to_owned()))
                .with_owner_is_ref(true),
            callable("caller", None, &["Vec2", "Vec2"], &[], 30),
        ],
        bindings: vec![
            Binding::new(
                "val".to_owned(),
                BindingSource::ExplicitType {
                    type_name: "Vec2".to_owned(),
                },
                Some(5),
                span(30, 38),
                span(30, 30),
            ),
            Binding::new(
                "r".to_owned(),
                BindingSource::ExplicitType {
                    type_name: "&Vec2".to_owned(),
                },
                Some(5),
                span(30, 38),
                span(30, 30),
            ),
        ],
        calls: vec![
            hir::CallSite::new(
                "#add".to_owned(),
                Some("val".to_owned()),
                Vec::new(),
                Some(5),
                span(31, 31),
            )
            .with_receiver_is_ref(Some(false)),
            hir::CallSite::new(
                "#add".to_owned(),
                Some("r".to_owned()),
                Vec::new(),
                Some(5),
                span(32, 32),
            )
            .with_receiver_is_ref(Some(true)),
            hir::CallSite::new(
                "#eq".to_owned(),
                Some("r".to_owned()),
                Vec::new(),
                Some(5),
                span(33, 33),
            )
            .with_receiver_is_ref(Some(true)),
            hir::CallSite::new(
                "tag".to_owned(),
                Some("val".to_owned()),
                Vec::new(),
                Some(5),
                span(34, 34),
            )
            .with_receiver_is_ref(Some(false)),
            hir::CallSite::new(
                "run".to_owned(),
                Some("val".to_owned()),
                Vec::new(),
                Some(5),
                span(35, 35),
            )
            .with_field_call(true),
            hir::CallSite::new(
                "nope".to_owned(),
                Some("val".to_owned()),
                Vec::new(),
                Some(5),
                span(36, 36),
            ),
        ],
        ..hir::File::default()
    };
    let index = Workspace::build(
        vec![ExtractedFile::new(
            "src/lib.rs".to_owned(),
            "rust",
            false,
            hir,
        )],
        WorkspaceMeta::default(),
        false,
    );
    let resolved = calls::resolve_all(&index, &Registry::new());
    let edge_at = |line: u32| -> Vec<(u32, Option<PossibleReason>)> {
        resolved
            .edges
            .iter()
            .filter(|edge| edge.line == line)
            .filter_map(|edge| {
                index
                    .callables
                    .get(edge.to.idx())
                    .map(|target| (target.span.start_line, edge.possible))
            })
            .collect()
    };
    assert_eq!(edge_at(31), vec![(5, None)]);
    assert_eq!(edge_at(32), vec![(10, None)]);
    assert_eq!(edge_at(33), vec![(15, None)]);
    assert_eq!(edge_at(34), vec![(25, None)]);
    assert!(
        edge_at(35).is_empty(),
        "(self.run)() must not call method run"
    );
    assert!(
        resolved
            .unresolved
            .iter()
            .any(|unres| unres.line == 35 && unres.reason == "call through a function-typed field"),
        "expected function-typed field reason: {:?}",
        resolved.unresolved
    );
    assert!(
        resolved
            .unresolved
            .iter()
            .any(|unres| unres.line == 36 && unres.reason == "method not found on receiver type"),
        "expected method not found reason: {:?}",
        resolved.unresolved
    );
    assert!(
        resolved.externals.is_empty(),
        "unexpected provided externals: {:?}",
        resolved.externals
    );
}

/// T10 (`RUST3-9` / `XL3-5`): C-ABI cross-language linking requires `is_c_exported` /
/// `c_abi_export` and non-private visibility on Rust targets.
#[test]
fn t10_c_abi_narrows_to_exported_public_rust_symbols() {
    let rs_hir = hir::File {
        callables: vec![
            callable("rs_pub_exported", None, &[], &[], 1)
                .with_visibility(Visibility::Public)
                .with_c_exported(true),
            callable("rs_internal_alias", None, &[], &[], 5)
                .with_visibility(Visibility::Public)
                .with_c_exported(true)
                .with_c_abi_export(Some("custom_c_sym".to_owned())),
            callable("rs_plain_pub", None, &[], &[], 10).with_visibility(Visibility::Public),
            callable("rs_private_mangle", None, &[], &[], 15)
                .with_visibility(Visibility::Module)
                .with_c_exported(true),
        ],
        ..hir::File::default()
    };
    let c_hir = hir::File {
        callables: vec![callable("c_main", None, &[], &[], 1)],
        calls: vec![
            hir::CallSite::new(
                "rs_pub_exported".to_owned(),
                None,
                Vec::new(),
                Some(0),
                span(2, 2),
            ),
            hir::CallSite::new(
                "custom_c_sym".to_owned(),
                None,
                Vec::new(),
                Some(0),
                span(3, 3),
            ),
            hir::CallSite::new(
                "rs_plain_pub".to_owned(),
                None,
                Vec::new(),
                Some(0),
                span(4, 4),
            ),
            hir::CallSite::new(
                "rs_private_mangle".to_owned(),
                None,
                Vec::new(),
                Some(0),
                span(5, 5),
            ),
        ],
        ..hir::File::default()
    };
    let index = Workspace::build(
        vec![
            ExtractedFile::new("src/lib.rs".to_owned(), "rust", false, rs_hir),
            ExtractedFile::new("csrc/main.c".to_owned(), "cpp", false, c_hir),
        ],
        WorkspaceMeta::default(),
        false,
    );
    let resolved = calls::resolve_all(&index, &Registry::new());
    let linked: Vec<(u32, &str)> = resolved
        .edges
        .iter()
        .filter_map(|edge| {
            index
                .callables
                .get(edge.to.idx())
                .map(|target| (edge.line, target.name.as_str()))
        })
        .collect();
    assert_eq!(
        linked,
        vec![(2, "rs_pub_exported"), (3, "rs_internal_alias")]
    );
}

/// PY4-3, PY4-6, PY4-8, PY3-11, and JAVA5-7 (workspace SAM): verifies `#dep:` alias refs,
/// `#fn_table:`/`#fn_table_read:` dispatch tables, class `FunctionValue` constructors,
/// `@singledispatch` `#dispatch:` + span disambiguation, and `<lambda>:N` workspace SAM
/// overload narrowing.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "multi-file synthetic Python HIR fixture covering PY4-3, PY4-6, PY4-8, PY3-11, and JAVA5-7 SAM"
)]
fn py_dep_fn_table_class_ref_singledispatch_and_lambda_sam_arity() {
    let deps_hir = hir::File {
        types: vec![
            TypeDecl::new(
                "SessionDep".to_owned(),
                TypeKind::Alias,
                Vec::new(),
                vec![Field::new(
                    Some(format!("{}0", hir::ANNOTATED_DEP_PREFIX)),
                    "get_db".to_owned(),
                    span(2, 2),
                )],
                Vec::new(),
                Some("Session".to_owned()),
                span(2, 2),
            ),
            TypeDecl::new(
                "Maker".to_owned(),
                TypeKind::Struct,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                None,
                span(5, 7),
            ),
        ],
        bindings: vec![
            Binding::new(
                "#fn_table:TEXT_STREAMS".to_owned(),
                BindingSource::FunctionValue {
                    target: "open_a".to_owned(),
                },
                None,
                span(1, 20),
                span(10, 10),
            )
            .with_possible(Some(PossibleReason::ReassignableBinding)),
        ],
        callables: vec![
            callable("get_db", None, &[], &[], 1),
            callable("__init__", Some("Maker"), &[], &[], 6),
            callable("open_a", None, &[], &[], 8),
        ],
        ..hir::File::default()
    };
    let app_hir = hir::File {
        imports: vec![
            Import::new(
                "deps".to_owned(),
                Some("SessionDep".to_owned()),
                None,
                false,
                span(1, 1),
            ),
            Import::new(
                "deps".to_owned(),
                Some("TEXT_STREAMS".to_owned()),
                None,
                false,
                span(2, 2),
            ),
            Import::new(
                "deps".to_owned(),
                Some("Maker".to_owned()),
                None,
                false,
                span(3, 3),
            ),
        ],
        types: vec![
            TypeDecl::new(
                "Zero".to_owned(),
                TypeKind::Interface,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                None,
                span(4, 5),
            ),
            TypeDecl::new(
                "One".to_owned(),
                TypeKind::Interface,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                None,
                span(6, 7),
            ),
        ],
        callables: vec![
            Callable::new(
                "run".to_owned(),
                CallableKind::Method,
                Some("Zero".to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(5, 5),
            )
            .with_body(false),
            Callable::new(
                "apply".to_owned(),
                CallableKind::Method,
                Some("One".to_owned()),
                Vec::new(),
                vec![Param::new(Some("s".to_owned()), "String".to_owned())],
                Vec::new(),
                span(7, 7),
            )
            .with_body(false),
            callable("route", None, &["SessionDep"], &[], 10),
            callable("show", None, &["x"], &[], 15),
            callable("_", None, &[""], &[], 18),
            callable("_", None, &["String"], &[], 22),
            callable("call_site", None, &["x"], &[], 25),
            callable("ws", None, &["Zero"], &[], 30),
            callable("ws", None, &["One"], &[], 31),
        ],
        bindings: vec![
            Binding::new(
                "op".to_owned(),
                BindingSource::FieldAccess {
                    expr: "#fn_table_read:TEXT_STREAMS".to_owned(),
                },
                Some(6),
                span(25, 35),
                span(25, 25),
            ),
            Binding::new(
                "mk".to_owned(),
                BindingSource::FunctionValue {
                    target: "Maker".to_owned(),
                },
                Some(6),
                span(25, 35),
                span(25, 25),
            ),
            Binding::new(
                "#dispatch:show".to_owned(),
                BindingSource::FunctionValue {
                    target: "int::_".to_owned(),
                },
                None,
                span(18, 20),
                span(18, 18),
            ),
            Binding::new(
                "#dispatch:show".to_owned(),
                BindingSource::FunctionValue {
                    target: "String::_".to_owned(),
                },
                None,
                span(22, 24),
                span(22, 22),
            ),
        ],
        calls: vec![
            hir::CallSite::new("op".to_owned(), None, Vec::new(), Some(6), span(26, 26)),
            hir::CallSite::new("show".to_owned(), None, Vec::new(), Some(6), span(27, 27))
                .with_arg_count(1)
                .with_arg_types(vec![Some("int".to_owned())]),
            hir::CallSite::new("show".to_owned(), None, Vec::new(), Some(6), span(28, 28))
                .with_arg_count(1),
            hir::CallSite::new("ws".to_owned(), None, Vec::new(), Some(6), span(29, 29))
                .with_arg_count(1)
                .with_arg_types(vec![Some("<lambda>:1".to_owned())]),
            hir::CallSite::new("_".to_owned(), None, Vec::new(), Some(6), span(19, 19))
                .with_function_reference(true),
            hir::CallSite::new("mk".to_owned(), None, Vec::new(), Some(6), span(32, 32)),
            hir::CallSite::new("Maker".to_owned(), None, Vec::new(), Some(6), span(33, 33))
                .with_function_reference(true),
        ],
        ..hir::File::default()
    };
    let index = Workspace::build(
        vec![
            ExtractedFile::new("deps.py".to_owned(), "python", false, deps_hir),
            ExtractedFile::new("app.py".to_owned(), "python", false, app_hir)
                .with_import_resolutions(vec![
                    Some("deps.py".to_owned()),
                    Some("deps.py".to_owned()),
                    Some("deps.py".to_owned()),
                ]),
        ],
        WorkspaceMeta::default(),
        false,
    );
    let resolved = calls::resolve_all(&index, &Registry::new());
    // PY4-3: route -> get_db [FunctionRef]
    assert!(
        resolved.edges.iter().any(|edge| {
            index
                .callables
                .get(edge.from.idx())
                .is_some_and(|caller| caller.name == "route")
                && index
                    .callables
                    .get(edge.to.idx())
                    .is_some_and(|target| target.name == "get_db")
                && edge.dispatch == DispatchKind::FunctionRef
        }),
        "expected PY4-3 route -> get_db ref: {:?}",
        resolved.edges
    );
    // PY4-6: op() on line 26 -> open_a [ReassignableBinding]
    assert!(
        resolved.edges.iter().any(|edge| {
            edge.line == 26
                && index
                    .callables
                    .get(edge.to.idx())
                    .is_some_and(|target| target.name == "open_a")
                && edge.possible == Some(PossibleReason::ReassignableBinding)
        }),
        "expected PY4-6 fn_table target open_a: {:?}",
        resolved.edges
    );
    // PY3-11: show(1) on line 27 -> _#18 Certain; show(unk) on line 28 -> show Certain + _#18/_#22 Possible
    let line27: Vec<(u32, Option<PossibleReason>)> = resolved
        .edges
        .iter()
        .filter(|edge| edge.line == 27)
        .filter_map(|edge| {
            index
                .callables
                .get(edge.to.idx())
                .map(|target| (target.span.start_line, edge.possible))
        })
        .collect();
    assert_eq!(line27, vec![(18, None)]);
    let line28: Vec<(u32, Option<PossibleReason>)> = resolved
        .edges
        .iter()
        .filter(|edge| edge.line == 28)
        .filter_map(|edge| {
            index
                .callables
                .get(edge.to.idx())
                .map(|target| (target.span.start_line, edge.possible))
        })
        .collect();
    assert_eq!(
        line28,
        vec![
            (15, None),
            (18, Some(PossibleReason::AlternativeDefinition)),
            (22, Some(PossibleReason::AlternativeDefinition)),
        ]
    );
    // PY3-11: decorator-span disambiguation on line 19 -> only _#18 Certain
    let line19: Vec<(u32, Option<PossibleReason>)> = resolved
        .edges
        .iter()
        .filter(|edge| edge.line == 19)
        .filter_map(|edge| {
            index
                .callables
                .get(edge.to.idx())
                .map(|target| (target.span.start_line, edge.possible))
        })
        .collect();
    assert_eq!(line19, vec![(18, None)]);
    // JAVA5-7: <lambda>:1 narrows ws to ws(One) at line 31
    let line29: Vec<(u32, Option<PossibleReason>)> = resolved
        .edges
        .iter()
        .filter(|edge| edge.line == 29)
        .filter_map(|edge| {
            index
                .callables
                .get(edge.to.idx())
                .map(|target| (target.span.start_line, edge.possible))
        })
        .collect();
    assert_eq!(line29, vec![(31, None)]);
    // PY4-8: mk() (via FunctionValue to class Maker) and Maker ref -> Maker.__init__
    assert!(
        resolved.edges.iter().any(|edge| {
            edge.line == 32
                && index
                    .callables
                    .get(edge.to.idx())
                    .is_some_and(|target| target.name == "__init__")
                && edge.dispatch == DispatchKind::Direct
        }),
        "expected PY4-8 mk() -> Maker.__init__: {:?}",
        resolved.edges
    );
    assert!(
        resolved.edges.iter().any(|edge| {
            edge.line == 33
                && index
                    .callables
                    .get(edge.to.idx())
                    .is_some_and(|target| target.name == "__init__")
                && edge.dispatch == DispatchKind::FunctionRef
        }),
        "expected PY4-8 Maker ref -> Maker.__init__: {:?}",
        resolved.edges
    );
}
