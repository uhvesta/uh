//! Unit tests for the type DAG builder and scope lookups in [`crate::types`], built
//! from hand-written HIR so they do not depend on any language adapter.

use crate::calls;
use crate::type_dag;
use crate::types::{ResolvedType, find_binding_in_scope, match_file_import, resolve_expr_type};
use uhdiff_hir::edge::{Confidence, DispatchKind, PossibleReason};
use uhdiff_hir::hir::{
    self, BindingSource, Callable, CallableKind, Field, Import, MethodSig, Param, TypeDecl,
    TypeKind,
};
use uhdiff_hir::ids::FileId;
use uhdiff_hir::language::Registry;
use uhdiff_hir::parse::discover::WorkspaceMeta;
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::{ExtractedFile, TypeLookup, Workspace};
use uhdiff_report::DagEdge;

/// A span covering lines `start..=end` (bytes are line numbers times 100).
fn span(start: u32, end: u32) -> Span {
    Span::new(
        start,
        end,
        start.saturating_mul(100),
        end.saturating_mul(100).saturating_add(99),
    )
}

/// A Go file in package `package` with the given declarations.
fn go_file(path: &str, package: &str, decls: hir::File) -> ExtractedFile {
    let file = hir::File {
        package: Some(package.to_owned()),
        ..decls
    };
    ExtractedFile::new(path.to_owned(), "go", false, file)
}

fn ws(files: Vec<ExtractedFile>) -> Workspace {
    let meta = WorkspaceMeta {
        go_modules: vec!["example.com/app".to_owned()],
        ..WorkspaceMeta::default()
    };
    Workspace::build(files, meta, false)
}

fn strukt(name: &str, line: u32) -> TypeDecl {
    TypeDecl::new(
        name.to_owned(),
        TypeKind::Struct,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        None,
        span(line, line.saturating_add(5)),
    )
}

fn iface(name: &str, type_params: &[&str], sigs: Vec<MethodSig>, embeds: &[&str]) -> TypeDecl {
    TypeDecl::new(
        name.to_owned(),
        TypeKind::Interface,
        type_params
            .iter()
            .map(|param| (*param).to_owned())
            .collect(),
        embeds
            .iter()
            .map(|embed| Field::new(None, (*embed).to_owned(), span(2, 2)))
            .collect(),
        sigs.iter().map(|sig| sig.name.clone()).collect(),
        None,
        span(1, 5),
    )
    .with_method_sigs(sigs)
}

fn sig(name: &str, params: &[&str], returns: &[&str]) -> MethodSig {
    MethodSig::new(
        name.to_owned(),
        params.iter().map(|param| (*param).to_owned()).collect(),
    )
    .with_return_types(returns.iter().map(|ret| (*ret).to_owned()).collect())
}

fn method(owner: &str, name: &str, params: &[&str], returns: &[&str], line: u32) -> Callable {
    Callable::new(
        name.to_owned(),
        CallableKind::Method,
        Some(owner.to_owned()),
        Vec::new(),
        params
            .iter()
            .map(|param| Param::new(None, (*param).to_owned()))
            .collect(),
        returns.iter().map(|ret| (*ret).to_owned()).collect(),
        span(line, line.saturating_add(2)),
    )
}

/// The `implements` edges of the type DAG.
fn implements(index: &Workspace) -> Vec<DagEdge> {
    type_dag::build(index)
        .edges
        .into_iter()
        .filter(|edge| edge.dispatch == DispatchKind::Implements)
        .collect()
}

fn has_implements(edges: &[DagEdge], from: &str, to: &str) -> bool {
    edges
        .iter()
        .any(|edge| edge.from.ends_with(from) && edge.to.ends_with(to))
}

#[test]
fn implements_compares_result_types() {
    let hir = hir::File {
        types: vec![
            iface("Timer", &[], vec![sig("Stop", &[], &["bool"])], &[]),
            iface("Flusher", &[], vec![sig("Flush", &[], &["error"])], &[]),
            strukt("ticker", 10),
            strukt("timer", 20),
        ],
        callables: vec![
            method("ticker", "Stop", &[], &[], 30),
            method("ticker", "Flush", &[], &[], 40),
            method("timer", "Stop", &[], &["bool"], 50),
            method("timer", "Flush", &[], &["error"], 60),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![go_file("clock/clock.go", "clock", hir)]);
    let edges = implements(&index);
    assert!(has_implements(&edges, ".timer", ".Timer"));
    assert!(has_implements(&edges, ".timer", ".Flusher"));
    assert!(!has_implements(&edges, ".ticker", ".Timer"));
    assert!(!has_implements(&edges, ".ticker", ".Flusher"));
}

#[test]
fn implements_tells_no_params_from_unknown_params() {
    let hir = hir::File {
        types: vec![
            // `Stop()` takes nothing: `Stop(ctx)` does not satisfy it.
            iface("Ticker", &[], vec![sig("Stop", &[], &[])], &[]),
            // Parameters mentioning `T` were dropped by the adapter, so they are unknown.
            iface("Map", &["T any"], vec![sig("Put", &[], &["error"])], &[]),
            strukt("client", 10),
        ],
        callables: vec![
            method("client", "Stop", &["context.Context"], &[], 30),
            method("client", "Put", &["string"], &["error"], 40),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![go_file("otel/client.go", "otel", hir)]);
    let edges = implements(&index);
    assert!(!has_implements(&edges, ".client", ".Ticker"));
    assert!(has_implements(&edges, ".client", ".Map"));
}

#[test]
fn implements_treats_type_parameter_results_as_wildcards() {
    let hir = hir::File {
        types: vec![
            iface(
                "Getter",
                &["V any"],
                vec![sig("Get", &[], &["V", "error"])],
                &[],
            ),
            strukt("store", 10),
            strukt("single", 20),
        ],
        callables: vec![
            method("store", "Get", &["string"], &["*Blob", "error"], 30),
            method("single", "Get", &["string"], &["error"], 40),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![go_file("lossy/map.go", "lossy", hir)]);
    let edges = implements(&index);
    assert!(has_implements(&edges, ".store", ".Getter"));
    assert!(!has_implements(&edges, ".single", ".Getter"));
}

#[test]
fn implements_of_interface_embedding_third_party_interface_is_possible() {
    let hir = hir::File {
        imports: vec![
            Import::new(
                "github.com/acme/remote".to_owned(),
                None,
                None,
                false,
                span(1, 1),
            ),
            Import::new("io".to_owned(), None, None, false, span(1, 1)),
        ],
        types: vec![
            iface(
                "Queue",
                &[],
                vec![sig("Capabilities", &[], &["error"])],
                &["remote.Server"],
            ),
            iface(
                "Device",
                &[],
                vec![sig("Sync", &[], &["error"])],
                &["io.ReaderAt"],
            ),
            strukt("provider", 10),
        ],
        callables: vec![
            method("provider", "Capabilities", &[], &["error"], 30),
            method("provider", "Sync", &[], &["error"], 40),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![go_file("builder/queue.go", "builder", hir)]);
    let edges = implements(&index);
    let queue = edges
        .iter()
        .find(|edge| edge.to.ends_with(".Queue"))
        .expect("an implements edge to Queue");
    assert_eq!(queue.confidence, Confidence::Possible);
    assert_eq!(queue.reason, Some(PossibleReason::DispatchNoEvidence));
    // Standard-library embeds are flattened by the adapter, so the requirement set is closed.
    let device = edges
        .iter()
        .find(|edge| edge.to.ends_with(".Device"))
        .expect("an implements edge to Device");
    assert_eq!(device.confidence, Confidence::Certain);
}

#[test]
fn binding_lookup_prefers_local_then_same_file_then_sibling_file() {
    let global = |name: &str, ty: &str| {
        hir::Binding::new(
            name.to_owned(),
            BindingSource::ExplicitType {
                type_name: ty.to_owned(),
            },
            None,
            span(1, 1000),
            span(1, 1),
        )
    };
    let main = hir::File {
        callables: vec![Callable::new(
            "run".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span(10, 20),
        )],
        bindings: vec![
            hir::Binding::new(
                "conf".to_owned(),
                BindingSource::ExplicitType {
                    type_name: "Local".to_owned(),
                },
                Some(0),
                span(10, 20),
                span(11, 11),
            ),
            global("conf", "SameFile"),
        ],
        ..hir::File::default()
    };
    let first = hir::File {
        bindings: vec![
            global("conf", "First"),
            global("only", "First"),
            global("dup", "First"),
        ],
        ..hir::File::default()
    };
    let second = hir::File {
        bindings: vec![global("dup", "Second")],
        ..hir::File::default()
    };
    let other_dir = hir::File {
        bindings: vec![global("elsewhere", "Other")],
        ..hir::File::default()
    };
    let index = ws(vec![
        go_file("app/a.go", "app", first),
        go_file("app/b.go", "app", second),
        go_file("app/main.go", "app", main),
        go_file("lib/c.go", "lib", other_dir),
    ]);
    let main_id = FileId(2);
    let caller = index
        .callables
        .iter()
        .find(|callable| callable.name == "run")
        .map(|callable| callable.id);
    let type_of = |enclosing, at: Span, name: &str| {
        let binding = find_binding_in_scope(&index, main_id, enclosing, at, name)?;
        if let BindingSource::ExplicitType { type_name } = &binding.source {
            Some(type_name.clone())
        } else {
            None
        }
    };
    assert_eq!(
        type_of(caller, span(15, 15), "conf").as_deref(),
        Some("Local")
    );
    assert_eq!(
        type_of(None, span(30, 30), "conf").as_deref(),
        Some("SameFile")
    );
    assert_eq!(
        type_of(caller, span(15, 15), "only").as_deref(),
        Some("First")
    );
    // A name two sibling files declare is no one binding: its type would hang on file order.
    assert_eq!(type_of(caller, span(15, 15), "dup"), None);
    assert_eq!(type_of(caller, span(15, 15), "elsewhere"), None);
}

/// A struct with one named field of type `ty`.
fn holder(name: &str, ty: &str) -> TypeDecl {
    TypeDecl::new(
        name.to_owned(),
        TypeKind::Struct,
        Vec::new(),
        vec![Field::new(
            Some("field".to_owned()),
            ty.to_owned(),
            span(3, 3),
        )],
        Vec::new(),
        None,
        span(1, 5),
    )
}

fn file_in(path: &str, language: &'static str, module: &str, decls: hir::File) -> ExtractedFile {
    ExtractedFile::new(path.to_owned(), language, false, decls).with_module(Some(module.to_owned()))
}

fn type_edge_pairs(index: &Workspace) -> Vec<(String, String)> {
    type_dag::build(index)
        .edges
        .into_iter()
        .map(|edge| (edge.from, edge.to))
        .collect()
}

#[test]
fn name_imported_from_outside_the_workspace_never_binds_a_workspace_type() {
    let user = hir::File {
        imports: vec![Import::new(
            "web_fw.responses".to_owned(),
            Some("Response".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        types: vec![holder("Route", "Response")],
        ..hir::File::default()
    };
    let models = hir::File {
        types: vec![strukt("Response", 1)],
        ..hir::File::default()
    };
    let index = Workspace::build(
        vec![
            file_in("app/routing.py", "python", "app", user),
            file_in("app/openapi/models.py", "python", "app.openapi", models),
        ],
        WorkspaceMeta::default(),
        false,
    );
    assert_eq!(type_edge_pairs(&index), Vec::new());
}

#[test]
fn sibling_file_type_is_visible_only_where_the_directory_is_one_namespace() {
    // `docs/use.py` names `BaseModel` without importing it; `docs/custom.py` declares one.
    let build = |language: &'static str, ext: &str, dir_visible: bool| {
        let user = hir::File {
            types: vec![holder("Model", "BaseModel")],
            ..hir::File::default()
        };
        let custom = hir::File {
            types: vec![strukt("BaseModel", 1)],
            ..hir::File::default()
        };
        let file = |name: &str, decls| {
            ExtractedFile::new(format!("docs/{name}.{ext}"), language, false, decls)
                .with_dir_visible(dir_visible)
        };
        Workspace::build(
            vec![file("use", user), file("custom", custom)],
            WorkspaceMeta::default(),
            false,
        )
    };
    // Python files are modules: a sibling's class needs an import.
    assert_eq!(type_edge_pairs(&build("python", "py", false)), Vec::new());
    // A Java package is its directory, though bare calls never cross files.
    assert_eq!(
        type_edge_pairs(&build("java", "java", false)),
        vec![(
            "docs/use.java::Model".to_owned(),
            "docs/custom.java::BaseModel".to_owned()
        )]
    );
}

#[test]
fn unqualified_type_of_another_module_needs_an_import() {
    let rope = |imports: Vec<Import>| hir::File {
        imports,
        types: vec![holder("Rope", "Header")],
        ..hir::File::default()
    };
    let tree = || hir::File {
        types: vec![strukt("Header", 1)],
        ..hir::File::default()
    };
    let build = |imports| {
        Workspace::build(
            vec![
                file_in(
                    "Sources/RopeModule/Rope.swift",
                    "swift",
                    "Sources/RopeModule",
                    rope(imports),
                ),
                file_in(
                    "Sources/Sorted/Node.swift",
                    "swift",
                    "Sources/Sorted",
                    tree(),
                ),
            ],
            WorkspaceMeta::default(),
            false,
        )
    };
    assert_eq!(type_edge_pairs(&build(Vec::new())), Vec::new());
    let imported = build(vec![Import::new(
        "_Sorted".to_owned(),
        None,
        None,
        false,
        span(1, 1),
    )]);
    assert_eq!(type_edge_pairs(&imported).len(), 1);
}

#[test]
fn tuple_field_reaches_each_element_type() {
    let decls = hir::File {
        types: vec![
            holder("Pair", "(key: Key, (Value, Int))?"),
            holder("Path", "pkg::Key"),
            strukt("Key", 10),
            strukt("Value", 20),
        ],
        ..hir::File::default()
    };
    let index = Workspace::build(
        vec![file_in("Sources/M/pair.swift", "swift", "Sources/M", decls)],
        WorkspaceMeta::default(),
        false,
    );
    let mut targets: Vec<String> = type_edge_pairs(&index)
        .into_iter()
        .filter(|(from, _)| from.ends_with("Pair"))
        .map(|(_, to)| to)
        .collect();
    targets.sort();
    assert_eq!(
        targets,
        vec![
            "Sources/M/pair.swift::Key".to_owned(),
            "Sources/M/pair.swift::Value".to_owned()
        ]
    );
}

#[test]
fn range_element_is_never_the_collection_itself() {
    let local = |name: &str, source: BindingSource| {
        hir::Binding::new(name.to_owned(), source, Some(0), span(10, 20), span(11, 11))
    };
    let typed = |ty: &str| BindingSource::ExplicitType {
        type_name: ty.to_owned(),
    };
    let over = |collection: &str| BindingSource::CollectionElem {
        collection: collection.to_owned(),
    };
    let returned = |expr: &str, return_index: u32| BindingSource::CallReturn {
        expr: expr.to_owned(),
        return_index,
    };
    let main = hir::File {
        types: vec![strukt("Item", 1), strukt("Level", 30)],
        callables: vec![
            Callable::new(
                "run".to_owned(),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(10, 20),
            ),
            method("Level", "All", &[], &["iter.Seq[*Item]"], 32),
            method("Level", "Pairs", &[], &["iter.Seq2[int, *Item]"], 35),
            method("Level", "Split", &[], &["error", "[]*Item"], 38),
        ],
        bindings: vec![
            local("seq", typed("iter.Seq[Item]")),
            local("pairs", typed("iter.Seq2[string, Item]")),
            local("level", typed("*Level")),
            local("item", over("seq")),
            local("pair", over("pairs")),
            local("table", over("level.All()")),
            local("entry", over("level.Pairs()")),
            local("all", returned("level.All()", 0)),
            local("pairs_of", returned("level.Pairs()", 0)),
            local("split", returned("level.Split()", 1)),
            local("held", over("all")),
            local("paired", over("pairs_of")),
            local("part", over("split")),
            local("recv", typed("<-chan *Item")),
            local("both", typed("chan Item")),
            local("send", typed("chan<- *Item")),
            local("channel", typed("chanItem")),
            local("got", over("recv")),
            local("taken", over("both")),
            local("sent", over("send")),
            local("named", over("channel")),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![go_file("app/main.go", "app", main)]);
    let registry = Registry::new();
    let caller = index
        .callables
        .iter()
        .find(|callable| callable.name == "run")
        .map(|callable| callable.id);
    let type_of = |expr: &str| match resolve_expr_type(
        &index,
        &registry,
        FileId(0),
        caller,
        span(15, 15),
        expr,
        0,
    ) {
        ResolvedType::Internal(inner) => Some(inner.name),
        ResolvedType::Unknown => None,
        other @ (ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)) => Some(format!("{other:?}")),
    };
    // `for item := range seq` over `iter.Seq[Item]` binds an `Item`.
    assert_eq!(type_of("item").as_deref(), Some("Item"));
    // `iter.Seq2` yields two values; which one a lone variable binds is not known here.
    assert_eq!(type_of("pair"), None);
    // A returned `iter.Seq[*Item]` yields `Item`s; a returned `iter.Seq2` is never typed as
    // the `iter` package.
    assert_eq!(type_of("table").as_deref(), Some("Item"));
    assert_eq!(type_of("entry"), None);
    // `all := level.All()` then `for x := range all`: the element of the call's declared
    // return, at the bound result's position.
    assert_eq!(type_of("held").as_deref(), Some("Item"));
    assert_eq!(type_of("paired"), None);
    assert_eq!(type_of("part").as_deref(), Some("Item"));
    // Ranging over or receiving from a channel of any direction yields its element; a type
    // merely spelled `chan...` is not a channel.
    assert_eq!(type_of("got").as_deref(), Some("Item"));
    assert_eq!(type_of("taken").as_deref(), Some("Item"));
    assert_eq!(type_of("sent").as_deref(), Some("Item"));
    assert_eq!(type_of("named"), None);
}

#[test]
fn range_over_a_func_iterator_binds_what_it_yields() {
    let local = |name: &str, source: BindingSource| {
        hir::Binding::new(name.to_owned(), source, Some(0), span(10, 20), span(11, 11))
    };
    let typed = |ty: &str| BindingSource::ExplicitType {
        type_name: ty.to_owned(),
    };
    let keyed = |collection: &str| BindingSource::CollectionKey {
        collection: collection.to_owned(),
    };
    let free = |name: &str, params: &[&str], line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            params
                .iter()
                .map(|param| Param::new(Some("yield".to_owned()), (*param).to_owned()))
                .collect(),
            Vec::new(),
            span(line, line.saturating_add(2)),
        )
    };
    let main = hir::File {
        types: vec![strukt("Item", 1), strukt("Level", 3), strukt("Ring", 5)],
        callables: vec![
            Callable::new(
                "run".to_owned(),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(10, 20),
            ),
            free("Levels", &["func(Level) bool"], 30),
            free("Shadowed", &["func(Level) bool"], 33),
            free("Count", &["int"], 36),
            free("Nonbool", &["func(Level) int"], 39),
            method("Ring", "All", &["func(*Item) bool"], &[], 42),
        ],
        bindings: vec![
            local("pairs", typed("iter.Seq2[Level, Item]")),
            local("walk", typed("func(yield func(Item, int) bool)")),
            local("ring", typed("*Ring")),
            local(
                "Shadowed",
                BindingSource::CallReturn {
                    expr: "mystery()".to_owned(),
                    return_index: 0,
                },
            ),
            local("level", keyed("Levels")),
            local("first", keyed("pairs")),
            local("walked", keyed("walk")),
            local("item", keyed("ring.All")),
            local("shadow", keyed("Shadowed")),
            local("count", keyed("Count")),
            local("nonbool", keyed("Nonbool")),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![go_file("app/main.go", "app", main)]);
    let registry = Registry::new();
    let caller = index
        .callables
        .iter()
        .find(|callable| callable.name == "run")
        .map(|callable| callable.id);
    let type_of = |expr: &str| match resolve_expr_type(
        &index,
        &registry,
        FileId(0),
        caller,
        span(15, 15),
        expr,
        0,
    ) {
        ResolvedType::Internal(inner) => Some(inner.name),
        ResolvedType::Unknown
        | ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_) => None,
    };
    // `for level := range Levels` over `func Levels(yield func(Level) bool)`.
    assert_eq!(type_of("level").as_deref(), Some("Level"));
    // `iter.Seq2[K, V]` and a func iterator type yield `K` first.
    assert_eq!(type_of("first").as_deref(), Some("Level"));
    assert_eq!(type_of("walked").as_deref(), Some("Item"));
    // A method value: `range ring.All`.
    assert_eq!(type_of("item").as_deref(), Some("Item"));
    // A local of unknown type shadows the function of its name.
    assert_eq!(type_of("shadow"), None);
    // Neither an ordinary function nor one whose callback returns no `bool` is an iterator.
    assert_eq!(type_of("count"), None);
    assert_eq!(type_of("nonbool"), None);
}

#[test]
fn generic_argument_resolves_where_the_generic_was_instantiated() {
    let import = |path: &str| Import::new(path.to_owned(), None, None, false, span(1, 1));
    let function = |name: &str, returns: &[&str], line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            returns.iter().map(|ret| (*ret).to_owned()).collect(),
            span(line, line.saturating_add(10)),
        )
    };
    // `gen.Ref[K, V]` declares `Value() V`; package `app` instantiates it with its own `val`,
    // which neither `gen` nor the caller in `cmd` can name.
    let generic = hir::File {
        types: vec![TypeDecl::new(
            "Ref".to_owned(),
            TypeKind::Struct,
            vec!["K".to_owned(), "V".to_owned()],
            Vec::new(),
            Vec::new(),
            None,
            span(1, 5),
        )],
        callables: vec![method("Ref", "Value", &[], &["V"], 10)],
        ..hir::File::default()
    };
    let app = hir::File {
        imports: vec![import("example.com/app/gen")],
        types: vec![strukt("val", 1)],
        callables: vec![function("Open", &["gen.Ref[string, val]"], 10)],
        ..hir::File::default()
    };
    let cmd = hir::File {
        imports: vec![import("example.com/app/app")],
        callables: vec![function("main", &[], 10)],
        bindings: vec![hir::Binding::new(
            "ref".to_owned(),
            BindingSource::CallReturn {
                expr: "app.Open()".to_owned(),
                return_index: 0,
            },
            Some(0),
            span(10, 20),
            span(11, 11),
        )],
        ..hir::File::default()
    };
    let index = ws(vec![
        go_file("cmd/main.go", "main", cmd),
        go_file("gen/ref.go", "gen", generic),
        go_file("app/open.go", "app", app),
    ]);
    let registry = Registry::new();
    let caller = index
        .callables
        .iter()
        .find(|callable| callable.name == "main")
        .map(|callable| callable.id);
    let resolved = resolve_expr_type(
        &index,
        &registry,
        FileId(0),
        caller,
        span(15, 15),
        "ref.Value()",
        0,
    );
    let ResolvedType::Internal(inner) = resolved else {
        panic!("ref.Value() is untyped: {resolved:?}");
    };
    let names: Vec<&str> = inner
        .ids
        .iter()
        .filter_map(|id| index.types.get(id.idx()))
        .map(|decl| decl.name.as_str())
        .collect();
    assert_eq!(names, ["val"]);
}

#[test]
fn go_unqualified_name_never_binds_a_type_of_another_package() {
    let go = |path: &str, types: &[&str]| {
        let decls = hir::File {
            types: types
                .iter()
                .zip(1..)
                .map(|(name, line)| strukt(name, line))
                .collect(),
            ..hir::File::default()
        };
        ExtractedFile::new(path.to_owned(), "go", false, decls)
    };
    let index = ws(vec![
        go("cache/cache.go", &["entry"]),
        go("cache/entry.go", &["entryList"]),
        go("tool/logs/level.go", &["level"]),
    ]);
    let found = |raw: &str| matches!(index.lookup_type(FileId(0), raw), TypeLookup::Found(_));
    assert!(found("entryList"), "same package");
    assert!(!found("level"), "another package's unexported type");
}

#[test]
fn java_on_demand_import_binds_a_name_its_own_package_lacks() {
    let java = |path: &str, package: &str, types: &[&str], globs: &[&str]| {
        let decls = hir::File {
            // The Java adapter leaves the package unset outside the type keys.
            package: (package != "x.y").then(|| package.to_owned()),
            imports: globs
                .iter()
                .map(|glob| Import::new((*glob).to_owned(), None, None, true, span(1, 1)))
                .collect(),
            types: types
                .iter()
                .zip(1..)
                .map(|(name, line)| strukt(name, line))
                .collect(),
            ..hir::File::default()
        };
        ExtractedFile::new(path.to_owned(), "java", false, decls)
    };
    let index = ws(vec![
        java(
            "x/y/Main.java",
            "x.y",
            &["x/y/Main"],
            &["a.b", "a.b.Util", "q"],
        ),
        java("x/y/Local.java", "x.y", &["x/y/Local"], &[]),
        java("a/b/Util.java", "a.b", &["a/b/Util", "a/b/Util$Inner"], &[]),
        java("q/Local.java", "q", &["q/Local"], &[]),
    ]);
    let named = |raw: &str| match index.lookup_type(FileId(0), raw) {
        TypeLookup::Found(ids) => ids
            .iter()
            .filter_map(|id| index.types.get(id.idx()))
            .map(|decl| decl.name.clone())
            .collect(),
        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => Vec::new(),
    };
    // `Util` is not in `x.y`: `import a.b.*` provides it, and its nested `Inner` through
    // `Util.Inner` or `import a.b.Util.*`.
    assert_eq!(named("x/y/Util"), ["a/b/Util"]);
    assert_eq!(named("x/y/Util$Inner"), ["a/b/Util$Inner"]);
    assert_eq!(named("x/y/Inner"), ["a/b/Util$Inner"]);
    // The file's own package shadows on-demand imports.
    assert_eq!(named("x/y/Local"), ["x/y/Local"]);
    assert_eq!(named("x/y/Missing"), Vec::<String>::new());
}

#[test]
fn java_on_demand_import_reaches_the_type_dag_past_the_synthetic_import() {
    // `package b; import a.*; class B { A f; }`: the adapter keys `A` as `b/A` and adds a
    // synthetic import of `b.A`, which names no workspace type.
    let user = hir::File {
        imports: vec![
            Import::new("a".to_owned(), None, None, true, span(2, 2)),
            Import::new(
                "b.A".to_owned(),
                None,
                Some("b/A".to_owned()),
                false,
                span(1, 1),
            ),
        ],
        types: vec![holder("b/B", "b/A")],
        ..hir::File::default()
    };
    let decl = hir::File {
        types: vec![strukt("a/A", 1)],
        ..hir::File::default()
    };
    let index = ws(vec![
        ExtractedFile::new("b/B.java".to_owned(), "java", false, user),
        ExtractedFile::new("a/A.java".to_owned(), "java", false, decl),
    ]);
    assert_eq!(
        type_edge_pairs(&index),
        vec![("b/B.java::b/B".to_owned(), "a/A.java::a/A".to_owned())]
    );
}

#[test]
fn python_package_attribute_follows_the_init_reexport_to_its_module() {
    // `from .. import abc` then `abc.Stream`, where `abc/__init__.py` only has
    // `from ._sockets import Stream`. The user's own `Stream` and a `Missing` elsewhere that
    // the package never binds are not candidates.
    let user = hir::File {
        imports: vec![Import::new(
            "pkg/abc/__init__.py".to_owned(),
            None,
            Some("abc".to_owned()),
            false,
            span(1, 1),
        )],
        types: vec![
            holder("Wrapper", "abc.Stream"),
            holder("Other", "abc.Missing"),
            strukt("Stream", 20),
        ],
        ..hir::File::default()
    };
    let init = hir::File {
        imports: vec![Import::new(
            "pkg/abc/_sockets.py".to_owned(),
            Some("Stream".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        ..hir::File::default()
    };
    let sockets = hir::File {
        types: vec![strukt("Stream", 1)],
        ..hir::File::default()
    };
    let missing = hir::File {
        types: vec![strukt("Missing", 1)],
        ..hir::File::default()
    };
    let index = Workspace::build(
        vec![
            file_in("pkg/backends/aio.py", "python", "pkg.backends.aio", user),
            file_in("pkg/abc/__init__.py", "python", "pkg.abc", init),
            file_in("pkg/abc/_sockets.py", "python", "pkg.abc._sockets", sockets),
            file_in("pkg/missing.py", "python", "pkg.missing", missing),
        ],
        WorkspaceMeta::default(),
        false,
    );
    assert_eq!(
        type_edge_pairs(&index),
        vec![(
            "pkg/backends/aio.py::Wrapper".to_owned(),
            "pkg/abc/_sockets.py::Stream".to_owned()
        )]
    );
}

#[test]
fn imported_symbol_follows_a_single_glob_reexport_of_its_package() {
    // `from pkg import logger`, where `pkg/__init__.py` only has `from lib.impl import *`
    // and `lib/impl.py` binds `logger: Logger`. `other/x.py` binds another `logger`.
    let logger = |ty: &str| {
        hir::Binding::new(
            "logger".to_owned(),
            BindingSource::ExplicitType {
                type_name: ty.to_owned(),
            },
            None,
            span(1, 30),
            span(2, 2),
        )
    };
    let main = hir::File {
        imports: vec![Import::new(
            "pkg/__init__.py".to_owned(),
            Some("logger".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        ..hir::File::default()
    };
    let globs = |paths: &[&str]| hir::File {
        imports: paths
            .iter()
            .map(|path| Import::new((*path).to_owned(), None, None, true, span(1, 1)))
            .collect(),
        ..hir::File::default()
    };
    let impl_file = hir::File {
        types: vec![strukt("Logger", 5)],
        bindings: vec![logger("Logger")],
        ..hir::File::default()
    };
    let other = hir::File {
        types: vec![strukt("Other", 5)],
        bindings: vec![logger("Other")],
        ..hir::File::default()
    };
    let type_of = |init: hir::File| {
        let index = Workspace::build(
            vec![
                file_in("app/main.py", "python", "app.main", main.clone()),
                file_in("pkg/__init__.py", "python", "pkg", init),
                file_in("lib/impl.py", "python", "lib.impl", impl_file.clone()),
                file_in("other/x.py", "python", "other.x", other.clone()),
            ],
            WorkspaceMeta::default(),
            false,
        );
        match resolve_expr_type(
            &index,
            &Registry::new(),
            FileId(0),
            None,
            span(10, 10),
            "logger",
            0,
        ) {
            ResolvedType::Internal(inner) => Some(inner.name),
            ResolvedType::Unknown
            | ResolvedType::Package(_)
            | ResolvedType::External {
                is_stdlib: _,
                origin: _,
                member: _,
            }
            | ResolvedType::Union(_)
            | ResolvedType::Builtin
            | ResolvedType::InterfaceLiteral(_) => None,
        }
    };
    assert_eq!(type_of(globs(&["lib/impl.py"])).as_deref(), Some("Logger"));
    // Two glob sources offering `logger` are ambiguous.
    assert_eq!(type_of(globs(&["lib/impl.py", "other/x.py"])), None);
}

#[test]
fn workspace_lookup_follows_a_package_reexport_past_same_named_types() {
    // `pkg/abc/__init__.py` has `from ._sockets import Stream`; `pkg/backends/aio.py` imports
    // the package and declares its own `Stream`, so the name is not workspace-unique.
    let user = hir::File {
        imports: vec![
            Import::new(
                "pkg/abc/__init__.py".to_owned(),
                None,
                Some("abc".to_owned()),
                false,
                span(1, 1),
            ),
            Import::new(
                "pkg/abc/__init__.py".to_owned(),
                Some("Stream".to_owned()),
                Some("Base".to_owned()),
                false,
                span(2, 2),
            ),
        ],
        types: vec![strukt("Stream", 20)],
        ..hir::File::default()
    };
    let init = hir::File {
        imports: vec![Import::new(
            "pkg/abc/_sockets.py".to_owned(),
            Some("Stream".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        ..hir::File::default()
    };
    let sockets = hir::File {
        types: vec![strukt("Stream", 1)],
        ..hir::File::default()
    };
    let index = Workspace::build(
        vec![
            file_in("pkg/backends/aio.py", "python", "pkg.backends.aio", user),
            file_in("pkg/abc/__init__.py", "python", "pkg.abc", init),
            file_in("pkg/abc/_sockets.py", "python", "pkg.abc._sockets", sockets),
        ],
        WorkspaceMeta::default(),
        false,
    );
    let declared_in = |raw: &str| match index.lookup_type(FileId(0), raw) {
        TypeLookup::Found(ids) => ids
            .iter()
            .filter_map(|id| index.types.get(id.idx()))
            .filter_map(|decl| index.files.get(decl.file_id.idx()))
            .map(|file| file.rel_path.clone())
            .collect(),
        TypeLookup::External { import_path: _ } | TypeLookup::NotFound => Vec::new(),
    };
    assert_eq!(
        declared_in("abc.Stream"),
        vec!["pkg/abc/_sockets.py".to_owned()]
    );
    assert_eq!(declared_in("Base"), vec!["pkg/abc/_sockets.py".to_owned()]);
    assert_eq!(declared_in("abc.Missing"), Vec::<String>::new());
}

#[test]
fn chained_call_return_follows_the_overload_taking_that_many_arguments() {
    let main = hir::File {
        types: vec![
            strukt("P", 1),
            strukt("TagSet", 10),
            strukt("Q", 20),
            strukt("A", 30),
            strukt("B", 40),
        ],
        callables: vec![
            Callable::new(
                "run".to_owned(),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(100, 120),
            ),
            method("P", "tagSet", &["TagSet"], &["P"], 2),
            method("P", "tagSet", &[], &["TagSet"], 5),
            method("Q", "get", &["int"], &["A"], 22),
            method("Q", "get", &["String"], &["B"], 25),
        ],
        bindings: ["parser:P", "q:Q"]
            .iter()
            .filter_map(|pair| pair.split_once(':'))
            .map(|(name, ty)| {
                hir::Binding::new(
                    name.to_owned(),
                    BindingSource::ExplicitType {
                        type_name: ty.to_owned(),
                    },
                    Some(0),
                    span(100, 120),
                    span(101, 101),
                )
            })
            .chain(
                // `var tags = parser.tagSet();` declared over the link's call site, and
                // `var other = parser.tagSet();` declared where no call site was recorded.
                [("tags", span(108, 111)), ("other", span(113, 114))].map(|(name, at)| {
                    hir::Binding::new(
                        name.to_owned(),
                        BindingSource::FieldAccess {
                            expr: "parser.tagSet()".to_owned(),
                        },
                        Some(0),
                        span(100, 120),
                        at,
                    )
                }),
            )
            .collect(),
        // The chain link `parser.tagSet()` of a call starting at byte 110, written with its
        // arguments dropped; its own call site counts none.
        calls: vec![{
            let mut link = hir::CallSite::new(
                "tagSet".to_owned(),
                Some("parser".to_owned()),
                Vec::new(),
                Some(0),
                span(110, 112),
            );
            link.arg_count = Some(0);
            link
        }],
        ..hir::File::default()
    };
    let index = ws(vec![file_in("p/Main.java", "java", "p", main)]);
    let registry = Registry::new();
    let caller = index
        .callables
        .iter()
        .find(|callable| callable.name == "run")
        .map(|callable| callable.id);
    let type_at = |at: u32, expr: &str| match resolve_expr_type(
        &index,
        &registry,
        FileId(0),
        caller,
        span(at, at),
        expr,
        0,
    ) {
        ResolvedType::Internal(inner) => Some(inner.name),
        ResolvedType::Union(_) | ResolvedType::Unknown => None,
        other @ (ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_)) => Some(format!("{other:?}")),
    };
    let type_of = |expr: &str| type_at(110, expr);
    assert_eq!(type_of("parser.tagSet(ts)").as_deref(), Some("P"));
    // `parser.tagSet().valueOf()`: the link's own call site says it takes no argument.
    assert_eq!(type_of("parser.tagSet()").as_deref(), Some("TagSet"));
    // Without a call site for the link, an empty `()` (arguments dropped) proves nothing:
    // both overloads fit and disagree, so the result is unknown, never the first overload's.
    assert_eq!(type_at(115, "parser.tagSet()"), None);
    // Both one-argument overloads fit and disagree: the result is unknown, not the first one.
    assert_eq!(type_of("q.get(key)"), None);
    // A local bound to the chain takes the arity of the link written in its declaration.
    assert_eq!(type_at(116, "tags").as_deref(), Some("TagSet"));
    assert_eq!(type_at(116, "other"), None);
}

#[test]
fn type_edges_into_and_within_a_recursive_group_name_their_members() {
    let hir = hir::File {
        types: vec![
            holder("Node", "Edge"),
            holder("Edge", "Node"),
            holder("Graph", "Node"),
        ],
        ..hir::File::default()
    };
    let dag = type_dag::build(&ws(vec![go_file("g/g.go", "g", hir)]));
    let into_group: Vec<_> = dag
        .edges
        .iter()
        .filter(|edge| edge.from.ends_with(".Graph"))
        .map(|edge| {
            (
                edge.to.as_str(),
                edge.from_member.as_deref(),
                edge.to_member.as_deref(),
            )
        })
        .collect();
    assert_eq!(into_group.len(), 1, "{into_group:?}");
    assert!(
        into_group
            .iter()
            .all(|(to, from_member, to_member)| to.starts_with("type_scc::")
                && from_member.is_none()
                && to_member.is_some_and(|member| member.ends_with(".Node")))
    );
    let mut within: Vec<(&str, &str)> = dag
        .intra_scc_edges
        .iter()
        .map(|edge| (edge.from.as_str(), edge.to.as_str()))
        .collect();
    within.sort_unstable();
    assert_eq!(within.len(), 2, "{within:?}");
    assert!(
        within
            .iter()
            .any(|(from, to)| from.ends_with(".Node") && to.ends_with(".Edge"))
    );
    assert!(
        within
            .iter()
            .any(|(from, to)| from.ends_with(".Edge") && to.ends_with(".Node"))
    );
}

#[test]
fn generic_interface_is_certain_only_under_one_consistent_substitution() {
    let hir = hir::File {
        types: vec![
            // The adapter drops parameters that mention a type parameter.
            iface(
                "Map",
                &["K any", "V any", "E any"],
                vec![
                    sig("Get", &[], &["V", "error"]),
                    sig("Put", &[], &["error"]),
                ],
                &[],
            ),
            iface(
                "Pair",
                &["T any"],
                vec![sig("First", &[], &["T"]), sig("Second", &[], &["T"])],
                &[],
            ),
            strukt("blobAccess", 10),
            strukt("ints", 20),
            strukt("mixed", 30),
        ],
        callables: vec![
            method(
                "blobAccess",
                "Get",
                &["context.Context", "digest.Digest"],
                &["T", "error"],
                40,
            ),
            method(
                "blobAccess",
                "Put",
                &["context.Context", "digest.Digest", "T"],
                &["error"],
                50,
            ),
            method("ints", "First", &[], &["int"], 60),
            method("ints", "Second", &[], &["int"], 70),
            method("mixed", "First", &[], &["int"], 80),
            method("mixed", "Second", &[], &["string"], 90),
        ],
        ..hir::File::default()
    };
    let edges = implements(&ws(vec![go_file("lossymap/map.go", "lossymap", hir)]));
    let confidence = |from: &str, to: &str| {
        edges
            .iter()
            .find(|edge| edge.from.ends_with(from) && edge.to.ends_with(to))
            .map(|edge| edge.confidence)
    };
    // Its parameters cannot be checked against the dropped ones: never certain.
    assert_eq!(
        confidence(".blobAccess", ".Map"),
        Some(Confidence::Possible)
    );
    // `T = int` satisfies both methods.
    assert_eq!(confidence(".ints", ".Pair"), Some(Confidence::Certain));
    // `T` cannot be both `int` and `string`.
    assert_eq!(confidence(".mixed", ".Pair"), None);
}

#[test]
fn implements_unifies_type_parameters_nested_in_parameters_and_results() {
    let hir = hir::File {
        types: vec![
            iface(
                "Creator",
                &["T any", "C any"],
                vec![
                    sig("Create", &["T", "*T", "C"], &["Value"]),
                    sig("Keys", &[], &["[]T"]),
                ],
                &[],
            ),
            strukt("bools", 10),
            strukt("maps", 20),
            strukt("mixed", 30),
            strukt("shapeless", 40),
        ],
        callables: vec![
            method(
                "bools",
                "Create",
                &["bool", "*bool", "Config"],
                &["Value"],
                50,
            ),
            method("bools", "Keys", &[], &["[]bool"], 52),
            // `*T` against `*map[string]V` binds `T` to the whole `map[string]V`.
            method(
                "maps",
                "Create",
                &["map[string]V", "*map[string]V", "Config"],
                &["Value"],
                60,
            ),
            method("maps", "Keys", &[], &["[]map[string]V"], 62),
            // `T` cannot be both `bool` and `int`.
            method(
                "mixed",
                "Create",
                &["bool", "*int", "Config"],
                &["Value"],
                70,
            ),
            method("mixed", "Keys", &[], &["[]bool"], 72),
            // A result of another shape binds nothing: unchecked, so only possible.
            method(
                "shapeless",
                "Create",
                &["bool", "*bool", "Config"],
                &["Value"],
                80,
            ),
            method("shapeless", "Keys", &[], &["Set"], 82),
        ],
        ..hir::File::default()
    };
    let edges = implements(&ws(vec![go_file("flag/flag.go", "flag", hir)]));
    let confidence = |from: &str| {
        edges
            .iter()
            .find(|edge| edge.from.ends_with(from) && edge.to.ends_with(".Creator"))
            .map(|edge| edge.confidence)
    };
    assert_eq!(confidence(".bools"), Some(Confidence::Certain));
    assert_eq!(confidence(".maps"), Some(Confidence::Certain));
    assert_eq!(confidence(".mixed"), None);
    assert_eq!(confidence(".shapeless"), Some(Confidence::Possible));
}

#[test]
fn a_method_promoted_from_an_embedded_generic_reads_the_embed_arguments() {
    let embedding = |name: &str, embed: &str, line: u32| {
        TypeDecl::new(
            name.to_owned(),
            TypeKind::Struct,
            Vec::new(),
            vec![Field::new(None, embed.to_owned(), span(line, line))],
            Vec::new(),
            None,
            span(line, line.saturating_add(5)),
        )
    };
    let hir = hir::File {
        types: vec![
            iface(
                "Pair",
                &["T any"],
                vec![sig("First", &[], &["T"]), sig("Second", &[], &["T"])],
                &[],
            ),
            TypeDecl::new(
                "base".to_owned(),
                TypeKind::Struct,
                vec!["T any".to_owned()],
                Vec::new(),
                Vec::new(),
                None,
                span(10, 15),
            ),
            embedding("ints", "base[int]", 20),
            embedding("strings", "*base[string]", 30),
            embedding("nested", "ints", 40),
        ],
        callables: vec![
            method("base", "Second", &[], &["T"], 50),
            method("ints", "First", &[], &["int"], 60),
            method("strings", "First", &[], &["int"], 70),
            method("nested", "First", &[], &["int"], 80),
        ],
        ..hir::File::default()
    };
    let edges = implements(&ws(vec![go_file("pair/pair.go", "pair", hir)]));
    let confidence = |from: &str, to: &str| {
        edges
            .iter()
            .find(|edge| edge.from.ends_with(from) && edge.to.ends_with(to))
            .map(|edge| edge.confidence)
    };
    // `Second` promoted from `base[int]` returns `int`, agreeing with the own `First`.
    assert_eq!(confidence(".ints", ".Pair"), Some(Confidence::Certain));
    // Through two embeds, the argument still reaches `base`.
    assert_eq!(confidence(".nested", ".Pair"), Some(Confidence::Certain));
    // `T` cannot be both `int` and `string`.
    assert_eq!(confidence(".strings", ".Pair"), None);
}

#[test]
fn a_call_promoted_from_an_embedded_generic_returns_through_the_embed_arguments() {
    let embedding = |name: &str, embed: &str, line: u32| {
        TypeDecl::new(
            name.to_owned(),
            TypeKind::Struct,
            Vec::new(),
            vec![Field::new(None, embed.to_owned(), span(line, line))],
            Vec::new(),
            None,
            span(line, line.saturating_add(1)),
        )
    };
    let hir = hir::File {
        types: vec![
            strukt("CS", 1),
            TypeDecl::new(
                "ByP".to_owned(),
                TypeKind::Struct,
                vec!["T any".to_owned()],
                Vec::new(),
                Vec::new(),
                None,
                span(3, 4),
            ),
            embedding("Wrap", "ByP[CS]", 5),
            embedding("Deep", "Wrap", 7),
        ],
        callables: vec![run_fn(), method("ByP", "Ptr", &["i int"], &["*T"], 30)],
        bindings: vec![
            run_local("w", explicit("Wrap")),
            run_local("d", explicit("Deep")),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![go_file("p/p.go", "p", hir)]);
    // `type Wrap struct{ ByP[CS] }`: the promoted `Ptr` returns `*T` with `T = CS`.
    assert_eq!(internal_name_at(&index, "w.Ptr(0)").as_deref(), Some("CS"));
    // Through a second embed, the argument still reaches `ByP`.
    assert_eq!(internal_name_at(&index, "d.Ptr(0)").as_deref(), Some("CS"));
}

#[test]
fn generic_interface_parameters_bind_its_type_parameters_consistently() {
    let hir = hir::File {
        types: vec![
            iface(
                "Map",
                &["K any", "V any", "E any"],
                vec![
                    sig("Get", &["K", "E"], &["V", "error"]),
                    sig("Put", &["K", "V", "E"], &["error"]),
                ],
                &[],
            ),
            strukt("blobAccess", 10),
            strukt("lossy", 20),
        ],
        callables: vec![
            method(
                "blobAccess",
                "Get",
                &["context.Context", "digest.Digest"],
                &["T", "error"],
                40,
            ),
            method(
                "blobAccess",
                "Put",
                &["context.Context", "digest.Digest", "T"],
                &["error"],
                50,
            ),
            method(
                "lossy",
                "Get",
                &["string", "time.Time"],
                &["*Blob", "error"],
                60,
            ),
            method(
                "lossy",
                "Put",
                &["string", "*Blob", "time.Time"],
                &["error"],
                70,
            ),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![go_file("lossymap/map.go", "lossymap", hir)]);
    let edges = implements(&index);
    let confidence = |from: &str| {
        edges
            .iter()
            .find(|edge| edge.from.ends_with(from) && edge.to.ends_with(".Map"))
            .map(|edge| edge.confidence)
    };
    // `V` would be both `T` (Get's result) and `digest.Digest` (Put's second parameter).
    assert_eq!(confidence(".blobAccess"), None);
    // `K = string, V = *Blob, E = time.Time` satisfies both methods.
    assert_eq!(confidence(".lossy"), Some(Confidence::Certain));
    // The index keeps only the implementation that holds, for dispatch as well.
    let named = |name: &str| {
        index
            .types
            .iter()
            .find(|decl| decl.name == name)
            .map(|decl| decl.id)
    };
    let impls: Vec<_> = named("Map")
        .and_then(|map| index.interface_impl_ids.get(&map))
        .cloned()
        .unwrap_or_default();
    assert_eq!(impls, named("lossy").into_iter().collect::<Vec<_>>());
    assert!(index.possible_impls.is_empty());
}

/// Whether each of `exprs` resolves to an external type (`Some(false)`: unknown), as seen
/// from a `run` function in `path` that imports `import_path`, binds `value: opt.Optional`
/// and `made = opt.Of(x)`.
fn external_results(
    path: &str,
    language: &'static str,
    import_path: &str,
    exprs: &[&str],
) -> Vec<Option<bool>> {
    let local = |name: &str, source: BindingSource| {
        hir::Binding::new(name.to_owned(), source, Some(0), span(10, 20), span(11, 11))
    };
    let main = hir::File {
        package: Some("app".to_owned()),
        imports: vec![Import::new(
            import_path.to_owned(),
            Some("opt".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        callables: vec![Callable::new(
            "run".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span(10, 20),
        )],
        bindings: vec![
            local(
                "value",
                BindingSource::ExplicitType {
                    type_name: "opt.Optional".to_owned(),
                },
            ),
            local(
                "made",
                BindingSource::CallReturn {
                    expr: "opt.Of(x)".to_owned(),
                    return_index: 0,
                },
            ),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![ExtractedFile::new(
        path.to_owned(),
        language,
        false,
        main,
    )]);
    let registry = Registry::new();
    let caller = index
        .callables
        .iter()
        .find(|callable| callable.name == "run")
        .map(|callable| callable.id);
    exprs
        .iter()
        .map(|expr| {
            match resolve_expr_type(&index, &registry, FileId(0), caller, span(15, 15), expr, 0) {
                ResolvedType::External {
                    is_stdlib: _,
                    origin: _,
                    member: _,
                } => Some(true),
                ResolvedType::Unknown => Some(false),
                ResolvedType::Internal(_)
                | ResolvedType::Package(_)
                | ResolvedType::Union(_)
                | ResolvedType::Builtin
                | ResolvedType::InterfaceLiteral(_) => None,
            }
        })
        .collect()
}

#[test]
fn method_of_an_external_type_never_returns_that_type() {
    let exprs = [
        "value",
        "value.Map(f)",
        "value.Map(f).Or(y)",
        "opt.Of(x)",
        "made",
    ];
    // The receiver itself is the external type, so `value.Get()` names it; what its methods
    // and the module's functions return is not known (no adapter table types them), in every
    // language: Go included, whose results no longer stay in the package by their access path.
    let expected = vec![
        Some(true),
        Some(false),
        Some(false),
        Some(false),
        Some(false),
    ];
    assert_eq!(
        external_results("app/main.py", "python", "opt", &exprs),
        expected
    );
    assert_eq!(
        external_results("app/main.go", "go", "github.com/other/opt", &exprs),
        expected
    );
}

#[test]
fn self_bound_with_type_arguments_types_fields_through_them() {
    let generic_map = TypeDecl::new(
        "Map".to_owned(),
        TypeKind::Struct,
        vec!["F".to_owned(), "G".to_owned()],
        vec![
            Field::new(Some("f".to_owned()), "F".to_owned(), span(2, 2)),
            Field::new(Some("g".to_owned()), "G".to_owned(), span(3, 3)),
        ],
        Vec::new(),
        None,
        span(1, 4),
    );
    let self_binding = |ty: &str, line: u32| {
        hir::Binding::new(
            "self".to_owned(),
            BindingSource::ExplicitType {
                type_name: ty.to_owned(),
            },
            Some(1),
            span(line, line.saturating_add(5)),
            span(line, line),
        )
    };
    let decls = hir::File {
        types: vec![
            iface("Parser", &[], vec![sig("process", &[], &[])], &[]),
            generic_map,
        ],
        callables: vec![
            method("Parser", "process", &[], &[], 1),
            method("Map", "process", &[], &[], 10),
            method("Map", "plain", &[], &[], 20),
        ],
        bindings: vec![self_binding("Map<Parser, _>", 10), self_binding("Map", 20)],
        ..hir::File::default()
    };
    let index = ws(vec![file_in(
        "src/internal.rs",
        "rust",
        "parser_lib",
        decls,
    )]);
    let registry = Registry::new();
    let in_method = |line: u32| {
        index
            .callables
            .iter()
            .find(|callable| callable.span.start_line == line)
            .map(|callable| callable.id)
    };
    let type_of = |line: u32, expr: &str| match resolve_expr_type(
        &index,
        &registry,
        FileId(0),
        in_method(line),
        span(line.saturating_add(1), line.saturating_add(1)),
        expr,
        0,
    ) {
        ResolvedType::Internal(inner) => Some(inner.name),
        ResolvedType::Unknown
        | ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        }
        | ResolvedType::Union(_)
        | ResolvedType::Builtin
        | ResolvedType::InterfaceLiteral(_) => None,
    };
    // `self: Map<Parser, _>`: `self.f` is the `Parser` the impl bound `F` to.
    assert_eq!(type_of(10, "self").as_deref(), Some("Map"));
    assert_eq!(type_of(10, "self.f").as_deref(), Some("Parser"));
    // An argument left `_` and a `self` without arguments type nothing further.
    assert_eq!(type_of(10, "self.g"), None);
    assert_eq!(type_of(20, "self.f"), None);
}

#[test]
fn a_bare_call_of_an_imported_function_types_from_its_result() {
    let module = hir::File {
        types: vec![strukt("P", 1)],
        callables: vec![
            Callable::new(
                "make".to_owned(),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                vec!["P".to_owned()],
                span(10, 12),
            ),
            method("Other", "make", &[], &["u8"], 20),
        ],
        ..hir::File::default()
    };
    let caller = hir::File {
        imports: vec![Import::new(
            "crate::a".to_owned(),
            Some("make".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        ..hir::File::default()
    };
    let index = ws(vec![
        file_in("src/a.rs", "rust", "mini", module),
        file_in("src/b/mod.rs", "rust", "mini", caller)
            .with_import_resolutions(vec![Some("src/a.rs".to_owned())]),
    ]);
    let resolved = resolve_expr_type(
        &index,
        &Registry::new(),
        FileId(1),
        None,
        span(5, 5),
        "make()",
        0,
    );
    // `make` lives in another directory: only the import reaches it, and the method
    // `Other.make` of the same name is not the function imported.
    assert!(
        matches!(&resolved, ResolvedType::Internal(inner) if inner.name == "P"),
        "{resolved:?}"
    );
}

#[test]
fn an_unexported_interface_method_is_implemented_only_in_its_package() {
    let package = |name: &str| hir::File {
        types: vec![
            iface("isPolicy", &[], vec![sig("isPolicy", &[], &[])], &[]),
            strukt(&format!("Policy{name}"), 10),
        ],
        callables: vec![method(&format!("Policy{name}"), "isPolicy", &[], &[], 12)],
        ..hir::File::default()
    };
    let index = ws(vec![
        go_file("a/a.go", "a", package("A")),
        go_file("b/b.go", "b", package("B")),
    ]);
    let mut pairs: Vec<(String, String)> = implements(&index)
        .into_iter()
        .map(|edge| (edge.from, edge.to))
        .collect();
    pairs.sort();
    assert_eq!(
        pairs,
        vec![
            (
                "a/a.go::a.PolicyA".to_owned(),
                "a/a.go::a.isPolicy".to_owned()
            ),
            (
                "b/b.go::b.PolicyB".to_owned(),
                "b/b.go::b.isPolicy".to_owned()
            ),
        ]
    );
}

/// What `expr` resolves to inside `run` (lines 10-20) of the first file.
fn internal_name_at(index: &Workspace, expr: &str) -> Option<String> {
    let registry = Registry::new();
    let caller = index
        .callables
        .iter()
        .find(|callable| callable.name == "run")
        .map(|callable| callable.id);
    match resolve_expr_type(index, &registry, FileId(0), caller, span(15, 15), expr, 0) {
        ResolvedType::Internal(inner) => Some(inner.name),
        ResolvedType::Builtin => Some("<builtin>".to_owned()),
        ResolvedType::InterfaceLiteral(_) => Some("<interface literal>".to_owned()),
        ResolvedType::Unknown
        | ResolvedType::Union(_)
        | ResolvedType::Package(_)
        | ResolvedType::External {
            is_stdlib: _,
            origin: _,
            member: _,
        } => None,
    }
}

/// A local of `run` (lines 10-20) bound from `source`.
fn run_local(name: &str, source: BindingSource) -> hir::Binding {
    hir::Binding::new(name.to_owned(), source, Some(0), span(10, 20), span(11, 11))
}

fn explicit(ty: &str) -> BindingSource {
    BindingSource::ExplicitType {
        type_name: ty.to_owned(),
    }
}

fn run_fn() -> Callable {
    Callable::new(
        "run".to_owned(),
        CallableKind::Function,
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        span(10, 20),
    )
}

#[test]
fn python_union_types_a_receiver_only_when_its_members_agree() {
    let main = hir::File {
        types: vec![strukt("A", 1), strukt("B", 3)],
        callables: vec![run_fn()],
        bindings: vec![
            run_local("either", explicit("Union[A, B]")),
            run_local("piped", explicit("A | B")),
            run_local("optional", explicit("Optional['A']")),
            run_local("or_none", explicit("\"None | A\"")),
            run_local("same", explicit("Union[A, A, None]")),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![file_in("pkg/a.py", "python", "pkg.a", main)]);
    assert_eq!(internal_name_at(&index, "either"), None);
    assert_eq!(internal_name_at(&index, "piped"), None);
    assert_eq!(internal_name_at(&index, "optional").as_deref(), Some("A"));
    assert_eq!(internal_name_at(&index, "or_none").as_deref(), Some("A"));
    assert_eq!(internal_name_at(&index, "same").as_deref(), Some("A"));
}

#[test]
fn python_element_comes_only_from_a_declared_iteration_or_subscript() {
    let over = |collection: &str| BindingSource::CollectionElem {
        collection: collection.to_owned(),
    };
    let main = hir::File {
        types: vec![
            strukt("Item", 1),
            strukt("Level", 3),
            strukt("Bag", 30),
            strukt("Table", 40),
            strukt("Agree", 50),
            strukt("Clash", 60),
        ],
        callables: vec![
            run_fn(),
            method("Bag", "__iter__", &[], &["Iterator[Item]"], 31),
            method("Table", "__getitem__", &["int"], &["Item"], 41),
            method("Agree", "__iter__", &[], &["Iterator[Item]"], 51),
            method("Agree", "__getitem__", &["int"], &["Item"], 54),
            method("Clash", "__iter__", &[], &["Iterator[Item]"], 61),
            method("Clash", "__getitem__", &["int"], &["Level"], 64),
        ],
        bindings: vec![
            run_local("bag", explicit("Bag")),
            run_local("table", explicit("Table")),
            run_local("agree", explicit("Agree")),
            run_local("clash", explicit("Clash")),
            run_local("plain", explicit("Item")),
            run_local("listed", explicit("list[Item]")),
            run_local(
                "made",
                BindingSource::CallReturn {
                    expr: "make()".to_owned(),
                    return_index: 0,
                },
            ),
            run_local("from_bag", over("bag")),
            run_local("from_table", over("table")),
            run_local("from_agree", over("agree")),
            run_local("from_clash", over("clash")),
            run_local("from_plain", over("plain")),
            run_local("from_listed", over("listed")),
            run_local("from_made", over("made")),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![file_in("pkg/a.py", "python", "pkg.a", main)]);
    // `for x in bag` where `Bag.__iter__ -> Iterator[Item]`, and `table[i]` where
    // `Table.__getitem__ -> Item`.
    assert_eq!(
        internal_name_at(&index, "from_bag").as_deref(),
        Some("Item")
    );
    assert_eq!(
        internal_name_at(&index, "from_table").as_deref(),
        Some("Item")
    );
    // Both declared: typed only when they agree, since one binding serves both forms.
    assert_eq!(
        internal_name_at(&index, "from_agree").as_deref(),
        Some("Item")
    );
    assert_eq!(internal_name_at(&index, "from_clash"), None);
    // A type declaring neither yields nothing, never the collection's own type.
    assert_eq!(internal_name_at(&index, "from_plain"), None);
    // A declared `list[Item]` still yields `Item`; an unannotated value yields nothing.
    assert_eq!(
        internal_name_at(&index, "from_listed").as_deref(),
        Some("Item")
    );
    assert_eq!(internal_name_at(&index, "from_made"), None);
}

#[test]
fn java_call_return_comes_from_the_overload_of_its_arity_on_a_base() {
    let sub = TypeDecl::new(
        "E".to_owned(),
        TypeKind::Struct,
        Vec::new(),
        vec![Field::new(None, "N".to_owned(), span(31, 31))],
        Vec::new(),
        None,
        span(30, 35),
    );
    let main = hir::File {
        types: vec![strukt("N", 1), sub, strukt("Name", 40)],
        callables: vec![
            run_fn(),
            method("N", "attr", &["String"], &["Name"], 2),
            method("N", "attr", &["String", "String"], &["N"], 4),
            method("E", "attr", &["String", "String"], &["E"], 32),
        ],
        bindings: vec![run_local("el", explicit("E"))],
        ..hir::File::default()
    };
    let index = ws(vec![file_in("p/E.java", "java", "p", main)]);
    // `E` overrides only the two-argument `attr`; a one-argument call returns what the
    // inherited `N.attr(String)` declares, never `E`.
    assert_eq!(
        internal_name_at(&index, "el.attr(\"x\")").as_deref(),
        Some("Name")
    );
    assert_eq!(
        internal_name_at(&index, "el.attr(\"x\", \"y\")").as_deref(),
        Some("E")
    );
}

#[test]
fn python_or_fallback_is_one_type_only_when_both_sides_agree() {
    let or_made = |declared: Option<&str>| BindingSource::OrFallback {
        declared: declared.map(str::to_owned),
        fallback: Box::new(BindingSource::CallReturn {
            expr: "make()".to_owned(),
            return_index: 0,
        }),
    };
    let make = Callable::new(
        "make".to_owned(),
        CallableKind::Function,
        None,
        Vec::new(),
        Vec::new(),
        vec!["A".to_owned()],
        span(30, 32),
    );
    let main = hir::File {
        types: vec![strukt("A", 1), strukt("B", 3)],
        callables: vec![run_fn(), make],
        bindings: vec![
            run_local("same", or_made(Some("A"))),
            run_local("other", or_made(Some("B"))),
            run_local("bare", or_made(None)),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![file_in("pkg/a.py", "python", "pkg.a", main)]);
    let registry = Registry::new();
    let caller = index
        .callables
        .iter()
        .find(|callable| callable.name == "run")
        .map(|callable| callable.id);
    let members = |expr: &str| {
        let resolved =
            resolve_expr_type(&index, &registry, FileId(0), caller, span(15, 15), expr, 0);
        let ResolvedType::Union(members) = resolved else {
            return vec![format!("{resolved:?}")];
        };
        members
            .into_iter()
            .map(|member| match member {
                ResolvedType::Internal(inner) => inner.name,
                other @ (ResolvedType::Package(_)
                | ResolvedType::External {
                    is_stdlib: _,
                    origin: _,
                    member: _,
                }
                | ResolvedType::Union(_)
                | ResolvedType::Builtin
                | ResolvedType::InterfaceLiteral(_)
                | ResolvedType::Unknown) => format!("{other:?}"),
            })
            .collect::<Vec<_>>()
    };
    // `a or make()` with `a: A` and `make() -> A`: an `A` either way.
    assert_eq!(internal_name_at(&index, "same").as_deref(), Some("A"));
    // `b or make()` with `b: B`: either type, so neither is certain.
    assert_eq!(members("other"), ["B", "A"]);
    // An undeclared first operand: `A` or something the workspace cannot type.
    assert_eq!(members("bare"), ["A", "Unknown"]);
}

#[test]
fn rust_use_of_an_inline_module_item_binds_its_type() {
    let module = hir::File {
        types: vec![strukt("guard.Guard", 5), strukt("Guard", 9)],
        imports: vec![Import::new(
            "self::guard".to_owned(),
            Some("Guard".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        ..hir::File::default()
    };
    let index = ws(vec![
        file_in("src/coll/mod.rs", "rust", "mini", module)
            .with_import_resolutions(vec![Some("src/coll/mod.rs".to_owned())]),
    ]);
    let registry = Registry::new();
    let bound = match match_file_import(&index, &registry, FileId(0), "Guard") {
        Some(ResolvedType::Internal(inner)) => Some((inner.name, inner.ids.len())),
        Some(_) | None => None,
    };
    // `use self::guard::Guard;` with `mod guard { struct Guard }` in this file: the inline
    // module's type, not the same-named top-level one.
    assert_eq!(bound, Some(("guard.Guard".to_owned(), 1)));
}

#[test]
fn error_is_a_builtin_type_only_in_go() {
    let decls = || hir::File {
        types: vec![strukt("error", 1)],
        callables: vec![run_fn()],
        bindings: vec![run_local("failure", explicit("error"))],
        ..hir::File::default()
    };
    let go = ws(vec![go_file("app/main.go", "app", decls())]);
    assert_eq!(
        internal_name_at(&go, "failure").as_deref(),
        Some("<builtin>")
    );
    let rust = ws(vec![file_in("src/lib.rs", "rust", "crate", decls())]);
    assert_eq!(internal_name_at(&rust, "failure").as_deref(), Some("error"));
}

#[test]
fn field_typed_by_its_assigned_value_resolves_through_that_value() {
    let main = hir::File {
        types: vec![
            strukt("A", 1),
            TypeDecl::new(
                "Holder".to_owned(),
                TypeKind::Struct,
                Vec::new(),
                vec![
                    Field::from_value(
                        "made".to_owned(),
                        BindingSource::CallReturn {
                            expr: "get_a()".to_owned(),
                            return_index: 0,
                        },
                        span(23, 23),
                    ),
                    Field::from_value(
                        "loop".to_owned(),
                        BindingSource::FieldAccess {
                            expr: "Holder().loop".to_owned(),
                        },
                        span(24, 24),
                    ),
                ],
                Vec::new(),
                None,
                span(22, 26),
            ),
        ],
        callables: vec![
            run_fn(),
            Callable::new(
                "get_a".to_owned(),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                vec!["A".to_owned()],
                span(30, 31),
            ),
        ],
        bindings: vec![run_local("holder", explicit("Holder"))],
        ..hir::File::default()
    };
    let index = ws(vec![file_in("pkg/a.py", "python", "pkg.a", main)]);
    assert_eq!(
        internal_name_at(&index, "holder.made").as_deref(),
        Some("A")
    );
    // A value that reads the field itself never resolves (and terminates).
    assert_eq!(internal_name_at(&index, "holder.loop"), None);
    // The field names no type, so it adds no type-DAG edge.
    assert!(
        type_edge_pairs(&index)
            .iter()
            .all(|(from, _)| !from.ends_with("Holder"))
    );
}

#[test]
fn a_binding_never_types_a_use_in_a_sibling_branch() {
    // def run(jar: A):          # line 10
    //     if c: jar = B()       # line 12, its `else` arm spans lines 14-16
    //     else: jar.set(1)      # line 15
    let mut in_if_arm = hir::Binding::new(
        "jar".to_owned(),
        explicit("B"),
        Some(0),
        span(10, 20),
        span(12, 12),
    );
    let parameter = hir::Binding::new(
        "jar".to_owned(),
        explicit("A"),
        Some(0),
        span(10, 20),
        span(10, 10),
    );
    let file = |bindings: Vec<hir::Binding>| hir::File {
        types: vec![strukt("A", 1), strukt("B", 3)],
        callables: vec![run_fn()],
        bindings,
        ..hir::File::default()
    };
    let unexcluded = ws(vec![file_in(
        "pkg/a.py",
        "python",
        "pkg.a",
        file(vec![parameter.clone(), in_if_arm.clone()]),
    )]);
    assert_eq!(internal_name_at(&unexcluded, "jar").as_deref(), Some("B"));
    in_if_arm.exclusive_with.push(span(14, 16));
    let excluded = ws(vec![file_in(
        "pkg/a.py",
        "python",
        "pkg.a",
        file(vec![parameter, in_if_arm]),
    )]);
    assert_eq!(internal_name_at(&excluded, "jar").as_deref(), Some("A"));
}

#[test]
fn rust_trait_impl_in_the_trait_file_makes_the_owner_implement_it_only_when_scoped() {
    let cached = hir::File {
        types: vec![iface("Cache", &[], vec![sig("powers", &[], &[])], &[])],
        imports: vec![Import::new(
            "crate::float".to_owned(),
            Some("Float".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        trait_impls: vec![
            hir::TraitImpl::new("Float".to_owned(), "Cache".to_owned(), span(9, 9)),
            hir::TraitImpl::new("Range".to_owned(), "Cache".to_owned(), span(12, 12)),
        ],
        ..hir::File::default()
    };
    let float = hir::File {
        types: vec![strukt("Float", 1)],
        ..hir::File::default()
    };
    let tests = hir::File {
        types: vec![strukt("Range", 1)],
        ..hir::File::default()
    };
    let index = ws(vec![
        file_in("src/cached.rs", "rust", "crate::cached", cached)
            .with_import_resolutions(vec![Some("src/float.rs".to_owned())]),
        file_in("src/float.rs", "rust", "crate::float", float),
        file_in("tests/issues.rs", "rust", "issues", tests),
    ]);
    let edges = type_edge_pairs(&index);
    // `impl Cache for Float` with `use crate::float::Float;` names the workspace `Float`;
    // `impl Cache for Range` names the prelude `Range`, not a test file's same-named struct.
    assert_eq!(
        edges,
        vec![(
            "src/float.rs::Float".to_owned(),
            "src/cached.rs::Cache".to_owned()
        )]
    );
}

/// `class Token` in `token.js` with a `source` method (static when `is_static`) and
/// `interface TokenStatic { source(): number }` in `types.d.ts`.
fn js_class_and_dts_interface(is_static: bool) -> Workspace {
    let class = hir::File {
        types: vec![strukt("Token", 1)],
        callables: vec![method("Token", "source", &[], &["number"], 3).with_static(is_static)],
        ..hir::File::default()
    };
    let decls = hir::File {
        types: vec![iface(
            "TokenStatic",
            &[],
            vec![sig("source", &[], &["number"])],
            &[],
        )],
        ..hir::File::default()
    };
    ws(vec![
        file_in("lib/token.js", "js", "lib/token", class),
        file_in("types.d.ts", "ts", "types", decls),
    ])
}

#[test]
fn a_javascript_class_satisfies_a_typescript_interface_only_through_instance_members() {
    // JS and TS are one language family: the instance method satisfies the `.d.ts` member.
    let instance = implements(&js_class_and_dts_interface(false));
    assert!(has_implements(
        &instance,
        "lib/token.js::Token",
        "types.d.ts::TokenStatic"
    ));
    // A static method belongs to the class object, not to its instances.
    let static_only = implements(&js_class_and_dts_interface(true));
    assert!(!has_implements(
        &static_only,
        "lib/token.js::Token",
        "types.d.ts::TokenStatic"
    ));
}

#[test]
fn an_es_module_names_another_modules_type_only_through_an_import() {
    let module = |types: Vec<TypeDecl>| hir::File {
        types,
        is_module: true,
        ..hir::File::default()
    };
    let user = module(vec![holder("Holder", "AErr"), holder("Box", "Global")]);
    let other = module(vec![strukt("AErr", 1)]);
    let script = hir::File {
        types: vec![strukt("Global", 1)],
        ..hir::File::default()
    };
    let reexported = hir::File {
        imports: vec![Import::new(
            "src/index.ts".to_owned(),
            Some("AErr".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        ..module(vec![holder("Uses", "AErr")])
    };
    let index = ws(vec![
        file_in("src/holder.ts", "ts", "src/holder", user),
        file_in("lib/errors.ts", "ts", "lib/errors", other),
        file_in("types/global.d.ts", "ts", "types/global", script),
        file_in("src/user.ts", "ts", "src/user", reexported),
        file_in("src/index.ts", "ts", "src/index", module(Vec::new())),
    ]);
    // `AErr` of a module `holder.ts` never imports is out of scope; a global script's
    // `Global` is visible everywhere; an import through a re-exporting barrel keeps it.
    assert_eq!(
        type_edge_pairs(&index),
        vec![
            (
                "src/holder.ts::Box".to_owned(),
                "types/global.d.ts::Global".to_owned()
            ),
            (
                "src/user.ts::Uses".to_owned(),
                "lib/errors.ts::AErr".to_owned()
            ),
        ]
    );
}

#[test]
fn rust_stdlib_wrapper_blanket_method_return_instantiates_self_and_type_arg() {
    let traits_file = hir::File {
        types: vec![
            iface("CloneLike", &[], vec![sig("dup", &[], &["Self"])], &[]),
            iface("BoxExt", &["T"], vec![sig("extract", &[], &["T"])], &[]),
        ],
        callables: vec![
            method("CloneLike", "dup", &[], &["Self"], 2),
            method("BoxExt", "extract", &[], &["T"], 6),
        ],
        stdlib_blanket_traits: vec![
            ("Arc".to_owned(), "CloneLike".to_owned()),
            ("Arc".to_owned(), "BoxExt".to_owned()),
        ],
        ..hir::File::default()
    };
    let bind_call = |name: &str, expr: &str, line: u32| {
        hir::Binding::new(
            name.to_owned(),
            BindingSource::CallReturn {
                expr: expr.to_owned(),
                return_index: 0,
            },
            None,
            span(10, 20),
            span(line, line),
        )
    };
    let caller_file = hir::File {
        imports: vec![
            Import::new(
                "src/traits.rs".to_owned(),
                Some("CloneLike".to_owned()),
                None,
                false,
                span(1, 1),
            ),
            Import::new(
                "src/traits.rs".to_owned(),
                Some("BoxExt".to_owned()),
                None,
                false,
                span(2, 2),
            ),
        ],
        types: vec![strukt("Widget", 4)],
        bindings: vec![
            hir::Binding::new(
                "w".to_owned(),
                BindingSource::ExplicitType {
                    type_name: "Arc<Widget>".to_owned(),
                },
                None,
                span(10, 20),
                span(10, 10),
            ),
            bind_call("w2", "w.dup()", 11),
            bind_call("w3", "w2.dup()", 12),
            bind_call("inner", "w.extract()", 13),
        ],
        ..hir::File::default()
    };
    let index = ws(vec![
        file_in("src/traits.rs", "rust", "src", traits_file),
        file_in("src/caller.rs", "rust", "src", caller_file),
    ]);
    let registry = Registry::new();
    let caller_fid = FileId(1);

    let w2 = resolve_expr_type(&index, &registry, caller_fid, None, span(15, 15), "w2", 0);
    let ResolvedType::Internal(w2_ty) = w2 else {
        panic!("expected Internal(Widget) wrapped in Arc, got {w2:?}");
    };
    assert_eq!(w2_ty.name, "Widget");
    assert_eq!(w2_ty.wrappers, vec!["Arc".to_owned()]);

    let w3 = resolve_expr_type(&index, &registry, caller_fid, None, span(15, 15), "w3", 0);
    let ResolvedType::Internal(w3_ty) = w3 else {
        panic!("expected chained Internal(Widget) wrapped in Arc, got {w3:?}");
    };
    assert_eq!(w3_ty.name, "Widget");
    assert_eq!(w3_ty.wrappers, vec!["Arc".to_owned()]);

    let extracted = resolve_expr_type(
        &index,
        &registry,
        caller_fid,
        None,
        span(15, 15),
        "inner",
        0,
    );
    let ResolvedType::Internal(extracted_ty) = extracted else {
        panic!("expected Internal(Widget), got {extracted:?}");
    };
    assert_eq!(extracted_ty.name, "Widget");
}

#[test]
fn qualified_call_return_follows_module_reexport_chain() {
    let impl_file = hir::File {
        types: vec![strukt("Item", 1)],
        callables: vec![Callable::new(
            "make_item".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            vec!["Item".to_owned()],
            span(10, 12),
        )],
        ..hir::File::default()
    };
    let reexport_file = hir::File {
        imports: vec![Import::new(
            "pkg/impl_mod.py".to_owned(),
            Some("make_item".to_owned()),
            Some("build_item".to_owned()),
            false,
            span(1, 1),
        )],
        ..hir::File::default()
    };
    let caller_file = hir::File {
        imports: vec![Import::new(
            "pkg/api.py".to_owned(),
            None,
            Some("api".to_owned()),
            false,
            span(1, 1),
        )],
        bindings: vec![hir::Binding::new(
            "x".to_owned(),
            BindingSource::CallReturn {
                expr: "api.build_item()".to_owned(),
                return_index: 0,
            },
            None,
            span(5, 10),
            span(5, 5),
        )],
        ..hir::File::default()
    };
    let index = ws(vec![
        file_in("pkg/impl_mod.py", "python", "pkg", impl_file),
        file_in("pkg/api.py", "python", "pkg", reexport_file),
        file_in("pkg/caller.py", "python", "pkg", caller_file),
    ]);
    let registry = Registry::new();
    let ty = resolve_expr_type(&index, &registry, FileId(2), None, span(6, 6), "x", 0);
    let ResolvedType::Internal(inner) = ty else {
        panic!("expected Internal(Item), got {ty:?}");
    };
    assert_eq!(inner.name, "Item");
}

#[test]
fn barrel_reexport_alias_rename_resolves_call_and_return_type() {
    let impl_file = hir::File {
        is_module: true,
        types: vec![strukt("Output", 1)],
        callables: vec![Callable::new(
            "computeCore".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            vec!["Output".to_owned()],
            span(10, 12),
        )],
        ..hir::File::default()
    };
    let barrel_file = hir::File {
        is_module: true,
        imports: vec![Import::new(
            "src/impl.ts".to_owned(),
            Some("computeCore".to_owned()),
            Some("computePublic".to_owned()),
            false,
            span(1, 1),
        )],
        ..hir::File::default()
    };
    let caller_file = hir::File {
        is_module: true,
        imports: vec![Import::new(
            "src/barrel.ts".to_owned(),
            Some("computePublic".to_owned()),
            None,
            false,
            span(1, 1),
        )],
        callables: vec![Callable::new(
            "run".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span(3, 10),
        )],
        bindings: vec![hir::Binding::new(
            "res".to_owned(),
            BindingSource::CallReturn {
                expr: "computePublic()".to_owned(),
                return_index: 0,
            },
            None,
            span(3, 10),
            span(4, 4),
        )],
        calls: vec![hir::CallSite::new(
            "computePublic".to_owned(),
            None,
            Vec::new(),
            Some(0),
            span(4, 4),
        )],
        ..hir::File::default()
    };
    let index = ws(vec![
        file_in("src/impl.ts", "ts", "src/impl", impl_file),
        file_in("src/barrel.ts", "ts", "src/barrel", barrel_file),
        file_in("src/caller.ts", "ts", "src/caller", caller_file),
    ]);
    let registry = Registry::new();

    let res_ty = resolve_expr_type(&index, &registry, FileId(2), None, span(5, 5), "res", 0);
    let ResolvedType::Internal(inner) = res_ty else {
        panic!("expected Internal(Output), got {res_ty:?}");
    };
    assert_eq!(inner.name, "Output");

    let resolved = calls::resolve_all(&index, &registry);
    let edge_targets: Vec<&str> = resolved
        .edges
        .iter()
        .filter_map(|edge| {
            index
                .callables
                .get(edge.to.idx())
                .map(|callable| callable.name.as_str())
        })
        .collect();
    assert_eq!(edge_targets, vec!["computeCore"]);
}

#[test]
fn cyclic_diamond_glob_barrel_resolves_and_misses_without_blowup() {
    // Build a 4-layer diamond of glob re-export barrels (`barrel_0a`/`barrel_0b` -> ... ->
    // `barrel_3a`/`barrel_3b`) plus a cycle back from `barrel_3b` to `barrel_0a`.
    let mut files = Vec::new();
    let layers = 4_usize;
    let glob = |path: String, line: u32| Import::new(path, None, None, true, span(line, line));
    for layer in 0..layers {
        let next = layer.saturating_add(1);
        for side in ["a", "b"] {
            let mut imports = Vec::new();
            if next < layers {
                imports.push(glob(format!("src/barrel_{next}a.ts"), 1));
                imports.push(glob(format!("src/barrel_{next}b.ts"), 2));
            } else if side == "b" {
                imports.push(glob("src/barrel_0a.ts".to_owned(), 1));
            } else {
                // Leaf `barrel_3a.ts` has no further glob imports.
            }
            let mut hir_file = hir::File {
                is_module: true,
                imports,
                ..hir::File::default()
            };
            if layer == layers.saturating_sub(1) && side == "a" {
                hir_file.types.push(TypeDecl::new(
                    "LeafWidget".to_owned(),
                    TypeKind::Struct,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    None,
                    span(4, 6),
                ));
                hir_file.bindings.push(hir::Binding::new(
                    "sharedWidget".to_owned(),
                    BindingSource::ExplicitType {
                        type_name: "LeafWidget".to_owned(),
                    },
                    None,
                    span(7, 7),
                    span(7, 7),
                ));
            }
            files.push(file_in(
                &format!("src/barrel_{layer}{side}.ts"),
                "ts",
                &format!("src/barrel_{layer}{side}"),
                hir_file,
            ));
        }
    }

    let caller = hir::File {
        is_module: true,
        imports: vec![
            Import::new(
                "src/barrel_0a.ts".to_owned(),
                Some("sharedWidget".to_owned()),
                None,
                false,
                span(1, 1),
            ),
            Import::new(
                "src/barrel_0a.ts".to_owned(),
                Some("nonExistentGlobal".to_owned()),
                None,
                false,
                span(2, 2),
            ),
        ],
        ..hir::File::default()
    };
    let caller_id = FileId(u32::try_from(files.len()).expect("small fixture"));
    files.push(file_in("src/consumer.ts", "ts", "src/consumer", caller));

    let index = ws(files);
    let registry = Registry::new();

    let found_ty = resolve_expr_type(
        &index,
        &registry,
        caller_id,
        None,
        span(5, 5),
        "sharedWidget",
        0,
    );
    let ResolvedType::Internal(inner) = found_ty else {
        panic!("expected Internal(LeafWidget), got {found_ty:?}");
    };
    assert_eq!(inner.name, "LeafWidget");

    let missing_ty = resolve_expr_type(
        &index,
        &registry,
        caller_id,
        None,
        span(6, 6),
        "nonExistentGlobal",
        0,
    );
    assert!(!matches!(missing_ty, ResolvedType::Internal(_)));
}
