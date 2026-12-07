//! Cross-stage unit tests for workspace lookups, call resolution and the type DAG, built from
//! hand-written HIR so they do not depend on any language adapter.

use alloc::collections::BTreeMap;

use crate::scc::condense_to_dag;
use std::path::Path;
use uhdiff_hir::edge::{Confidence, DispatchKind, ExternalKind, PossibleReason};
use uhdiff_hir::hir::{
    self, BindingSource, CallSite, Callable, CallableKind, Field, ImplementsEvidence, Import,
    MethodSig, ModDecl, Param, TypeDecl, TypeKind,
};
use uhdiff_hir::ids::{CallableId, FileId, TypeId};
use uhdiff_hir::language::{Adapter, LambdaTarget, Registry, Subtyping};
use uhdiff_hir::parse::discover::{
    WorkspaceMeta, parse_bazel_module_name, parse_cargo_package_name,
};
use uhdiff_hir::parse::treesitter::{ParseError, Span};
use uhdiff_index::{ExtractedFile, TypeLookup, Workspace};
use uhdiff_report::DagNodeKind;
use uhdiff_resolve::calls::{ResolutionOutput, ResolvedEdge, resolve_all};
use uhdiff_resolve::type_dag;

/// A span covering lines `start..=end` (bytes are line numbers times 100).
fn span(start: u32, end: u32) -> Span {
    Span::new(
        start,
        end,
        start.saturating_mul(100),
        end.saturating_mul(100).saturating_add(99),
    )
}

/// Minimal fluent builder for one extracted file.
struct Src {
    path: &'static str,
    lang: &'static str,
    hir: hir::File,
    os_tags: Vec<String>,
}

impl Src {
    fn go(path: &'static str, package: &str) -> Self {
        Self::new(path, "go", Some(package))
    }

    fn new(path: &'static str, lang: &'static str, package: Option<&str>) -> Self {
        Self {
            path,
            lang,
            hir: hir::File {
                package: package.map(str::to_owned),
                ..hir::File::default()
            },
            os_tags: Vec::new(),
        }
    }

    fn import(mut self, path: &str, symbol: Option<&str>, alias: Option<&str>) -> Self {
        self.hir.imports.push(Import::new(
            path.to_owned(),
            symbol.map(str::to_owned),
            alias.map(str::to_owned),
            false,
            span(1, 1),
        ));
        self
    }

    /// Adds a non-glob import at `line` (a function-local import inside a callable's span).
    fn import_at(mut self, path: &str, symbol: &str, line: u32) -> Self {
        self.hir.imports.push(Import::new(
            path.to_owned(),
            Some(symbol.to_owned()),
            None,
            false,
            span(line, line),
        ));
        self
    }

    /// Marks the last import private to its module ([`hir::Import::is_private`]).
    fn private(mut self) -> Self {
        if let Some(import) = self.hir.imports.pop() {
            self.hir.imports.push(import.with_private(true));
        }
        self
    }

    fn glob_import(mut self, path: &str) -> Self {
        self.hir
            .imports
            .push(Import::new(path.to_owned(), None, None, true, span(1, 1)));
        self
    }

    fn glob_import_at(mut self, path: &str, line: u32) -> Self {
        self.hir.imports.push(Import::new(
            path.to_owned(),
            None,
            None,
            true,
            span(line, line),
        ));
        self
    }

    fn ty(mut self, decl: TypeDecl) -> Self {
        self.hir.types.push(decl);
        self
    }

    /// Adds a callable spanning `line..=line.saturating_add(9)` and returns its index.
    fn func(mut self, owner: Option<&str>, name: &str, returns: &[&str], line: u32) -> Self {
        self.hir.callables.push(Callable::new(
            name.to_owned(),
            if owner.is_some() {
                CallableKind::Method
            } else {
                CallableKind::Function
            },
            owner.map(str::to_owned),
            Vec::new(),
            Vec::new(),
            returns.iter().map(|ret| (*ret).to_owned()).collect(),
            span(line, line.saturating_add(9)),
        ));
        self
    }

    fn func_with(mut self, callable: Callable) -> Self {
        self.hir.callables.push(callable);
        self
    }

    /// Adds a local binding inside callable `enclosing` declared at `line`.
    fn local(mut self, enclosing: usize, name: &str, source: BindingSource, line: u32) -> Self {
        let scope = self.hir.callables.get(enclosing).map_or_else(
            || span(line, line.saturating_add(9)),
            |callable| callable.span,
        );
        self.hir.bindings.push(hir::Binding::new(
            name.to_owned(),
            source,
            Some(enclosing),
            scope,
            span(line, line),
        ));
        self
    }

    /// Records every bound of the last binding's type parameter ([`hir::Binding::bounds`]).
    fn bounds(mut self, bounds: &[&str]) -> Self {
        if let Some(binding) = self.hir.bindings.pop() {
            self.hir.bindings.push(
                binding.with_bounds(bounds.iter().map(|bound| (*bound).to_owned()).collect()),
            );
        }
        self
    }

    fn global(mut self, name: &str, source: BindingSource) -> Self {
        self.hir.bindings.push(hir::Binding::new(
            name.to_owned(),
            source,
            None,
            span(1, 1000),
            span(1, 1),
        ));
        self
    }

    /// Marks the last binding as only possibly reaching its target, for `reason`.
    fn possible(mut self, reason: PossibleReason) -> Self {
        if let Some(binding) = self.hir.bindings.pop() {
            self.hir.bindings.push(binding.with_possible(Some(reason)));
        }
        self
    }

    /// Adds a call inside callable `enclosing` at `line`.
    fn call(mut self, enclosing: usize, qualifier: Option<&str>, callee: &str, line: u32) -> Self {
        self.hir.calls.push(CallSite::new(
            callee.to_owned(),
            qualifier.map(str::to_owned),
            Vec::new(),
            Some(enclosing),
            span(line, line),
        ));
        self
    }

    fn site(mut self, site: CallSite) -> Self {
        self.hir.calls.push(site);
        self
    }

    fn generated(mut self, entry: hir::GeneratedName) -> Self {
        self.hir.generated.push(entry);
        self
    }

    fn tags(mut self, tags: &[&str]) -> Self {
        self.os_tags = tags.iter().map(|tag| (*tag).to_owned()).collect();
        self
    }

    fn done(self) -> ExtractedFile {
        ExtractedFile::new(self.path.to_owned(), self.lang, false, self.hir)
            .with_os_tags(self.os_tags)
    }
}

fn strukt(name: &str, fields: Vec<Field>, line: u32) -> TypeDecl {
    TypeDecl::new(
        name.to_owned(),
        TypeKind::Struct,
        Vec::new(),
        fields,
        Vec::new(),
        None,
        span(line, line.saturating_add(5)),
    )
}

fn iface(name: &str, sigs: Vec<MethodSig>, embeds: &[&str], line: u32) -> TypeDecl {
    TypeDecl::new(
        name.to_owned(),
        TypeKind::Interface,
        Vec::new(),
        embeds.iter().map(|embed| anon(embed)).collect(),
        sigs.iter().map(|sig| sig.name.clone()).collect(),
        None,
        span(line, line.saturating_add(5)),
    )
    .with_method_sigs(sigs)
}

fn field(name: &str, ty: &str) -> Field {
    Field::new(Some(name.to_owned()), ty.to_owned(), span(2, 2))
}

fn anon(ty: &str) -> Field {
    Field::new(None, ty.to_owned(), span(2, 2))
}

fn sig(name: &str) -> MethodSig {
    MethodSig::new(name.to_owned(), Vec::new())
}

fn ws(files: Vec<ExtractedFile>) -> Workspace {
    ws_meta(files, "example.com/app")
}

fn ws_meta(files: Vec<ExtractedFile>, module: &str) -> Workspace {
    let meta = WorkspaceMeta {
        go_modules: vec![module.to_owned()],
        ..WorkspaceMeta::default()
    };
    Workspace::build(files, meta, false)
}

fn type_names(index: &Workspace, lookup: &TypeLookup) -> Vec<String> {
    match lookup {
        TypeLookup::Found(ids) => {
            let mut names: Vec<String> = ids
                .iter()
                .filter_map(|id| index.types.get(id.idx()))
                .map(|decl| decl.qualified_name.clone())
                .collect();
            names.sort();
            names
        }
        TypeLookup::External { import_path } => vec![format!("external:{import_path}")],
        TypeLookup::NotFound => Vec::new(),
    }
}

fn file_id(index: &Workspace, path: &str) -> FileId {
    *index.files_by_path.get(path).expect("file indexed")
}

fn resolve(index: &Workspace) -> ResolutionOutput {
    resolve_all(index, &Registry::new())
}

/// Test adapter whose optional resolution hooks are switched on by name.
#[derive(Default)]
struct TestLang {
    id: &'static str,
    hooks: &'static [&'static str],
}

impl TestLang {
    fn on(&self, hook: &str) -> bool {
        self.hooks.contains(&hook)
    }
}

#[expect(
    clippy::missing_trait_methods,
    reason = "the test adapter only overrides the hooks under test"
)]
impl Adapter for TestLang {
    fn id(&self) -> &'static str {
        self.id
    }
    fn matches_path(&self, _path: &Path) -> bool {
        false
    }
    fn is_test_path(&self, _path: &Path) -> bool {
        false
    }
    fn extract(&self, _source: &str) -> Result<hir::File, ParseError> {
        Ok(hir::File::default())
    }
    fn is_stdlib_import(&self, _import_path: &str) -> bool {
        self.on("stdlib_imports")
    }
    fn is_builtin(&self, name: &str) -> bool {
        name == "println!"
    }
    fn bare_calls_search_imported_files(&self) -> bool {
        self.on("search_imported_files")
    }
    fn implicit_self_bare_calls(&self) -> bool {
        !self.on("no_implicit_self")
    }
    fn bare_call_dir_fallback(&self) -> bool {
        !self.on("no_dir_fallback")
    }
    fn bare_call_global_fallback(&self) -> bool {
        !self.on("no_global_fallback")
    }
    fn undeclared_bare_names_are_globals(&self) -> bool {
        self.on("runtime_globals")
    }
    fn is_global_object(&self, name: &str) -> bool {
        self.on("runtime_globals") && name == "window"
    }
    fn self_calls_dispatch_to_overrides(&self) -> bool {
        self.on("overrides")
    }
    fn package_function_values_reassignable(&self) -> bool {
        self.on("reassignable")
    }
    fn subtyping(&self) -> Subtyping {
        if self.on("nominal") {
            Subtyping::Nominal
        } else {
            Subtyping::Structural
        }
    }

    fn overloading(&self) -> bool {
        true
    }
    fn overloads_accumulate_across_bases(&self) -> bool {
        self.on("accumulate")
    }
    fn types_have_provided_methods(&self) -> bool {
        self.on("provided")
    }
    fn trait_members_record_implements(&self) -> bool {
        self.on("record_implements")
    }
    fn module_imports_scope_unknown_types(&self) -> bool {
        self.on("module_scope")
    }
    fn stdlib_type_module(&self, _ty: &str) -> Option<&'static str> {
        None
    }
    fn provided_method_trait(&self, method: &str) -> Option<&'static str> {
        (self.on("provided") && method == "clone").then_some("Clone")
    }
    fn enum_provided_method(&self, _method: &str) -> Option<(&'static str, bool)> {
        None
    }
    fn later_glob_imports_shadow(&self) -> bool {
        self.on("later_globs")
    }
    fn glob_import_exports(&self, name: &str) -> bool {
        !name.is_empty()
    }
    fn index_reads_declared_element(&self) -> bool {
        false
    }
    fn is_builtin_type(&self, _name: &str) -> bool {
        false
    }
    fn is_builtin_type_method(&self, method: &str) -> bool {
        self.is_builtin_method(method)
    }
    fn module_member_spec(&self, _spec: &str) -> Option<(String, String)> {
        None
    }
    fn external_type_identity(
        &self,
        _written: &str,
        _import: (&str, Option<&str>, Option<&str>),
    ) -> Option<(String, Option<String>)> {
        None
    }
    fn injected_definition_files(&self, _file_path: &str, _marker: &str) -> Vec<String> {
        Vec::new()
    }
    fn is_stdlib_qualifier(&self, name: &str) -> bool {
        self.on("stdlib_string") && name == "String"
    }
    fn stdlib_supertypes(&self, ty: &str) -> &'static [&'static str] {
        if self.on("stdlib_string") && ty == "String" {
            &["StringProtocol", "Collection", "Sequence"]
        } else {
            &[]
        }
    }
    fn interface_literal_methods(&self, literal: &str) -> Option<Vec<MethodSig>> {
        if !self.on("interface_literals") {
            return None;
        }
        let listed = ["m", "q", "File"]
            .into_iter()
            .find(|name| literal.contains(&format!("{name}()")))?;
        let returns = if listed == "File" {
            vec!["*F".to_owned(), "error".to_owned()]
        } else {
            Vec::new()
        };
        Some(vec![sig(listed).with_return_types(returns)])
    }
    fn library_lambda_param(&self, target: LambdaTarget<'_>, param_index: u32) -> Option<String> {
        if !self.on("lambdas") || param_index != 0 {
            return None;
        }
        // `Consumer<Node>`, and `forEach` on `List<Node>` directly or through `stream()`.
        match target {
            LambdaTarget::Functional {
                type_text: "Consumer<Node>",
            }
            | LambdaTarget::LibraryCall {
                receiver_type: "List<Node>",
                steps: [] | ["stream()"],
                method: "forEach",
                arg_count: 1,
                arg_index: 0,
            } => Some("Node".to_owned()),
            LambdaTarget::Functional { type_text: _ }
            | LambdaTarget::LibraryCall {
                receiver_type: _,
                steps: _,
                method: _,
                arg_count: _,
                arg_index: _,
            } => None,
        }
    }
}

fn resolve_with(index: &Workspace, lang: TestLang) -> ResolutionOutput {
    let mut registry = Registry::new();
    registry.register(lang);
    resolve_all(index, &registry)
}

/// Returns sorted `caller -> callee` qualified-name pairs with their dispatch kind.
/// The sorted targets of the call edges made at `line` (override edges excluded).
fn calls_at(index: &Workspace, out: &ResolutionOutput, line: u32) -> Vec<String> {
    let mut got: Vec<String> = out
        .edges
        .iter()
        .filter(|edge| edge.line == line && edge.dispatch != DispatchKind::Override)
        .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
        .collect();
    got.sort();
    got
}

/// The sorted `(declaration, override, certain)` override edges.
fn override_edges(index: &Workspace, out: &ResolutionOutput) -> Vec<(String, String, bool)> {
    let name = |id: CallableId| index.callables[id.idx()].qualified_name.clone();
    let mut got: Vec<(String, String, bool)> = out
        .edges
        .iter()
        .filter(|edge| edge.dispatch == DispatchKind::Override)
        .map(|edge| (name(edge.from), name(edge.to), edge.possible.is_none()))
        .collect();
    got.sort();
    got
}

fn edges(index: &Workspace, out: &ResolutionOutput) -> Vec<(String, String, DispatchKind)> {
    let name = |id: CallableId| {
        index
            .callables
            .get(id.idx())
            .map_or_default(|callable| callable.qualified_name.clone())
    };
    let mut pairs: Vec<(String, String, DispatchKind)> = out
        .edges
        .iter()
        .map(|edge| (name(edge.from), name(edge.to), edge.dispatch))
        .collect();
    pairs.sort();
    pairs.dedup();
    pairs
}

fn has_edge(index: &Workspace, out: &ResolutionOutput, from: &str, to: &str) -> bool {
    edges(index, out)
        .iter()
        .any(|(caller, callee, _)| caller.ends_with(from) && callee.ends_with(to))
}

fn type_edges(index: &Workspace) -> Vec<(String, String)> {
    let dag = type_dag::build(index);
    let mut pairs: Vec<(String, String)> = dag
        .edges
        .iter()
        .map(|edge| (edge.from.clone(), edge.to.clone()))
        .collect();
    pairs.sort();
    pairs
}

// ---------------------------------------------------------------------------------------------
// Item 1: language-scoped, package-qualified type identity.
// ---------------------------------------------------------------------------------------------

#[test]
fn qualified_type_resolves_through_import_dir() {
    let index = ws(vec![
        Src::go("a/value.go", "a")
            .ty(strukt("Value", Vec::new(), 1))
            .done(),
        Src::go("b/value.go", "b")
            .ty(strukt("Value", Vec::new(), 1))
            .done(),
        Src::go("c/use.go", "c")
            .import("example.com/app/b", None, None)
            .ty(strukt("User", vec![field("v", "*b.Value")], 1))
            .done(),
    ]);
    let user_file = file_id(&index, "c/use.go");
    assert_eq!(
        type_names(&index, &index.lookup_type(user_file, "*b.Value")),
        vec!["b/value.go::b.Value"]
    );
    assert_eq!(
        type_edges(&index),
        vec![(
            "c/use.go::c.User".to_owned(),
            "b/value.go::b.Value".to_owned()
        )]
    );
}

#[test]
fn a_namespace_qualifier_binds_a_type_declared_in_that_namespace() {
    // sample's common.h declares `level_enum` in `sample::level`, but the file's package is
    // the namespace holding most of its functions (`details`); `level::level_enum` from a
    // sink must still bind it, while a qualifier naming no namespace of it stays unbound.
    let index = ws(vec![
        Src::new("inc/common.h", "cpp", Some("details"))
            .ty(strukt("level_enum", Vec::new(), 1).with_namespace("sample::level".to_owned()))
            .done(),
        Src::new("inc/sinks/dup.h", "cpp", Some("sample"))
            .ty(strukt(
                "dup_filter_sink",
                vec![
                    field("level_", "level::level_enum"),
                    field("other_", "colors::level_enum"),
                ],
                1,
            ))
            .done(),
    ]);
    let sink_file = file_id(&index, "inc/sinks/dup.h");
    assert_eq!(
        type_names(&index, &index.lookup_type(sink_file, "level::level_enum")),
        vec!["inc/common.h::details.level_enum"]
    );
    assert_eq!(
        type_names(&index, &index.lookup_type(sink_file, "colors::level_enum")),
        Vec::<String>::new()
    );
    assert_eq!(
        type_edges(&index),
        vec![(
            "inc/sinks/dup.h::sample.dup_filter_sink".to_owned(),
            "inc/common.h::details.level_enum".to_owned()
        )]
    );
}

#[test]
fn qualified_external_import_is_not_internal() {
    let index = ws(vec![
        Src::go("myflag/value.go", "myflag")
            .ty(strukt("Value", Vec::new(), 1))
            .done(),
        Src::go("x/use.go", "x")
            .import("flag", None, Some("goflag"))
            .ty(strukt("Wrapper", vec![field("v", "goflag.Value")], 1))
            .done(),
    ]);
    let user_file = file_id(&index, "x/use.go");
    assert_eq!(
        index.lookup_type(user_file, "goflag.Value"),
        TypeLookup::External {
            import_path: "flag".to_owned()
        }
    );
    assert_eq!(type_edges(&index), Vec::<(String, String)>::new());
}

#[test]
fn unqualified_type_prefers_same_file_then_dir_and_never_crosses_languages() {
    let index = ws(vec![
        Src::go("p/one.go", "p")
            .ty(strukt("Item", Vec::new(), 1))
            .done(),
        Src::go("p/two.go", "p")
            .ty(strukt("Holder", vec![field("i", "Item")], 1))
            .done(),
        Src::go("q/item.go", "q")
            .ty(strukt("Item", Vec::new(), 1))
            .done(),
        Src::new("py/item.py", "python", None)
            .ty(strukt("Holder", Vec::new(), 1))
            .ty(strukt("Lonely", Vec::new(), 10))
            .done(),
    ]);
    let two = file_id(&index, "p/two.go");
    assert_eq!(
        type_names(&index, &index.lookup_type(two, "Item")),
        vec!["p/one.go::p.Item"]
    );
    // `Lonely` exists only in Python: a Go file never resolves to it.
    assert_eq!(index.lookup_type(two, "Lonely"), TypeLookup::NotFound);
    // Same-file wins over the same-name Go type in another dir.
    let one = file_id(&index, "q/item.go");
    assert_eq!(
        type_names(&index, &index.lookup_type(one, "Item")),
        vec!["q/item.go::q.Item"]
    );
}

#[test]
fn ambiguous_global_type_is_not_resolved() {
    let index = ws(vec![
        Src::new("x/a.java", "java", None)
            .ty(strukt("Builder", Vec::new(), 1))
            .done(),
        Src::new("y/b.java", "java", None)
            .ty(strukt("Builder", Vec::new(), 1))
            .done(),
        Src::new("z/c.java", "java", None)
            .ty(strukt("Use", vec![field("b", "Builder")], 1))
            .done(),
    ]);
    let use_file = file_id(&index, "z/c.java");
    assert_eq!(index.lookup_type(use_file, "Builder"), TypeLookup::NotFound);
    assert_eq!(type_edges(&index), Vec::<(String, String)>::new());
}

#[test]
fn a_java_name_of_the_files_own_package_binds_the_member_type_its_class_inherits() {
    // `Node extends Base`, `Base implements Instance`, `Instance` declares `Failed`: inside
    // `Node` the simple name `Failed` (the adapter's `b/Failed`, with its alias import of
    // `b.Failed`) is `Instance.Failed` (JLS 8.5). `Twice` inherits a `Failed` from both
    // `Instance` and `Other`: the name is ambiguous there and binds nothing.
    let index = ws(vec![
        Src::new("a/Instance.java", "java", None)
            .ty(iface("a/Instance", Vec::new(), &[], 1))
            .ty(strukt("a/Instance$Failed", Vec::new(), 3))
            .done(),
        Src::new("a/Other.java", "java", None)
            .ty(iface("a/Other", Vec::new(), &[], 1))
            .ty(strukt("a/Other$Failed", Vec::new(), 3))
            .done(),
        Src::new("a/Base.java", "java", None)
            .ty(strukt("a/Base", vec![anon("a/Instance")], 1))
            .done(),
        Src::new("b/Node.java", "java", None)
            .import("a.Base", None, Some("a/Base"))
            .import("b.Failed", None, Some("b/Failed"))
            .ty(strukt("b/Node", vec![anon("a/Base")], 1))
            .done(),
        Src::new("c/Twice.java", "java", None)
            .import("a.Base", None, Some("a/Base"))
            .import("a.Other", None, Some("a/Other"))
            .import("c.Failed", None, Some("c/Failed"))
            .ty(strukt("c/Twice", vec![anon("a/Base"), anon("a/Other")], 1))
            .done(),
    ]);
    let node = file_id(&index, "b/Node.java");
    assert_eq!(
        type_names(&index, &index.lookup_type(node, "b/Failed")),
        vec!["a/Instance.java::a/Instance$Failed"]
    );
    let twice = file_id(&index, "c/Twice.java");
    assert!(!matches!(
        index.lookup_type(twice, "c/Failed"),
        TypeLookup::Found(_)
    ));
}

#[test]
fn module_path_import_binds_exact_file() {
    let index = ws(vec![
        Src::new("src/com/acme/Builder.java", "java", None)
            .ty(strukt("Builder", Vec::new(), 1))
            .done(),
        Src::new("src/com/other/Builder.java", "java", None)
            .ty(strukt("Builder", Vec::new(), 1))
            .done(),
        Src::new("src/com/acme/app/Main.java", "java", None)
            .import("com/acme/Builder", Some("Builder"), None)
            .ty(strukt("Main", vec![field("b", "Builder")], 1))
            .done(),
    ]);
    let main = file_id(&index, "src/com/acme/app/Main.java");
    assert_eq!(
        type_names(&index, &index.lookup_type(main, "Builder")),
        vec!["src/com/acme/Builder.java::Builder"]
    );
}

#[test]
fn dotted_nested_type_names_resolve() {
    let index = ws(vec![
        Src::new("api/a.proto", "proto", Some("api"))
            .ty(strukt("Outer", Vec::new(), 1))
            .ty(strukt("Outer.Inner", Vec::new(), 10))
            .ty(strukt("Other.Inner", Vec::new(), 20))
            .ty(strukt("Msg", vec![field("i", "Outer.Inner")], 30))
            .done(),
    ]);
    let file = file_id(&index, "api/a.proto");
    assert_eq!(
        type_names(&index, &index.lookup_type(file, "Outer.Inner")),
        vec!["api/a.proto::api.Outer.Inner"]
    );
    assert_eq!(
        type_names(&index, &index.lookup_type(file, "api.Outer.Inner")),
        vec!["api/a.proto::api.Outer.Inner"]
    );
}

#[test]
fn a_package_qualified_proto_reference_binds_in_exactly_that_package() {
    let index = ws(vec![
        Src::new("a/a.proto", "proto", Some("a"))
            .import("b.proto", None, None)
            .ty(strukt("Configuration", Vec::new(), 4))
            .ty(strukt("Holder", vec![field("conf", "b.Configuration")], 5))
            .done(),
        Src::new("b/b.proto", "proto", Some("b"))
            .ty(strukt("Configuration", Vec::new(), 3))
            .done(),
        Src::new("p/x.proto", "proto", Some("p.x"))
            .ty(strukt("Holder", vec![field("a", "p.sub.Status")], 5))
            .done(),
        Src::new("p/sub/m.proto", "proto", Some("p.sub"))
            .ty(strukt("Status", Vec::new(), 3))
            .done(),
        Src::new("p/sub2/m.proto", "proto", Some("p.sub2"))
            .ty(strukt("Status", Vec::new(), 3))
            .done(),
        Src::new("d/one.proto", "proto", Some("d"))
            .ty(strukt("Twice", Vec::new(), 3))
            .done(),
        Src::new("d/two.proto", "proto", Some("d"))
            .ty(strukt("Twice", Vec::new(), 3))
            .done(),
        Src::new("e/e.proto", "proto", Some("e"))
            .ty(strukt("Twice", Vec::new(), 3))
            .ty(strukt("Uses", vec![field("t", "d.Twice")], 5))
            .done(),
    ]);
    let holder_file = file_id(&index, "a/a.proto");
    assert_eq!(
        type_names(&index, &index.lookup_type(holder_file, "b.Configuration")),
        vec!["b/b.proto::b.Configuration"]
    );
    // `sub.Status` from package `p.x` is `p.sub.Status` (protobuf scoping, outward).
    let scoped_file = file_id(&index, "p/x.proto");
    assert_eq!(
        type_names(&index, &index.lookup_type(scoped_file, "sub.Status")),
        vec!["p/sub/m.proto::p.sub.Status"]
    );
    // Two declarations in package `d` are alternatives: both, each edge possible.
    let twice_file = file_id(&index, "e/e.proto");
    assert_eq!(
        type_names(&index, &index.lookup_type(twice_file, "d.Twice")),
        vec!["d/one.proto::d.Twice", "d/two.proto::d.Twice"]
    );
    let uses: Vec<(String, Option<PossibleReason>)> = type_dag::build(&index)
        .edges
        .iter()
        .filter(|edge| edge.from == "e/e.proto::e.Uses")
        .map(|edge| (edge.to.clone(), edge.reason))
        .collect();
    assert_eq!(
        uses,
        vec![
            (
                "d/one.proto::d.Twice".to_owned(),
                Some(PossibleReason::AlternativeDefinition)
            ),
            (
                "d/two.proto::d.Twice".to_owned(),
                Some(PossibleReason::AlternativeDefinition)
            ),
        ]
    );
    let edges = type_edges(&index);
    assert!(edges.contains(&(
        "a/a.proto::a.Holder".to_owned(),
        "b/b.proto::b.Configuration".to_owned()
    )));
    assert!(edges.contains(&(
        "p/x.proto::p.x.Holder".to_owned(),
        "p/sub/m.proto::p.sub.Status".to_owned()
    )));
}

#[test]
fn a_call_of_a_type_with_no_constructor_runs_its_files_same_named_free_callable() {
    // a.bzl: `withprov = rule(implementation = _impl, provides = [FooInfo])` is both the
    // callable `withprov` and a type `withprov`; b.bzl loads it and calls `withprov(...)`.
    // c.bzl declares a type `Twice` and two free callables of that name, which d.bzl calls.
    let index = ws(vec![
        Src::new("a.bzl", "starlark", None)
            .ty(strukt("withprov", Vec::new(), 4))
            .func(None, "withprov", &[], 4)
            .done(),
        Src::new("b.bzl", "starlark", None)
            .import("a.bzl", Some("withprov"), None)
            .func(None, "other", &[], 2)
            .call(0, Some("withprov"), "withprov", 3)
            .done(),
        Src::new("c.bzl", "starlark", None)
            .ty(strukt("Twice", Vec::new(), 1))
            .func(None, "Twice", &[], 2)
            .func(None, "Twice", &[], 3)
            .done(),
        Src::new("d.bzl", "starlark", None)
            .import("c.bzl", Some("Twice"), None)
            .func(None, "caller", &[], 2)
            .call(0, Some("Twice"), "Twice", 3)
            .done(),
    ]);
    let out = resolve(&index);
    let found: Vec<(String, bool)> = out
        .edges
        .iter()
        .filter_map(|edge| {
            let from = index.callables.get(edge.from.idx())?;
            let to = index.callables.get(edge.to.idx())?;
            (from.name == "other" || from.name == "caller").then(|| {
                (
                    format!("{} -> {}", from.name, to.qualified_name),
                    edge.possible.is_none(),
                )
            })
        })
        .collect();
    assert_eq!(
        found,
        vec![
            ("other -> a.bzl::withprov".to_owned(), true),
            ("caller -> c.bzl::Twice#2".to_owned(), false),
            ("caller -> c.bzl::Twice#3".to_owned(), false),
        ],
        "{found:?}"
    );
}

#[test]
fn new_this_in_a_static_method_constructs_the_owner_or_possibly_a_subclass() {
    // a.js: `class H { constructor() {} static concat() { new this() } static plain() { new
    // H() } }`, `class Sub extends H { constructor() {} }`, `class Sub2 extends Sub {}`,
    // `class Sub3 extends Sub2 { constructor() {} }`, and an unrelated `class Other {
    // constructor() {} }`. `Sub3.concat()` runs `new this()` with `this` = Sub3.
    let ctor = |owner: &str, line: u32| {
        Callable::new(
            "constructor".to_owned(),
            CallableKind::Constructor,
            Some(owner.to_owned()),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span(line, line),
        )
    };
    let index = ws(vec![
        Src::new("a.js", "js", None)
            .ty(strukt("H", Vec::new(), 1))
            .ty(strukt("Sub", vec![anon("H")], 10))
            .ty(strukt("Sub2", vec![anon("Sub")], 20))
            .ty(strukt("Sub3", vec![anon("Sub2")], 30))
            .ty(strukt("Other", Vec::new(), 40))
            .func_with(ctor("H", 2))
            .func_with(ctor("Sub", 11))
            .func_with(ctor("Sub3", 31))
            .func_with(ctor("Other", 41))
            .func(Some("H"), "concat", &[], 3)
            .func(Some("H"), "plain", &[], 6)
            .site(
                CallSite::new("H".to_owned(), None, Vec::new(), Some(4), span(4, 4))
                    .with_constructs_this_class(true),
            )
            .call(5, None, "H", 7)
            .done(),
    ]);
    let out = resolve(&index);
    let mut found: Vec<(String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .filter_map(|edge| {
            let from = index.callables.get(edge.from.idx())?;
            let to = index.callables.get(edge.to.idx())?;
            Some((
                format!("{} -> {}", from.name, to.qualified_name),
                edge.possible,
            ))
        })
        .collect();
    found.sort();
    assert_eq!(
        found,
        vec![
            ("concat -> a.js::H.constructor".to_owned(), None),
            (
                "concat -> a.js::Sub.constructor".to_owned(),
                Some(PossibleReason::DispatchNoEvidence)
            ),
            (
                "concat -> a.js::Sub3.constructor".to_owned(),
                Some(PossibleReason::DispatchNoEvidence)
            ),
            ("plain -> a.js::H.constructor".to_owned(), None),
        ],
        "{found:?}"
    );
}

#[test]
fn a_default_import_reads_the_members_of_the_default_exported_object() {
    // utils.js: `function findKey() {}`, `function hasOwnProperty() {}`, `function lateImpl() {}`,
    // `export default { late: lateImpl, ...more, findKey, hasOwnProp: hasOwnProperty, other: 1 }`;
    // use.js: `import utils from './utils.js'` and calls each key. `late` may be replaced by
    // `...more`, and `other` names no function.
    let mut utils = Src::new("utils.js", "js", None)
        .func(None, "findKey", &[], 1)
        .func(None, "hasOwnProperty", &[], 2)
        .func(None, "lateImpl", &[], 3);
    utils.hir.default_export_members = vec![
        hir::ExportMember::new(Some("late".to_owned()), Some("lateImpl".to_owned())),
        hir::ExportMember::new(None, None),
        hir::ExportMember::new(Some("findKey".to_owned()), Some("findKey".to_owned())),
        hir::ExportMember::new(
            Some("hasOwnProp".to_owned()),
            Some("hasOwnProperty".to_owned()),
        ),
        hir::ExportMember::new(Some("other".to_owned()), None),
    ];
    let index = ws(vec![
        utils.done(),
        Src::new("use.js", "js", None)
            .import("utils.js", Some("utils"), Some("utils"))
            .func(None, "caller", &[], 2)
            .call(0, Some("utils"), "findKey", 3)
            .call(0, Some("utils"), "hasOwnProp", 4)
            .call(0, Some("utils"), "late", 5)
            .call(0, Some("utils"), "other", 6)
            .done(),
    ]);
    let out = resolve(&index);
    let found: Vec<(String, bool)> = out
        .edges
        .iter()
        .filter_map(|edge| {
            let to = index.callables.get(edge.to.idx())?;
            Some((to.qualified_name.clone(), edge.possible.is_none()))
        })
        .collect();
    assert_eq!(
        found,
        vec![
            ("utils.js::findKey".to_owned(), true),
            ("utils.js::hasOwnProperty".to_owned(), true),
        ],
        "{found:?}"
    );
}

#[test]
fn method_call_uses_receiver_type_declared_in_its_own_package() {
    let index = ws(vec![
        Src::go("a/s.go", "a")
            .ty(strukt("Store", Vec::new(), 1))
            .func(Some("Store"), "Save", &[], 10)
            .done(),
        Src::go("b/s.go", "b")
            .ty(strukt("Store", Vec::new(), 1))
            .func(Some("Store"), "Save", &[], 10)
            .done(),
        Src::go("b/use.go", "b")
            .ty(strukt("Server", vec![field("store", "*Store")], 1))
            .func(Some("Server"), "Run", &[], 10)
            .local(
                0,
                "s",
                BindingSource::ExplicitType {
                    type_name: "*Server".to_owned(),
                },
                10,
            )
            .call(0, Some("s.store"), "Save", 12)
            .done(),
    ]);
    let out = resolve(&index);
    assert!(
        has_edge(&index, &out, "Server.Run", "b/s.go::Store.Save"),
        "{:?} {:?}",
        edges(&index, &out),
        out.unresolved
    );
    assert!(!has_edge(&index, &out, "Server.Run", "a/s.go::Store.Save"));
}

#[test]
fn a_type_assertion_in_a_chain_continues_from_the_asserted_type() {
    let index = ws(vec![
        Src::go("a/x.go", "a")
            .ty(strukt("DirLock", vec![field("refs", "Counter")], 1))
            .ty(strukt("Counter", Vec::new(), 10))
            .ty(strukt("Other", Vec::new(), 20))
            .func(None, "run", &[], 1)
            .func(Some("Counter"), "Load", &[], 30)
            .func(Some("DirLock"), "Name", &[], 40)
            .func(Some("Other"), "Name", &[], 50)
            .local(
                0,
                "obj",
                BindingSource::ExplicitType {
                    type_name: "any".to_owned(),
                },
                2,
            )
            .call(0, Some("obj.(*DirLock).refs"), "Load", 3)
            .call(0, Some("obj.(*DirLock)"), "Name", 4)
            .done(),
    ]);
    let out = resolve(&index);
    // e.g. internal/base/directory_lock.go: `obj.(*DirLock).refs.Load()`.
    assert_eq!(
        calls_at(&index, &out, 3),
        vec!["a/x.go::Counter.Load".to_owned()]
    );
    assert_eq!(
        calls_at(&index, &out, 4),
        vec!["a/x.go::DirLock.Name".to_owned()]
    );
}

#[test]
fn a_local_never_types_a_use_written_before_its_declaration() {
    let explicit = |type_name: &str| BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    };
    let file = |path: &'static str, lang: &'static str| {
        Src::new(path, lang, Some("a"))
            .ty(strukt("User", Vec::new(), 1))
            .ty(strukt("Ticker", Vec::new(), 2))
            .func(None, "run", &[], 1)
            .func(Some("User"), "f", &[], 20)
            .func(Some("Ticker"), "f", &[], 30)
            .global("u", explicit("Ticker"))
            .call(0, Some("u"), "f", 2)
            .local(0, "u", explicit("User"), 5)
            .call(0, Some("u"), "f", 6)
    };
    let strict = ws(vec![file("a/x.go", "go").done()]);
    let strict_out = resolve(&strict);
    // `u.f()` at line 2 runs before `u` is declared at line 5: it reads the package `u`.
    assert_eq!(
        calls_at(&strict, &strict_out, 2),
        vec!["a/x.go::Ticker.f".to_owned()]
    );
    assert_eq!(
        calls_at(&strict, &strict_out, 6),
        vec!["a/x.go::User.f".to_owned()]
    );
    // An adapter whose locals type earlier uses keeps them.
    let lenient = ws(vec![
        file("a/x.go", "go")
            .done()
            .with_locals_type_earlier_uses(true),
    ]);
    let lenient_out = resolve(&lenient);
    assert_eq!(
        calls_at(&lenient, &lenient_out, 2),
        vec!["a/x.go::User.f".to_owned()]
    );
    // A Python name assigned in a function is its local throughout (`v.decode()` before
    // `v = Decimal(v)` in a validator): the module `u` is hidden there, and
    // the later local types nothing before it.
    let python = ws(vec![file("a/x.py", "python").done()]);
    let python_out = resolve(&python);
    assert_eq!(calls_at(&python, &python_out, 2), Vec::<String>::new());
    assert_eq!(
        calls_at(&python, &python_out, 6),
        vec!["a/x.py::User.f".to_owned()]
    );
}

#[test]
fn a_call_through_an_interface_literal_dispatches_to_every_structural_implementer() {
    let explicit = |type_name: &str| BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    };
    let index = ws(vec![
        Src::go("a/x.go", "a")
            .ty(strukt("Impl", Vec::new(), 1))
            .ty(strukt("F", Vec::new(), 2))
            .func(None, "run", &[], 1)
            .func(Some("Impl"), "m", &[], 20)
            .func(Some("Impl"), "Other", &[], 30)
            .func(Some("F"), "Close", &[], 40)
            .local(0, "c", explicit("interface{ m() }"), 1)
            .local(0, "n", explicit("interface{ q() }"), 1)
            .local(0, "g", explicit("interface{ File() (*F, error) }"), 1)
            .call(0, Some("c"), "m", 2)
            .call(0, Some("c"), "Other", 3)
            .call(0, Some("n"), "q", 4)
            .local(
                0,
                "f",
                BindingSource::CallReturn {
                    expr: "g.File()".to_owned(),
                    return_index: 0,
                },
                5,
            )
            .call(0, Some("f"), "Close", 6)
            .done()
            .with_subtyping(Subtyping::StructuralIdentical),
        Src::go("b/y.go", "b")
            .ty(strukt("Remote", Vec::new(), 1))
            .func(Some("Remote"), "m", &[], 20)
            .done()
            .with_subtyping(Subtyping::StructuralIdentical),
    ]);
    // No named interface is declared: the literal alone makes the method sets matter.
    let out = resolve_with(
        &index,
        TestLang {
            id: "go",
            hooks: &["interface_literals"],
        },
    );
    // `c.m()` reaches the same-package type that has `m`, without evidence; the unexported
    // `m` of another package's type never satisfies the literal.
    assert_eq!(calls_at(&index, &out, 2), vec!["a/x.go::Impl.m".to_owned()]);
    assert!(out.edges.iter().any(|edge| edge.line == 2
        && edge.dispatch == DispatchKind::DynamicDispatch
        && edge.possible == Some(PossibleReason::DispatchNoEvidence)));
    // A listed method with no workspace implementer runs on a type from outside: reported
    // unresolved, never dropped. `Other` is not listed and is reported as on any builtin
    // receiver.
    assert_eq!(calls_at(&index, &out, 4), Vec::<String>::new());
    let lines: Vec<u32> = out.unresolved.iter().map(|call| call.line).collect();
    assert_eq!(lines, vec![3, 4], "{:?}", out.unresolved);
    // The listed method's declared result types the call: `f, err := g.File()` binds a `*F`.
    assert_eq!(
        calls_at(&index, &out, 6),
        vec!["a/x.go::F.Close".to_owned()]
    );
}

#[test]
fn bazel_module_name_is_parsed() {
    assert_eq!(
        parse_bazel_module_name(
            "module(\n    name = \"bazel_skylib\",\n    version = \"1.0\",\n)\n"
        ),
        Some("bazel_skylib".to_owned())
    );
    assert_eq!(parse_bazel_module_name("bazel_dep(name = \"x\")"), None);
}

/// Keeps helpers referenced by later tests from tripping dead-code lints.
#[test]
fn helpers_compile() {
    let callable = Callable::new(
        "f".to_owned(),
        CallableKind::Function,
        None,
        Vec::new(),
        vec![Param::new(Some("x".to_owned()), "int".to_owned())],
        Vec::new(),
        span(1, 2),
    );
    let index = ws(vec![
        Src::go("t/a.go", "t")
            .func_with(callable)
            .global(
                "g",
                BindingSource::Alias {
                    target: "f".to_owned(),
                },
            )
            .tags(&["linux"])
            .ty(iface("I", vec![sig("M")], &[], 20))
            .done(),
    ]);
    assert_eq!(index.files.len(), 1);
}

// ---------------------------------------------------------------------------------------------
// Item 2: same-file first for bare calls.
// ---------------------------------------------------------------------------------------------

#[test]
fn bare_call_prefers_same_file_over_same_dir() {
    let index = ws(vec![
        Src::new("bench/a.zig", "zig", None)
            .func(None, "run", &[], 1)
            .func(None, "main", &[], 20)
            .call(0, None, "main", 3)
            .done(),
        Src::new("bench/b.zig", "zig", None)
            .func(None, "main", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    assert!(has_edge(&index, &out, "run", "bench/a.zig::main"));
    assert!(!has_edge(&index, &out, "run", "bench/b.zig::main"));
}

// ---------------------------------------------------------------------------------------------
// Item 3: methods promoted from embedded external types.
// ---------------------------------------------------------------------------------------------

#[test]
fn embedded_external_type_methods_are_external_boundaries() {
    let index = ws(vec![
        Src::go("a/s.go", "a")
            .import("sync", None, None)
            .ty(strukt("Guarded", vec![anon("sync.Mutex")], 1))
            .ty(strukt("Outer", vec![anon("*Guarded")], 5))
            .func(Some("Outer"), "Run", &[], 10)
            .local(
                0,
                "o",
                BindingSource::ExplicitType {
                    type_name: "*Outer".to_owned(),
                },
                10,
            )
            .call(0, Some("o"), "Lock", 12)
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(out.unresolved, Vec::new());
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert_eq!(ids, vec!["ext::sync.Mutex.Lock"]);
}

// ---------------------------------------------------------------------------------------------
// Item 4: type conversions.
// ---------------------------------------------------------------------------------------------

#[test]
fn conversions_are_typed_and_never_unresolved() {
    let index = ws_meta(
        vec![
            Src::go("base/kind.go", "base")
                .ty(TypeDecl::new(
                    "Kind".to_owned(),
                    TypeKind::Alias,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Some("uint8".to_owned()),
                    span(1, 1),
                ))
                .func(Some("Kind"), "String", &["string"], 5)
                .done(),
            Src::go("use/use.go", "use")
                .import("example.com/app/base", None, None)
                .ty(strukt("Node", Vec::new(), 1))
                .func(Some("Node"), "decRef", &[], 3)
                .func(None, "run", &[], 20)
                .local(
                    1,
                    "n",
                    BindingSource::ExplicitType {
                        type_name: "**Node".to_owned(),
                    },
                    20,
                )
                .call(1, Some("base"), "Kind", 22)
                .call(1, Some("base.Kind(x)"), "String", 23)
                .call(1, None, "Node", 24)
                .call(1, Some("(*n)"), "decRef", 25)
                .done(),
        ],
        "example.com/app",
    );
    let out = resolve(&index);
    assert_eq!(out.unresolved, Vec::new());
    assert!(has_edge(&index, &out, "run", "base/kind.go::Kind.String"));
    assert!(has_edge(&index, &out, "run", "use/use.go::Node.decRef"));
    assert_eq!(edges(&index, &out).len(), 2);
}

// ---------------------------------------------------------------------------------------------
// Item 5: interface impls across embeds and type-parameter constraints.
// ---------------------------------------------------------------------------------------------

#[test]
fn interface_impls_flatten_embeds_across_packages_and_follow_aliases() {
    let index = ws_meta(
        vec![
            Src::go("io2/io.go", "io2")
                .ty(iface("Closer", vec![sig("Close")], &[], 1))
                .done(),
            Src::go("a/a.go", "a")
                .import("example.com/app/io2", None, None)
                .ty(iface("ReadCloser", vec![sig("Read")], &["io2.Closer"], 1))
                .ty(TypeDecl::new(
                    "RC".to_owned(),
                    TypeKind::Alias,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    Some("ReadCloser".to_owned()),
                    span(8, 8),
                ))
                .ty(strukt("File", Vec::new(), 10))
                .func(Some("File"), "Read", &[], 12)
                .func(Some("File"), "Close", &[], 14)
                .ty(strukt("Half", Vec::new(), 30))
                .func(Some("Half"), "Read", &[], 32)
                .func(None, "use", &[], 40)
                .local(
                    3,
                    "r",
                    BindingSource::ExplicitType {
                        type_name: "RC".to_owned(),
                    },
                    40,
                )
                .call(3, Some("r"), "Close", 42)
                .done(),
        ],
        "example.com/app",
    );
    let out = resolve(&index);
    assert!(
        has_edge(&index, &out, "use", "a/a.go::File.Close"),
        "{:?} {:?} {:?}",
        edges(&index, &out),
        out.unresolved,
        type_edges(&index)
    );
    assert_eq!(edges(&index, &out).len(), 1, "{:?}", edges(&index, &out));
    let impls = type_edges(&index);
    assert!(impls.contains(&(
        "a/a.go::a.File".to_owned(),
        "a/a.go::a.ReadCloser".to_owned()
    )));
    assert!(!impls.contains(&(
        "a/a.go::a.Half".to_owned(),
        "a/a.go::a.ReadCloser".to_owned()
    )));
}

#[test]
fn an_alias_receiver_and_an_embedded_alias_are_the_aliased_interface() {
    // `type internalIterator = base.Iter`; `type errIter struct { internalIterator }` with its
    // own `First`; `func use(it internalIterator) { it.First(); it.Next() }`. The call binds to
    // `Iter.First`, which `errIter.First` overrides, not to `errIter.First` itself.
    let requirement =
        |name: &str, line: u32| method_with_params("Iter", name, 0, line).with_body(false);
    let index = ws(vec![
        Src::go("base/iter.go", "base")
            .ty(iface("Iter", vec![sig("First"), sig("Next")], &[], 1))
            .func_with(requirement("First", 2))
            .func_with(requirement("Next", 3))
            .done(),
        Src::go("a/a.go", "a")
            .import("example.com/app/base", None, None)
            .ty(TypeDecl::new(
                "internalIterator".to_owned(),
                TypeKind::Alias,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Some("base.Iter".to_owned()),
                span(1, 1),
            ))
            .ty(strukt("errIter", vec![anon("internalIterator")], 3))
            .func(Some("errIter"), "First", &[], 6)
            .func(None, "use", &[], 10)
            .local(
                1,
                "it",
                BindingSource::ExplicitType {
                    type_name: "internalIterator".to_owned(),
                },
                10,
            )
            .call(1, Some("it"), "First", 11)
            .call(1, Some("it"), "Next", 12)
            .done(),
    ]);
    let out = resolve(&index);
    let mut calls: Vec<(String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .filter(|edge| edge.dispatch != DispatchKind::Override)
        .map(|edge| {
            (
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    calls.sort();
    assert_eq!(
        calls,
        vec![
            ("base/iter.go::Iter.First".to_owned(), None),
            ("base/iter.go::Iter.Next".to_owned(), None),
        ]
    );
    assert_eq!(
        override_edges(&index, &out),
        vec![(
            "base/iter.go::Iter.First".to_owned(),
            "a/a.go::errIter.First".to_owned(),
            true
        )]
    );
}

#[test]
fn type_parameter_receiver_uses_its_constraint() {
    let generic = Callable::new(
        "Each".to_owned(),
        CallableKind::Function,
        None,
        vec!["T Named".to_owned()],
        vec![Param::new(Some("item".to_owned()), "T".to_owned())],
        Vec::new(),
        span(20, 29),
    );
    let index = ws(vec![
        Src::go("g/g.go", "g")
            .ty(iface("Named", vec![sig("Name")], &[], 1))
            .ty(strukt("User", Vec::new(), 5))
            .func(Some("User"), "Name", &[], 7)
            .func_with(generic)
            .local(
                1,
                "item",
                BindingSource::ExplicitType {
                    type_name: "T".to_owned(),
                },
                20,
            )
            .call(1, Some("item"), "Name", 22)
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(out.unresolved, Vec::new());
    assert!(has_edge(&index, &out, "Each", "g/g.go::User.Name"));
}

// ---------------------------------------------------------------------------------------------
// Item 6: return types from interface signatures and function-typed fields.
// ---------------------------------------------------------------------------------------------

#[test]
fn interface_signature_and_func_field_returns_type_receivers() {
    let index = ws(vec![
        Src::go("r/r.go", "r")
            .ty(strukt("Iter", Vec::new(), 1))
            .func(Some("Iter"), "Next", &[], 3)
            .ty(iface(
                "Reader",
                vec![sig("NewIter").with_return_types(vec!["*Iter".to_owned()])],
                &[],
                20,
            ))
            .ty(strukt(
                "Opts",
                vec![field("factory", "func(n int) (it *Iter, err error)")],
                30,
            ))
            .func(None, "use", &[], 40)
            .local(
                1,
                "rd",
                BindingSource::ExplicitType {
                    type_name: "Reader".to_owned(),
                },
                40,
            )
            .local(
                1,
                "o",
                BindingSource::ExplicitType {
                    type_name: "Opts".to_owned(),
                },
                40,
            )
            .call(1, Some("rd.NewIter()"), "Next", 42)
            .call(1, Some("o.factory(1)"), "Next", 43)
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(out.unresolved, Vec::new());
    let found = edges(&index, &out);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(has_edge(&index, &out, "use", "r/r.go::Iter.Next"));
}

#[test]
fn a_field_of_a_named_func_type_returns_what_its_signature_says() {
    // e.g. pkg/builder/demultiplexing_build_queue.go: `getBackend` is a
    // `DemultiplexedBuildQueueGetter`, a named `func(..) (BuildQueue, Name, Name, error)`.
    let index = ws(vec![
        Src::go("b/b.go", "b")
            .ty(strukt("Queue", Vec::new(), 1))
            .ty(strukt("Name", Vec::new(), 2))
            .func(Some("Queue"), "Execute", &[], 3)
            .func(Some("Name"), "String", &[], 4)
            .ty(TypeDecl::new(
                "Getter".to_owned(),
                TypeKind::Alias,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Some("func(n Name) (*Queue, Name, Name, error)".to_owned()),
                span(10, 10),
            ))
            .ty(strukt("Demux", vec![field("get", "Getter")], 20))
            .func(Some("Demux"), "Run", &[], 30)
            .local(
                2,
                "d",
                BindingSource::ExplicitType {
                    type_name: "Demux".to_owned(),
                },
                30,
            )
            .local(
                2,
                "q",
                BindingSource::CallReturn {
                    expr: "d.get(n)".to_owned(),
                    return_index: 0,
                },
                31,
            )
            .local(
                2,
                "name",
                BindingSource::CallReturn {
                    expr: "d.get(n)".to_owned(),
                    return_index: 2,
                },
                31,
            )
            .call(2, Some("q"), "Execute", 32)
            .call(2, Some("name"), "String", 33)
            .call(2, Some("d.get(n)"), "Execute", 34)
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(32), vec!["b/b.go::Queue.Execute"]);
    assert_eq!(at(33), vec!["b/b.go::Name.String"]);
    assert_eq!(at(34), vec!["b/b.go::Queue.Execute"]);
}

#[test]
fn a_parenthesized_type_conversion_types_its_result() {
    // e.g. pkg/filesystem/local_directory_windows.go:
    // `p := (*windowsext.SymbolicLinkReparseBuffer)(ptr)` then `p.Path()`.
    let index = ws(vec![
        Src::go("b/b.go", "b")
            .ty(strukt("Buf", Vec::new(), 1))
            .func(Some("Buf"), "Path", &[], 3)
            .func(None, "run", &[], 10)
            .local(
                1,
                "p",
                BindingSource::CallReturn {
                    expr: "(*Buf)(ptr)".to_owned(),
                    return_index: 0,
                },
                11,
            )
            .call(1, Some("p"), "Path", 12)
            .call(1, Some("(Buf)(ptr)"), "Path", 13)
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(12), vec!["b/b.go::Buf.Path"]);
    assert_eq!(at(13), vec!["b/b.go::Buf.Path"]);
}

#[test]
fn func_type_return_parses_result_lists() {
    use uhdiff_resolve::types::func_type_return;
    assert_eq!(func_type_return("func() *T", 0), Some("*T"));
    assert_eq!(
        func_type_return("func(a, b int) (map[K]V, error)", 1),
        Some("error")
    );
    assert_eq!(func_type_return("fn(u8) -> Box<T>", 0), Some("Box<T>"));
    assert_eq!(func_type_return("func(x int)", 0), None);
}

// ---------------------------------------------------------------------------------------------
// Item 7: binding sources resolve at their own declaration.
// ---------------------------------------------------------------------------------------------

#[test]
fn shadowing_binding_resolves_its_source_at_its_declaration() {
    let index = ws(vec![
        Src::go("s/s.go", "s")
            .ty(strukt("Outer", Vec::new(), 1))
            .func(Some("Outer"), "Inner", &["*Inner"], 2)
            .ty(strukt("Inner", Vec::new(), 12))
            .func(Some("Inner"), "Run", &[], 13)
            .func(None, "use", &[], 30)
            .local(
                2,
                "s",
                BindingSource::ExplicitType {
                    type_name: "*Outer".to_owned(),
                },
                30,
            )
            .local(
                2,
                "s",
                BindingSource::CallReturn {
                    expr: "s.Inner()".to_owned(),
                    return_index: 0,
                },
                32,
            )
            .call(2, Some("s"), "Run", 33)
            .call(2, Some("y"), "Run", 34)
            .local(
                2,
                "y",
                BindingSource::ExplicitType {
                    type_name: "*Outer".to_owned(),
                },
                35,
            )
            .local(
                2,
                "y",
                BindingSource::ExplicitType {
                    type_name: "*Inner".to_owned(),
                },
                31,
            )
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(out.unresolved, Vec::new());
    assert!(has_edge(&index, &out, "use", "s/s.go::Inner.Run"));
}

// ---------------------------------------------------------------------------------------------
// Item 8: OS build tags.
// ---------------------------------------------------------------------------------------------

#[test]
fn files_with_disjoint_os_tags_are_never_linked() {
    let index = ws(vec![
        Src::go("p/run_linux.go", "p")
            .ty(strukt("Poller", Vec::new(), 1))
            .func(None, "poll", &[], 3)
            .call(0, None, "wait", 5)
            .tags(&["linux"])
            .done(),
        Src::go("p/wait_windows.go", "p")
            .ty(strukt("Poller", Vec::new(), 1))
            .func(None, "wait", &[], 3)
            .tags(&["windows"])
            .done(),
        Src::go("p/wait_unix.go", "p")
            .func(None, "wait", &[], 3)
            .tags(&["linux", "darwin"])
            .done(),
        Src::go("p/use.go", "p")
            .ty(strukt("Loop", vec![field("poller", "Poller")], 1))
            .tags(&["windows"])
            .done(),
    ]);
    let out = resolve(&index);
    assert!(
        has_edge(&index, &out, "poll", "p/wait_unix.go::p.wait"),
        "{:?}",
        edges(&index, &out)
    );
    assert!(!has_edge(&index, &out, "poll", "p/wait_windows.go::p.wait"));
    assert_eq!(
        type_edges(&index),
        vec![(
            "p/use.go::p.Loop".to_owned(),
            "p/wait_windows.go::p.Poller".to_owned()
        )]
    );
}

// ---------------------------------------------------------------------------------------------
// Item 9: interface methods without implementations become labelled boundaries.
// ---------------------------------------------------------------------------------------------

#[test]
fn unimplemented_interface_method_is_a_labelled_boundary() {
    let index = ws(vec![
        Src::go("a/a.go", "a")
            .ty(iface("Reader", vec![sig("Read")], &[], 1))
            .func(None, "use", &[], 10)
            .local(
                0,
                "r",
                BindingSource::ExplicitType {
                    type_name: "Reader".to_owned(),
                },
                10,
            )
            .call(0, Some("r"), "Read", 12)
            .call(0, Some("r"), "Write", 13)
            // Named like the interface: the construction of an anonymous implementation.
            .call(0, Some("r"), "Reader", 14)
            .done(),
    ]);
    let out = resolve(&index);
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert_eq!(ids, vec!["ext::iface::a/a.go::Reader.Read"]);
    assert_eq!(
        out.unresolved.len(),
        1,
        "undeclared methods stay unresolved"
    );
}

// ---------------------------------------------------------------------------------------------
// Item 10: adapter-resolved imports bind exactly.
// ---------------------------------------------------------------------------------------------

#[test]
fn file_import_scopes_qualified_calls_to_that_file() {
    let mut main = Src::new("a/main.zig", "zig", None)
        .import("queue.zig", None, Some("q"))
        .func(None, "main", &[], 10)
        .call(0, Some("q"), "push", 12)
        .done();
    main.import_candidates = vec![vec!["a/missing.zig".to_owned(), "a/queue.zig".to_owned()]];
    let index = ws(vec![
        main,
        Src::new("a/queue.zig", "zig", None)
            .func(None, "push", &[], 1)
            .done(),
        Src::new("a/other.zig", "zig", None)
            .func(None, "push", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    let got = edges(&index, &out);
    assert_eq!(got.len(), 1, "{got:?}");
    assert!(
        has_edge(&index, &out, "main", "a/queue.zig::push"),
        "{got:?}"
    );
}

#[test]
fn bare_calls_search_transitive_includes_when_enabled() {
    let index = ws(vec![
        Src::new("a/main.cc", "cpp", None)
            .import("b/b.h", None, None)
            .func(None, "main", &[], 10)
            .call(0, None, "helper", 12)
            .done(),
        Src::new("b/b.h", "cpp", None)
            .import("c/c.h", None, None)
            .done(),
        Src::new("c/c.h", "cpp", None)
            .func(None, "helper", &[], 1)
            .done(),
        Src::new("d/d.cc", "cpp", None)
            .func(None, "helper", &[], 1)
            .done(),
    ]);
    let enabled = resolve_with(
        &index,
        TestLang {
            id: "cpp",
            hooks: &["search_imported_files"],
        },
    );
    assert_eq!(
        edges(&index, &enabled)
            .into_iter()
            .map(|(_, to, _)| to)
            .collect::<Vec<_>>(),
        vec!["c/c.h::helper".to_owned()]
    );
    let disabled = resolve_with(
        &index,
        TestLang {
            id: "cpp",
            hooks: &[],
        },
    );
    assert_eq!(edges(&index, &disabled), Vec::new());
}

#[test]
fn a_guessed_c_target_is_certain_only_as_the_sole_linkable_definition() {
    // a/main.c calls functions defined in its sibling a/util.c. `helper` has no other
    // definition; `dup` also has an external one in b/other.c, either of which may be linked
    // (e.g. overloaded `throw_ex` functions); b/other.c's `hidden` is `static`, so it links
    // nowhere else and leaves a/util.c's the only one.
    let hidden = Callable::new(
        "hidden".to_owned(),
        CallableKind::Function,
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        span(21, 30),
    )
    .with_visibility(hir::Visibility::File);
    let index = ws(vec![
        Src::new("a/main.c", "cpp", None)
            .func(None, "main", &[], 10)
            .call(0, None, "helper", 12)
            .call(0, None, "dup", 13)
            .call(0, None, "hidden", 14)
            .done(),
        Src::new("a/util.c", "cpp", None)
            .func(None, "helper", &[], 1)
            .func(None, "dup", &[], 11)
            .func(None, "hidden", &[], 21)
            .done(),
        Src::new("b/other.c", "cpp", None)
            .func(None, "dup", &[], 1)
            .func_with(hidden)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "cpp",
            hooks: &[],
        },
    );
    let mut found: Vec<(u32, String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                edge.line,
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    found.sort();
    assert_eq!(
        found,
        vec![
            (12, "a/util.c::helper".to_owned(), None),
            (
                13,
                "a/util.c::dup".to_owned(),
                Some(PossibleReason::FallbackNameMatch)
            ),
            (14, "a/util.c::hidden".to_owned(), None),
        ]
    );
}

// ---------------------------------------------------------------------------------------------
// Item 11: imported symbols bind to their definition.
// ---------------------------------------------------------------------------------------------

#[test]
fn a_submodule_the_file_loads_is_an_attribute_of_its_imported_package() {
    // e.g. pkg/utils.py: `import pkg`, `from pkg.exceptions import ..`,
    // then `pkg.exceptions.AppError(..)`. `pkg.other` is never imported: unresolved.
    let index = ws(vec![
        Src::new("user.py", "python", None)
            .import("pkg", None, None)
            .import("pkg.exc", Some("Err"), None)
            .func(None, "run", &[], 10)
            .call(0, Some("pkg.exc"), "g", 11)
            .call(0, Some("pkg.exc"), "K", 12)
            .call(0, Some("pkg.other"), "g", 13)
            .done(),
        Src::new("pkg/__init__.py", "python", None).done(),
        Src::new("pkg/exc.py", "python", None)
            .ty(strukt("Err", Vec::new(), 1))
            .ty(strukt("K", Vec::new(), 3))
            .func(Some("K"), "__init__", &[], 4)
            .func(None, "g", &[], 6)
            .done(),
        Src::new("pkg/other.py", "python", None)
            .func(None, "g", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    assert!(
        has_edge(&index, &out, "run", "g"),
        "{:?}",
        edges(&index, &out)
    );
    assert!(
        has_edge(&index, &out, "run", "K.__init__"),
        "{:?}",
        edges(&index, &out)
    );
    assert!(
        !edges(&index, &out)
            .iter()
            .any(|(_, to, _)| to.starts_with("pkg/other.py")),
        "{:?}",
        edges(&index, &out)
    );
    assert_eq!(out.unresolved.len(), 1, "{:?}", out.unresolved);
}

#[test]
fn a_chain_headed_by_an_external_call_without_a_known_type_is_opaque() {
    // e.g. pkg/dependencies/utils.py `logger.error(..)` on `logging.getLogger(..)`,
    // and pkg/_wrap.py `re.compile(..).match(..).span()` with no adapter typing the external
    // calls: no boundary id may be built from the access path (`ext::re.compile.match.span`
    // names nothing real), and no workspace source could type the value.
    let index = ws(vec![
        Src::new("a.py", "python", None)
            .import("logging", None, None)
            .import("re", None, None)
            .import("functools", None, None)
            .ty(strukt("Job", Vec::new(), 1))
            .func(Some("Job"), "run", &[], 2)
            .func(None, "use", &[], 10)
            .local(
                1,
                "log",
                BindingSource::CallReturn {
                    expr: "logging.getLogger(x)".to_owned(),
                    return_index: 0,
                },
                11,
            )
            .call(1, Some("log"), "error", 12)
            .call(1, Some("re.compile(p).match(s)"), "span", 13)
            .call(1, Some("functools.partial(f)"), "run", 14)
            .call(1, Some("re.compile(p).get()"), "run", 15)
            .call(1, Some("re.compile(Job)"), "run", 16)
            .call(1, Some("re.compile(Job).run()"), "run", 17)
            .call(1, Some("re.compile(Job)"), "other", 18)
            .done(),
    ]);
    let out = resolve(&index);
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert!(ids.is_empty(), "{ids:?}");
    // The steps of a chain external code produced are opaque external chain steps, headed
    // at the last call whose receiver was known; none is an unresolved call.
    let opaque: Vec<(u32, &str)> = out
        .opaque
        .iter()
        .map(|step| (step.line, step.head.as_str()))
        .collect();
    assert_eq!(
        opaque,
        vec![
            (12, "ext::logging.getLogger"),
            (13, "ext::re.compile"),
            (17, "ext::re.compile"),
            (18, "ext::re.compile"),
        ],
        "{:?}",
        out.opaque
    );
    assert!(
        out.opaque
            .iter()
            .all(|step| step.kind == ExternalKind::Dependency && step.calls == 1),
        "{:?}",
        out.opaque
    );
    // A generic wrapper or an element accessor may hand back a workspace value the walk
    // could not see flow in (`f`, `p` are untyped): a workspace reason, still unresolved.
    let unresolved: Vec<(u32, &str)> = out
        .unresolved
        .iter()
        .map(|entry| (entry.line, entry.reason.as_str()))
        .collect();
    assert_eq!(
        unresolved,
        vec![(14, "unknown receiver type"), (15, "unknown receiver type")],
        "{:?}",
        out.unresolved
    );
    // `Job` flowed into `re.compile(Job)` and declares `run`: a possible edge, at line 16
    // only. At line 17 `run` is a method the chain already called on the external value, and
    // `other` (line 18) is no method of `Job`.
    let passthrough: Vec<(u32, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| (edge.line, edge.possible))
        .collect();
    assert_eq!(
        passthrough,
        vec![(16, Some(PossibleReason::ExternalPassthrough))],
        "{:?}",
        edges(&index, &out)
    );
    assert!(
        has_edge(&index, &out, "use", "Job.run"),
        "{:?}",
        edges(&index, &out)
    );
}

#[test]
fn an_opaque_chain_headed_in_the_standard_library_is_counted_as_a_table_gap() {
    // `os.popen(c).fetch().strip()`: the adapter's table types neither step, so the chain is
    // opaque, but a standard-library head is a gap a language table can close: kept apart
    // from third-party chains in the entry's kind and in the stats.
    let source = || {
        Src::new("a.py", "python", None)
            .import("os", None, None)
            .func(None, "use", &[], 10)
            .call(0, Some("os.popen(c)"), "fetch", 11)
            .call(0, Some("os.popen(c).fetch()"), "strip", 11)
            .call(0, Some("os.popen(c)"), "close", 12)
            .done()
    };
    let stdlib = TestLang {
        id: "python",
        hooks: &["stdlib_imports"],
    };
    let index = ws(vec![source()]);
    let dag = condense_to_dag(&index, resolve_with(&index, stdlib));
    let chains: Vec<(u32, &str, &str, ExternalKind, u32)> = dag
        .opaque_external_chains
        .iter()
        .map(|chain| {
            (
                chain.line,
                chain.expression.as_str(),
                chain.head.as_str(),
                chain.kind,
                chain.calls,
            )
        })
        .collect();
    // One entry per chain: the two steps written on line 11 are one chain of two calls.
    assert_eq!(
        chains,
        vec![
            (
                11,
                "os.popen(c).fetch().strip()",
                "ext::os.popen",
                ExternalKind::Stdlib,
                2
            ),
            (
                12,
                "os.popen(c).close()",
                "ext::os.popen",
                ExternalKind::Stdlib,
                1
            ),
        ]
    );
    assert_eq!(
        (
            dag.stats.unresolved,
            dag.stats.opaque_external,
            dag.stats.untyped_stdlib
        ),
        (0, 0, 3)
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    // The same chain headed in third-party code counts as opaque external.
    let third_party = condense_to_dag(&index, resolve(&index));
    assert_eq!(
        (
            third_party.stats.unresolved,
            third_party.stats.opaque_external,
            third_party.stats.untyped_stdlib
        ),
        (0, 3, 0)
    );
}

#[test]
fn imported_global_binds_to_its_declared_type() {
    let index = ws(vec![
        Src::new("app/main.py", "python", None)
            .import("pkg.logger", Some("logger"), None)
            .func(None, "run", &[], 10)
            .call(0, Some("logger"), "info", 12)
            .done(),
        Src::new("pkg/logger.py", "python", None)
            .ty(strukt("Logger", Vec::new(), 1))
            .func(Some("Logger"), "info", &[], 3)
            .global(
                "logger",
                BindingSource::ExplicitType {
                    type_name: "Logger".to_owned(),
                },
            )
            .done(),
    ]);
    let out = resolve(&index);
    assert!(
        has_edge(&index, &out, "run", "Logger.info"),
        "{:?} {:?}",
        edges(&index, &out),
        out.unresolved
    );
    assert_eq!(out.unresolved.len(), 0);
}

#[test]
fn a_dotted_import_of_a_module_value_binds_the_value() {
    let mut main = Src::new("a/main.py", "python", None)
        .import("._pal.STANDARD", None, Some("STANDARD"))
        .import(".missing.OTHER", None, Some("OTHER"))
        .func(None, "run", &[], 10)
        .call(0, Some("STANDARD"), "match", 12)
        .call(0, Some("OTHER"), "match", 13)
        .done();
    main.member_candidates = vec![
        vec!["a/_pal.py".to_owned()],
        vec!["a/missing.py".to_owned()],
    ];
    let index = ws(vec![
        main,
        Src::new("a/_pal.py", "python", None)
            .ty(strukt("Palette", Vec::new(), 1))
            .func(Some("Palette"), "match", &[], 3)
            .global(
                "STANDARD",
                BindingSource::ExplicitType {
                    type_name: "Palette".to_owned(),
                },
            )
            .done(),
    ]);
    let out = resolve(&index);
    assert!(
        has_edge(&index, &out, "run", "Palette.match"),
        "{:?} {:?}",
        edges(&index, &out),
        out.unresolved
    );
    let external: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert_eq!(external, Vec::<&str>::new());
    assert_eq!(
        out.unresolved
            .iter()
            .map(|call| call.reason.as_str())
            .collect::<Vec<_>>(),
        vec!["relative import not found in the workspace"]
    );
}

#[test]
fn aliased_symbol_import_follows_re_exports() {
    let index = ws(vec![
        Src::new("app/main.py", "python", None)
            .import("pkg", Some("helper"), Some("h"))
            .func(None, "run", &[], 10)
            .call(0, None, "h", 12)
            .done(),
        Src::new("pkg/__init__.py", "python", None)
            .import("lib.impl", Some("helper"), None)
            .done(),
        Src::new("lib/impl.py", "python", None)
            .func(None, "helper", &[], 1)
            .done(),
        Src::new("other/x.py", "python", None)
            .func(None, "helper", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(
        edges(&index, &out)
            .into_iter()
            .map(|(_, to, _)| to)
            .collect::<Vec<_>>(),
        vec!["lib/impl.py::helper".to_owned()]
    );
}

#[test]
fn explicit_external_symbol_import_shadows_a_same_directory_type() {
    let index = ws(vec![
        Src::new("pkg/fileio.py", "python", None)
            .ty(strukt("Path", Vec::new(), 1))
            .func(Some("Path"), "__init__", &[], 2)
            .done(),
        Src::new("pkg/a.py", "python", None)
            .import("pathlib", Some("Path"), None)
            .func(None, "shadowed", &[], 10)
            .call(0, None, "Path", 11)
            .done(),
        Src::new("pkg/b.py", "python", None)
            .func(None, "sibling", &[], 10)
            .call(0, None, "Path", 11)
            .done(),
    ]);
    let out = resolve(&index);
    let got = edges(&index, &out);
    assert!(
        !has_edge(&index, &out, "shadowed", "Path.__init__"),
        "{got:?}"
    );
    // A Python module sees a sibling module's class only through an import (PY-4 / RES-3).
    assert!(
        !has_edge(&index, &out, "sibling", "Path.__init__"),
        "{got:?}"
    );
}

#[test]
fn a_module_reexporting_an_external_symbol_shadows_a_workspace_unique_type() {
    // src/body.rs: `pub use http_body::Body;`; src/conn.rs: `use crate::body::Body;` and
    // `Body::new()`; examples/e.rs declares its own `struct Body`.
    let index = ws(vec![
        Src::new("src/body.rs", "rust", None)
            .import("http_body", Some("Body"), None)
            .done(),
        Src::new("examples/e.rs", "rust", None)
            .ty(strukt("Body", Vec::new(), 1))
            .func(Some("Body"), "new", &[], 2)
            .done(),
        Src::new("src/conn.rs", "rust", None)
            .import("src/body.rs", Some("Body"), None)
            .func(None, "serve", &[], 10)
            .call(0, Some("Body"), "new", 11)
            .done(),
    ]);
    let conn = index
        .files
        .iter()
        .position(|file| file.rel_path == "src/conn.rs")
        .expect("conn.rs is indexed");
    let found = index.lookup_type(FileId(u32::try_from(conn).unwrap_or_default()), "Body");
    assert!(
        matches!(&found, TypeLookup::External { import_path } if import_path == "http_body"),
        "{found:?}"
    );
}

#[test]
fn a_rust_import_follows_a_modules_pub_use_to_the_type_it_reexports() {
    // src/lib.rs: `use crate::iterators::IntoIter;`; src/iterators/mod.rs:
    // `pub use self::intoiter::IntoIter;`, which src/iterators/intoiter.rs declares; src/vec.rs
    // declares a second `IntoIter`. The re-export chain names the first alone.
    let index = ws(vec![
        Src::new("src/iterators/intoiter.rs", "rust", None)
            .ty(strukt("IntoIter", Vec::new(), 1))
            .done(),
        Src::new("src/vec.rs", "rust", None)
            .ty(strukt("IntoIter", Vec::new(), 1))
            .done(),
        Src::new("src/iterators/mod.rs", "rust", None)
            .import("src/iterators/intoiter.rs", Some("IntoIter"), None)
            .done(),
        Src::new("src/lib.rs", "rust", None)
            .import("src/iterators/mod.rs", Some("IntoIter"), None)
            .done(),
    ]);
    let file = |path: &str| {
        let at = index
            .files
            .iter()
            .position(|file| file.rel_path == path)
            .expect("file is indexed");
        FileId(u32::try_from(at).unwrap_or_default())
    };
    let found = index.lookup_type(file("src/lib.rs"), "IntoIter");
    let TypeLookup::Found(ids) = &found else {
        panic!("{found:?}");
    };
    let files: Vec<FileId> = ids.iter().map(|id| index.types[id.idx()].file_id).collect();
    assert_eq!(files, vec![file("src/iterators/intoiter.rs")]);
}

#[test]
fn a_rust_import_follows_every_glob_reexport_and_keeps_distinct_types_apart() {
    // src/lib.rs: `pub use self::internal::*; pub use self::traits::*;`;
    // internal.rs declares `Parser`, traits.rs `Input`; src/glue.rs and src/alt.rs each
    // declare a `Both`, and both modules are globbed by src/lib.rs too.
    let index = ws(vec![
        Src::new("src/internal.rs", "rust", None)
            .ty(strukt("Parser", Vec::new(), 1))
            .done(),
        Src::new("src/traits.rs", "rust", None)
            .ty(strukt("Input", Vec::new(), 1))
            .glob_import("src/internal.rs")
            .done(),
        Src::new("src/glue.rs", "rust", None)
            .ty(strukt("Both", Vec::new(), 1))
            .done(),
        Src::new("src/alt.rs", "rust", None)
            .ty(strukt("Both", Vec::new(), 1))
            .done(),
        Src::new("src/lib.rs", "rust", None)
            .glob_import("src/internal.rs")
            .glob_import("src/traits.rs")
            .glob_import("src/glue.rs")
            .glob_import("src/alt.rs")
            .done(),
        Src::new("examples/ex.rs", "rust", None)
            .import("src/lib.rs", Some("Parser"), None)
            .import("src/lib.rs", Some("Both"), None)
            .done(),
    ]);
    let file = |path: &str| {
        let at = index
            .files
            .iter()
            .position(|file| file.rel_path == path)
            .expect("file is indexed");
        FileId(u32::try_from(at).unwrap_or_default())
    };
    let files_of = |name: &str| {
        let found = index.lookup_type(file("examples/ex.rs"), name);
        let TypeLookup::Found(ids) = &found else {
            panic!("{name}: {found:?}");
        };
        let mut files: Vec<FileId> = ids.iter().map(|id| index.types[id.idx()].file_id).collect();
        files.sort_unstable();
        files
    };
    // `Parser` reaches lib.rs through two globs (directly and via traits.rs): one type.
    assert_eq!(files_of("Parser"), vec![file("src/internal.rs")]);
    let mut both = vec![file("src/glue.rs"), file("src/alt.rs")];
    both.sort_unstable();
    assert_eq!(
        files_of("Both"),
        both,
        "distinct types through globs are all candidates"
    );
}

#[test]
fn a_path_qualified_type_call_resolves_in_the_module_its_path_names() {
    // `crate::proto::h1::dispatch::Server::new()` with a second `Server` in h2; a path to a
    // module that shows no `Server` only possibly runs the same-named types' `new`.
    let path_call = |module: &str, line: u32| {
        CallSite::new(
            "new".to_owned(),
            Some(format!("{module}::Server")),
            Vec::new(),
            Some(0),
            span(line, line),
        )
        .with_path_qualifier(true)
    };
    let index = ws(vec![
        Src::new("src/proto/h2/server.rs", "rust", None)
            .ty(strukt("Server", Vec::new(), 1))
            .func(Some("Server"), "new", &[], 2)
            .done(),
        Src::new("src/proto/h1/dispatch.rs", "rust", None)
            .ty(strukt("Server", Vec::new(), 1))
            .func(Some("Server"), "new", &[], 2)
            .done(),
        Src::new("src/proto/h1/conn.rs", "rust", None)
            .func(None, "helper", &[], 1)
            .done(),
        Src::new("src/server/http1.rs", "rust", None)
            .import(
                "src/proto/h1/dispatch.rs",
                Some("Server"),
                Some("crate::proto::h1::dispatch::Server"),
            )
            .import(
                "src/proto/h1/conn.rs",
                Some("Server"),
                Some("crate::proto::h1::conn::Server"),
            )
            .func(None, "serve", &[], 10)
            .site(path_call("crate::proto::h1::dispatch", 11))
            .site(path_call("crate::proto::h1::conn", 12))
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(
        calls_at(&index, &out, 11),
        ["src/proto/h1/dispatch.rs::Server.new"]
    );
    let at = |line: u32| out.edges.iter().filter(move |edge| edge.line == line);
    assert!(at(11).all(|edge| edge.possible.is_none()));
    assert!(at(12).next().is_some(), "{:?}", calls_at(&index, &out, 12));
    assert!(at(12).all(|edge| edge.possible.is_some()));
}

#[test]
fn an_inline_module_path_does_not_reach_its_enclosing_files_glob_reexports() {
    // src/internal.rs `crate::lib::std::convert::Into::into`: `lib` is an inline
    // `pub mod lib { pub mod std { pub use core::convert; } }` in src/lib.rs, so the import
    // reaches lib.rs only as the enclosing file. lib.rs's `pub use self::internal::*` offers
    // internal.rs's own `struct Into` (internal.rs:757), which is not what the path names.
    let mut user = Src::new("src/internal.rs", "rust", None)
        .ty(strukt("Into", Vec::new(), 1))
        .func(Some("Into"), "into", &[], 2)
        .import(
            "crate::lib::std::convert",
            Some("Into"),
            Some("crate::lib::std::convert::Into"),
        )
        .func(None, "convert", &[], 20)
        .site(
            CallSite::new(
                "into".to_owned(),
                Some("crate::lib::std::convert::Into".to_owned()),
                Vec::new(),
                Some(1),
                span(21, 21),
            )
            .with_path_qualifier(true),
        )
        .done();
    user.import_candidates = vec![vec![
        "src/lib/std/convert.rs".to_owned(),
        "src/lib/std/convert/mod.rs".to_owned(),
        "src/lib/std.rs".to_owned(),
        "src/lib.rs".to_owned(),
    ]];
    let index = ws(vec![
        user,
        Src::new("src/lib.rs", "rust", None)
            .glob_import("src/internal.rs")
            .done(),
    ]);
    let out = resolve(&index);
    assert!(
        out.edges
            .iter()
            .all(|edge| edge.line != 21 || edge.possible.is_some()),
        "{:?}",
        calls_at(&index, &out, 21)
    );
}

#[test]
fn an_inline_test_module_path_reaches_its_enclosing_files_own_declaration() {
    // crates/ignore/src/walk.rs `use crate::tests::TempDir;` then `TempDir::new()`:
    // `tests` is lib.rs's inline `#[cfg(test)] mod tests`, whose `pub struct TempDir` the
    // Rust adapter names bare. The import reaches lib.rs only as the enclosing file, and
    // lib.rs's own declaration answers, unless lib.rs globs a module that could give `tests`
    // another `TempDir`.
    let user = |line: u32| {
        let mut src = Src::new("src/dir.rs", "rust", None)
            .import("crate::tests", Some("TempDir"), None)
            .func(None, "tmpdir", &[], line)
            .site(
                CallSite::new(
                    "new".to_owned(),
                    Some("TempDir".to_owned()),
                    Vec::new(),
                    Some(0),
                    span(line.saturating_add(1), line.saturating_add(1)),
                )
                .with_path_qualifier(true),
            )
            .done();
        src.import_candidates = vec![vec![
            "src/tests.rs".to_owned(),
            "src/tests/mod.rs".to_owned(),
            "src/lib.rs".to_owned(),
            "src/main.rs".to_owned(),
        ]];
        src
    };
    let root = || {
        Src::new("src/lib.rs", "rust", None)
            .ty(strukt("TempDir", Vec::new(), 5))
            .func(Some("TempDir"), "new", &[], 8)
    };
    let index = ws(vec![user(10), root().done()]);
    assert_eq!(
        calls_at(&index, &resolve(&index), 11),
        vec!["src/lib.rs::TempDir.new".to_owned()]
    );
    let globbed = ws(vec![
        user(10),
        root().glob_import("src/other.rs").done(),
        Src::new("src/other.rs", "rust", None)
            .ty(strukt("TempDir", Vec::new(), 1))
            .func(Some("TempDir"), "new", &[], 2)
            .done(),
    ]);
    assert!(
        calls_at(&globbed, &resolve(&globbed), 11)
            .iter()
            .all(|callee| callee != "src/lib.rs::TempDir.new")
    );
}

/// A Rust `name!(..)` invocation at `line` in the file's callable `caller`.
fn macro_site(name: &str, line: u32, caller: usize) -> CallSite {
    CallSite::new(
        name.to_owned(),
        None,
        Vec::new(),
        Some(caller),
        span(line, line),
    )
    .with_macro_invocation(true)
}

/// A one-line `macro_rules! name` at `line`.
fn macro_def(name: &str, line: u32) -> Callable {
    Callable::new(
        name.to_owned(),
        CallableKind::Macro,
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        span(line, line),
    )
}

/// The sorted `(target, possible)` edges of calls at `line` in the file `path`.
fn edges_from_file_at(
    index: &Workspace,
    out: &ResolutionOutput,
    path: &str,
    line: u32,
) -> Vec<(String, Option<PossibleReason>)> {
    let mut got: Vec<_> = out
        .edges
        .iter()
        .filter(|edge| {
            edge.line == line
                && index
                    .callables
                    .get(edge.from.idx())
                    .and_then(|from| index.files.get(from.file_id.idx()))
                    .is_some_and(|file| file.rel_path == path)
        })
        .map(|edge| {
            (
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    got.sort();
    got
}

#[test]
fn a_macro_invocation_runs_the_macros_in_its_textual_scope() {
    // src/lib.rs `macro_rules! tri` is in scope in `pub mod de` and in
    // the `#[macro_use] mod macros` before it; src/man.rs's own `write` macro
    // is out of scope in its sibling src/version.rs.
    let decl = |name: &str, inline: bool, macro_use: bool, from: u32, to: u32| {
        ModDecl::new(name.to_owned(), inline, macro_use, span(from, to))
    };
    let mut lib = Src::new("src/lib.rs", "rust", None)
        .func_with(macro_def("tri", 10))
        .func_with(macro_def("hidden", 41))
        .func(None, "f", &[], 60)
        .site(macro_site("hidden", 61, 2))
        .site(macro_site("tri", 62, 2))
        .done();
    lib.hir.mod_decls = vec![
        decl("late", false, false, 5, 5),
        decl("macros", false, true, 20, 20),
        decl("de", false, false, 30, 30),
        decl("man", false, false, 31, 31),
        decl("version", false, false, 32, 32),
        decl("t", true, false, 40, 50),
    ];
    let candidates = |name: &str| vec![format!("src/{name}.rs"), format!("src/{name}/mod.rs")];
    lib.mod_candidates = ["late", "macros", "de", "man", "version"]
        .into_iter()
        .map(candidates)
        .chain([Vec::new()])
        .collect();
    let index = ws(vec![
        lib,
        Src::new("src/macros.rs", "rust", None)
            .func_with(macro_def("m", 1))
            .done(),
        Src::new("src/de.rs", "rust", None)
            .func(None, "parse", &[], 1)
            .site(macro_site("tri", 2, 0))
            .site(macro_site("m", 3, 0))
            .site(macro_site("println", 4, 0))
            .func_with(macro_def("m", 10))
            .func(None, "g", &[], 11)
            .site(macro_site("m", 12, 2))
            .func(None, "tri", &[], 20)
            .done(),
        Src::new("src/late.rs", "rust", None)
            .func(None, "h", &[], 1)
            .site(macro_site("tri", 2, 0))
            .done(),
        Src::new("src/man.rs", "rust", None)
            .func_with(macro_def("write", 1))
            .func(None, "page", &[], 2)
            .site(macro_site("write", 3, 1))
            .done(),
        Src::new("src/version.rs", "rust", None)
            .func(None, "generate", &[], 1)
            .site(macro_site("write", 4, 0))
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &[],
        },
    );
    let at = |path: &str, line: u32| edges_from_file_at(&index, &out, path, line);
    let certain = |to: &str| vec![(to.to_owned(), None)];
    assert_eq!(at("src/lib.rs", 62), certain("src/lib.rs::tri"));
    assert_eq!(
        at("src/lib.rs", 61),
        Vec::new(),
        "inside the inline module only"
    );
    assert_eq!(at("src/de.rs", 2), certain("src/lib.rs::tri"));
    assert_eq!(at("src/de.rs", 3), certain("src/macros.rs::m"));
    assert_eq!(at("src/de.rs", 4), Vec::new());
    let alternative = Some(PossibleReason::AlternativeDefinition);
    assert_eq!(
        at("src/de.rs", 12),
        vec![
            ("src/de.rs::m".to_owned(), alternative),
            ("src/macros.rs::m".to_owned(), alternative)
        ]
    );
    assert_eq!(
        at("src/late.rs", 2),
        Vec::new(),
        "declared before the macro"
    );
    assert_eq!(at("src/man.rs", 3), certain("src/man.rs::write"));
    assert_eq!(at("src/version.rs", 4), Vec::new());
    let mut unresolved: Vec<(&str, u32)> = out
        .unresolved
        .iter()
        .map(|call| (call.file.as_str(), call.line))
        .collect();
    unresolved.sort_unstable();
    assert_eq!(
        unresolved,
        vec![
            ("src/late.rs", 2),
            ("src/lib.rs", 61),
            ("src/version.rs", 4)
        ]
    );
}

// ---------------------------------------------------------------------------------------------
// Item 13: constructor calls link to the constructor.
// ---------------------------------------------------------------------------------------------

#[test]
fn construction_runs_new_unless_a_foreign_base_may_own_the_call() {
    let index = ws(vec![
        Src::new("m/sync.py", "python", None)
            .import("enum", Some("IntEnum"), None)
            .ty(strukt("Event", Vec::new(), 1))
            .func(Some("Event"), "__new__", &[], 2)
            .ty(strukt("Codes", vec![anon("IntEnum")], 10))
            .func(Some("Codes"), "__new__", &[], 11)
            .func(None, "make", &[], 60)
            .call(2, None, "Event", 61)
            .call(2, None, "Codes", 62)
            .done(),
    ]);
    let out = resolve(&index);
    let got = edges(&index, &out);
    assert!(has_edge(&index, &out, "make", "Event.__new__"), "{got:?}");
    assert!(!has_edge(&index, &out, "make", "Codes.__new__"), "{got:?}");
}

#[test]
fn constructor_calls_link_to_init_walking_bases() {
    let index = ws(vec![
        Src::new("m/models.py", "python", None)
            .ty(strukt("Base", Vec::new(), 1))
            .func(Some("Base"), "__init__", &[], 2)
            .ty(strukt("Child", vec![anon("Base")], 20))
            .ty(strukt("Plain", Vec::new(), 40))
            .func(None, "make", &[], 60)
            .call(1, None, "Child", 61)
            .call(1, None, "Plain", 62)
            .done(),
        Src::new("j/Foo.java", "java", None)
            .ty(strukt("Foo", Vec::new(), 1))
            .func_with(Callable::new(
                "Foo".to_owned(),
                CallableKind::Constructor,
                Some("Foo".to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(2, 4),
            ))
            .func(None, "build", &[], 20)
            .call(1, None, "Foo", 21)
            .done(),
    ]);
    let out = resolve(&index);
    let got = edges(&index, &out);
    assert!(has_edge(&index, &out, "make", "Base.__init__"), "{got:?}");
    assert!(has_edge(&index, &out, "build", "Foo.Foo"), "{got:?}");
    assert_eq!(got.len(), 2, "{got:?}");
    assert_eq!(
        out.unresolved.len(),
        0,
        "a type without a constructor stays silent"
    );
}

// ---------------------------------------------------------------------------------------------
// Item 14: methods inherited from an unseen base become external boundaries.
// ---------------------------------------------------------------------------------------------

#[test]
fn method_missing_on_type_with_unresolved_base_is_external() {
    let index = ws(vec![
        Src::new("j/Err.java", "java", None)
            .ty(strukt("Base", vec![anon("Exception")], 1))
            .ty(strukt("Err", vec![anon("Base")], 10))
            .ty(strukt("Leaf", Vec::new(), 20))
            .func(None, "use", &[], 30)
            .local(
                0,
                "e",
                BindingSource::ExplicitType {
                    type_name: "Err".to_owned(),
                },
                30,
            )
            .local(
                0,
                "l",
                BindingSource::ExplicitType {
                    type_name: "Leaf".to_owned(),
                },
                30,
            )
            .call(0, Some("e"), "getMessage", 31)
            .call(0, Some("l"), "getMessage", 32)
            .done(),
    ]);
    let out = resolve(&index);
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert_eq!(ids, vec!["ext::Exception.getMessage"]);
    assert_eq!(
        out.unresolved.len(),
        1,
        "a base-less type still reports the miss"
    );
}

#[test]
fn a_method_inherited_five_bases_up_resolves() {
    // `_reportError(..)` is declared five `extends` up on `L5` (via `L1`, `L2`, `L3`, `L4`).
    let index = ws(vec![
        Src::new("j/P.java", "java", None)
            .ty(strukt("L0", vec![anon("L1")], 1))
            .ty(strukt("L1", vec![anon("L2")], 2))
            .ty(strukt("L2", vec![anon("L3")], 3))
            .ty(strukt("L3", vec![anon("L4")], 4))
            .ty(strukt("L4", vec![anon("L5")], 5))
            .ty(strukt("L5", Vec::new(), 6))
            .func(Some("L5"), "report", &[], 10)
            .func(None, "feed", &[], 30)
            .local(
                1,
                "p",
                BindingSource::ExplicitType {
                    type_name: "L0".to_owned(),
                },
                30,
            )
            .call(1, Some("p"), "report", 31)
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(
        calls_at(&index, &out, 31),
        vec!["j/P.java::L5.report".to_owned()]
    );
}

// ---------------------------------------------------------------------------------------------
// Item 17: bare-call hygiene.
// ---------------------------------------------------------------------------------------------

#[test]
fn global_unique_fallback_skips_methods_and_other_languages() {
    let index = ws(vec![
        Src::new("a/main.py", "python", None)
            .func(None, "run", &[], 1)
            .call(0, None, "app", 2)
            .call(0, None, "helper", 3)
            .done(),
        Src::new("b/routing.py", "python", None)
            .ty(strukt("APIRouter", Vec::new(), 1))
            .func(Some("APIRouter"), "app", &[], 2)
            .done(),
        Src::go("c/c.go", "c").func(None, "helper", &[], 1).done(),
        Src::new("d/d.py", "python", None)
            .func(None, "helper", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(
        edges(&index, &out)
            .into_iter()
            .map(|(_, to, _)| to)
            .collect::<Vec<_>>(),
        vec!["d/d.py::helper".to_owned()],
        "methods never match; the caller's language is preferred"
    );
    // Nothing in the caller's scope names it: the edge is only possible.
    assert!(
        out.edges
            .iter()
            .all(|edge| edge.possible == Some(PossibleReason::FallbackNameMatch))
    );
}

#[test]
fn an_imported_name_wins_over_same_dir_and_global_matches() {
    let index = ws(vec![
        Src::new("a/main.py", "python", None)
            .import("requests", Some("get"), None)
            .func(None, "run", &[], 1)
            .call(0, None, "get", 2)
            .done(),
        Src::new("a/util.py", "python", None)
            .func(None, "get", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    assert!(out.edges.is_empty(), "{:?}", edges(&index, &out));
    assert_eq!(out.externals.len(), 1);
}

#[test]
fn adapters_can_disable_implicit_self_dir_and_global_fallbacks() {
    let index = ws(vec![
        Src::new("p/a.py", "python", None)
            .ty(strukt("C", Vec::new(), 1))
            .func(Some("C"), "m", &[], 2)
            .func(Some("C"), "caller", &[], 20)
            .call(1, None, "m", 21)
            .call(1, None, "sibling", 22)
            .call(1, None, "unique", 23)
            .done(),
        Src::new("p/b.py", "python", None)
            .func(None, "sibling", &[], 1)
            .done(),
        Src::new("q/b.py", "python", None)
            .func(None, "sibling", &[], 1)
            .func(None, "unique", &[], 20)
            .done(),
    ]);
    let callees = |out: &ResolutionOutput| {
        edges(&index, out)
            .into_iter()
            .map(|(_, to, _)| to)
            .collect::<Vec<_>>()
    };
    let default = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &[],
        },
    );
    assert_eq!(
        callees(&default),
        vec!["p/a.py::C.m", "p/b.py::sibling", "q/b.py::unique"]
    );
    let strict = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &["no_implicit_self", "no_dir_fallback", "no_global_fallback"],
        },
    );
    assert_eq!(callees(&strict), Vec::<String>::new());
}

#[test]
fn bare_calls_reach_nested_functions_of_enclosing_scopes() {
    let index = ws(vec![
        Src::new("r/auth.py", "python", None)
            .ty(strukt("Auth", Vec::new(), 1))
            .func(Some("Auth"), "header", &[], 2)
            .func(Some("Auth.header"), "md5", &[], 3)
            .func(Some("Auth.header"), "kd", &[], 5)
            .func(Some("Auth"), "other", &[], 30)
            .call(0, None, "md5", 8)
            .call(2, None, "md5", 6)
            .call(3, None, "header", 31)
            .func(Some("Auth"), "header.sha", &[], 40)
            .call(3, None, "header.sha", 41)
            .done(),
    ]);
    let python = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &["no_implicit_self", "no_global_fallback"],
        },
    );
    assert_eq!(
        edges(&index, &python)
            .into_iter()
            .map(|(from, to, _)| format!("{from} -> {to}"))
            .collect::<Vec<_>>(),
        vec![
            "r/auth.py::Auth.header -> r/auth.py::Auth.header.md5",
            "r/auth.py::Auth.header.kd -> r/auth.py::Auth.header.md5",
            "r/auth.py::Auth.other -> r/auth.py::Auth.header.sha",
        ],
        "a class is not a lexical scope for Python bare calls"
    );
}

#[test]
fn recursive_edges_are_kept_as_member_level_intra_scc_edges() {
    let index = ws(vec![
        Src::go("a/a.go", "a")
            .func(None, "fact", &[], 1)
            .call(0, None, "fact", 2)
            .func(None, "even", &[], 5)
            .call(1, None, "odd", 6)
            .func(None, "odd", &[], 8)
            .call(2, None, "even", 9)
            .call(2, None, "fact", 10)
            .done(),
    ]);
    let dag = condense_to_dag(&index, resolve(&index));
    let intra: Vec<(&str, &str)> = dag
        .intra_scc_edges
        .iter()
        .map(|edge| (edge.from.as_str(), edge.to.as_str()))
        .collect();
    assert_eq!(
        intra,
        vec![
            ("a/a.go::a.even", "a/a.go::a.odd"),
            ("a/a.go::a.fact", "a/a.go::a.fact"),
            ("a/a.go::a.odd", "a/a.go::a.even"),
        ]
    );
    assert!(dag.edges.iter().all(|edge| edge.from != edge.to));
    let out_of_scc: Vec<(&str, Option<&str>, Option<&str>)> = dag
        .edges
        .iter()
        .filter(|edge| edge.from == "scc::a/a.go::a.even")
        .map(|edge| {
            (
                edge.to.as_str(),
                edge.from_member.as_deref(),
                edge.to_member.as_deref(),
            )
        })
        .collect();
    assert_eq!(
        out_of_scc,
        vec![("a/a.go::a.fact", Some("a/a.go::a.odd"), None)]
    );
}

#[test]
fn property_reads_link_only_to_property_callables() {
    let read = |callee: &str, line: u32| {
        CallSite::new(
            callee.to_owned(),
            Some("b".to_owned()),
            Vec::new(),
            Some(2),
            span(line, line),
        )
        .with_property_access(true)
    };
    let index = ws(vec![
        Src::go("a/a.go", "a")
            .ty(strukt("Box", vec![field("size", "int")], 1))
            .func_with(
                Callable::new(
                    "count".to_owned(),
                    CallableKind::Method,
                    Some("Box".to_owned()),
                    Vec::new(),
                    Vec::new(),
                    vec!["int".to_owned()],
                    span(5, 7),
                )
                .with_property(true),
            )
            .func(Some("Box"), "reset", &[], 10)
            .func(None, "use", &[], 30)
            .local(
                2,
                "b",
                BindingSource::ExplicitType {
                    type_name: "Box".to_owned(),
                },
                30,
            )
            .site(read("count", 31))
            .site(read("size", 32))
            .site(read("reset", 33))
            .site(read("missing", 34))
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(
        edges(&index, &out)
            .into_iter()
            .map(|(from, to, _)| format!("{from} -> {to}"))
            .collect::<Vec<_>>(),
        vec!["a/a.go::a.use -> a/a.go::Box.count"]
    );
    assert_eq!(out.unresolved, Vec::new());
    assert_eq!(out.externals.len(), 0);
}

#[test]
fn function_values_link_only_to_the_workspace_callables_they_name() {
    let value = |qualifier: Option<&str>, callee: &str, enclosing: usize, line: u32| {
        CallSite::new(
            callee.to_owned(),
            qualifier.map(str::to_owned),
            Vec::new(),
            Some(enclosing),
            span(line, line),
        )
        .with_function_reference(true)
    };
    let index = ws(vec![
        Src::go("a/a.go", "a")
            .import("fmt", None, None)
            .ty(strukt("Box", vec![field("size", "int")], 1))
            .func(Some("Box"), "tick", &[], 10)
            .func(None, "NoArgs", &[], 20)
            .func(None, "use", &[], 30)
            .local(
                2,
                "b",
                BindingSource::ExplicitType {
                    type_name: "Box".to_owned(),
                },
                30,
            )
            .site(value(Some("b"), "tick", 2, 31))
            .site(value(None, "NoArgs", 2, 32))
            .site(value(Some("b"), "size", 2, 33))
            .site(value(Some("b"), "missing", 2, 34))
            .site(value(Some("fmt"), "Println", 2, 35))
            .site(value(None, "nothing", 2, 36))
            .func(None, "shadowed", &[], 40)
            .local(
                3,
                "NoArgs",
                BindingSource::ExplicitType {
                    type_name: "int".to_owned(),
                },
                40,
            )
            .site(value(None, "NoArgs", 3, 41))
            .done(),
        Src::go("b/b.go", "b")
            .import("example.com/app/a", None, None)
            .func(None, "wire", &[], 1)
            .site(value(Some("a"), "NoArgs", 0, 2))
            .site(value(Some("a"), "Gone", 0, 3))
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(
        edges(&index, &out)
            .into_iter()
            .map(|(from, to, _)| format!("{from} -> {to}"))
            .collect::<Vec<_>>(),
        vec![
            "a/a.go::a.use -> a/a.go::Box.tick",
            "a/a.go::a.use -> a/a.go::a.NoArgs",
            "b/b.go::b.wire -> a/a.go::a.NoArgs",
        ]
    );
    assert!(out.edges.iter().all(|edge| edge.possible.is_none()));
    assert_eq!(out.unresolved, Vec::new());
    assert_eq!(out.externals.len(), 0);
}

#[test]
fn self_calls_in_a_base_class_dispatch_to_subclass_overrides() {
    let index = ws(vec![
        Src::new("a/base.py", "python", None)
            .ty(strukt("Base", Vec::new(), 1))
            .func(Some("Base"), "run", &[], 2)
            .local(
                0,
                "self",
                BindingSource::ExplicitType {
                    type_name: "Base".to_owned(),
                },
                2,
            )
            .call(0, Some("self"), "step", 3)
            .call(0, None, "step", 4)
            .func(Some("Base"), "step", &[], 20)
            .done(),
        Src::new("a/sub.py", "python", None)
            .import("a.base", Some("Base"), None)
            .ty(strukt("Sub", vec![anon("Base")], 1))
            .ty(strukt("Leaf", vec![anon("Sub")], 30))
            .ty(strukt("Other", Vec::new(), 50))
            .func(Some("Sub"), "step", &[], 2)
            .func(Some("Leaf"), "step", &[], 31)
            .func(Some("Other"), "step", &[], 51)
            .done(),
    ]);
    let on = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &["overrides"],
        },
    );
    // Both the `self.step()` (line 3) and implicit `step()` (line 4) sites call the
    // declaration; its overrides are reached through a chain of override edges.
    for line in [3, 4] {
        assert_eq!(calls_at(&index, &on, line), vec!["a/base.py::Base.step"]);
    }
    let certain = |from: &str, to: &str| (from.to_owned(), to.to_owned(), true);
    assert_eq!(
        override_edges(&index, &on),
        vec![
            certain("a/base.py::Base.step", "a/sub.py::Sub.step"),
            certain("a/sub.py::Sub.step", "a/sub.py::Leaf.step"),
        ]
    );
    let off = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &[],
        },
    );
    assert_eq!(override_edges(&index, &off), Vec::new());
    assert!(
        edges(&index, &off)
            .iter()
            .all(|(_, to, _)| to == "a/base.py::Base.step")
    );
}

#[test]
fn receiver_calls_dispatch_only_to_true_overrides() {
    let typed = |callable: Callable, ty: &str| {
        let mut out = callable;
        out.params = vec![Param::new(Some("x".to_owned()), ty.to_owned())];
        out
    };
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(strukt("Base", Vec::new(), 1))
            .ty(strukt("Sub", vec![anon("Base")], 20))
            .ty(strukt("User", Vec::new(), 40))
            .func_with(method_with_params("Base", "step", 0, 2))
            .func_with(method_with_params("Base", "fin", 0, 4).with_final(true))
            .func_with(
                method_with_params("Base", "priv", 0, 6).with_visibility(hir::Visibility::File),
            )
            .func_with(typed(method_with_params("Base", "put", 1, 8), "int"))
            .func_with(method_with_params("Base", "virt", 0, 10).with_virtual(Some(true)))
            .func_with(method_with_params("Sub", "step", 0, 21))
            .func_with(method_with_params("Sub", "fin", 0, 23))
            .func_with(method_with_params("Sub", "priv", 0, 25))
            .func_with(typed(method_with_params("Sub", "put", 1, 27), "String"))
            .func_with(method_with_params("Sub", "virt", 0, 29))
            .func(Some("User"), "use", &[], 41)
            .local(
                10,
                "b",
                BindingSource::ExplicitType {
                    type_name: "Base".to_owned(),
                },
                41,
            )
            .call(10, Some("b"), "step", 42)
            .call(10, Some("b"), "fin", 43)
            .call(10, Some("b"), "priv", 44)
            .call(10, Some("b"), "put", 45)
            .call(10, Some("b"), "virt", 46)
            .done(),
    ]);
    let on = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides"],
        },
    );
    // Each call binds to the method it names.
    for (line, name) in [
        (42, "step"),
        (43, "fin"),
        (44, "priv"),
        (45, "put"),
        (46, "virt"),
    ] {
        assert_eq!(
            calls_at(&index, &on, line),
            vec![format!("a/A.java::Base.{name}")]
        );
    }
    // Final and private methods are never overridden, and a same-named method with other
    // parameter types is an overload, not an override.
    let certain =
        |from: &str, to: &str| (format!("a/A.java::{from}"), format!("a/A.java::{to}"), true);
    assert_eq!(
        override_edges(&index, &on),
        vec![
            certain("Base.step", "Sub.step"),
            certain("Base.virt", "Sub.virt")
        ]
    );
    let off = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &[],
        },
    );
    // Without the language default, only a method declared virtual dispatches.
    assert_eq!(
        override_edges(&index, &off),
        vec![certain("Base.virt", "Sub.virt")]
    );
}

#[test]
fn bodyless_requirements_dispatch_to_declared_implementations() {
    let typ = |name: &str| BindingSource::ExplicitType {
        type_name: name.to_owned(),
    };
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(iface("I", Vec::new(), &[], 1))
            .ty(iface("J", Vec::new(), &[], 3))
            .ty(strukt("Impl", vec![anon("I")], 10))
            .ty(strukt("Base", Vec::new(), 20))
            .ty(strukt("Mid", vec![anon("Base"), anon("I")], 30))
            .ty(strukt("Decoy", Vec::new(), 40))
            .ty(strukt("User", Vec::new(), 50))
            .func_with(method_with_params("I", "run", 0, 2).with_body(false))
            .func_with(method_with_params("J", "go", 0, 4).with_body(false))
            .func_with(method_with_params("Impl", "run", 0, 11))
            .func_with(method_with_params("Base", "run", 0, 21))
            .func_with(method_with_params("Decoy", "run", 0, 41))
            .func(Some("User"), "use", &[], 51)
            .local(5, "i", typ("I"), 51)
            .local(5, "j", typ("J"), 51)
            .call(5, Some("i"), "run", 52)
            .call(5, Some("j"), "go", 53)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let lang = || TestLang {
        id: "java",
        hooks: &["overrides", "nominal"],
    };
    let out = resolve_with(&index, lang());
    // Calls bind to the declarations; an unimplemented one is a leaf.
    assert_eq!(calls_at(&index, &out, 52), vec!["a/A.java::I.run"]);
    assert_eq!(calls_at(&index, &out, 53), vec!["a/A.java::J.go"]);
    assert_eq!(out.externals.len() + out.unresolved.len(), 0);
    // `Mid` implements `I.run` through `Base`; `Decoy` matches by name only.
    let certain = |to: &str| {
        (
            "a/A.java::I.run".to_owned(),
            format!("a/A.java::{to}"),
            true,
        )
    };
    assert_eq!(
        override_edges(&index, &out),
        vec![certain("Base.run"), certain("Impl.run")]
    );
    let TypeLookup::Found(iface_ids) = index.lookup_type(FileId(0), "I") else {
        panic!("I is declared");
    };
    assert_eq!(index.interface_impl_ids[&iface_ids[0]].len(), 2);
    let dag = condense_to_dag(&index, resolve_with(&index, lang()));
    let declarations: Vec<&str> = dag
        .nodes
        .iter()
        .filter(|node| node.kind == DagNodeKind::Declaration)
        .map(|node| node.id.as_str())
        .collect();
    assert_eq!(declarations, vec!["a/A.java::I.run", "a/A.java::J.go"]);
    assert_eq!(dag.stats.callables, 6);
}

#[test]
fn possible_edges_stay_possible_until_a_certain_site_joins_them() {
    let index = ws(vec![
        Src::new("a/a.go", "go", Some("a"))
            .func(None, "caller", &[], 1)
            .func(None, "maybe", &[], 10)
            .func(None, "mixed", &[], 20)
            .done(),
    ]);
    let site = |to: u32, line: u32, possible: Option<PossibleReason>| ResolvedEdge {
        from: CallableId(0),
        to: CallableId(to),
        dispatch: DispatchKind::Direct,
        line,
        possible,
    };
    let mut resolution = ResolutionOutput::default();
    resolution.edges = vec![
        site(1, 2, Some(PossibleReason::AmbiguousOverload)),
        site(1, 3, Some(PossibleReason::FallbackNameMatch)),
        site(2, 4, Some(PossibleReason::AmbiguousOverload)),
        site(2, 5, None),
    ];
    let dag = condense_to_dag(&index, resolution);
    let shape: Vec<(&str, Confidence, Option<PossibleReason>, &[u32])> = dag
        .edges
        .iter()
        .map(|edge| {
            (
                edge.to.as_str(),
                edge.confidence,
                edge.reason,
                edge.call_lines.as_slice(),
            )
        })
        .collect();
    assert_eq!(
        shape,
        vec![
            (
                "a/a.go::a.maybe",
                Confidence::Possible,
                Some(PossibleReason::AmbiguousOverload),
                &[2, 3][..]
            ),
            ("a/a.go::a.mixed", Confidence::Certain, None, &[4, 5][..]),
        ]
    );
}

fn method_with_params(owner: &str, name: &str, params: usize, line: u32) -> Callable {
    Callable::new(
        name.to_owned(),
        CallableKind::Method,
        Some(owner.to_owned()),
        Vec::new(),
        (0..params)
            .map(|idx| Param::new(Some(format!("p{idx}")), "int".to_owned()))
            .collect(),
        Vec::new(),
        span(line, line.saturating_add(2)),
    )
}

#[test]
fn overloads_are_selected_by_argument_count() {
    let call = |callee: &str, args: u32, line: u32| {
        CallSite::new(
            callee.to_owned(),
            Some("s".to_owned()),
            Vec::new(),
            Some(8),
            span(line, line),
        )
        .with_arg_count(args)
    };
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(strukt("Base", Vec::new(), 1))
            .ty(strukt("Sub", vec![anon("Base")], 20))
            .func_with(method_with_params("Base", "put", 2, 2))
            .func_with(method_with_params("Sub", "put", 1, 21))
            .func_with(method_with_params("Sub", "get", 0, 24))
            .func_with(method_with_params("Sub", "get", 1, 26))
            .func_with(method_with_params("Sub", "opt", 1, 28).with_arity(false, 1))
            .func_with(method_with_params("Sub", "log", 2, 30).with_arity(true, 0))
            .func_with(method_with_params("Sub", "log", 1, 33))
            .func_with(method_with_params("Sub", "fmt", 2, 36).with_arity(true, 0))
            .func(None, "use", &[], 40)
            .local(
                8,
                "s",
                BindingSource::ExplicitType {
                    type_name: "Sub".to_owned(),
                },
                40,
            )
            .site(call("put", 1, 41))
            .site(call("put", 2, 42))
            .site(call("get", 1, 43))
            .site(call("get", 3, 44))
            .site(call("opt", 0, 45))
            .site(call("log", 1, 46))
            .site(call("log", 3, 47))
            .site(call("fmt", 1, 48))
            .func_with(method_with_params("Sub", "pick", 1, 50).with_arity(true, 0))
            .func_with(typed_method("Sub", "pick", &["String", "String"], 53))
            .func_with(method_with_params("Sub", "take", 1, 56).with_arity(true, 0))
            .func_with(typed_method("Sub", "take", &["Object"], 59))
            .site(call("pick", 2, 49))
            .site(call("take", 1, 40))
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        let mut got: Vec<String> = out
            .edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect();
        got.sort();
        got
    };
    assert_eq!(at(41), vec!["a/A.java::Sub.put"]);
    assert_eq!(at(42), vec!["a/A.java::Base.put"]);
    assert_eq!(at(43), vec!["a/A.java::Sub.get#26"]);
    // No overload takes 3 arguments: no edge, and the call is reported unresolved.
    assert_eq!(at(44), Vec::<String>::new());
    assert!(
        out.unresolved
            .iter()
            .any(|unresolved| unresolved.line == 44)
    );
    assert_eq!(at(45), vec!["a/A.java::Sub.opt"]);
    // A fixed-arity overload outranks a variadic one that binds the call with an empty tail.
    assert_eq!(at(46), vec!["a/A.java::Sub.log#33"]);
    assert_eq!(at(47), vec!["a/A.java::Sub.log#30"]);
    // A variadic parameter may receive no argument.
    assert_eq!(at(48), vec!["a/A.java::Sub.fmt"]);
    // `pick(int...)` binds two ints that the fixed `pick(String, String)` does not: the
    // argument types decide, so both stay, as possible.
    assert_eq!(
        at(49),
        vec!["a/A.java::Sub.pick#50", "a/A.java::Sub.pick#53"]
    );
    assert!(
        out.edges
            .iter()
            .filter(|edge| edge.line == 49)
            .all(|edge| edge.possible == Some(PossibleReason::AmbiguousOverload))
    );
    // `take(Object)` binds any argument, so it outranks `take(int...)`.
    assert_eq!(at(40), vec!["a/A.java::Sub.take#59"]);
}

/// A method of `owner` whose parameters have the types `params`.
fn typed_method(owner: &str, name: &str, params: &[&str], line: u32) -> Callable {
    Callable::new(
        name.to_owned(),
        CallableKind::Method,
        Some(owner.to_owned()),
        Vec::new(),
        params
            .iter()
            .enumerate()
            .map(|(idx, ty)| Param::new(Some(format!("p{idx}")), (*ty).to_owned()))
            .collect(),
        Vec::new(),
        span(line, line.saturating_add(2)),
    )
}

#[test]
fn argument_labels_select_the_overload_and_drop_mismatches() {
    let labels = |names: &[&str]| -> Vec<Option<String>> {
        names
            .iter()
            .map(|name| (!name.is_empty()).then(|| (*name).to_owned()))
            .collect()
    };
    let call = |args: &[&str], line: u32| {
        CallSite::new(
            "insert".to_owned(),
            Some("s".to_owned()),
            Vec::new(),
            Some(2),
            span(line, line),
        )
        .with_arg_labels(labels(args))
    };
    let index = ws(vec![
        Src::new("a/a.swift", "swift", None)
            .ty(strukt("Store", Vec::new(), 1))
            .func_with(
                method_with_params("Store", "insert", 2, 2).with_param_labels(labels(&["", "at"])),
            )
            .func_with(
                method_with_params("Store", "insert", 2, 5)
                    .with_param_labels(labels(&["contentsOf", "at"])),
            )
            .func(None, "use", &[], 20)
            .local(
                2,
                "s",
                BindingSource::ExplicitType {
                    type_name: "Store".to_owned(),
                },
                20,
            )
            .site(call(&["", "at"], 21))
            .site(call(&["contentsOf", "at"], 22))
            .site(call(&["", "before"], 23))
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(21), vec!["a/a.swift::Store.insert#2"]);
    assert_eq!(at(22), vec!["a/a.swift::Store.insert#5"]);
    assert_eq!(at(23), Vec::<String>::new());
}

#[test]
fn static_methods_are_never_dispatch_candidates() {
    let index = ws(vec![
        Src::go("a/a.go", "a")
            .ty(iface("Shape", vec![sig("Area")], &[], 1))
            .ty(strukt("Circle", Vec::new(), 5))
            .ty(strukt("Square", Vec::new(), 8))
            .func(Some("Circle"), "Area", &[], 10)
            .func_with(method_with_params("Square", "Area", 0, 20).with_static(true))
            .func(None, "use", &[], 30)
            .local(
                2,
                "s",
                BindingSource::ExplicitType {
                    type_name: "Shape".to_owned(),
                },
                30,
            )
            .call(2, Some("s"), "Area", 31)
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(
        edges(&index, &out),
        vec![(
            "a/a.go::a.use".to_owned(),
            "a/a.go::Circle.Area".to_owned(),
            DispatchKind::DynamicDispatch
        )]
    );
}

#[test]
fn private_and_module_internal_declarations_respect_visibility() {
    let private_fn = |name: &str, visibility: hir::Visibility, line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span(line, line.saturating_add(2)),
        )
        .with_visibility(visibility)
    };
    let index = ws(vec![
        Src::new("App/main.swift", "swift", None)
            .func(None, "run", &[], 1)
            .call(0, None, "secret", 2)
            .call(0, None, "shared", 3)
            .call(0, None, "open", 4)
            .done()
            .with_module(Some("App".to_owned())),
        Src::new("Lib/a.swift", "swift", None)
            .func_with(private_fn("secret", hir::Visibility::File, 1))
            .func_with(private_fn("shared", hir::Visibility::Module, 5))
            .func_with(private_fn("open", hir::Visibility::Public, 9))
            .done()
            .with_module(Some("Lib".to_owned())),
    ]);
    let out = resolve(&index);
    assert_eq!(
        edges(&index, &out)
            .into_iter()
            .map(|(_, to, _)| to)
            .collect::<Vec<_>>(),
        vec!["Lib/a.swift::open".to_owned()]
    );
}

#[test]
fn path_qualifiers_are_not_shadowed_by_locals() {
    let site = |is_path: bool, line: u32| {
        CallSite::new(
            "New".to_owned(),
            Some("digest".to_owned()),
            Vec::new(),
            Some(1),
            span(line, line),
        )
        .with_path_qualifier(is_path)
    };
    let index = ws(vec![
        Src::go("digest/d.go", "digest")
            .func(None, "New", &[], 1)
            .done(),
        Src::go("c/use.go", "c")
            .import("example.com/app/digest", None, None)
            .ty(strukt("Other", Vec::new(), 1))
            .func(Some("Other"), "New", &[], 3)
            .func(None, "run", &[], 20)
            .local(
                1,
                "digest",
                BindingSource::ExplicitType {
                    type_name: "Other".to_owned(),
                },
                20,
            )
            .site(site(true, 21))
            .site(site(false, 22))
            .done(),
        Src::new("src/lib.rs", "rust", None)
            .ty(strukt("Digest", Vec::new(), 1))
            .func(Some("Digest"), "build", &["Digest"], 5)
            .func(None, "run", &[], 20)
            .local(
                1,
                "made",
                BindingSource::Alias {
                    target: "Digest::build().build()".to_owned(),
                },
                23,
            )
            .call(1, Some("made"), "build", 24)
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(21), vec!["digest/d.go::digest.New"]);
    assert_eq!(at(22), vec!["c/use.go::Other.New"]);
    // `Digest::build()` is a path call inside an expression, and a trailing call's receiver
    // is everything before its own argument list.
    assert_eq!(at(24), vec!["src/lib.rs::Digest.build"]);
}

#[test]
fn missing_method_on_resolved_receiver_is_provided_when_enabled() {
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(strukt("Config", Vec::new(), 1))
            .func(None, "run", &[], 10)
            .local(
                0,
                "cfg",
                BindingSource::ExplicitType {
                    type_name: "Config".to_owned(),
                },
                10,
            )
            .call(0, Some("cfg"), "clone", 11)
            .done(),
    ]);
    let on = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["provided"],
        },
    );
    assert_eq!(on.unresolved.len(), 0);
    assert_eq!(
        on.externals
            .iter()
            .map(|hit| hit.target.as_str())
            .collect::<Vec<_>>(),
        vec!["Clone.clone"]
    );
    let off = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &[],
        },
    );
    assert_eq!(off.unresolved.len(), 1);
}

#[test]
fn a_range_key_binds_the_map_key_type_and_nothing_else() {
    let key = |coll: &str| BindingSource::CollectionKey {
        collection: coll.to_owned(),
    };
    let explicit = |ty: &str| BindingSource::ExplicitType {
        type_name: ty.to_owned(),
    };
    let index = ws(vec![
        Src::go("p/a.go", "p")
            .ty(strukt("Key", Vec::new(), 1))
            .ty(strukt("Item", Vec::new(), 2))
            .func(Some("Key"), "Hash", &[], 3)
            .func(Some("Item"), "Hash", &[], 4)
            .func(None, "run", &[], 10)
            .local(2, "table", explicit("map[Key]*Item"), 10)
            .local(2, "k", key("table"), 11)
            .call(2, Some("k"), "Hash", 11)
            .local(2, "list", explicit("[]Item"), 12)
            .local(2, "i", key("list"), 13)
            .call(2, Some("i"), "Hash", 13)
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(11), vec!["p/a.go::Key.Hash"]);
    assert_eq!(at(13), Vec::<String>::new());
}

#[test]
fn iteration_and_closure_params_bind_the_collection_element_type() {
    let explicit = |ty: &str| BindingSource::ExplicitType {
        type_name: ty.to_owned(),
    };
    let elem = |coll: &str| BindingSource::CollectionElem {
        collection: coll.to_owned(),
    };
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(strukt("Item", Vec::new(), 1))
            .ty(strukt("Key", Vec::new(), 2))
            .ty(strukt("Store", vec![field("items", "Vec<Item>")], 3))
            .func(Some("Item"), "run", &[], 5)
            .func(Some("Key"), "hash", &[], 6)
            .func(Some("Store"), "all", &[], 10)
            .local(2, "list", explicit("[Item]"), 10)
            .local(2, "a", elem("list"), 11)
            .call(2, Some("a"), "run", 11)
            .local(2, "table", explicit("[Key: Item]"), 12)
            .local(2, "v", elem("table.values"), 13)
            .call(2, Some("v"), "run", 13)
            .local(2, "k", elem("table.keys"), 14)
            .call(2, Some("k"), "hash", 14)
            .local(2, "b", elem("self.items.iter()"), 15)
            .call(2, Some("b"), "run", 15)
            .local(2, "maybe", explicit("Item?"), 16)
            .call(2, Some("maybe"), "run", 16)
            .local(2, "pair", elem("table"), 17)
            .call(2, Some("pair"), "run", 17)
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    for line in [11, 13, 15, 16] {
        assert_eq!(at(line), vec!["src/lib.rs::Item.run"], "line {line}");
    }
    assert_eq!(at(14), vec!["src/lib.rs::Key.hash"]);
    // Iterating a map directly yields pairs, which have no member `run`.
    assert_eq!(at(17).len(), 0);
}

#[test]
fn an_element_of_a_go_array_type_never_has_the_array_types_methods() {
    let explicit = |ty: &str| BindingSource::ExplicitType {
        type_name: ty.to_owned(),
    };
    let elem = |coll: &str| BindingSource::CollectionElem {
        collection: coll.to_owned(),
    };
    let alias = |name: &str, target: &str, line: u32| {
        TypeDecl::new(
            name.to_owned(),
            TypeKind::Alias,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Some(target.to_owned()),
            span(line, line),
        )
    };
    // internal/cache/metrics.go: `v := hm[i]` is an anonymous struct, not an HM.
    let index = ws(vec![
        Src::go("p/a.go", "p")
            .ty(strukt("Entry", Vec::new(), 1))
            .ty(alias("HM", "[3]struct{ Hits int64 }", 2))
            .ty(alias("Row", "[N]Entry", 3))
            .func(Some("HM"), "Hits", &[], 4)
            .func(Some("Row"), "Hits", &[], 5)
            .func(Some("Entry"), "Hits", &[], 6)
            .func(None, "one", &[], 10)
            .local(3, "hm", explicit("HM"), 10)
            .local(3, "v", elem("hm"), 11)
            .call(3, Some("v"), "Hits", 11)
            .func(None, "two", &[], 20)
            .local(4, "row", explicit("Row"), 20)
            .local(4, "e", elem("row"), 21)
            .call(4, Some("e"), "Hits", 21)
            // generator.go: a value of `map[objID]objIDSet` is an
            // objIDSet, though objIDSet is itself a map type.
            .ty(alias("Set", "map[int]struct{}", 7))
            .func(Some("Set"), "sorted", &[], 8)
            .func(None, "three", &[], 30)
            .local(6, "byID", explicit("map[int]Set"), 30)
            .local(6, "set", elem("byID"), 31)
            .call(6, Some("set"), "sorted", 31)
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(11), Vec::<String>::new());
    assert_eq!(at(21), vec!["p/a.go::Entry.Hits"]);
    assert_eq!(at(31), vec!["p/a.go::Set.sorted"]);
}

#[test]
fn nested_type_suffix_matching_can_be_turned_off_per_file() {
    let build = |nested: bool| {
        ws(vec![
            Src::new("Sources/A.swift", "swift", None)
                .ty(strukt("Outer.Config", Vec::new(), 1))
                .func(Some("Outer.Config"), "load", &[], 3)
                .func(None, "run", &[], 10)
                .local(
                    1,
                    "cfg",
                    BindingSource::ExplicitType {
                        type_name: "Config".to_owned(),
                    },
                    10,
                )
                .call(1, Some("cfg"), "load", 11)
                .done()
                .with_nested_simple_names(nested),
        ])
    };
    let on = build(true);
    assert_eq!(edges(&on, &resolve(&on)).len(), 1);
    let off = build(false);
    assert_eq!(edges(&off, &resolve(&off)).len(), 0);
}

#[test]
fn a_bare_type_in_a_member_names_the_owners_nested_type_first() {
    // table/iterator.cc vs db/skiplist.h: inside `List`, a bare `Iterator` is the
    // nested `List::Iterator`; outside it, the top-level `Iterator`. The same holds for a
    // bare construction `Iterator()` in a member of `List`.
    let index = ws(vec![
        Src::new("a.h", "cpp", None)
            .ty(strukt("Iterator", Vec::new(), 1))
            .ty(strukt("List", Vec::new(), 2))
            .ty(strukt("List.Iterator", Vec::new(), 3))
            .func(Some("Iterator"), "Valid", &[], 4)
            .func(Some("List.Iterator"), "Valid", &[], 5)
            .func_with(Callable::new(
                "Iterator".to_owned(),
                CallableKind::Constructor,
                Some("List.Iterator".to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(6, 6),
            ))
            .func(Some("List"), "Seek", &[], 10)
            .local(
                3,
                "it",
                BindingSource::ExplicitType {
                    type_name: "Iterator".to_owned(),
                },
                10,
            )
            .call(3, Some("it"), "Valid", 11)
            .call(3, None, "Iterator", 12)
            .func(None, "run", &[], 20)
            .local(
                4,
                "it",
                BindingSource::ExplicitType {
                    type_name: "Iterator".to_owned(),
                },
                20,
            )
            .call(4, Some("it"), "Valid", 21)
            .done()
            .with_nested_simple_names(false),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(11), vec!["a.h::List.Iterator.Valid"]);
    assert_eq!(at(12), vec!["a.h::List.Iterator.Iterator"]);
    assert_eq!(at(21), vec!["a.h::Iterator.Valid"]);
}

#[test]
fn extension_methods_on_external_receivers_are_workspace_edges() {
    let index = ws(vec![
        Src::new("Sources/Ext.swift", "swift", None)
            .func(Some("String"), "shout", &[], 1)
            .func_with(Callable::new(
                "init".to_owned(),
                CallableKind::Constructor,
                Some("String".to_owned()),
                Vec::new(),
                vec![Param::new(Some("n".to_owned()), "Int".to_owned())],
                Vec::new(),
                span(3, 4),
            ))
            .func(None, "run", &[], 10)
            .local(
                2,
                "name",
                BindingSource::ExplicitType {
                    type_name: "String".to_owned(),
                },
                10,
            )
            .call(2, Some("name"), "shout", 11)
            .call(2, Some("name"), "count", 12)
            .site(CallSite::new(
                "init".to_owned(),
                Some("String".to_owned()),
                Vec::new(),
                Some(2),
                span(13, 13),
            ))
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "swift",
            hooks: &["stdlib_string"],
        },
    );
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(11), vec!["Sources/Ext.swift::String.shout"]);
    assert_eq!(at(12).len(), 0);
    // `String()` with no reported arity is the external type's own initializer.
    assert_eq!(at(13).len(), 0);
    assert_eq!(
        out.externals
            .iter()
            .map(|hit| hit.target.as_str())
            .collect::<Vec<_>>(),
        vec!["String.count", "String.init"]
    );
}

#[test]
fn unmatched_calls_on_builtin_receivers_are_reported_unresolved() {
    let site = |callee: &str, callbacks: &[&str], line: u32| {
        CallSite::new(
            callee.to_owned(),
            Some("func()".to_owned()),
            Vec::new(),
            Some(0),
            span(line, line),
        )
        .with_callback_args(callbacks.iter().map(|name| (*name).to_owned()).collect())
    };
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .func(None, "run", &[], 1)
            .func(None, "stats", &[], 20)
            .site(site("missing", &[], 2))
            .site(site("stats", &["stats"], 3))
            .done(),
    ]);
    let out = resolve(&index);
    let lines: Vec<u32> = out.unresolved.iter().map(|call| call.line).collect();
    // No method of the builtin `func()` is named `missing`: reported, not dropped.
    assert_eq!(lines, vec![2]);
    // A callee passed as its own callback argument resolves as a function value.
    assert!(
        out.edges
            .iter()
            .any(|edge| edge.line == 3 && index.callables[edge.to.idx()].name == "stats")
    );
}

#[test]
fn unknown_capitalized_names_under_module_imports_are_external_when_enabled() {
    let index = ws(vec![
        Src::new("Sources/App/Model.swift", "swift", None)
            .ty(strukt("Model", Vec::new(), 1))
            .func(Some("Model"), "load", &[], 2)
            .done(),
        Src::new("Sources/App/View.swift", "swift", None)
            .import("SwiftUI", None, None)
            .func(None, "body", &[], 10)
            .call(0, None, "Text", 11)
            .call(0, Some("Color.red"), "opacity", 12)
            .call(0, Some("JSONDecoder()"), "decode", 13)
            .call(0, Some("Model"), "missing", 14)
            .call(0, None, "lowercase", 15)
            .call(0, None, "Row", 16)
            .done(),
        Src::new("Sources/A/Row.swift", "swift", None)
            .ty(strukt("Row", Vec::new(), 1))
            .done(),
        Src::new("Sources/B/Row.swift", "swift", None)
            .ty(strukt("Row", Vec::new(), 1))
            .done(),
    ]);
    let on = resolve_with(
        &index,
        TestLang {
            id: "swift",
            hooks: &["module_scope"],
        },
    );
    let mut targets: Vec<&str> = on.externals.iter().map(|hit| hit.id.as_str()).collect();
    targets.sort_unstable();
    assert_eq!(
        targets,
        vec![
            "ext::SwiftUI.Color.red.opacity",
            "ext::SwiftUI.JSONDecoder.decode",
            "ext::SwiftUI.Text"
        ]
    );
    // A workspace type with a missing member, a lowercase name, and an ambiguous workspace
    // type name stay unresolved.
    assert_eq!(on.unresolved.len(), 3);
    let off = resolve_with(
        &index,
        TestLang {
            id: "swift",
            hooks: &[],
        },
    );
    assert_eq!(off.externals.len(), 0);
}

#[test]
fn uses_of_a_workspace_cargo_package_are_internal() {
    let mut packages = BTreeMap::new();
    drop(packages.insert("my_impl".to_owned(), "impl".to_owned()));
    let meta = WorkspaceMeta {
        packages,
        ..WorkspaceMeta::default()
    };
    let index = Workspace::build(
        vec![
            Src::new("impl/src/lib.rs", "rust", None)
                .func(None, "derive_error", &[], 1)
                .done(),
            Src::new("impl/src/ast.rs", "rust", None)
                .func(None, "parse", &[], 1)
                .done(),
            Src::new("src/lib.rs", "rust", None)
                .import("my_impl", Some("derive_error"), None)
                .import("my_impl::ast", None, None)
                .func(None, "run", &[], 10)
                .call(0, None, "derive_error", 11)
                .call(0, Some("ast"), "parse", 12)
                .done(),
        ],
        meta,
        false,
    );
    let out = resolve(&index);
    let names: Vec<String> = out
        .edges
        .iter()
        .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
        .collect();
    assert_eq!(
        names,
        vec!["impl/src/lib.rs::derive_error", "impl/src/ast.rs::parse"]
    );
    assert_eq!(out.externals.len(), 0);
    assert_eq!(
        parse_cargo_package_name("[package]\nname = \"my-impl\"\n"),
        Some("my-impl".to_owned())
    );
}

#[test]
fn types_of_a_package_under_a_source_root_are_never_external() {
    let explicit = |type_name: &str| BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    };
    let index = ws(vec![
        Src::new("src/main/java/build/cas/Storage.java", "java", None)
            .ty(strukt("build/cas/Storage", Vec::new(), 1))
            .ty(strukt("build/cas/Storage$Blob", Vec::new(), 10))
            .func(Some("build/cas/Storage$Blob"), "getData", &[], 12)
            .done(),
        Src::new(
            "src/main/protobuf/build/v1/api.proto",
            "proto",
            Some("build.v1"),
        )
        .ty(strukt("Digest", Vec::new(), 1))
        .done(),
        Src::new("src/main/java/build/res/Parser.java", "java", None)
            .ty(strukt("build/res/Parser", Vec::new(), 1))
            .done(),
        Src::new(
            "src/main/java/build/res/res.proto",
            "proto",
            Some("build.res"),
        )
        .ty(strukt("Request", Vec::new(), 1))
        .done(),
        Src::new("src/main/java/build/cas/Memory.java", "java", None)
            .import("build.cas.Blob", None, Some("build/cas/Blob"))
            .import("build.v1.Digest", None, Some("build/v1/Digest"))
            .import("build.gone.Thing", None, Some("build/gone/Thing"))
            .import("build.res.Request", None, Some("build/res/Request"))
            .ty(strukt("build/cas/Memory", Vec::new(), 1))
            .func(Some("build/cas/Memory"), "get", &[], 20)
            .local(0, "blob", explicit("build/cas/Blob"), 20)
            .local(0, "digest", explicit("build/v1/Digest"), 20)
            .local(0, "thing", explicit("build/gone/Thing"), 20)
            .local(0, "request", explicit("build/res/Request"), 20)
            .call(0, Some("blob"), "getData", 21)
            .call(0, Some("digest"), "getHash", 22)
            .call(0, Some("thing"), "run", 23)
            .call(0, Some("request"), "getBlob", 24)
            .done(),
    ]);
    assert!(index.source_roots.contains("src/main/java"));
    let out = resolve(&index);
    let names: Vec<String> = out
        .edges
        .iter()
        .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
        .collect();
    assert_eq!(
        names,
        vec!["src/main/java/build/cas/Storage.java::build/cas/Storage$Blob.getData"]
    );
    // A non-Java (proto) package, a package that also holds proto types, and an unindexed
    // package stay external.
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert_eq!(
        ids,
        vec![
            "ext::build.v1.Digest.getHash",
            "ext::build.gone.Thing.run",
            "ext::build.res.Request.getBlob"
        ]
    );
}

#[test]
fn a_member_of_a_workspace_type_is_its_field_or_inherited_member_type() {
    let index = ws(vec![
        Src::new("src/main/java/org/acme/Pool.java", "java", None)
            .ty(strukt("org/acme/Pool", Vec::new(), 1))
            .func(Some("org/acme/Pool"), "borrow", &[], 2)
            .done(),
        Src::new("src/main/java/org/acme/Input.java", "java", None)
            .import("org.acme.Pool", None, Some("org/acme/Pool"))
            .ty(strukt(
                "org/acme/Input",
                vec![field("BufferPool", "org/acme/Pool<byte[]>")],
                1,
            ))
            .done(),
        Src::new("src/main/java/org/acme/Base.java", "java", None)
            .ty(strukt("org/acme/Base", Vec::new(), 1))
            .ty(strukt(
                "org/acme/Base$Feature",
                vec![field("CONST", "org/acme/Base$Feature")],
                5,
            ))
            .func(Some("org/acme/Base$Feature"), "enabledIn", &[], 8)
            .done(),
        Src::new("src/main/java/org/acme/json/Factory.java", "java", None)
            .import("org.acme.Base", None, Some("org/acme/Base"))
            .ty(strukt(
                "org/acme/json/Factory",
                vec![anon("org/acme/Base")],
                1,
            ))
            .done(),
        Src::new("src/main/java/org/acme/sym/User.java", "java", None)
            .import(
                "org.acme.Input.BufferPool",
                None,
                Some("org/acme/Input$BufferPool"),
            )
            .import(
                "org.acme.json.Factory.Feature",
                None,
                Some("org/acme/json/Factory$Feature"),
            )
            .import(
                "org.acme.Input.Missing",
                None,
                Some("org/acme/Input$Missing"),
            )
            .ty(strukt("org/acme/sym/User", Vec::new(), 1))
            .func(Some("org/acme/sym/User"), "run", &[], 10)
            .call(0, Some("org/acme/Input$BufferPool"), "borrow", 11)
            .call(
                0,
                Some("org/acme/json/Factory$Feature.CONST"),
                "enabledIn",
                12,
            )
            .call(0, Some("org/acme/Input$Missing"), "run", 13)
            .done(),
    ]);
    let user = file_id(&index, "src/main/java/org/acme/sym/User.java");
    assert_eq!(
        type_names(
            &index,
            &index.lookup_type(user, "org/acme/json/Factory$Feature")
        ),
        vec!["src/main/java/org/acme/Base.java::org/acme/Base$Feature"]
    );
    let out = resolve(&index);
    let names: Vec<String> = out
        .edges
        .iter()
        .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
        .collect();
    // `Input.BufferPool` is the field, typed `Pool`; `Factory.Feature` the member type
    // `Factory` inherits from `Base`. `Input.Missing` names neither and is no external.
    assert_eq!(
        names,
        vec![
            "src/main/java/org/acme/Pool.java::org/acme/Pool.borrow",
            "src/main/java/org/acme/Base.java::org/acme/Base$Feature.enabledIn"
        ]
    );
    assert!(out.edges.iter().all(|edge| edge.possible.is_none()));
    assert_eq!(out.externals.len(), 0);
}

#[test]
fn display_names_label_output_without_changing_ids() {
    let index = ws(vec![
        Src::new("src/pkg/Outer.java", "java", None)
            .ty(strukt("pkg/Outer$Inner", Vec::new(), 1)
                .with_display_name("Outer.Inner".to_owned()))
            .ty(strukt(
                "pkg/Outer",
                vec![field("inner", "pkg/Outer$Inner")],
                10,
            ))
            .func(Some("pkg/Outer$Inner"), "run", &[], 3)
            .func(Some("pkg/Outer"), "go", &[], 12)
            .call(1, None, "run", 13)
            .done(),
    ]);
    let types = type_dag::build(&index);
    let inner = types
        .nodes
        .iter()
        .find(|node| node.id == "src/pkg/Outer.java::pkg/Outer$Inner")
        .unwrap();
    assert_eq!(inner.name, "Outer.Inner");
    assert_eq!(inner.qualified_name, "src/pkg/Outer.java::Outer.Inner");
    let outer = types
        .nodes
        .iter()
        .find(|node| node.id == "src/pkg/Outer.java::pkg/Outer")
        .unwrap();
    assert_eq!(outer.qualified_name, "src/pkg/Outer.java::pkg/Outer");
    let calls = condense_to_dag(&index, resolve(&index));
    let run = calls
        .nodes
        .iter()
        .find(|node| node.id == "src/pkg/Outer.java::pkg/Outer$Inner.run")
        .unwrap();
    assert_eq!(run.qualified_name, "src/pkg/Outer.java::Outer.Inner.run");
}

// ---------------------------------------------------------------------------------------------
// Item 27: cross-language references to proto declarations through generated names.
// ---------------------------------------------------------------------------------------------

/// `api.proto` (package `build.v1`): messages `Digest { string hash; Sub sub }` and `Sub`,
/// service `Cas { rpc FindMissing(..) returns (Sub) }`, with Java and Go generated names.
fn proto_api() -> ExtractedFile {
    let java = |name: &str, declared: &str| {
        hir::GeneratedName::new(
            "java".to_owned(),
            None,
            name.to_owned(),
            declared.to_owned(),
        )
    };
    let stub_rpcs = vec![("findMissing".to_owned(), "FindMissing".to_owned())];
    Src::new("proto/build/v1/api.proto", "proto", Some("build.v1"))
        .ty(strukt(
            "Digest",
            vec![field("hash", "string"), field("sub", "Sub")],
            1,
        ))
        .ty(strukt("Sub", Vec::new(), 5))
        .ty(iface("Cas", Vec::new(), &[], 8))
        .func(Some("Cas"), "FindMissing", &["Sub"], 9)
        .generated(java("build/v1/Digest", "Digest"))
        .generated(java("build/v1/Sub", "Sub"))
        .generated(
            java("build/v1/CasGrpc$CasBlockingStub", "Cas")
                .with_rpcs(stub_rpcs.clone())
                .with_role(hir::GeneratedRole::Client),
        )
        .generated(
            java("build/v1/CasGrpc$CasImplBase", "Cas")
                .with_rpcs(stub_rpcs)
                .with_role(hir::GeneratedRole::Server),
        )
        .generated(hir::GeneratedName::new(
            "go".to_owned(),
            Some("github.com/acme/proto/build/v1".to_owned()),
            "Digest".to_owned(),
            "Digest".to_owned(),
        ))
        .done()
}

#[test]
fn generated_java_names_reach_proto_messages_rpcs_and_server_impls() {
    let explicit = |type_name: &str| BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    };
    let index = ws(vec![
        proto_api(),
        Src::new("src/build/srv/Server.java", "java", None)
            .import("build.v1.Digest", None, Some("build/v1/Digest"))
            .ty(strukt(
                "build/srv/Server",
                vec![
                    anon("build/v1/CasGrpc$CasImplBase"),
                    field("last", "build/v1/Digest"),
                ],
                1,
            ))
            .func(Some("build/srv/Server"), "findMissing", &[], 3)
            .func(Some("build/srv/Server"), "use", &[], 10)
            .local(1, "digest", explicit("build/v1/Digest"), 10)
            .local(1, "stub", explicit("build/v1/CasGrpc$CasBlockingStub"), 10)
            .call(1, Some("digest"), "getHash", 11)
            .call(1, Some("stub"), "findMissing", 12)
            .done(),
        // A bare short name without the generated import never matches.
        Src::new("src/other/Other.java", "java", None)
            .ty(strukt("other/Other", vec![field("d", "Digest")], 1))
            .func(Some("other/Other"), "run", &[], 3)
            .local(0, "d", explicit("Digest"), 3)
            .call(0, Some("d"), "getHash", 4)
            .done(),
    ]);
    let out = resolve(&index);
    assert_eq!(
        edges(&index, &out),
        vec![
            (
                "proto/build/v1/api.proto::Cas.FindMissing".to_owned(),
                "src/build/srv/Server.java::build/srv/Server.findMissing".to_owned(),
                DispatchKind::Generated
            ),
            (
                "src/build/srv/Server.java::build/srv/Server.use".to_owned(),
                "proto/build/v1/api.proto::Cas.FindMissing".to_owned(),
                DispatchKind::Generated
            ),
        ]
    );
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert_eq!(
        ids,
        vec!["ext::generated::proto/build/v1/api.proto::build.v1.Digest.getHash"]
    );
    let types = type_edges(&index);
    assert!(types.contains(&(
        "src/build/srv/Server.java::build/srv/Server".to_owned(),
        "proto/build/v1/api.proto::build.v1.Digest".to_owned()
    )));
    assert!(
        !types
            .iter()
            .any(|(from, _)| from.starts_with("src/other/Other.java"))
    );
}

#[test]
fn generated_go_names_resolve_only_through_the_generated_import() {
    let explicit = |type_name: &str| BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    };
    let index = ws(vec![
        proto_api(),
        Src::go("pkg/cas/server.go", "cas")
            .import("github.com/acme/proto/build/v1", None, Some("remote"))
            .func(None, "Use", &[], 3)
            .local(0, "digest", explicit("*remote.Digest"), 3)
            .local(0, "sub", explicit("*remote.Sub"), 3)
            .call(0, Some("digest"), "GetHash", 4)
            .call(0, Some("sub"), "GetX", 5)
            .done(),
    ]);
    let out = resolve(&index);
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    // `Sub` has no Go generated name in `api.proto`, but `github.com/acme/proto/build/v1` is a
    // generated Go module, so un-extracted symbols stay `ext::generated::...` rather than third-party.
    assert_eq!(
        ids,
        vec![
            "ext::generated::proto/build/v1/api.proto::build.v1.Digest.GetHash",
            "ext::generated::github.com/acme/proto/build/v1.Sub.GetX"
        ]
    );
    assert_eq!(out.edges.len(), 0);
}

#[test]
fn same_arity_overloads_with_different_parameter_types_are_possible_edges() {
    let typed = |name: &str, param: &str, line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Method,
            Some("V".to_owned()),
            Vec::new(),
            vec![Param::new(Some("p".to_owned()), param.to_owned())],
            Vec::new(),
            span(line, line.saturating_add(2)),
        )
    };
    let call = |callee: &str, line: u32| {
        CallSite::new(
            callee.to_owned(),
            Some("v".to_owned()),
            Vec::new(),
            Some(5),
            span(line, line),
        )
        .with_arg_count(1)
    };
    let index = ws(vec![
        Src::new("a/V.java", "java", Some("a"))
            .ty(strukt("V", Vec::new(), 1))
            .func_with(typed("visit", "Ident", 2))
            .func_with(typed("visit", "Call", 5))
            .func_with(typed("put", "int", 8))
            .func_with(typed("put", "int", 11))
            .func_with(typed("get", "int", 14))
            .func(None, "use", &[], 20)
            .local(
                5,
                "v",
                BindingSource::ExplicitType {
                    type_name: "V".to_owned(),
                },
                20,
            )
            .site(call("visit", 21))
            .site(call("get", 22))
            .site(call("put", 23))
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<Option<PossibleReason>> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| edge.possible)
            .collect()
    };
    // The argument's type would pick one overload: both are only possible targets.
    assert_eq!(at(21), vec![Some(PossibleReason::AmbiguousOverload); 2]);
    assert_eq!(at(22), vec![None]);
    // Alternative definitions of one signature: which one runs is not known.
    assert_eq!(at(23), vec![Some(PossibleReason::AlternativeDefinition); 2]);
}

#[test]
fn a_subclass_overload_leaves_the_bases_other_overloads_callable() {
    // `class B { void m(String s) {} void n(int x) {} private void q(String s) {} }`,
    // `class D extends B { void m(int x) {} void n(int x) {} void q(int x) {} }`: on a `D`,
    // `d.m(v)` picks `D.m(int)` or the inherited `B.m(String)` by `v`'s type (JLS 15.12.2.1),
    // `d.n(v)` reaches only the override, and `B.q` is private, so it is not inherited.
    let method = |owner: &str, name: &str, param: &str, line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Method,
            Some(owner.to_owned()),
            Vec::new(),
            vec![Param::new(Some("p".to_owned()), param.to_owned())],
            Vec::new(),
            span(line, line.saturating_add(1)),
        )
    };
    let call = |callee: &str, line: u32| {
        CallSite::new(
            callee.to_owned(),
            Some("d".to_owned()),
            Vec::new(),
            Some(3),
            span(line, line),
        )
        .with_arg_count(1)
    };
    let index = ws(vec![
        Src::new("a/B.java", "java", Some("a"))
            .ty(strukt("B", Vec::new(), 1))
            .func_with(method("B", "m", "String", 2))
            .func_with(method("B", "n", "int", 4))
            .func_with(method("B", "q", "String", 6).with_visibility(hir::Visibility::File))
            .done(),
        Src::new("a/D.java", "java", Some("a"))
            .ty(strukt("D", vec![anon("B")], 1))
            .func_with(method("D", "m", "int", 2))
            .func_with(method("D", "n", "int", 4))
            .func_with(method("D", "q", "int", 6))
            .func(None, "use", &[], 10)
            .local(
                3,
                "d",
                BindingSource::ExplicitType {
                    type_name: "D".to_owned(),
                },
                10,
            )
            .site(call("m", 11))
            .site(call("n", 12))
            .site(call("q", 13))
            .done(),
    ]);
    let lang = || TestLang {
        id: "java",
        hooks: &["accumulate"],
    };
    let out = resolve_with(&index, lang());
    let at = |line: u32| -> Vec<(String, Option<PossibleReason>)> {
        let mut got: Vec<(String, Option<PossibleReason>)> = out
            .edges
            .iter()
            .filter(|edge| edge.line == line && edge.dispatch != DispatchKind::Override)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].qualified_name.clone(),
                    edge.possible,
                )
            })
            .collect();
        got.sort();
        got
    };
    let ambiguous = Some(PossibleReason::AmbiguousOverload);
    assert_eq!(
        at(11),
        vec![
            ("a/B.java::B.m".to_owned(), ambiguous),
            ("a/D.java::D.m".to_owned(), ambiguous),
        ]
    );
    assert_eq!(at(12), vec![("a/D.java::D.n".to_owned(), None)]);
    assert_eq!(at(13), vec![("a/D.java::D.q".to_owned(), None)]);
    // Where a subclass member hides the base's (C++), only `D.m` is found.
    let hiding = resolve(&index);
    assert_eq!(
        calls_at(&index, &hiding, 11),
        vec!["a/D.java::D.m".to_owned()]
    );
}

#[test]
fn an_abstract_class_receiver_calls_the_declaration_and_dispatches_to_overrides() {
    // LeafNode.java `nodeName()`: abstract on Node, implemented by each leaf subclass
    // and not by LeafNode itself, so the call's static target is Node.nodeName and each
    // implementation is a dispatch candidate, never a certain direct target.
    let index = ws(vec![
        Src::new("a/Node.java", "java", Some("a"))
            .ty(strukt("Node", Vec::new(), 1))
            .func_with(method_with_params("Node", "nodeName", 0, 2).with_body(false))
            .ty(strukt("Leaf", vec![anon("Node")], 10))
            .ty(strukt("Text", vec![anon("Leaf")], 20))
            .func(Some("Text"), "nodeName", &[], 21)
            .ty(strukt("Comment", vec![anon("Leaf")], 30))
            .func(Some("Comment"), "nodeName", &[], 31)
            .func(None, "use", &[], 40)
            .local(
                3,
                "leaf",
                BindingSource::ExplicitType {
                    type_name: "Leaf".to_owned(),
                },
                40,
            )
            .local(
                3,
                "text",
                BindingSource::ExplicitType {
                    type_name: "Text".to_owned(),
                },
                40,
            )
            .call(3, Some("leaf"), "nodeName", 41)
            .call(3, Some("text"), "nodeName", 42)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<(String, DispatchKind, Option<PossibleReason>)> {
        let mut got: Vec<_> = out
            .edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].qualified_name.clone(),
                    edge.dispatch,
                    edge.possible,
                )
            })
            .collect();
        got.sort();
        got
    };
    assert_eq!(
        at(41),
        vec![
            (
                "a/Node.java::Comment.nodeName".to_owned(),
                DispatchKind::DynamicDispatch,
                None
            ),
            (
                "a/Node.java::Node.nodeName".to_owned(),
                DispatchKind::Direct,
                None
            ),
            (
                "a/Node.java::Text.nodeName".to_owned(),
                DispatchKind::DynamicDispatch,
                None
            ),
        ]
    );
    assert_eq!(
        at(42),
        vec![(
            "a/Node.java::Text.nodeName".to_owned(),
            DispatchKind::Direct,
            None
        )]
    );
}

#[test]
fn same_arity_abstract_overloads_are_possible_edges() {
    // `abstract class G { abstract G write(int v); abstract G write(String v);
    // abstract void flush(int v); }`: `g.write(x)` reaches either overload by the argument's
    // type, so neither edge is certain; `g.flush(x)` has one.
    let abstract_method = |name: &str, param: &str, line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Method,
            Some("G".to_owned()),
            Vec::new(),
            vec![Param::new(Some("v".to_owned()), param.to_owned())],
            Vec::new(),
            span(line, line),
        )
        .with_body(false)
    };
    let call = |callee: &str, line: u32| {
        CallSite::new(
            callee.to_owned(),
            Some("g".to_owned()),
            Vec::new(),
            Some(3),
            span(line, line),
        )
        .with_arg_count(1)
    };
    let index = ws(vec![
        Src::new("a/G.java", "java", Some("a"))
            .ty(strukt("G", Vec::new(), 1))
            .func_with(abstract_method("write", "int", 2))
            .func_with(abstract_method("write", "String", 3))
            .func_with(abstract_method("flush", "int", 4))
            .func(None, "use", &[], 10)
            .local(
                3,
                "g",
                BindingSource::ExplicitType {
                    type_name: "G".to_owned(),
                },
                10,
            )
            .site(call("write", 11))
            .site(call("flush", 12))
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<(u32, Option<PossibleReason>)> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].span.start_line,
                    edge.possible,
                )
            })
            .collect()
    };
    let ambiguous = Some(PossibleReason::AmbiguousOverload);
    assert_eq!(at(11), vec![(2, ambiguous), (3, ambiguous)]);
    assert_eq!(at(12), vec![(4, None)]);
}

#[test]
fn structural_dispatch_is_certain_only_for_evidenced_implementers() {
    let mut src = Src::go("a/a.go", "a")
        .ty(iface("Runner", vec![sig("Run")], &[], 1))
        .ty(strukt("Fast", Vec::new(), 4))
        .func(Some("Fast"), "Run", &[], 5)
        .ty(strukt("Slow", Vec::new(), 8))
        .func(Some("Slow"), "Run", &[], 9)
        .func(None, "use", &[], 20)
        .local(
            2,
            "r",
            BindingSource::ExplicitType {
                type_name: "Runner".to_owned(),
            },
            20,
        )
        .call(2, Some("r"), "Run", 21);
    // `var _ Runner = (*Fast)(nil)`
    src.hir.implementations.push(ImplementsEvidence::new(
        "*Fast".to_owned(),
        "Runner".to_owned(),
    ));
    let index = ws(vec![src.done()]);
    let out = resolve(&index);
    let mut got: Vec<(String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    got.sort();
    assert_eq!(
        got,
        vec![
            ("a/a.go::Fast.Run".to_owned(), None),
            (
                "a/a.go::Slow.Run".to_owned(),
                Some(PossibleReason::DispatchNoEvidence)
            ),
        ]
    );
}

#[test]
fn interface_default_methods_reach_implementer_overrides() {
    let mut src = Src::go("a/a.go", "a")
        .ty(iface("Runner", vec![sig("Run")], &[], 1))
        .func(Some("Runner"), "Step", &[], 2)
        .ty(strukt("Fast", Vec::new(), 4))
        .func(Some("Fast"), "Run", &[], 5)
        .func(Some("Fast"), "Step", &[], 6)
        .ty(strukt("Slow", Vec::new(), 8))
        .func(Some("Slow"), "Run", &[], 9)
        .func(Some("Slow"), "Step", &[], 10)
        .func(None, "use", &[], 20)
        .local(
            5,
            "r",
            BindingSource::ExplicitType {
                type_name: "Runner".to_owned(),
            },
            20,
        )
        .call(5, Some("r"), "Step", 21);
    src.hir.implementations.push(ImplementsEvidence::new(
        "Fast".to_owned(),
        "Runner".to_owned(),
    ));
    let index = ws(vec![src.done()]);
    let out = resolve(&index);
    let mut got: Vec<(String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    got.sort();
    assert_eq!(
        got,
        vec![
            ("a/a.go::Fast.Step".to_owned(), None),
            ("a/a.go::Runner.Step".to_owned(), None),
            (
                "a/a.go::Slow.Step".to_owned(),
                Some(PossibleReason::DispatchNoEvidence)
            ),
        ]
    );
}

#[test]
fn a_method_the_type_does_not_override_runs_the_interface_default() {
    let mut src = Src::go("a/a.go", "a")
        .ty(iface("Runner", vec![sig("Run")], &[], 1))
        .func(Some("Runner"), "Step", &[], 2)
        .ty(strukt("Fast", Vec::new(), 4))
        .func(Some("Fast"), "Run", &[], 5)
        .func(None, "use", &[], 20)
        .local(
            2,
            "f",
            BindingSource::ExplicitType {
                type_name: "Fast".to_owned(),
            },
            20,
        )
        .call(2, Some("f"), "Step", 21);
    src.hir.implementations.push(ImplementsEvidence::new(
        "Fast".to_owned(),
        "Runner".to_owned(),
    ));
    let index = ws(vec![src.done()]);
    let out = resolve(&index);
    let got: Vec<(String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    assert_eq!(got, vec![("a/a.go::Runner.Step".to_owned(), None)]);
}

#[test]
fn a_parameterless_requirement_is_not_met_by_a_method_with_parameters() {
    let index = ws(vec![
        Src::go("a/a.go", "a")
            .ty(iface("Stringer", vec![sig("String")], &[], 1))
            .ty(strukt("Plain", Vec::new(), 4))
            .func(Some("Plain"), "String", &[], 5)
            .ty(strukt("Keyed", Vec::new(), 20))
            .func_with(Callable::new(
                "String".to_owned(),
                CallableKind::Method,
                Some("Keyed".to_owned()),
                Vec::new(),
                vec![Param::new(Some("key".to_owned()), "string".to_owned())],
                Vec::new(),
                span(21, 23),
            ))
            .done(),
    ]);
    let impls: Vec<&str> = index.interface_impl_ids[&TypeId(0)]
        .iter()
        .map(|id| index.types[id.idx()].name.as_str())
        .collect();
    assert_eq!(impls, vec!["Plain"]);
}

#[test]
fn a_go_method_naming_a_different_declared_type_does_not_satisfy_the_interface() {
    // a: `type Span struct{}`, `type Getter interface{ Span() *Span }`, `type Putter
    // interface{ Put(*Span) }`. b declares its own `type Span struct{}`; It's `Span() *Span`
    // and `Put(*Span)` name b.Span, Value's `Span() a.Span` drops the pointer, and Ok's
    // `Span() *a.Span` / `Put(*a.Span)` name a.Span. Ext's `Span() *ext.Span` names an
    // external type, which is never the workspace's a.Span (identity spells a workspace type
    // by its package), so it does not satisfy Getter either.
    let method = |owner: &str, name: &str, params: &[&str], returns: &[&str], line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Method,
            Some(owner.to_owned()),
            Vec::new(),
            params
                .iter()
                .map(|ty| Param::new(Some("s".to_owned()), (*ty).to_owned()))
                .collect(),
            returns.iter().map(|ty| (*ty).to_owned()).collect(),
            span(line, line),
        )
    };
    let index = ws(vec![
        Src::go("a/a.go", "a")
            .ty(strukt("Span", Vec::new(), 1))
            .ty(iface(
                "Getter",
                vec![
                    MethodSig::new("Span".to_owned(), Vec::new())
                        .with_return_types(vec!["*Span".to_owned()]),
                ],
                &[],
                3,
            ))
            .ty(iface(
                "Putter",
                vec![MethodSig::new("Put".to_owned(), vec!["*Span".to_owned()])],
                &[],
                10,
            ))
            .done()
            .with_subtyping(Subtyping::StructuralIdentical),
        Src::go("b/b.go", "b")
            .import("example.com/app/a", None, None)
            .import("example.com/ext", None, None)
            .ty(strukt("Span", Vec::new(), 1))
            .ty(strukt("It", Vec::new(), 10))
            .ty(strukt("Value", Vec::new(), 20))
            .ty(strukt("Ok", Vec::new(), 30))
            .ty(strukt("Ext", Vec::new(), 40))
            .func_with(method("It", "Span", &[], &["*Span"], 11))
            .func_with(method("It", "Put", &["*Span"], &[], 12))
            .func_with(method("Value", "Span", &[], &["a.Span"], 21))
            .func_with(method("Ok", "Span", &[], &["*a.Span"], 31))
            .func_with(method("Ok", "Put", &["*a.Span"], &[], 32))
            .func_with(method("Ext", "Span", &[], &["*ext.Span"], 41))
            .done()
            .with_subtyping(Subtyping::StructuralIdentical),
    ]);
    let impls = |iface: &str| -> Vec<&str> {
        let id = index
            .types
            .iter()
            .find(|decl| decl.name == iface)
            .map(|decl| decl.id)
            .expect("interface");
        index
            .interface_impl_ids
            .get(&id)
            .into_iter()
            .flatten()
            .map(|impl_id| index.types[impl_id.idx()].name.as_str())
            .collect()
    };
    assert_eq!(impls("Getter"), vec!["Ok"]);
    assert_eq!(impls("Putter"), vec!["Ok"]);
}

#[test]
fn an_imported_name_both_aliased_and_defined_possibly_runs_each() {
    // pkg/typing.py: `if old: hints = get_type_hints` / `else: def hints(...)`, plus a
    // second module-level `wrap = helper` alias of a workspace function.
    let index = ws(vec![
        Src::new("pkg/typing.py", "python", None)
            .import("typing", Some("get_type_hints"), None)
            .global(
                "hints",
                BindingSource::Alias {
                    target: "get_type_hints".to_owned(),
                },
            )
            .func(None, "hints", &[], 5)
            .global(
                "wrap",
                BindingSource::FunctionValue {
                    target: "helper".to_owned(),
                },
            )
            .func(None, "wrap", &[], 10)
            .func(None, "helper", &[], 15)
            .done(),
        Src::new("pkg/user.py", "python", None)
            .import("pkg.typing", Some("hints"), None)
            .import("pkg.typing", Some("wrap"), None)
            .func(None, "run", &[], 1)
            .call(0, None, "hints", 2)
            .call(0, None, "wrap", 3)
            .done(),
    ]);
    let out = resolve(&index);
    let reason = |to: &str| {
        out.edges
            .iter()
            .filter(|edge| {
                index
                    .callables
                    .get(edge.to.idx())
                    .is_some_and(|callable| callable.qualified_name.ends_with(to))
            })
            .map(|edge| edge.possible)
            .collect::<Vec<_>>()
    };
    let alternative = vec![Some(PossibleReason::AlternativeDefinition)];
    assert_eq!(reason("::hints"), alternative);
    assert_eq!(reason("::wrap"), alternative);
    assert_eq!(reason("::helper"), alternative);
    assert!(
        out.externals
            .iter()
            .any(|ext| ext.id.ends_with("get_type_hints")),
        "{:?}",
        out.externals
    );
}

#[test]
fn package_function_values_are_visible_package_wide_and_only_possibly_bound() {
    // a.go: `var ShowVersion = DefaultPrintVersion`; b.go calls `ShowVersion()` and
    // `ts := v.ToString; ts()` on a local of a package type.
    let index = ws(vec![
        Src::go("cli/a.go", "cli")
            .global(
                "ShowVersion",
                BindingSource::FunctionValue {
                    target: "DefaultPrintVersion".to_owned(),
                },
            )
            .func(None, "DefaultPrintVersion", &[], 3)
            .done(),
        Src::go("cli/b.go", "cli")
            .ty(strukt("Value", Vec::new(), 1))
            .func(Some("Value"), "ToString", &[], 3)
            .func(None, "run", &[], 10)
            .local(
                1,
                "v",
                BindingSource::ExplicitType {
                    type_name: "Value".to_owned(),
                },
                11,
            )
            .local(
                1,
                "ts",
                BindingSource::FunctionValue {
                    target: "v.ToString".to_owned(),
                },
                12,
            )
            .call(1, None, "ShowVersion", 13)
            .call(1, None, "ts", 14)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "go",
            hooks: &["reassignable"],
        },
    );
    let reason = |to: &str| {
        out.edges
            .iter()
            .find(|edge| {
                index
                    .callables
                    .get(edge.to.idx())
                    .is_some_and(|callable| callable.qualified_name.ends_with(to))
            })
            .map(|edge| edge.possible)
    };
    assert_eq!(
        reason("DefaultPrintVersion"),
        Some(Some(PossibleReason::ReassignableBinding))
    );
    assert_eq!(reason("Value.ToString"), Some(None));
}

#[test]
fn free_function_overloads_split_by_parameter_types_are_possible() {
    let free = |param: &str, line: u32| {
        Callable::new(
            "write".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            vec![Param::new(Some("p".to_owned()), param.to_owned())],
            Vec::new(),
            span(line, line.saturating_add(2)),
        )
    };
    let index = ws(vec![
        Src::new("a/w.cc", "cpp", Some("a"))
            .func_with(free("int", 1))
            .func_with(free("double", 4))
            .func(None, "use", &[], 10)
            .site(
                CallSite::new("write".to_owned(), None, Vec::new(), Some(2), span(11, 11))
                    .with_arg_count(1),
            )
            .done(),
    ]);
    let out = resolve(&index);
    let reasons: Vec<Option<PossibleReason>> = out
        .edges
        .iter()
        .filter(|edge| edge.line == 11)
        .map(|edge| edge.possible)
        .collect();
    assert_eq!(reasons, vec![Some(PossibleReason::AmbiguousOverload); 2]);
}

#[test]
fn a_method_inherited_from_an_external_base_dispatches_to_workspace_overrides() {
    // `abstract class Feedback extends java.io.OutputStream` declares no `close`: `f.close()`
    // on a `Feedback` runs `OutputStream.close` or an override, `Mem.close` (and, through its
    // override edge, `Deep.close`). Neither takes an argument, so `Mem.close` overrides for
    // certain; `Mem.write(int)` may be an overload of a `write` the call does not run.
    // `super.close()` names the inherited method and runs no override.
    let index = ws(vec![
        Src::new("a/F.java", "java", Some("a"))
            .ty(strukt("Feedback", vec![anon("java/io/OutputStream")], 1))
            .ty(strukt("Mem", vec![anon("Feedback")], 10))
            .func_with(method_with_params("Mem", "close", 0, 11))
            .func_with(method_with_params("Mem", "write", 1, 14))
            .ty(strukt("Deep", vec![anon("Mem")], 20))
            .func_with(method_with_params("Deep", "close", 0, 21))
            .func(None, "go", &[], 30)
            .local(
                3,
                "f",
                BindingSource::ExplicitType {
                    type_name: "Feedback".to_owned(),
                },
                30,
            )
            .site(
                CallSite::new(
                    "close".to_owned(),
                    Some("f".to_owned()),
                    Vec::new(),
                    Some(3),
                    span(31, 31),
                )
                .with_arg_count(0),
            )
            .site(
                CallSite::new(
                    "write".to_owned(),
                    Some("f".to_owned()),
                    Vec::new(),
                    Some(3),
                    span(32, 32),
                )
                .with_arg_count(1),
            )
            .site(
                CallSite::new(
                    "close".to_owned(),
                    Some("f".to_owned()),
                    Vec::new(),
                    Some(3),
                    span(33, 33),
                )
                .with_arg_count(0)
                .with_non_virtual(true),
            )
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides"],
        },
    );
    let at = |line: u32| -> Vec<(String, Option<PossibleReason>)> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line && edge.dispatch == DispatchKind::DynamicDispatch)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].qualified_name.clone(),
                    edge.possible,
                )
            })
            .collect()
    };
    assert_eq!(at(31), vec![("a/F.java::Mem.close".to_owned(), None)]);
    assert_eq!(
        at(32),
        vec![(
            "a/F.java::Mem.write".to_owned(),
            Some(PossibleReason::AmbiguousOverload)
        )]
    );
    assert_eq!(calls_at(&index, &out, 33), Vec::<String>::new());
    assert!(override_edges(&index, &out).contains(&(
        "a/F.java::Mem.close".to_owned(),
        "a/F.java::Deep.close".to_owned(),
        true
    )));
}

#[test]
fn a_statically_bound_call_reaches_no_override() {
    // `Sub.step` calls `super.step()`: only `Base.step` runs, not `Sub.step` itself.
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(strukt("Base", Vec::new(), 1))
            .ty(strukt("Sub", vec![anon("Base")], 20))
            .func_with(method_with_params("Base", "step", 0, 2))
            .func_with(method_with_params("Sub", "step", 0, 21))
            .local(
                1,
                "Base",
                BindingSource::ExplicitType {
                    type_name: "Base".to_owned(),
                },
                22,
            )
            .site(
                CallSite::new(
                    "step".to_owned(),
                    Some("Base".to_owned()),
                    Vec::new(),
                    Some(1),
                    span(22, 22),
                )
                .with_non_virtual(true),
            )
            .call(1, Some("Base"), "step", 23)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides"],
        },
    );
    // Both calls bind to `Base.step`, which reaches `Sub.step` only by an override edge; the
    // `super.step()` call is marked statically bound.
    assert_eq!(calls_at(&index, &out, 22), vec!["a/A.java::Base.step"]);
    assert!(
        out.edges
            .iter()
            .any(|edge| edge.line == 22 && edge.dispatch == DispatchKind::NonVirtual)
    );
    assert!(
        out.edges
            .iter()
            .any(|edge| edge.line == 23 && edge.dispatch == DispatchKind::Direct)
    );
    assert_eq!(calls_at(&index, &out, 23), vec!["a/A.java::Base.step"]);
    assert_eq!(
        override_edges(&index, &out),
        vec![(
            "a/A.java::Base.step".to_owned(),
            "a/A.java::Sub.step".to_owned(),
            true
        )]
    );
    // The virtual call at line 23 may run `Sub.step` again: a cycle.
    let lang = || TestLang {
        id: "java",
        hooks: &["overrides"],
    };
    let cyclic = condense_to_dag(&index, resolve_with(&index, lang()));
    let members: Vec<usize> = cyclic.nodes.iter().map(|node| node.members.len()).collect();
    assert_eq!(members, vec![2], "{:?}", cyclic.nodes);
    // The `super.step()` call and the override edge are no cycle: the two stay apart, and
    // `Base.step` sits above `Sub.step` through the override edge.
    let mut static_only = out;
    static_only.edges.retain(|edge| edge.line != 23);
    let dag = condense_to_dag(&index, static_only);
    assert!(
        dag.nodes.iter().all(|node| node.members.len() <= 1),
        "{:?}",
        dag.nodes
    );
    let layer = |id: &str| {
        dag.nodes
            .iter()
            .find(|node| node.id == id)
            .map(|node| node.topo_layer)
    };
    assert!(layer("a/A.java::Base.step") > layer("a/A.java::Sub.step"));
}

#[test]
fn a_call_through_one_of_several_function_value_bindings_is_possible() {
    // `hash = md5` / `hash = sha1` in branches, then `hash()`: either may run.
    let index = ws(vec![
        Src::go("p/a.go", "p")
            .func(None, "md5", &[], 1)
            .func(None, "sha1", &[], 2)
            .func(None, "one", &[], 3)
            .func(None, "run", &[], 10)
            .local(
                3,
                "hash",
                BindingSource::FunctionValue {
                    target: "md5".to_owned(),
                },
                11,
            )
            .local(
                3,
                "hash",
                BindingSource::FunctionValue {
                    target: "sha1".to_owned(),
                },
                12,
            )
            .local(
                3,
                "f",
                BindingSource::FunctionValue {
                    target: "one".to_owned(),
                },
                13,
            )
            .call(3, None, "hash", 14)
            .call(3, None, "f", 15)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "go",
            hooks: &[],
        },
    );
    let labels = |line: u32| -> Vec<(String, Option<PossibleReason>)> {
        let mut got: Vec<_> = out
            .edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].qualified_name.clone(),
                    edge.possible,
                )
            })
            .collect();
        got.sort();
        got
    };
    let possible = Some(PossibleReason::ReassignableBinding);
    assert_eq!(
        labels(14),
        vec![
            ("p/a.go::p.md5".to_owned(), possible),
            ("p/a.go::p.sha1".to_owned(), possible)
        ]
    );
    assert_eq!(labels(15), vec![("p/a.go::p.one".to_owned(), None)]);
}

#[test]
fn a_binding_the_adapter_declares_possible_carries_its_reason() {
    let index = ws(vec![
        Src::go("p/a.go", "p")
            .func(None, "command", &[], 1)
            .func(None, "other", &[], 2)
            .func(None, "run", &[], 10)
            .local(
                2,
                "cmd",
                BindingSource::FunctionValue {
                    target: "command".to_owned(),
                },
                11,
            )
            .possible(PossibleReason::DecoratorWrapped)
            .local(
                2,
                "cmd",
                BindingSource::FunctionValue {
                    target: "other".to_owned(),
                },
                12,
            )
            .call(2, None, "cmd", 14)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "go",
            hooks: &[],
        },
    );
    let mut got: Vec<(String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    got.sort();
    let wrapped = Some(PossibleReason::DecoratorWrapped);
    assert_eq!(
        got,
        vec![
            ("p/a.go::p.command".to_owned(), wrapped),
            (
                "p/a.go::p.other".to_owned(),
                Some(PossibleReason::ReassignableBinding)
            )
        ]
    );
}

/// The callables from which `target` is reachable, by every edge kind, sorted.
fn reaching(index: &Workspace, out: &ResolutionOutput, target: &str) -> Vec<String> {
    let name = |id: CallableId| index.callables[id.idx()].qualified_name.clone();
    let mut seen: Vec<String> = Vec::new();
    let mut todo = vec![target.to_owned()];
    while let Some(at) = todo.pop() {
        for edge in &out.edges {
            let from = name(edge.from);
            if name(edge.to) == at && !seen.contains(&from) && from != target {
                seen.push(from.clone());
                todo.push(from);
            }
        }
    }
    seen.sort();
    seen
}

#[test]
fn dispatch_through_an_interface_and_abstract_class_chains_override_edges() {
    // `interface I { void run(); }`, `abstract class B implements I { void run() {..} }`,
    // `class C extends B { void run() {..} }`, `class D implements I { void run() {..} }`.
    let typ = |name: &str| BindingSource::ExplicitType {
        type_name: name.to_owned(),
    };
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(iface("I", Vec::new(), &[], 1))
            .ty(strukt("B", vec![anon("I")], 10))
            .ty(strukt("C", vec![anon("B")], 20))
            .ty(strukt("D", vec![anon("I")], 30))
            .ty(strukt("User", Vec::new(), 40))
            .func_with(method_with_params("I", "run", 0, 2).with_body(false))
            .func_with(method_with_params("B", "run", 0, 11))
            .func_with(method_with_params("C", "run", 0, 21))
            .func_with(method_with_params("D", "run", 0, 31))
            .func(Some("User"), "viaI", &[], 41)
            .local(4, "i", typ("I"), 41)
            .call(4, Some("i"), "run", 42)
            .func(Some("User"), "viaB", &[], 43)
            .local(5, "b", typ("B"), 43)
            .call(5, Some("b"), "run", 44)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides", "nominal"],
        },
    );
    // Each caller has one edge, to the declaration its receiver's static type names.
    assert_eq!(calls_at(&index, &out, 42), vec!["a/A.java::I.run"]);
    assert_eq!(calls_at(&index, &out, 44), vec!["a/A.java::B.run"]);
    // `C.run` is reached through `B.run`, not straight from `I.run`.
    let certain =
        |from: &str, to: &str| (format!("a/A.java::{from}"), format!("a/A.java::{to}"), true);
    assert_eq!(
        override_edges(&index, &out),
        vec![
            certain("B.run", "C.run"),
            certain("I.run", "B.run"),
            certain("I.run", "D.run")
        ]
    );
    // Reverse reachability from an implementation still finds every caller that may run it.
    assert_eq!(
        reaching(&index, &out, "a/A.java::C.run"),
        vec![
            "a/A.java::B.run",
            "a/A.java::I.run",
            "a/A.java::User.viaB",
            "a/A.java::User.viaI"
        ]
    );
    assert_eq!(
        reaching(&index, &out, "a/A.java::D.run"),
        vec!["a/A.java::I.run", "a/A.java::User.viaI"]
    );
    let dag = condense_to_dag(&index, out);
    let kind = |id: &str| {
        dag.nodes
            .iter()
            .find(|node| node.id == id)
            .map(|node| node.kind)
    };
    assert_eq!(kind("a/A.java::I.run"), Some(DagNodeKind::Declaration));
    assert!(
        dag.edges
            .iter()
            .any(|edge| edge.from == "a/A.java::I.run" && edge.dispatch == DispatchKind::Override)
    );
}

#[test]
fn a_trait_default_method_reaches_its_overrides_through_override_edges() {
    // `trait T { fn req(&self); fn def(&self) { self.req() } }`; `S` overrides both, `U`
    // keeps the default.
    let typ = |name: &str| BindingSource::ExplicitType {
        type_name: name.to_owned(),
    };
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(iface("T", Vec::new(), &[], 1))
            .ty(strukt("S", vec![anon("T")], 10))
            .ty(strukt("U", vec![anon("T")], 20))
            .func_with(method_with_params("T", "req", 0, 2).with_body(false))
            .func_with(method_with_params("T", "def", 0, 3))
            .func_with(method_with_params("S", "req", 0, 11))
            .func_with(method_with_params("S", "def", 0, 12))
            .func_with(method_with_params("U", "req", 0, 21))
            .func(None, "use_t", &[], 30)
            .local(5, "t", typ("T"), 30)
            .call(5, Some("t"), "def", 31)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["nominal"],
        },
    );
    assert_eq!(calls_at(&index, &out, 31), vec!["src/lib.rs::T.def"]);
    let certain = |from: &str, to: &str| {
        (
            format!("src/lib.rs::{from}"),
            format!("src/lib.rs::{to}"),
            true,
        )
    };
    assert_eq!(
        override_edges(&index, &out),
        vec![
            certain("T.def", "S.def"),
            certain("T.req", "S.req"),
            certain("T.req", "U.req")
        ]
    );
    assert_eq!(
        reaching(&index, &out, "src/lib.rs::S.def"),
        vec!["src/lib.rs::T.def", "src/lib.rs::use_t"]
    );
}

#[test]
fn a_trait_method_over_a_marked_type_parameter_reaches_every_implementation() {
    // `trait Parser<Input> { fn process(&mut self, input: Input); }`: the adapter marks the
    // parameter `Input#generic`; implementations take a bound (`I: Input` -> `Input`) or
    // their own parameter (`I#generic`).
    let with_param = |owner: &str, ty: &str, line: u32| {
        let mut method = method_with_params(owner, "process", 1, line);
        method.params = vec![Param::new(Some("i".to_owned()), ty.to_owned())];
        method
    };
    let mut parser = iface("Parser", Vec::new(), &[], 1);
    parser.type_params = vec!["Input".to_owned()];
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(parser)
            .ty(strukt("Tag", vec![anon("Parser")], 10))
            .ty(strukt("Map", vec![anon("Parser")], 20))
            .func_with(with_param("Parser", "Input#generic", 2).with_body(false))
            .func_with(with_param("Tag", "Input", 11))
            .func_with(with_param("Map", "I#generic", 21))
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["nominal"],
        },
    );
    let certain = |to: &str| {
        (
            "src/lib.rs::Parser.process".to_owned(),
            format!("src/lib.rs::{to}"),
            true,
        )
    };
    assert_eq!(
        override_edges(&index, &out),
        vec![certain("Map.process"), certain("Tag.process")]
    );
}

#[test]
fn a_trait_implemented_on_a_foreign_type_dispatches_to_that_impl() {
    // `trait Offset { fn offset(&self); }`, `impl Offset for str { fn offset(&self) {} }` and
    // `impl Other for str { fn offset(&self) {} }`: only the first implements Offset.offset.
    let foreign = |implements: &str, line: u32| {
        method_with_params("str", "offset", 0, line).with_implements(Some(implements.to_owned()))
    };
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(iface("Offset", Vec::new(), &[], 1))
            .ty(iface("Other", Vec::new(), &[], 30))
            .func_with(method_with_params("Offset", "offset", 0, 2).with_body(false))
            .func_with(foreign("Offset", 10))
            .func_with(foreign("Other", 20))
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["nominal"],
        },
    );
    let at_line = |line: u32| -> String {
        index
            .callables
            .iter()
            .find(|callable| callable.span.start_line == line)
            .map_or_else(String::new, |callable| callable.qualified_name.clone())
    };
    assert_eq!(
        override_edges(&index, &out),
        vec![(at_line(2), at_line(10), true)]
    );
}

#[test]
fn a_trait_member_dispatches_only_to_the_impl_of_that_trait() {
    // `trait A { fn full(&self); }`, `trait B { fn full(&self); }`, `impl A for S { fn full }`
    // and `impl B for S { fn full }`: each impl's `full` implements its own trait's member.
    let member =
        |owner: &str, line: u32| method_with_params(owner, "full", 0, line).with_body(false);
    let implementation = |implements: &str, line: u32| {
        method_with_params("S", "full", 0, line).with_implements(Some(implements.to_owned()))
    };
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(iface("A", Vec::new(), &[], 1))
            .ty(iface("B", Vec::new(), &[], 4))
            .ty(strukt("S", vec![anon("A"), anon("B")], 7))
            .func_with(member("A", 2))
            .func_with(member("B", 5))
            .func_with(implementation("A", 10))
            .func_with(implementation("B", 20))
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["nominal"],
        },
    );
    let at_line = |line: u32| -> String {
        index
            .callables
            .iter()
            .find(|callable| callable.span.start_line == line)
            .map_or_else(String::new, |callable| callable.qualified_name.clone())
    };
    assert_eq!(
        override_edges(&index, &out),
        vec![
            (at_line(2), at_line(10), true),
            (at_line(5), at_line(20), true)
        ]
    );
}

#[test]
fn a_call_no_bound_declares_reaches_only_trait_members_and_is_possible() {
    // `trait Buf {}`, `trait Other {}`, `impl Chain { fn into_inner }` (inherent),
    // `impl Other for Limit { fn into_inner }`, then `fn run<B: Buf>(b: B) { b.into_inner() }`:
    // `Buf` declares no `into_inner`, so only an unrecorded bound (`B: Buf + Other`) could
    // supply it. Chain's inherent method never runs through `B`.
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(iface("Buf", Vec::new(), &[], 1))
            .ty(iface("Other", Vec::new(), &[], 3))
            .ty(strukt("Chain", vec![anon("Buf")], 5))
            .ty(strukt("Limit", vec![anon("Buf"), anon("Other")], 7))
            .func_with(method_with_params("Chain", "into_inner", 0, 10))
            .func_with(
                method_with_params("Limit", "into_inner", 0, 12)
                    .with_implements(Some("Other".to_owned())),
            )
            .func(None, "run", &[], 20)
            .local(
                2,
                "b",
                BindingSource::ExplicitType {
                    type_name: "Buf".to_owned(),
                },
                20,
            )
            .call(2, Some("b"), "into_inner", 21)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let from_run = |hooks: &'static [&'static str]| -> Vec<(String, Option<PossibleReason>)> {
        let out = resolve_with(&index, TestLang { id: "rust", hooks });
        let mut edges: Vec<_> = out
            .edges
            .iter()
            .filter(|edge| edge.line == 21)
            .map(|edge| {
                let to = index
                    .callables
                    .get(edge.to.idx())
                    .map_or_else(String::new, |callable| callable.qualified_name.clone());
                (to, edge.possible)
            })
            .collect();
        edges.sort();
        edges
    };
    let possible = Some(PossibleReason::DispatchNoEvidence);
    assert_eq!(
        from_run(&["nominal", "record_implements"]),
        vec![("src/lib.rs::Limit.into_inner".to_owned(), possible)]
    );
    // Where an interface has members it does not list (Java's implicit `equals`), the
    // implementers' evidence labels the edges.
    assert_eq!(
        from_run(&["nominal"]),
        vec![
            ("src/lib.rs::Chain.into_inner".to_owned(), None),
            ("src/lib.rs::Limit.into_inner".to_owned(), None),
        ]
    );
}

#[test]
fn a_call_another_recorded_bound_declares_dispatches_through_that_bound() {
    // `trait Read {}`, `trait Write { fn is_write_vectored }`, `impl Write for Rewind`,
    // `impl Read for Rewind`, then `fn new<T: Read + Write>(io: T) { io.is_write_vectored() }`:
    // `io` is typed by its first bound `Read`, but its bounds name `Write`, which declares
    // the method, so the call dispatches through `Write` as on any `Write` receiver.
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(iface("Read", Vec::new(), &[], 1))
            .ty(iface("Write", vec![sig("is_write_vectored")], &[], 3))
            .func_with(method_with_params("Write", "is_write_vectored", 0, 4))
            .ty(strukt("Rewind", vec![anon("Read"), anon("Write")], 5))
            .func_with(
                method_with_params("Rewind", "is_write_vectored", 0, 7)
                    .with_implements(Some("Write".to_owned())),
            )
            .func(None, "new", &[], 20)
            .local(
                2,
                "io",
                BindingSource::ExplicitType {
                    type_name: "Read".to_owned(),
                },
                20,
            )
            .bounds(&["Read", "Write"])
            .call(2, Some("io"), "is_write_vectored", 21)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["nominal", "record_implements"],
        },
    );
    let mut got: Vec<_> = out
        .edges
        .iter()
        .filter(|edge| edge.line == 21)
        .filter_map(|edge| {
            let callable = index.callables.get(edge.to.idx())?;
            Some((callable.qualified_name.clone(), edge.possible))
        })
        .collect();
    got.sort();
    assert!(
        got.contains(&("src/lib.rs::Rewind.is_write_vectored".to_owned(), None)),
        "{got:?}"
    );
    assert!(
        got.iter().all(|(_, possible)| possible.is_none()),
        "{got:?}"
    );
}

#[test]
fn a_bound_declaring_the_method_owns_it_over_the_first_bounds_external_supertrait() {
    // `trait Input: Clone`, `trait Compare<T> { fn compare }`, then
    // `fn tag<I: Input + Compare<u8>>(i: I) { i.compare(1) }`. `i` is typed by `Input`, whose
    // only supertrait is the external `Clone`; the recorded bound `Compare` declares
    // `compare`, so the call is `Compare::compare`, not an external `Clone.compare`.
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(iface("Input", Vec::new(), &["Clone"], 1))
            .ty(iface("Compare", vec![sig("compare")], &[], 3))
            .func_with(method_with_params("Compare", "compare", 1, 4).with_body(false))
            .func(None, "tag", &[], 20)
            .local(
                1,
                "i",
                BindingSource::ExplicitType {
                    type_name: "Input".to_owned(),
                },
                20,
            )
            .bounds(&["Input", "Compare"])
            .call(1, Some("i"), "compare", 21)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["nominal", "record_implements"],
        },
    );
    assert_eq!(calls_at(&index, &out, 21), ["src/lib.rs::Compare.compare"]);
    assert!(
        out.edges
            .iter()
            .all(|edge| edge.line != 21 || edge.possible.is_none())
    );
    assert!(out.externals.is_empty(), "{:?}", out.externals);
}

#[test]
fn a_private_use_binds_only_for_its_module_and_the_modules_nested_in_it() {
    // src/lib.rs `pub use self::internal::*; pub use self::traits::*;` where traits.rs
    // has a private `use crate::internal::Needed;` and src/other.rs a private
    // `use crate::alt::Needed;`: `crate::Needed` is internal.rs's alone. src/traits/sub.rs
    // (nested in traits) sees traits.rs's private `use crate::alt::Needed` as `super::Needed`.
    let index = ws(vec![
        Src::new("src/internal.rs", "rust", None)
            .ty(strukt("Needed", Vec::new(), 1))
            .done(),
        Src::new("src/alt.rs", "rust", None)
            .ty(strukt("Needed", Vec::new(), 1))
            .done(),
        Src::new("src/traits.rs", "rust", None)
            .import("src/internal.rs", Some("Needed"), None)
            .private()
            .done(),
        Src::new("src/other.rs", "rust", None)
            .import("src/alt.rs", Some("Needed"), None)
            .private()
            .done(),
        Src::new("src/lib.rs", "rust", None)
            .glob_import("src/internal.rs")
            .glob_import("src/traits.rs")
            .glob_import("src/other.rs")
            .done(),
        Src::new("src/user.rs", "rust", None)
            .import("src/lib.rs", Some("Needed"), None)
            .done(),
        Src::new("examples/away.rs", "rust", None)
            .import("src/other.rs", Some("Needed"), None)
            .done(),
        Src::new("src/other/sub.rs", "rust", None)
            .import("src/other.rs", Some("Needed"), None)
            .done(),
    ]);
    let file = |path: &str| {
        let at = index
            .files
            .iter()
            .position(|file| file.rel_path == path)
            .expect("file is indexed");
        FileId(u32::try_from(at).unwrap_or_default())
    };
    let files_of = |from: &str| -> Vec<FileId> {
        let TypeLookup::Found(ids) = index.lookup_type(file(from), "Needed") else {
            return Vec::new();
        };
        ids.iter().map(|id| index.types[id.idx()].file_id).collect()
    };
    assert_eq!(files_of("src/user.rs"), vec![file("src/internal.rs")]);
    assert_eq!(files_of("examples/away.rs"), Vec::<FileId>::new());
    assert_eq!(files_of("src/other/sub.rs"), vec![file("src/alt.rs")]);
}

#[test]
fn a_go_interface_declaration_dispatches_certainly_only_to_evidenced_implementers() {
    let mut src = Src::go("a/a.go", "a")
        .ty(iface("Runner", vec![sig("Run")], &[], 1))
        .func_with(method_with_params("Runner", "Run", 0, 2).with_body(false))
        .ty(strukt("Fast", Vec::new(), 4))
        .func(Some("Fast"), "Run", &[], 5)
        .ty(strukt("Slow", Vec::new(), 8))
        .func(Some("Slow"), "Run", &[], 9)
        .func(None, "use", &[], 20)
        .local(
            3,
            "r",
            BindingSource::ExplicitType {
                type_name: "Runner".to_owned(),
            },
            20,
        )
        .call(3, Some("r"), "Run", 21);
    // `var _ Runner = (*Fast)(nil)`
    src.hir.implementations.push(ImplementsEvidence::new(
        "*Fast".to_owned(),
        "Runner".to_owned(),
    ));
    let index = ws(vec![src.done()]);
    let out = resolve(&index);
    assert_eq!(calls_at(&index, &out, 21), vec!["a/a.go::Runner.Run"]);
    assert_eq!(
        override_edges(&index, &out),
        vec![
            (
                "a/a.go::Runner.Run".to_owned(),
                "a/a.go::Fast.Run".to_owned(),
                true
            ),
            (
                "a/a.go::Runner.Run".to_owned(),
                "a/a.go::Slow.Run".to_owned(),
                false
            )
        ]
    );
    assert_eq!(
        reaching(&index, &out, "a/a.go::Slow.Run"),
        vec!["a/a.go::Runner.Run", "a/a.go::a.use"]
    );
}

#[test]
fn a_python_protocol_method_dispatches_to_its_implementations() {
    // `class Sized(Protocol): def size(self): ...`; `Box(Sized)` subclasses it, `Loose` only
    // matches its shape.
    let index = ws(vec![
        Src::new("a/m.py", "python", None)
            .ty(iface("Sized", vec![sig("size")], &[], 1))
            .func_with(method_with_params("Sized", "size", 0, 2).with_body(false))
            .ty(strukt("Box", vec![anon("Sized")], 10))
            .func(Some("Box"), "size", &[], 11)
            .ty(strukt("Loose", Vec::new(), 20))
            .func(Some("Loose"), "size", &[], 21)
            .func(None, "measure", &[], 30)
            .local(
                3,
                "s",
                BindingSource::ExplicitType {
                    type_name: "Sized".to_owned(),
                },
                30,
            )
            .call(3, Some("s"), "size", 31)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &["overrides"],
        },
    );
    assert_eq!(calls_at(&index, &out, 31), vec!["a/m.py::Sized.size"]);
    assert_eq!(
        override_edges(&index, &out),
        vec![
            (
                "a/m.py::Sized.size".to_owned(),
                "a/m.py::Box.size".to_owned(),
                true
            ),
            (
                "a/m.py::Sized.size".to_owned(),
                "a/m.py::Loose.size".to_owned(),
                false
            )
        ]
    );
}

#[test]
fn recursion_through_an_interface_declaration_is_one_scc() {
    // `Tree.walk` calls `n.walk()` on a `Node`, which `Tree` implements: a real recursion.
    let typ = |name: &str| BindingSource::ExplicitType {
        type_name: name.to_owned(),
    };
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(iface("Node", Vec::new(), &[], 1))
            .ty(strukt("Tree", vec![anon("Node")], 10))
            .func_with(method_with_params("Node", "walk", 0, 2).with_body(false))
            .func_with(method_with_params("Tree", "walk", 0, 11))
            .local(1, "n", typ("Node"), 11)
            .call(1, Some("n"), "walk", 12)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides", "nominal"],
        },
    );
    let dag = condense_to_dag(&index, out);
    let members: Vec<usize> = dag.nodes.iter().map(|node| node.members.len()).collect();
    assert_eq!(members, vec![2], "{:?}", dag.nodes);
}

#[test]
fn a_call_on_a_trait_binds_to_its_member_not_the_blanket_impl() {
    // `trait Matcher { fn find(&self) {..} }`, `impl<M: Matcher> Matcher for &M { fn find }`
    // (owned by `Matcher`, outside the trait), and `impl Matcher for Re { fn find }`.
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(iface("Matcher", Vec::new(), &[], 1))
            .ty(strukt("Re", vec![anon("Matcher")], 20))
            .func_with(method_with_params("Matcher", "find", 0, 2))
            .func_with(method_with_params("Matcher", "find", 0, 10))
            .func_with(method_with_params("Re", "find", 0, 21))
            .func(None, "search", &[], 30)
            .local(
                3,
                "m",
                BindingSource::ExplicitType {
                    type_name: "Matcher".to_owned(),
                },
                30,
            )
            .call(3, Some("m"), "find", 31)
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["nominal"],
        },
    );
    let at = |line: u32| -> Vec<u32> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line && edge.dispatch != DispatchKind::Override)
            .map(|edge| index.callables[edge.to.idx()].span.start_line)
            .collect()
    };
    assert_eq!(at(31), vec![2]);
    assert!(
        out.edges.iter().all(|edge| edge.possible.is_none()),
        "{:?}",
        out.edges
    );
    let mut overrides: Vec<(u32, u32)> = out
        .edges
        .iter()
        .filter(|edge| edge.dispatch == DispatchKind::Override)
        .map(|edge| {
            (
                index.callables[edge.from.idx()].span.start_line,
                index.callables[edge.to.idx()].span.start_line,
            )
        })
        .collect();
    overrides.sort_unstable();
    assert_eq!(overrides, vec![(2, 10), (2, 21)]);
}

#[test]
fn without_overloading_an_override_matches_by_name_alone() {
    // `class Base: def run(self)`; `class Sub(Base): def run(self, a)` overrides it in Python,
    // but not in a language with overloading.
    let build = |overloading: bool| {
        ws(vec![
            Src::new("a/m.py", "python", None)
                .ty(strukt("Base", Vec::new(), 1))
                .func_with(method_with_params("Base", "run", 0, 2))
                .ty(strukt("Sub", vec![anon("Base")], 10))
                .func_with(method_with_params("Sub", "run", 1, 11))
                .func(None, "go", &[], 30)
                .local(
                    2,
                    "b",
                    BindingSource::ExplicitType {
                        type_name: "Base".to_owned(),
                    },
                    30,
                )
                .call(2, Some("b"), "run", 31)
                .done()
                .with_overloading(overloading),
        ])
    };
    let lang = || TestLang {
        id: "python",
        hooks: &["overrides"],
    };
    let by_name = build(false);
    let out = resolve_with(&by_name, lang());
    assert_eq!(calls_at(&by_name, &out, 31), vec!["a/m.py::Base.run"]);
    assert_eq!(
        override_edges(&by_name, &out),
        vec![(
            "a/m.py::Base.run".to_owned(),
            "a/m.py::Sub.run".to_owned(),
            true
        )]
    );
    let by_signature = build(true);
    let overloaded = resolve_with(&by_signature, lang());
    assert_eq!(override_edges(&by_signature, &overloaded), Vec::new());
}

#[test]
fn a_call_on_a_subclass_reaches_only_overrides_below_it() {
    // `Base.m`; `Mid extends Base` (no `m`); `Left extends Mid { m }`; `Deep extends Left
    // { m }`; the sibling `Right extends Base { m }`; `Solo extends Base` (no subclasses).
    let explicit = |type_name: &str| BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    };
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(strukt("Base", Vec::new(), 1))
            .func_with(method_with_params("Base", "m", 0, 2))
            .ty(strukt("Mid", vec![anon("Base")], 10))
            .ty(strukt("Left", vec![anon("Mid")], 20))
            .func_with(method_with_params("Left", "m", 0, 21))
            .ty(strukt("Deep", vec![anon("Left")], 25))
            .func_with(method_with_params("Deep", "m", 0, 26))
            .ty(strukt("Right", vec![anon("Base")], 30))
            .func_with(method_with_params("Right", "m", 0, 31))
            .ty(strukt("Solo", vec![anon("Base")], 40))
            .ty(strukt("User", Vec::new(), 49))
            .func(Some("User"), "go", &[], 50)
            .local(4, "x", explicit("Mid"), 50)
            .local(4, "s", explicit("Solo"), 50)
            .local(4, "b", explicit("Base"), 50)
            .call(4, Some("x"), "m", 52)
            .call(4, Some("s"), "m", 53)
            .call(4, Some("b"), "m", 54)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides"],
        },
    );
    let at = |line: u32| -> Vec<(DispatchKind, u32, bool)> {
        let mut found: Vec<(DispatchKind, u32, bool)> = out
            .edges
            .iter()
            .filter(|edge| edge.line == line && edge.dispatch != DispatchKind::Override)
            .map(|edge| {
                (
                    edge.dispatch,
                    index.callables[edge.to.idx()].span.start_line,
                    edge.possible.is_none(),
                )
            })
            .collect();
        found.sort_unstable_by_key(|(_, to, _)| *to);
        found
    };
    // `Mid` runs `Base.m` itself or an override below it, never `Right.m`. The inherited
    // body is bound as is (`non_virtual`: its own override edges, which reach `Right.m`, are
    // not followed); `Left.m` runs by dispatch on the value's runtime class.
    assert_eq!(
        at(52),
        vec![
            (DispatchKind::NonVirtual, 2, true),
            (DispatchKind::DynamicDispatch, 21, true)
        ]
    );
    // Nothing below `Solo` overrides `m`: the call runs `Base.m` only.
    assert_eq!(at(53), vec![(DispatchKind::NonVirtual, 2, true)]);
    // On `Base` itself the call dispatches through `Base.m`'s override edges.
    assert_eq!(at(54), vec![(DispatchKind::Direct, 2, true)]);
    let lines = |name: &str| -> u32 {
        index
            .callables
            .iter()
            .find(|callable| callable.qualified_name == name)
            .map_or(0, |callable| callable.span.start_line)
    };
    let mut overrides: Vec<(u32, u32)> = override_edges(&index, &out)
        .into_iter()
        .map(|(from, to, _)| (lines(&from), lines(&to)))
        .collect();
    overrides.sort_unstable();
    assert_eq!(overrides, vec![(2, 21), (2, 31), (21, 26)]);
}

#[test]
fn a_narrowed_call_reaches_only_overrides_of_the_overload_it_selects() {
    // `interface Cache { void clear(); void clear(int a); }`; `interface Loading extends Cache`;
    // `class Impl implements Loading` implements both. `loading.clear()` runs `Impl.clear()`.
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(iface("Cache", Vec::new(), &[], 1))
            .func_with(method_with_params("Cache", "clear", 0, 2).with_body(false))
            .func_with(method_with_params("Cache", "clear", 1, 5).with_body(false))
            .ty(iface("Loading", Vec::new(), &["Cache"], 10))
            .ty(strukt("Impl", vec![anon("Loading")], 20))
            .func_with(method_with_params("Impl", "clear", 0, 21))
            .func_with(method_with_params("Impl", "clear", 1, 25))
            .ty(strukt("User", Vec::new(), 49))
            .func(Some("User"), "go", &[], 50)
            .local(
                4,
                "loading",
                BindingSource::ExplicitType {
                    type_name: "Loading".to_owned(),
                },
                50,
            )
            .site(
                CallSite::new(
                    "clear".to_owned(),
                    Some("loading".to_owned()),
                    Vec::new(),
                    Some(4),
                    span(52, 52),
                )
                .with_arg_count(0),
            )
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides"],
        },
    );
    let lines: Vec<u32> = out
        .edges
        .iter()
        .filter(|edge| edge.line == 52)
        .map(|edge| index.callables[edge.to.idx()].span.start_line)
        .collect();
    assert_eq!(lines, vec![21]);
}

#[test]
fn a_call_on_a_subinterface_dispatches_only_to_its_implementations() {
    // `trait Consumer { fn full(&self) -> bool; }`; `trait Unindexed: Consumer`; `Left` and
    // `Right` implement both, `Only` implements `Consumer` alone. `c.full()` on `c: Unindexed`
    // dispatches to `Left.full` and `Right.full`; `c` is never an `Only`.
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(iface("Consumer", Vec::new(), &[], 1))
            .func_with(method_with_params("Consumer", "full", 0, 2).with_body(false))
            .ty(iface("Unindexed", Vec::new(), &["Consumer"], 10))
            .ty(strukt("Left", vec![anon("Unindexed")], 20))
            .func_with(method_with_params("Left", "full", 0, 21))
            .ty(strukt("Right", vec![anon("Unindexed")], 30))
            .func_with(method_with_params("Right", "full", 0, 31))
            .ty(strukt("Only", vec![anon("Consumer")], 40))
            .func_with(method_with_params("Only", "full", 0, 41))
            .ty(strukt("User", Vec::new(), 49))
            .func(Some("User"), "go", &[], 50)
            .local(
                4,
                "c",
                BindingSource::ExplicitType {
                    type_name: "Unindexed".to_owned(),
                },
                50,
            )
            .site(
                CallSite::new(
                    "full".to_owned(),
                    Some("c".to_owned()),
                    Vec::new(),
                    Some(4),
                    span(52, 52),
                )
                .with_arg_count(0),
            )
            .done()
            .with_subtyping(Subtyping::Nominal),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides"],
        },
    );
    let calls: Vec<(u32, DispatchKind)> = out
        .edges
        .iter()
        .filter(|edge| edge.line == 52)
        .map(|edge| {
            (
                index.callables[edge.to.idx()].span.start_line,
                edge.dispatch,
            )
        })
        .collect();
    assert_eq!(
        calls,
        vec![
            (21, DispatchKind::DynamicDispatch),
            (31, DispatchKind::DynamicDispatch)
        ]
    );
}

#[test]
fn a_call_on_a_union_receiver_possibly_reaches_each_member() {
    // `class A(Base)`, `class B(Base)` and `class C(Base)`; `A` and `B` define `stat`, all
    // inherit `common` from `Base`. On `x: A | B`, `x.stat()` runs either `stat`; on
    // `y: A | C`, only `A.stat` exists; `x.common()` runs `Base.common` whichever `x` holds.
    let explicit = |type_name: &str| BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    };
    let index = ws(vec![
        Src::new("a/m.py", "python", None)
            .ty(strukt("Base", Vec::new(), 1))
            .func(Some("Base"), "common", &[], 2)
            .ty(strukt("A", vec![anon("Base")], 10))
            .func(Some("A"), "stat", &[], 11)
            .ty(strukt("B", vec![anon("Base")], 20))
            .func(Some("B"), "stat", &[], 21)
            .ty(strukt("C", vec![anon("Base")], 30))
            .func(None, "run", &[], 40)
            .local(3, "x", explicit("A | B"), 40)
            .local(3, "y", explicit("Union[A, C]"), 40)
            .call(3, Some("x"), "stat", 41)
            .call(3, Some("y"), "stat", 42)
            .call(3, Some("x"), "common", 43)
            .done(),
    ]);
    let out = resolve(&index);
    let at = |line: u32| -> Vec<(u32, Option<PossibleReason>)> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].span.start_line,
                    edge.possible,
                )
            })
            .collect()
    };
    let union = Some(PossibleReason::UnionMember);
    assert_eq!(at(41), vec![(11, union), (21, union)]);
    assert_eq!(at(42), vec![(11, union)]);
    assert_eq!(at(43), vec![(2, None)]);
    assert_eq!(out.unresolved.len(), 0, "{:?}", out.unresolved);
}

#[test]
fn a_call_through_a_bounded_associated_type_names_the_bound_trait() {
    // `trait OutputMode { type Output: Mode; }` and `trait Loose { type Output: Foreign; }`:
    // `OM::Output::bind()` arrives as `OutputMode.Output#assoc` and calls `Mode::bind`; a
    // bound outside the workspace types nothing.
    let with_assoc = |name: &str, bound: &str, line: u32| {
        TypeDecl::new(
            name.to_owned(),
            TypeKind::Interface,
            Vec::new(),
            vec![field("#assoc.Output", bound)],
            Vec::new(),
            None,
            span(line, line.saturating_add(2)),
        )
    };
    let site = |qualifier: &str, line: u32| {
        CallSite::new(
            "bind".to_owned(),
            Some(qualifier.to_owned()),
            Vec::new(),
            Some(1),
            span(line, line),
        )
        .with_path_qualifier(true)
    };
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .ty(iface("Mode", vec![sig("bind")], &[], 1))
            .func(Some("Mode"), "bind", &[], 2)
            .ty(with_assoc("OutputMode", "Mode", 10))
            .ty(with_assoc("Loose", "Foreign", 15))
            .func(None, "run", &[], 20)
            .site(site("OutputMode.Output#assoc", 21))
            .site(site("Loose.Output#assoc", 22))
            .done(),
    ]);
    let out = resolve(&index);
    let bound: Vec<(u32, String)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                edge.line,
                index.callables[edge.to.idx()].qualified_name.clone(),
            )
        })
        .collect();
    assert_eq!(bound, vec![(21, "src/lib.rs::Mode.bind".to_owned())]);
}

#[test]
fn an_external_union_member_is_a_possible_boundary() {
    // `x: ssl.SSLContext | str` and `y: ssl.SSLContext | A`: `load` crosses into `ssl`
    // only when the value is the context, never for certain; `A.load` is possible too.
    // `z: ssl.SSLContext` alone crosses for certain.
    let explicit = |type_name: &str| BindingSource::ExplicitType {
        type_name: type_name.to_owned(),
    };
    let index = ws(vec![
        Src::new("a/m.py", "python", None)
            .import("ssl", None, None)
            .ty(strukt("A", Vec::new(), 1))
            .func(Some("A"), "load", &[], 2)
            .func(None, "run", &[], 10)
            .local(1, "x", explicit("ssl.SSLContext | str"), 10)
            .local(1, "y", explicit("Union[ssl.SSLContext, A]"), 10)
            .local(1, "z", explicit("ssl.SSLContext"), 10)
            .call(1, Some("x"), "load", 11)
            .call(1, Some("y"), "load", 12)
            .call(1, Some("z"), "load", 13)
            .done(),
    ]);
    let out = resolve(&index);
    let hits: Vec<(u32, &str, Option<PossibleReason>)> = out
        .externals
        .iter()
        .map(|hit| (hit.line, hit.id.as_str(), hit.possible))
        .collect();
    let union = Some(PossibleReason::UnionMember);
    assert_eq!(
        hits,
        vec![
            (11, "ext::ssl.SSLContext.load", union),
            (12, "ext::ssl.SSLContext.load", union),
            (13, "ext::ssl.SSLContext.load", None),
        ]
    );
    let internal: Vec<(u32, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| (edge.line, edge.possible))
        .collect();
    assert_eq!(internal, vec![(12, union)]);
    assert_eq!(out.unresolved.len(), 0, "{:?}", out.unresolved);
}

#[test]
fn recursion_through_a_statically_bound_call_is_one_scc() {
    // `Sub.step` calls `super.step()`; `Base.step` calls `again()`, which calls `sub.step()`
    // on a `Sub`: `Sub.step` recurses through `Base.step`'s body.
    let index = ws(vec![
        Src::new("a/A.java", "java", Some("a"))
            .ty(strukt("Base", Vec::new(), 1))
            .ty(strukt("Sub", vec![anon("Base")], 20))
            .func_with(method_with_params("Base", "step", 0, 2))
            .func_with(method_with_params("Sub", "step", 0, 21))
            .func(None, "again", &[], 40)
            .local(
                1,
                "Base",
                BindingSource::ExplicitType {
                    type_name: "Base".to_owned(),
                },
                22,
            )
            .site(
                CallSite::new(
                    "step".to_owned(),
                    Some("Base".to_owned()),
                    Vec::new(),
                    Some(1),
                    span(22, 22),
                )
                .with_non_virtual(true),
            )
            .call(0, None, "again", 3)
            .local(
                2,
                "sub",
                BindingSource::ExplicitType {
                    type_name: "Sub".to_owned(),
                },
                41,
            )
            .call(2, Some("sub"), "step", 42)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["overrides"],
        },
    );
    assert_eq!(calls_at(&index, &out, 22), vec!["a/A.java::Base.step"]);
    assert_eq!(calls_at(&index, &out, 42), vec!["a/A.java::Sub.step"]);
    let dag = condense_to_dag(&index, out);
    let groups: Vec<Vec<String>> = dag
        .nodes
        .iter()
        .filter(|node| node.members.len() > 1)
        .map(|node| node.members.clone())
        .collect();
    assert_eq!(
        groups,
        vec![vec![
            "a/A.java::Base.step".to_owned(),
            "a/A.java::Sub.step".to_owned(),
            "a/A.java::a.again".to_owned(),
        ]]
    );
}

#[test]
fn a_bare_call_returns_a_free_function_result_and_an_index_reads_the_element() {
    let returned = |expr: &str| BindingSource::CallReturn {
        expr: expr.to_owned(),
        return_index: 0,
    };
    let selected = |expr: &str| BindingSource::FieldAccess {
        expr: expr.to_owned(),
    };
    let index = ws(vec![
        Src::go("s/w.go", "s")
            .ty(strukt("Writer", Vec::new(), 1))
            .ty(strukt("Policy", Vec::new(), 10))
            .ty(strukt("FilterWriter", Vec::new(), 20))
            .ty(strukt("LM", Vec::new(), 30))
            .ty(strukt("It", Vec::new(), 40))
            .ty(strukt(
                "V",
                vec![
                    field("Levels", "[7]LM"),
                    field("M", "map[string]LM"),
                    field("Sub", "[]LM"),
                    field("Errs", "lms"),
                ],
                50,
            ))
            // A named slice indexes as the slice it is defined as.
            .ty(TypeDecl::new(
                "lms".to_owned(),
                TypeKind::Alias,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Some("[]*LM".to_owned()),
                span(56, 56),
            ))
            // `(*Policy).NewWriter` shares the directory, never a bare `NewWriter()`.
            .func(Some("Policy"), "NewWriter", &["FilterWriter"], 60)
            .func(None, "NewWriter", &["*Writer"], 70)
            .func(Some("Writer"), "Close", &[], 80)
            .func(Some("FilterWriter"), "Close", &[], 90)
            .func(Some("LM"), "Iter", &["It"], 100)
            .func(Some("It"), "First", &[], 110)
            .func(None, "use", &[], 200)
            .func(None, "use2", &[], 220)
            .func(Some("V"), "Get", &["It"], 300)
            .func(Some("V"), "All", &["[]LM"], 310)
            .local(
                6,
                "v",
                BindingSource::ExplicitType {
                    type_name: "*V".to_owned(),
                },
                200,
            )
            .local(6, "w", returned("NewWriter()"), 201)
            .call(6, Some("w"), "Close", 202)
            .local(6, "a", returned("v.Levels[l].Iter()"), 203)
            .call(6, Some("a"), "First", 204)
            .local(6, "b", returned("v.M[k].Iter()"), 205)
            .call(6, Some("b"), "First", 206)
            .local(6, "ls", selected("v.Sub"), 207)
            .local(6, "c", returned("ls[0].Iter()"), 207)
            .call(6, Some("c"), "First", 208)
            .local(
                7,
                "v",
                BindingSource::ExplicitType {
                    type_name: "*V".to_owned(),
                },
                220,
            )
            .local(7, "d", returned("v.Errs[0].Iter()"), 221)
            .call(7, Some("d"), "First", 222)
            // `get := v.Get` then `get()` calls the bound method.
            .local(7, "get", selected("v.Get"), 223)
            .local(7, "e", returned("get()"), 223)
            .call(7, Some("e"), "First", 224)
            // `v.All()[0]`: an index into what a method returns.
            .local(7, "f", returned("v.All()[0].Iter()"), 225)
            .call(7, Some("f"), "First", 226)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "go",
            hooks: &["no_implicit_self"],
        },
    );
    assert_eq!(calls_at(&index, &out, 202), vec!["s/w.go::Writer.Close"]);
    for line in [204, 206, 208, 222, 224, 226] {
        assert_eq!(
            calls_at(&index, &out, line),
            vec!["s/w.go::It.First"],
            "line {line}"
        );
    }
}

#[test]
fn a_context_var_get_returns_the_held_type() {
    let returned = |expr: &str| BindingSource::CallReturn {
        expr: expr.to_owned(),
        return_index: 0,
    };
    let index = ws(vec![
        Src::new("pkg/m.py", "python", None)
            .import("contextvars", Some("ContextVar"), None)
            .ty(strukt("A", Vec::new(), 1))
            .func(Some("A"), "m", &[], 2)
            .global(
                "v",
                BindingSource::ExplicitType {
                    type_name: "ContextVar[A]".to_owned(),
                },
            )
            .func(None, "f", &[], 10)
            .call(1, Some("v.get()"), "m", 11)
            .local(1, "ctx", returned("v.get(None)"), 12)
            .call(1, Some("ctx"), "m", 13)
            // `v.get(other)` may return the default instead.
            .local(1, "alt", returned("v.get(other)"), 14)
            .call(1, Some("alt"), "m", 15)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &[],
        },
    );
    let at = |line: u32| {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].qualified_name.clone(),
                    edge.possible,
                )
            })
            .collect::<Vec<_>>()
    };
    let certain = vec![("pkg/m.py::A.m".to_owned(), None)];
    assert_eq!(at(11), certain);
    assert_eq!(at(13), certain);
    assert_eq!(
        at(15),
        vec![(
            "pkg/m.py::A.m".to_owned(),
            Some(PossibleReason::UnionMember)
        )]
    );
}

#[test]
fn a_use_inside_its_own_assignment_reads_the_earlier_binding() {
    let index = ws(vec![
        Src::new("pkg/m.py", "python", None)
            .ty(strukt("A", Vec::new(), 1))
            .func(Some("A"), "conv", &["B"], 2)
            .ty(strukt("B", Vec::new(), 4))
            .func(Some("B"), "conv", &["A"], 5)
            .func(None, "f", &[], 20)
            .local(
                2,
                "x",
                BindingSource::ExplicitType {
                    type_name: "A".to_owned(),
                },
                20,
            )
            // `x = x.conv()`: the receiver is the `A` bound before the statement.
            .local(
                2,
                "x",
                BindingSource::CallReturn {
                    expr: "x.conv()".to_owned(),
                    return_index: 0,
                },
                22,
            )
            .site(CallSite::new(
                "conv".to_owned(),
                Some("x".to_owned()),
                Vec::new(),
                Some(2),
                Span::new(22, 22, 2204, 2212),
            ))
            .call(2, Some("x"), "conv", 23)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &[],
        },
    );
    let at = |line: u32| {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].qualified_name.clone(),
                    edge.possible,
                )
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(at(22), vec![("pkg/m.py::A.conv".to_owned(), None)]);
    assert_eq!(at(23), vec![("pkg/m.py::B.conv".to_owned(), None)]);
}

#[test]
fn a_type_reference_with_several_declarations_is_possible_to_each() {
    let index = ws(vec![
        Src::go("a/value_x.go", "a")
            .ty(strukt("Value", Vec::new(), 1))
            .done(),
        Src::go("a/value_y.go", "a")
            .ty(strukt("Value", Vec::new(), 1))
            .done(),
        Src::go("a/one.go", "a")
            .ty(strukt("One", Vec::new(), 1))
            .done(),
        Src::go("a/use.go", "a")
            .ty(strukt(
                "User",
                vec![field("v", "Value"), field("o", "*One")],
                1,
            ))
            .done(),
    ]);
    let dag = type_dag::build(&index);
    let mut edges: Vec<(String, Option<PossibleReason>)> = dag
        .edges
        .iter()
        .map(|edge| (edge.to.clone(), edge.reason))
        .collect();
    edges.sort();
    // `Value` is declared twice in package `a`: the field may name either, never certainly one.
    assert_eq!(
        edges,
        vec![
            ("a/one.go::a.One".to_owned(), None),
            (
                "a/value_x.go::a.Value".to_owned(),
                Some(PossibleReason::AlternativeDefinition)
            ),
            (
                "a/value_y.go::a.Value".to_owned(),
                Some(PossibleReason::AlternativeDefinition)
            ),
        ]
    );
}

#[test]
fn a_type_redefined_in_functions_binds_the_innermost_declaration() {
    let index = ws(vec![
        Src::new("t.py", "python", None)
            .func(None, "test_a", &[], 10)
            .ty(strukt("C", Vec::new(), 11))
            .func(None, "test_b", &[], 20)
            .ty(strukt("C", Vec::new(), 21))
            .ty(strukt("User", vec![field("c", "C")], 22))
            .ty(strukt("M", Vec::new(), 40))
            .ty(strukt("M", Vec::new(), 50))
            .ty(strukt("Both", vec![field("m", "M")], 60))
            .done(),
    ]);
    let dag = type_dag::build(&index);
    let mut edges: Vec<(String, String, Option<PossibleReason>)> = dag
        .edges
        .iter()
        .map(|edge| (edge.from.clone(), edge.to.clone(), edge.reason))
        .collect();
    edges.sort();
    // `User` sees the `C` of its own function, never `test_a`'s; the two module-level `M`s
    // (an `if`/`else` pair) may each be the one `Both` names.
    assert_eq!(
        edges,
        vec![
            (
                "t.py::Both".to_owned(),
                "t.py::M#40".to_owned(),
                Some(PossibleReason::AlternativeDefinition)
            ),
            (
                "t.py::Both".to_owned(),
                "t.py::M#50".to_owned(),
                Some(PossibleReason::AlternativeDefinition)
            ),
            ("t.py::User".to_owned(), "t.py::C#21".to_owned(), None),
        ]
    );
}

#[test]
fn an_imported_member_type_inherited_from_another_package_is_the_workspace_type() {
    let index = ws(vec![
        Src::new("src/main/java/org/acme/Base.java", "java", None)
            .ty(strukt("org/acme/Base", Vec::new(), 1))
            .ty(strukt("org/acme/Base$Feature", Vec::new(), 5))
            .done(),
        Src::new("src/main/java/org/acme/json/Factory.java", "java", None)
            .import("org.acme.Base", None, Some("org/acme/Base"))
            .ty(strukt(
                "org/acme/json/Factory",
                vec![anon("org/acme/Base")],
                1,
            ))
            .done(),
        Src::new("src/main/java/org/acme/sym/User.java", "java", None)
            .import(
                "org.acme.json.Factory.Feature",
                None,
                Some("org/acme/json/Factory$Feature"),
            )
            .ty(strukt(
                "org/acme/sym/User",
                vec![field("feature", "org/acme/json/Factory$Feature")],
                1,
            ))
            .done(),
    ]);
    // `Factory.Feature` is the member type `Factory` inherits from `Base`, in package
    // `org.acme`, not an external type of package `org.acme.json`.
    assert!(type_edges(&index).contains(&(
        "src/main/java/org/acme/sym/User.java::org/acme/sym/User".to_owned(),
        "src/main/java/org/acme/Base.java::org/acme/Base$Feature".to_owned()
    )));
}

#[test]
fn an_element_accessor_on_a_builtin_collection_reads_its_element_type() {
    let index = ws(vec![
        Src::new("pkg/a.py", "python", None)
            .ty(strukt("A", Vec::new(), 1))
            .func(Some("A"), "run", &[], 2)
            .ty(strukt(
                "Holder",
                vec![
                    field("items", "list[A]"),
                    field("table", "dict[str, A]"),
                    field("waiters", "deque[A]"),
                ],
                5,
            ))
            .func(Some("Holder"), "go", &[], 10)
            .call(1, Some("self.items.pop()"), "run", 11)
            .call(1, Some("self.waiters.popleft()"), "run", 12)
            .call(1, Some("self.table.get(\"k\")"), "run", 13)
            .done(),
    ]);
    let out = resolve(&index);
    let mut lines: Vec<u32> = out
        .edges
        .iter()
        .filter(|edge| {
            index.callables[edge.to.idx()]
                .qualified_name
                .ends_with("A.run")
        })
        .map(|edge| edge.line)
        .collect();
    lines.sort_unstable();
    // `pop`, `popleft` and `get` on a `list`, `deque` and `dict` field read an `A`.
    assert_eq!(lines, vec![11, 12, 13]);
}

#[test]
fn a_rust_value_named_like_an_imported_module_is_not_the_module() {
    let index = ws(vec![
        Src::new("src/lib.rs", "rust", None)
            .import("std", Some("io"), None)
            .import("http_lib::service", Some("service_fn"), None)
            .func(None, "run", &[], 10)
            .call(0, Some("io"), "source", 11)
            .call(0, Some("service_fn"), "service_fn", 12)
            .done(),
    ]);
    let out = resolve(&index);
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert_eq!(ids, vec!["ext::http_lib::service.service_fn"]);
}

#[test]
fn a_rust_local_closure_named_like_an_imported_module_is_not_the_module() {
    let index = ws(vec![
        Src::new("src/util.rs", "rust", None)
            .import("std", Some("fmt"), None)
            .func(None, "run", &[], 10)
            .local(
                0,
                "fmt",
                BindingSource::FunctionValue {
                    target: "<closure>".to_owned(),
                },
                11,
            )
            .call(0, Some("fmt"), "fmt", 12)
            .done(),
    ]);
    let out = resolve(&index);
    let ids: Vec<&str> = out.externals.iter().map(|hit| hit.id.as_str()).collect();
    assert_eq!(ids, Vec::<&str>::new());
}

#[test]
fn a_function_local_import_binds_the_imported_def_over_the_enclosing_one() {
    let index = ws(vec![
        // def get_pager():            (1)  from pkg.impl import get_pager (2); get_pager() (3)
        // def twice():                (11) from pkg.impl import get_pager (12) /
        //                                  from pkg.alt import get_pager (13); get_pager() (14)
        // def other():                (21) get_pager() (22)
        // def late():                 (31) get_pager() (32); from pkg.impl import get_pager (33)
        Src::new("pkg/termui.py", "python", None)
            .import_at("pkg.impl", "get_pager", 2)
            .import_at("pkg.impl", "get_pager", 12)
            .import_at("pkg.alt", "get_pager", 13)
            .import_at("pkg.impl", "get_pager", 33)
            .func(None, "get_pager", &[], 1)
            .call(0, None, "get_pager", 3)
            .func(None, "twice", &[], 11)
            .call(1, None, "get_pager", 14)
            .func(None, "other", &[], 21)
            .call(2, None, "get_pager", 22)
            .func(None, "late", &[], 31)
            .call(3, None, "get_pager", 32)
            .done(),
        Src::new("pkg/impl.py", "python", None)
            .func(None, "get_pager", &[], 1)
            .done(),
        Src::new("pkg/alt.py", "python", None)
            .func(None, "get_pager", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    let mut found: Vec<(String, String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                index.callables[edge.from.idx()].qualified_name.clone(),
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    found.sort();
    let edge = |from: &str, to: &str, possible| (from.to_owned(), to.to_owned(), possible);
    assert_eq!(
        found,
        vec![
            edge("pkg/termui.py::get_pager", "pkg/impl.py::get_pager", None),
            edge("pkg/termui.py::late", "pkg/termui.py::get_pager", None),
            edge("pkg/termui.py::other", "pkg/termui.py::get_pager", None),
            edge(
                "pkg/termui.py::twice",
                "pkg/alt.py::get_pager",
                Some(PossibleReason::AlternativeDefinition)
            ),
            edge(
                "pkg/termui.py::twice",
                "pkg/impl.py::get_pager",
                Some(PossibleReason::AlternativeDefinition)
            ),
        ],
        "{:?}",
        out.unresolved
    );
}

#[test]
fn a_primitive_method_its_trait_impl_delegates_to_shadows_the_impl() {
    // `impl Float for f64 { fn to_bits(self) -> u64 { f64::to_bits(self) } fn exponent(self) }`
    // (src/lexical/num.rs): `f64::to_bits` is the primitive's inherent
    // method, which a method call `f.to_bits()` of a `f64` reaches before the trait's, while
    // `f.exponent()` has no inherent rival and calls the impl.
    let member = |name: &str, line: u32| {
        method_with_params("f64", name, 0, line).with_implements(Some("Float".to_owned()))
    };
    let index = ws(vec![
        Src::new("src/num.rs", "rust", None)
            .import("core::primitive", Some("f64"), None)
            .ty(iface("Float", Vec::new(), &[], 1))
            .func_with(member("to_bits", 10))
            .func_with(member("exponent", 20))
            .func(None, "run", &[], 30)
            .call(0, Some("f64"), "to_bits", 11)
            .local(
                2,
                "f",
                BindingSource::ExplicitType {
                    type_name: "f64".to_owned(),
                },
                30,
            )
            .call(2, Some("f"), "to_bits", 31)
            .call(2, Some("f"), "exponent", 32)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "rust",
            hooks: &["nominal"],
        },
    );
    let at = |line: u32| -> Vec<String> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect()
    };
    assert_eq!(at(31), Vec::<String>::new());
    assert_eq!(at(32), vec!["src/num.rs::f64.exponent"]);
    assert!(
        out.externals
            .iter()
            .any(|hit| hit.line == 31 && hit.target.ends_with("to_bits")),
        "{:?}",
        out.externals
    );
}

#[test]
fn a_function_local_import_binds_no_call_outside_its_function() {
    let index = ws(vec![
        // from pkg.mod import shared  (1, module level)
        // def lazy():  (11) from pkg.impl import helper (12); from pkg.impl import shared (13)
        //              helper() (14); def inner(): (15) helper() (16)
        // def other(): (31) helper() (32); shared() (33)
        Src::new("pkg/termui.py", "python", None)
            .import_at("pkg.mod", "shared", 1)
            .import_at("pkg.impl", "helper", 12)
            .import_at("pkg.impl", "shared", 13)
            .func_with(Callable::new(
                "lazy".to_owned(),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(11, 20),
            ))
            .call(0, None, "helper", 14)
            .func_with(Callable::new(
                "inner".to_owned(),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(15, 16),
            ))
            .call(1, None, "helper", 16)
            .func(None, "other", &[], 31)
            .call(2, None, "helper", 32)
            .call(2, None, "shared", 33)
            .done(),
        Src::new("pkg/impl.py", "python", None)
            .func(None, "helper", &[], 1)
            .func(None, "shared", &[], 11)
            .done(),
        Src::new("pkg/mod.py", "python", None)
            .func(None, "shared", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    let mut found: Vec<(u32, String)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                edge.line,
                index.callables[edge.to.idx()].qualified_name.clone(),
            )
        })
        .collect();
    found.sort();
    // `other`'s `helper()` is bound by no import it sees, and its `shared()` by the
    // module-level one, never by `lazy`'s.
    assert_eq!(
        found,
        vec![
            (14, "pkg/impl.py::helper".to_owned()),
            (16, "pkg/impl.py::helper".to_owned()),
            (33, "pkg/mod.py::shared".to_owned()),
        ],
        "{:?}",
        out.unresolved
    );
    assert!(
        out.unresolved.iter().any(|hit| hit.line == 32),
        "{:?}",
        out.unresolved
    );
}

#[test]
fn a_crate_relative_glob_binds_only_what_its_module_declares() {
    // src/user.rs: `use crate::m::*; use crate::gone::*; use proptest::prelude::*;` then
    // `one_of()` (m.rs declares it, as does x/other.rs), `size_of()` (the std prelude's,
    // src/slice/mod.rs) and `crate::seeded()` (demo/src/sort.rs). A glob rooted at
    // `crate` never names an external module, and a `crate::` path is never an external
    // glob's member.
    let mut user = Src::new("src/user.rs", "rust", None)
        .glob_import("crate::m")
        .glob_import("crate::gone")
        .glob_import("proptest::prelude")
        .func(None, "run", &[], 10)
        .call(0, None, "one_of", 11)
        .call(0, None, "size_of", 12)
        .call(0, None, "crate::seeded", 13)
        .done();
    user.import_candidates = vec![
        vec!["src/m.rs".to_owned()],
        vec!["src/gone.rs".to_owned()],
        Vec::new(),
    ];
    let index = ws(vec![
        user,
        Src::new("src/m.rs", "rust", None)
            .func(None, "one_of", &[], 1)
            .done(),
        Src::new("src/x/other.rs", "rust", None)
            .func(None, "one_of", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    let to: Vec<(u32, String)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                edge.line,
                index.callables[edge.to.idx()].qualified_name.clone(),
            )
        })
        .collect();
    assert_eq!(to, vec![(11, "src/m.rs::one_of".to_owned())]);
    let externals: Vec<(u32, &str)> = out
        .externals
        .iter()
        .map(|hit| (hit.line, hit.target.as_str()))
        .collect();
    assert!(
        externals
            .iter()
            .all(|(line, target)| *line == 12 && target.starts_with("proptest::prelude")),
        "{externals:?}"
    );
}

#[test]
fn a_glob_in_the_callers_body_binds_a_name_another_function_imports() {
    // src/bytes/complete.rs: `escaped_string` (11) imports `one_of` from `crate::m` (12);
    // `unquote` (31) globs `crate::c` (32) and calls `one_of()` (33) and `char('"')` (34),
    // which the adapter's `core::primitive::char` import (for `char::from_u32` paths) never
    // names; `other` (51) sees neither import.
    let mut user = Src::new("src/bytes.rs", "rust", None)
        .import_at("core::primitive", "char", 1)
        .import_at("crate::m", "one_of", 12)
        .glob_import_at("crate::c", 32)
        .func(None, "escaped_string", &[], 11)
        .call(0, None, "one_of", 13)
        .func(None, "unquote", &[], 31)
        .call(1, None, "one_of", 33)
        .call(1, None, "char", 34)
        .func(None, "other", &[], 51)
        .call(2, None, "one_of", 52)
        .done();
    user.import_candidates = vec![
        Vec::new(),
        vec!["src/m.rs".to_owned()],
        vec!["src/c.rs".to_owned()],
    ];
    let index = ws(vec![
        user,
        Src::new("src/m.rs", "rust", None)
            .func(None, "one_of", &[], 1)
            .done(),
        Src::new("src/c.rs", "rust", None)
            .func(None, "one_of", &[], 1)
            .func(None, "char", &[], 11)
            .done(),
        Src::new("src/x/d.rs", "rust", None)
            .func(None, "char", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    let mut found: Vec<(u32, String)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                edge.line,
                index.callables[edge.to.idx()].qualified_name.clone(),
            )
        })
        .collect();
    found.sort();
    assert_eq!(
        found,
        vec![
            (13, "src/m.rs::one_of".to_owned()),
            (33, "src/c.rs::one_of".to_owned()),
            (34, "src/c.rs::char".to_owned()),
        ]
    );
    assert!(out.externals.is_empty(), "{:?}", out.externals.len());
    assert!(out.unresolved.iter().any(|miss| miss.line == 52));
}

#[test]
fn a_workspace_glob_binds_a_name_ahead_of_the_unique_name_guess() {
    // src/vec.rs `use crate::iter::plumbing::*` and `bridge(self, consumer)`:
    // the glob's module declares the workspace's only `bridge` (plumbing/mod.rs:346), so the
    // glob binds it (certain), not the workspace-unique name fallback (possible).
    let mut user = Src::new("src/vec.rs", "rust", None)
        .glob_import_at("crate::iter::plumbing", 1)
        .func(None, "drive", &[], 11)
        .call(0, None, "bridge", 12)
        .done();
    user.import_candidates = vec![vec!["src/iter/plumbing/mod.rs".to_owned()]];
    let index = ws(vec![
        user,
        Src::new("src/iter/plumbing/mod.rs", "rust", None)
            .func(None, "bridge", &[], 1)
            .done(),
    ]);
    let out = resolve(&index);
    let found: Vec<(String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    assert_eq!(
        found,
        vec![("src/iter/plumbing/mod.rs::bridge".to_owned(), None)]
    );
}

/// Resolves `run` in `app/main` calling `k` at line 12, with globs of `app/a` and `app/b` (each
/// declaring `k`) at `lines`, in language `lang`.
fn two_globs_declaring(lang: TestLang, lines: [u32; 2]) -> Vec<(String, Option<PossibleReason>)> {
    let [a_line, b_line] = lines;
    let mut user = Src::new("app/main", lang.id, None)
        .glob_import_at("app.a", a_line)
        .glob_import_at("app.b", b_line)
        .func(None, "run", &[], 11)
        .call(0, None, "k", 12)
        .done();
    user.import_candidates = vec![vec!["app/a".to_owned()], vec!["app/b".to_owned()]];
    let index = ws(vec![
        user,
        Src::new("app/a", lang.id, None)
            .func(None, "k", &[], 1)
            .done(),
        Src::new("app/b", lang.id, None)
            .func(None, "k", &[], 1)
            .done(),
    ]);
    let out = resolve_with(&index, lang);
    let mut found: Vec<(String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    found.sort();
    found
}

#[test]
fn of_two_globs_declaring_a_name_the_later_one_binds_it_only_where_imports_rebind() {
    // Python `from a import *` then `from b import *`: b's `k` replaces a's, so a call below
    // both runs b's.
    let python = || TestLang {
        id: "python",
        hooks: &["later_globs"],
    };
    let alt = Some(PossibleReason::AlternativeDefinition);
    assert_eq!(
        two_globs_declaring(python(), [1, 2]),
        vec![("app/b::k".to_owned(), None)]
    );
    // A module-level glob below the calling function (line 30) may run before the call.
    assert_eq!(
        two_globs_declaring(python(), [1, 30]),
        vec![("app/a::k".to_owned(), alt), ("app/b::k".to_owned(), alt)]
    );
    // Rust: two globs bringing in one name are ambiguous, an error unless an item the index
    // missed shadows them.
    let rust = TestLang {
        id: "rust",
        hooks: &[],
    };
    assert_eq!(
        two_globs_declaring(rust, [1, 2]),
        vec![("app/a::k".to_owned(), alt), ("app/b::k".to_owned(), alt)]
    );
}

#[test]
fn a_use_in_an_inline_module_binds_only_in_that_module() {
    // `mod m { .. }` (20-59) holds `use crate::a::f` (21) and `use crate::b::*` (22), which
    // bind `f()` (24) and `k()` (25) in its `g`; neither reaches `mod n` (40-55) inside `m`, a
    // child module, nor the file's top level (`top`, 70).
    let mut lib = Src::new("src/lib.rs", "rust", None)
        .import_at("crate::a", "f", 21)
        .glob_import_at("crate::b", 22)
        .func(None, "g", &[], 23)
        .call(0, None, "f", 24)
        .call(0, None, "k", 25)
        .func(None, "h", &[], 41)
        .call(1, None, "f", 42)
        .call(1, None, "k", 43)
        .func(None, "top", &[], 70)
        .call(2, None, "f", 71)
        .call(2, None, "k", 72)
        .done();
    lib.hir.mod_decls = vec![
        ModDecl::new("m".to_owned(), true, false, span(20, 59)),
        ModDecl::new("n".to_owned(), true, false, span(40, 55)),
    ];
    lib.import_candidates = vec![vec!["src/a.rs".to_owned()], vec!["src/b.rs".to_owned()]];
    let index = ws(vec![
        lib,
        Src::new("src/a.rs", "rust", None)
            .func(None, "f", &[], 1)
            .done(),
        Src::new("src/b.rs", "rust", None)
            .func(None, "k", &[], 1)
            .done(),
        Src::new("src/c.rs", "rust", None)
            .func(None, "f", &[], 1)
            .func(None, "k", &[], 11)
            .done(),
    ]);
    let out = resolve(&index);
    let mut found: Vec<(u32, String, Option<PossibleReason>)> = out
        .edges
        .iter()
        .map(|edge| {
            (
                edge.line,
                index.callables[edge.to.idx()].qualified_name.clone(),
                edge.possible,
            )
        })
        .collect();
    found.sort();
    let alt = Some(PossibleReason::AlternativeDefinition);
    assert_eq!(
        found,
        vec![
            (24, "src/a.rs::f".to_owned(), None),
            (25, "src/b.rs::k".to_owned(), None),
            // Unbound, `k` is one of the workspace's two (possible).
            (43, "src/b.rs::k".to_owned(), alt),
            (43, "src/c.rs::k".to_owned(), alt),
            (72, "src/b.rs::k".to_owned(), alt),
            (72, "src/c.rs::k".to_owned(), alt),
        ]
    );
}

#[test]
fn a_method_on_a_fn_item_runs_the_trait_its_blanket_impl_gives_it() {
    // src/internal.rs: `trait Parser { fn map(..) {..} fn process(..) {..} }` (1) and
    // `impl<F: FnMut(..)> Parser for F { fn process(..) }` (10); src/number/complete.rs:
    // `use crate::internal::*;`, `fn be_u8` (11) and `fn be_i8` (21) calling `be_u8.map(..)`
    // (22, internal.rs:431), `be_u8.push(..)` (23, no `Parser` member), and `string.map(..)`
    // (24, no function `string`) and `p.map(..)` (25, a binding).
    let mut user = Src::new("src/number.rs", "rust", None)
        .glob_import("crate::internal")
        .func(None, "be_u8", &[], 11)
        .func(None, "be_i8", &[], 21)
        .call(1, Some("be_u8"), "map", 22)
        .call(1, Some("be_u8"), "push", 23)
        .call(1, Some("string"), "map", 24)
        .call(1, Some("p"), "map", 25)
        .func(None, "p", &[], 31)
        .local(
            1,
            "p",
            BindingSource::FieldAccess {
                expr: "unknown".to_owned(),
            },
            21,
        )
        .done();
    user.import_candidates = vec![vec!["src/internal.rs".to_owned()]];
    let index = ws(vec![
        user,
        Src::new("src/internal.rs", "rust", None)
            .ty(iface("Parser", Vec::new(), &[], 1))
            .func_with(method_with_params("Parser", "map", 1, 2))
            .func_with(method_with_params("Parser", "process", 1, 3))
            .func_with(method_with_params("Parser", "process", 1, 10))
            .done(),
    ]);
    let out = resolve(&index);
    let found: Vec<(u32, String)> = out
        .edges
        .iter()
        .filter(|edge| edge.dispatch != DispatchKind::Override)
        .map(|edge| {
            (
                edge.line,
                index.callables[edge.to.idx()].qualified_name.clone(),
            )
        })
        .collect();
    assert_eq!(found, vec![(22, "src/internal.rs::Parser.map".to_owned())]);
}

#[test]
fn a_call_through_a_returned_closure_reaches_what_the_maker_returns() {
    let returned = |expr: &str| BindingSource::CallReturn {
        expr: expr.to_owned(),
        return_index: 0,
    };
    let returning = |name: &str, line: u32, values: Vec<Option<&str>>| {
        let mut callable = Callable::new(
            name.to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            span(line, line.saturating_add(9)),
        );
        callable.returned_values = values
            .into_iter()
            .map(|value| hir::ReturnedValue::new(value.map(str::to_owned), span(line, line)))
            .collect();
        callable
    };
    let index = ws(vec![
        Src::new("py/m.py", "python", None)
            // `def make(): def inner(): ...; return inner` (e.g. trans.py).
            .func_with(returning("make", 10, vec![Some("make.inner")]))
            .func(None, "make.inner", &[], 12)
            // `return a if flag else b`.
            .func_with(returning("pick", 30, vec![Some("a"), Some("b")]))
            .func(None, "a", &[], 50)
            .func(None, "b", &[], 60)
            // `return a` on one path, `return lambda: 0` on another.
            .func_with(returning("lam", 70, vec![Some("a"), None]))
            // Returns only values the adapter cannot name.
            .func(None, "opaque", &[], 80)
            .func(None, "use", &[], 100)
            .local(7, "f", returned("make()"), 101)
            .call(7, None, "make", 101)
            .call(7, None, "f", 102)
            .local(7, "g", returned("pick()"), 103)
            .call(7, None, "pick", 103)
            .call(7, None, "g", 104)
            .local(7, "h", returned("lam()"), 105)
            .call(7, None, "lam", 105)
            .call(7, None, "h", 106)
            .local(7, "k", returned("opaque()"), 107)
            .call(7, None, "opaque", 107)
            .call(7, None, "k", 108)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "python",
            hooks: &[],
        },
    );
    let at = |line: u32| -> Vec<(String, bool)> {
        let mut got: Vec<(String, bool)> = out
            .edges
            .iter()
            .filter(|edge| edge.line == line)
            .map(|edge| {
                (
                    index.callables[edge.to.idx()].qualified_name.clone(),
                    edge.possible.is_none(),
                )
            })
            .collect();
        got.sort();
        got
    };
    // The one function `make` returns: certain.
    assert_eq!(at(102), vec![("py/m.py::make.inner".to_owned(), true)]);
    // Either of two functions: each possible.
    assert_eq!(
        at(104),
        vec![
            ("py/m.py::a".to_owned(), false),
            ("py/m.py::b".to_owned(), false)
        ]
    );
    // A function or a value the workspace cannot name: possible.
    assert_eq!(at(106), vec![("py/m.py::a".to_owned(), false)]);
    // No returned function known: no edge.
    assert_eq!(at(108), Vec::<(String, bool)>::new());
    // The call that makes the value is not a call through it.
    assert_eq!(at(101), vec![("py/m.py::make".to_owned(), true)]);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one workspace exercising every lambda target"
)]
fn a_lambda_parameter_takes_the_single_abstract_method_parameter_type() {
    let method = |owner: &str, name: &str, params: &[&str], line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Method,
            Some(owner.to_owned()),
            Vec::new(),
            params
                .iter()
                .map(|ty| Param::new(Some("p".to_owned()), (*ty).to_owned()))
                .collect(),
            Vec::new(),
            span(line, line.saturating_add(1)),
        )
    };
    let generic = |name: &str, params: &[&str], line: u32| {
        TypeDecl::new(
            name.to_owned(),
            TypeKind::Interface,
            params.iter().map(|param| (*param).to_owned()).collect(),
            Vec::new(),
            Vec::new(),
            None,
            span(line, line.saturating_add(5)),
        )
    };
    let lambda = |line: u32, declared: Option<&str>| BindingSource::LambdaParam {
        call: (line > 0).then(|| span(line, line)),
        arg_index: 0,
        param_index: 0,
        declared: declared.map(str::to_owned),
    };
    let call = |qualifier: &str, callee: &str, line: u32| {
        CallSite::new(
            callee.to_owned(),
            Some(qualifier.to_owned()),
            Vec::new(),
            Some(12),
            span(line, line),
        )
        .with_arg_count(1)
    };
    let index = ws(vec![
        Src::new("p/A.java", "java", None)
            .import("java/util/List", Some("List"), None)
            .import("java/util/function/Consumer", Some("Consumer"), None)
            // `interface Visitor<T> { void visit(T t); default void done() {} }`
            .ty(generic("Visitor", &["T"], 1))
            .func_with(method("Visitor", "visit", &["T"], 2).with_body(false))
            .func_with(method("Visitor", "done", &[], 3))
            // `interface Sink { void sink(Other o); }`
            .ty(generic("Sink", &[], 10))
            .func_with(method("Sink", "sink", &["Other"], 11).with_body(false))
            // Two abstract methods: no functional interface.
            .ty(generic("Pair", &[], 20))
            .func_with(method("Pair", "left", &["Node"], 21).with_body(false))
            .func_with(method("Pair", "right", &["Node"], 22).with_body(false))
            .ty(strukt("Node", Vec::new(), 30))
            .func(Some("Node"), "accept", &[], 31)
            .ty(strukt("Other", Vec::new(), 40))
            .func(Some("Other"), "accept", &[], 41)
            .ty(strukt("Registry", Vec::new(), 50))
            .func_with(method("Registry", "each", &["Visitor<? super Node>"], 51))
            // Overloads whose interfaces give the parameter different types.
            .func_with(method("Registry", "pick", &["Visitor<Node>"], 53))
            .func_with(method("Registry", "pick", &["Sink"], 55))
            .func_with(method("Registry", "both", &["Pair"], 57))
            // `<E> void gen(Visitor<E> v)`: the call site picks the type.
            .func_with(Callable::new(
                "gen".to_owned(),
                CallableKind::Method,
                Some("Registry".to_owned()),
                vec!["E".to_owned()],
                vec![Param::new(Some("v".to_owned()), "Visitor<E>".to_owned())],
                Vec::new(),
                span(59, 60),
            ))
            // `void use()`, lines 100..=130.
            .func_with(Callable::new(
                "use".to_owned(),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(100, 130),
            ))
            .local(12, "r", BindingSource::ExplicitType {
                type_name: "Registry".to_owned(),
            }, 100)
            .local(12, "lib", BindingSource::ExplicitType {
                type_name: "List<Node>".to_owned(),
            }, 100)
            .site(call("r", "each", 101))
            .local(12, "a", lambda(101, None), 101)
            .call(12, Some("a"), "accept", 102)
            .site(call("r", "pick", 103))
            .local(12, "b", lambda(103, None), 103)
            .call(12, Some("b"), "accept", 104)
            .site(call("r", "both", 105))
            .local(12, "c", lambda(105, None), 105)
            .call(12, Some("c"), "accept", 106)
            .site(call("r", "gen", 107))
            .local(12, "d", lambda(107, None), 107)
            .call(12, Some("d"), "accept", 108)
            .local(12, "e", lambda(0, Some("Visitor<Node>")), 109)
            .call(12, Some("e"), "accept", 110)
            .site(call("lib", "forEach", 111))
            .local(12, "f", lambda(111, None), 111)
            .call(12, Some("f"), "accept", 112)
            .site(call("lib.stream()", "forEach", 113))
            .local(12, "g", lambda(113, None), 113)
            .call(12, Some("g"), "accept", 114)
            .local(12, "h", lambda(0, Some("Consumer<Node>")), 115)
            .call(12, Some("h"), "accept", 116)
            .site(call("lib.stream()", "map", 117))
            .local(12, "k", lambda(117, None), 117)
            .call(12, Some("k"), "accept", 118)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "java",
            hooks: &["lambdas"],
        },
    );
    let certain = |line: u32| -> Vec<String> {
        let mut got: Vec<String> = out
            .edges
            .iter()
            .filter(|edge| edge.line == line && edge.possible.is_none())
            .map(|edge| index.callables[edge.to.idx()].qualified_name.clone())
            .collect();
        got.sort();
        got
    };
    let accept = vec!["p/A.java::Node.accept".to_owned()];
    // `r.each(a -> a.accept())`: `Visitor<? super Node>.visit(T)` takes a `Node`.
    assert_eq!(certain(102), accept);
    // `pick` takes a `Visitor<Node>` or a `Sink`: no type.
    assert_eq!(certain(104), Vec::<String>::new());
    // `Pair` has two abstract methods.
    assert_eq!(certain(106), Vec::<String>::new());
    // `gen`'s parameter is its own type parameter's.
    assert_eq!(certain(108), Vec::<String>::new());
    // `Visitor<Node> e = n -> ..`.
    assert_eq!(certain(110), accept);
    // `lib.forEach(..)` and `lib.stream().forEach(..)` on a `List<Node>`, per the adapter.
    assert_eq!(certain(112), accept);
    assert_eq!(certain(114), accept);
    // `Consumer<Node> h = n -> ..`, per the adapter.
    assert_eq!(certain(116), accept);
    // A library method the adapter does not know: no type.
    assert_eq!(certain(118), Vec::<String>::new());
}

#[test]
fn ts_inherited_constructor_resolves_to_superclass_constructor() {
    let index = ws(vec![
        Src::new("src/types.ts", "ts", None)
            .ty(strukt("Base", Vec::new(), 1))
            .func_with(Callable::new(
                "constructor".to_owned(),
                CallableKind::Constructor,
                Some("Base".to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(2, 4),
            ))
            .ty(TypeDecl::new(
                "Sub".to_owned(),
                TypeKind::Class,
                Vec::new(),
                vec![Field::new(None, "Base".to_owned(), span(6, 6))],
                Vec::new(),
                None,
                span(6, 8),
            ))
            .func(None, "make", &[], 10)
            .site(
                CallSite::new("Sub".to_owned(), None, Vec::new(), Some(1), span(11, 11))
                    .with_arg_count(0),
            )
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "ts",
            hooks: &[],
        },
    );
    let targets: Vec<&str> = out
        .edges
        .iter()
        .filter(|edge| edge.line == 11 && edge.possible.is_none())
        .map(|edge| index.callables[edge.to.idx()].qualified_name.as_str())
        .collect();
    assert_eq!(targets, vec!["src/types.ts::Base.constructor"]);
}

#[test]
fn local_param_shadows_bare_constructor_call() {
    let index = ws(vec![
        Src::new("src/api.ts", "ts", None)
            .ty(strukt("Class", Vec::new(), 1))
            .func_with(Callable::new(
                "constructor".to_owned(),
                CallableKind::Constructor,
                Some("Class".to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(2, 4),
            ))
            .func(None, "make", &[], 10)
            .local(
                1,
                "Class",
                BindingSource::ExplicitType {
                    type_name: "SchemaClass".to_owned(),
                },
                10,
            )
            .site(
                CallSite::new("Class".to_owned(), None, Vec::new(), Some(1), span(11, 11))
                    .with_arg_count(0),
            )
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "ts",
            hooks: &[],
        },
    );
    assert!(
        out.edges.iter().all(|edge| edge.line != 11),
        "local parameter `Class` must shadow workspace `Class.constructor`"
    );
}

#[test]
fn interface_overrides_checks_param_labels() {
    let proto_a = Callable::new(
        "request".to_owned(),
        CallableKind::Method,
        Some("Monitor".to_owned()),
        Vec::new(),
        vec![Param::new(Some("req".to_owned()), "Request".to_owned())],
        Vec::new(),
        span(2, 2),
    )
    .with_body(false)
    .with_param_labels(vec![Some("didResume".to_owned())]);
    let impl_a = Callable::new(
        "request".to_owned(),
        CallableKind::Method,
        Some("Impl".to_owned()),
        Vec::new(),
        vec![Param::new(Some("req".to_owned()), "Request".to_owned())],
        Vec::new(),
        span(10, 12),
    )
    .with_param_labels(vec![Some("didResume".to_owned())]);
    let impl_b = Callable::new(
        "request".to_owned(),
        CallableKind::Method,
        Some("Impl".to_owned()),
        Vec::new(),
        vec![Param::new(Some("req".to_owned()), "Request".to_owned())],
        Vec::new(),
        span(14, 16),
    )
    .with_param_labels(vec![Some("didCancel".to_owned())]);

    let index = ws(vec![
        Src::new("Sources/Monitor.swift", "swift", None)
            .ty(TypeDecl::new(
                "Monitor".to_owned(),
                TypeKind::Interface,
                Vec::new(),
                Vec::new(),
                vec!["request".to_owned()],
                None,
                span(1, 3),
            ))
            .func_with(proto_a)
            .ty(TypeDecl::new(
                "Impl".to_owned(),
                TypeKind::Class,
                Vec::new(),
                vec![Field::new(None, "Monitor".to_owned(), span(9, 9))],
                vec!["request".to_owned()],
                None,
                span(9, 17),
            ))
            .func_with(impl_a)
            .func_with(impl_b)
            .done(),
    ]);
    let overrides: Vec<CallableId> = index
        .interface_overrides(CallableId(0), &[TypeId(0)])
        .into_iter()
        .map(|(cid, _)| cid)
        .collect();
    assert_eq!(overrides, vec![CallableId(1)]);
}

#[test]
fn promoted_generic_field_and_multidim_array_index() {
    let index = ws(vec![
        Src::new("pkg/cache.go", "go", Some("pkg"))
            .ty(strukt("CountAndSize", Vec::new(), 1))
            .func(Some("CountAndSize"), "Inc", &[], 2)
            .ty(TypeDecl::new(
                "ByPlacement".to_owned(),
                TypeKind::Struct,
                vec!["T".to_owned()],
                vec![Field::new(
                    Some("Local".to_owned()),
                    "T".to_owned(),
                    span(6, 6),
                )],
                Vec::new(),
                None,
                span(5, 7),
            ))
            .ty(TypeDecl::new(
                "Stats".to_owned(),
                TypeKind::Struct,
                Vec::new(),
                vec![Field::new(
                    None,
                    "ByPlacement[CountAndSize]".to_owned(),
                    span(10, 10),
                )],
                Vec::new(),
                None,
                span(9, 11),
            ))
            .func(None, "record", &[], 15)
            .local(
                1,
                "stats",
                BindingSource::ExplicitType {
                    type_name: "Stats".to_owned(),
                },
                15,
            )
            .local(
                1,
                "grid",
                BindingSource::ExplicitType {
                    type_name: "[2][3]CountAndSize".to_owned(),
                },
                15,
            )
            .call(1, Some("stats.Local"), "Inc", 16)
            .call(1, Some("grid[i][j]"), "Inc", 17)
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "go",
            hooks: &[],
        },
    );
    let certain = |line: u32| -> Vec<&str> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line && edge.possible.is_none())
            .map(|edge| index.callables[edge.to.idx()].qualified_name.as_str())
            .collect()
    };
    assert_eq!(certain(16), vec!["pkg/cache.go::CountAndSize.Inc"]);
    assert_eq!(certain(17), vec!["pkg/cache.go::CountAndSize.Inc"]);
}

#[test]
fn contextual_arg_resolves_cross_file_implicit_member_and_array_literal() {
    let make_init = |label: &str, ty: &str, line: u32| {
        Callable::new(
            "init".to_owned(),
            CallableKind::Constructor,
            Some("ArgumentDefinition".to_owned()),
            Vec::new(),
            vec![Param::new(Some(label.to_owned()), ty.to_owned())],
            vec!["ArgumentDefinition".to_owned()],
            span(line, line + 1),
        )
        .with_param_labels(vec![Some(label.to_owned())])
    };
    let make_factory = |owner: &str, name: &str, line: u32| {
        Callable::new(
            name.to_owned(),
            CallableKind::Method,
            Some(owner.to_owned()),
            Vec::new(),
            Vec::new(),
            vec![owner.to_owned()],
            span(line, line + 1),
        )
        .with_static(true)
    };
    let outer_kind_span = span(20, 20);
    let outer_headers_span = span(22, 22);
    let index = ws(vec![
        Src::new("Sources/Defs.swift", "swift", None)
            .ty(strukt("ArgumentDefinition", Vec::new(), 1))
            .func_with(make_init("kind", "Optional<Kind>", 2))
            .func_with(make_init("headers", "Array<Header>", 4))
            .ty(strukt("Kind", Vec::new(), 7))
            .func_with(make_factory("Kind", "name", 8))
            .ty(strukt("Header", Vec::new(), 11))
            .func_with(make_factory("Header", "contentType", 12))
            .done(),
        Src::new("Sources/Use.swift", "swift", None)
            .func(None, "run", &[], 19)
            .site(
                CallSite::new(
                    "init".to_owned(),
                    Some("ArgumentDefinition".to_owned()),
                    Vec::new(),
                    Some(0),
                    outer_kind_span,
                )
                .with_arg_labels(vec![Some("kind".to_owned())])
                .with_arg_count(1),
            )
            .site(
                CallSite::new("name".to_owned(), None, Vec::new(), Some(0), span(21, 21))
                    .with_arg_count(0)
                    .with_contextual_arg(hir::ContextualArg::new(outer_kind_span, 0, false)),
            )
            .site(
                CallSite::new(
                    "init".to_owned(),
                    Some("ArgumentDefinition".to_owned()),
                    Vec::new(),
                    Some(0),
                    outer_headers_span,
                )
                .with_arg_labels(vec![Some("headers".to_owned())])
                .with_arg_count(1),
            )
            .site(
                CallSite::new(
                    "contentType".to_owned(),
                    None,
                    Vec::new(),
                    Some(0),
                    span(23, 23),
                )
                .with_arg_count(0)
                .with_contextual_arg(hir::ContextualArg::new(outer_headers_span, 0, true)),
            )
            .done(),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "swift",
            hooks: &["nominal", "provided"],
        },
    );
    let targets = |line: u32| -> Vec<&str> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line && edge.possible.is_none())
            .map(|edge| index.callables[edge.to.idx()].qualified_name.as_str())
            .collect()
    };
    assert_eq!(targets(21), vec!["Sources/Defs.swift::Kind.name"]);
    assert_eq!(targets(23), vec!["Sources/Defs.swift::Header.contentType"]);
}

#[test]
fn cross_file_nested_typealias_chain_expands_prefix_and_static_calls() {
    let rope_join = Callable::new(
        "join".to_owned(),
        CallableKind::Method,
        Some("Rope".to_owned()),
        Vec::new(),
        Vec::new(),
        vec!["Rope".to_owned()],
        span(2, 3),
    )
    .with_static(true);
    let builder_init = Callable::new(
        "init".to_owned(),
        CallableKind::Constructor,
        Some("Rope~Builder".to_owned()),
        Vec::new(),
        Vec::new(),
        vec!["Rope~Builder".to_owned()],
        span(6, 7),
    );
    let index = ws(vec![
        Src::new("Sources/Rope.swift", "swift", None)
            .ty(strukt("Rope", Vec::new(), 1))
            .func_with(rope_join)
            .ty(strukt("Rope~Builder", Vec::new(), 5))
            .func_with(builder_init)
            .ty(strukt("BigString", Vec::new(), 10))
            .ty(TypeDecl::new(
                "BigString~_Rope".to_owned(),
                TypeKind::Alias,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Some("Rope<Chunk>".to_owned()),
                span(11, 11),
            ))
            .ty(TypeDecl::new(
                "BigString~_Storage".to_owned(),
                TypeKind::Alias,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Some("BigString~_Rope".to_owned()),
                span(12, 12),
            ))
            .done(),
        Src::new("Sources/BigStringExt.swift", "swift", None)
            .func(Some("BigString"), "build", &[], 20)
            .site(
                CallSite::new(
                    "init".to_owned(),
                    Some("_Storage~Builder".to_owned()),
                    Vec::new(),
                    Some(0),
                    span(21, 21),
                )
                .with_arg_count(0),
            )
            .site(
                CallSite::new(
                    "join".to_owned(),
                    Some("_Rope".to_owned()),
                    Vec::new(),
                    Some(0),
                    span(22, 22),
                )
                .with_arg_count(0),
            )
            .done()
            .with_nested_simple_names(false),
    ]);
    let out = resolve_with(
        &index,
        TestLang {
            id: "swift",
            hooks: &["nominal", "no_nested_simple"],
        },
    );
    let targets = |line: u32| -> Vec<&str> {
        out.edges
            .iter()
            .filter(|edge| edge.line == line && edge.possible.is_none())
            .map(|edge| index.callables[edge.to.idx()].qualified_name.as_str())
            .collect()
    };
    assert_eq!(targets(21), vec!["Sources/Rope.swift::Rope~Builder.init"]);
    assert_eq!(targets(22), vec!["Sources/Rope.swift::Rope.join"]);
}

#[test]
fn cross_file_trait_impl_on_synthesized_type_and_stdlib_protocol_extension() {
    let req_proto = Callable::new(
        "asURLRequest".to_owned(),
        CallableKind::Method,
        Some("URLRequestConvertible".to_owned()),
        Vec::new(),
        Vec::new(),
        vec!["URLRequest".to_owned()],
        span(2, 2),
    )
    .with_body(false);
    let req_impl = Callable::new(
        "asURLRequest".to_owned(),
        CallableKind::Method,
        Some("URLRequest".to_owned()),
        Vec::new(),
        Vec::new(),
        vec!["URLRequest".to_owned()],
        span(10, 11),
    )
    .with_implements(Some("URLRequestConvertible".to_owned()));
    let coll_ext = Callable::new(
        "customTrim".to_owned(),
        CallableKind::Method,
        Some("Collection".to_owned()),
        Vec::new(),
        Vec::new(),
        vec!["String".to_owned()],
        span(14, 15),
    );
    let mut ext_file = Src::new("Sources/Ext.swift", "swift", None)
        .func_with(req_impl)
        .func_with(coll_ext)
        .func(None, "use", &[], 20)
        .local(
            2,
            "s",
            BindingSource::ExplicitType {
                type_name: "String".to_owned(),
            },
            20,
        )
        .call(2, Some("s"), "customTrim", 21)
        .done();
    ext_file.hir.trait_impls.push(hir::TraitImpl::new(
        "URLRequest".to_owned(),
        "URLRequestConvertible".to_owned(),
        span(9, 9),
    ));
    let index = ws(vec![
        Src::new("Sources/Types.swift", "swift", None)
            .ty(TypeDecl::new(
                "URLRequestConvertible".to_owned(),
                TypeKind::Interface,
                Vec::new(),
                Vec::new(),
                vec!["asURLRequest".to_owned()],
                None,
                span(1, 3),
            ))
            .func_with(req_proto)
            .ty(strukt("URLRequest", Vec::new(), 5))
            .done(),
        ext_file,
    ]);
    let overrides: Vec<CallableId> = index
        .interface_overrides(CallableId(0), &[TypeId(0)])
        .into_iter()
        .map(|(cid, _)| cid)
        .collect();
    assert_eq!(overrides, vec![CallableId(1)]);

    let out = resolve_with(
        &index,
        TestLang {
            id: "swift",
            hooks: &["nominal", "stdlib_string"],
        },
    );
    let trim_targets: Vec<&str> = out
        .edges
        .iter()
        .filter(|edge| edge.line == 21 && edge.possible.is_none())
        .map(|edge| index.callables[edge.to.idx()].qualified_name.as_str())
        .collect();
    assert_eq!(
        trim_targets,
        vec!["Sources/Ext.swift::Collection.customTrim"]
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "synthetic high-fan-in multi-file dual-DAG parity test"
)]
fn dual_dags_incremental_matches_cold_for_high_fan_in_edit() {
    use crate::pipeline::{DagOptions, build_dual_dags_cold, build_dual_dags_incremental};
    use uhdiff_hir::fx::FxHashSet;
    use uhdiff_hir::hir::{Binding, BindingSource, CallSite, Callable, CallableKind, Visibility};
    use uhdiff_hir::language::Registry;
    use uhdiff_hir::parse::discover::WorkspaceMeta;

    let make_files = |factory_ret: &str| {
        let mut files = Vec::new();

        let mut types_hir = hir::File {
            package: Some("core".to_owned()),
            ..hir::File::default()
        };
        types_hir.types.push(strukt("EngineA", Vec::new(), 1));
        types_hir.types.push(strukt("EngineB", Vec::new(), 2));
        for owner in ["EngineA", "EngineB"] {
            let mut method_decl = Callable::new(
                "execute".to_owned(),
                CallableKind::Method,
                Some(owner.to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(3, 3),
            );
            method_decl.visibility = Visibility::Public;
            method_decl.has_body = true;
            types_hir.callables.push(method_decl);
        }
        files.push(ExtractedFile::new(
            "core/types.go".to_owned(),
            "go",
            false,
            types_hir,
        ));

        let mut factory_hir = hir::File {
            package: Some("core".to_owned()),
            ..hir::File::default()
        };
        let mut mk = Callable::new(
            "create_engine".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            vec![factory_ret.to_owned()],
            span(1, 1),
        );
        mk.visibility = Visibility::Public;
        mk.has_body = true;
        factory_hir.callables.push(mk);
        files.push(ExtractedFile::new(
            "core/factory.go".to_owned(),
            "go",
            false,
            factory_hir,
        ));

        // 12 consumer files calling `create_engine()` -> `eng.execute()`, plus 4 unrelated files.
        for idx in 0..12_u32 {
            let mut consumer_hir = hir::File {
                package: Some("core".to_owned()),
                ..hir::File::default()
            };
            let mut worker_fn = Callable::new(
                format!("run_worker_{idx}"),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Span {
                    start_line: 1,
                    end_line: 10,
                    start_byte: 0,
                    end_byte: 200,
                },
            );
            worker_fn.visibility = Visibility::Public;
            worker_fn.has_body = true;
            consumer_hir.callables.push(worker_fn);
            consumer_hir.bindings.push(Binding::new(
                "eng".to_owned(),
                BindingSource::CallReturn {
                    expr: "create_engine()".to_owned(),
                    return_index: 0,
                },
                Some(0),
                Span {
                    start_line: 1,
                    end_line: 10,
                    start_byte: 0,
                    end_byte: 200,
                },
                Span {
                    start_line: 2,
                    end_line: 2,
                    start_byte: 10,
                    end_byte: 30,
                },
            ));
            consumer_hir.calls.push(CallSite::new(
                "create_engine".to_owned(),
                None,
                Vec::new(),
                Some(0),
                Span {
                    start_line: 2,
                    end_line: 2,
                    start_byte: 15,
                    end_byte: 25,
                },
            ));
            consumer_hir.calls.push(CallSite::new(
                "execute".to_owned(),
                Some("eng".to_owned()),
                Vec::new(),
                Some(0),
                Span {
                    start_line: 3,
                    end_line: 3,
                    start_byte: 35,
                    end_byte: 45,
                },
            ));
            files.push(ExtractedFile::new(
                format!("core/worker_{idx:02}.go"),
                "go",
                false,
                consumer_hir,
            ));
        }

        for idx in 0..4_u32 {
            let mut un_hir = hir::File {
                package: Some("core".to_owned()),
                ..hir::File::default()
            };
            let mut helper_fn = Callable::new(
                format!("helper_{idx}"),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(1, 1),
            );
            helper_fn.visibility = Visibility::Public;
            helper_fn.has_body = true;
            un_hir.callables.push(helper_fn);
            files.push(ExtractedFile::new(
                format!("core/unrelated_{idx:02}.go"),
                "go",
                false,
                un_hir,
            ));
        }
        files.sort_by(|left, right| left.rel_path.cmp(&right.rel_path));
        files
    };

    let registry = Registry::new();
    let opts = DagOptions::new(true);
    let base_files = make_files("EngineA");
    let head_files = make_files("EngineB");
    let mut edited = FxHashSet::default();
    let _: bool = edited.insert("core/factory.go".to_owned());

    let (cold_base, cold_head) = build_dual_dags_cold(
        base_files.clone(),
        WorkspaceMeta::default(),
        head_files.clone(),
        WorkspaceMeta::default(),
        &registry,
        &opts,
    );
    let (inc_base, inc_head, stats, _) = build_dual_dags_incremental(
        base_files,
        WorkspaceMeta::default(),
        head_files,
        WorkspaceMeta::default(),
        &edited,
        &registry,
        &opts,
    );

    assert_eq!(inc_base.nodes.len(), cold_base.nodes.len());
    assert_eq!(inc_base.edges.len(), cold_base.edges.len());
    assert_eq!(inc_head.nodes.len(), cold_head.nodes.len());
    assert_eq!(inc_head.edges.len(), cold_head.edges.len());
    // Only factory.go + 12 consumer files should be dirty; types.go + 4 unrelated files reused!
    assert_eq!(stats.dirty_files, 13);
    assert_eq!(stats.reused_files, 5);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "end-to-end demand-driven skeleton parity test"
)]
fn demand_driven_skeleton_session_exact_parity() {
    use alloc::collections::BTreeMap;
    use core::sync::atomic::{AtomicUsize, Ordering};
    use uhdiff_hir::hir::{
        self, Binding, BindingSource, CallSite, Callable, CallableKind, TypeDecl, TypeKind,
        Visibility,
    };
    use uhdiff_hir::language::Registry;
    use uhdiff_hir::parse::discover::WorkspaceMeta;
    use uhdiff_hir::parse::treesitter::Span;
    use uhdiff_index::{ExtractedFile, Workspace};
    use uhdiff_resolve::calls;

    use crate::pipeline::{DagOptions, DemandDrivenSession, build_dual_dags_cold};

    let span = |line: u32| Span::new(line, line, line * 10, line * 10 + 5);
    let make_files = |ret_type: &str| -> Vec<ExtractedFile> {
        let mut files = Vec::new();
        let mut types_hir = hir::File {
            package: Some("core".to_owned()),
            ..hir::File::default()
        };
        for (ty_name, line) in [("EngineA", 1_u32), ("EngineB", 5_u32)] {
            types_hir.types.push(TypeDecl::new(
                ty_name.to_owned(),
                TypeKind::Struct,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                None,
                span(line),
            ));
            let mut run_m = Callable::new(
                "Run".to_owned(),
                CallableKind::Method,
                Some(ty_name.to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(line + 1),
            );
            run_m.visibility = Visibility::Public;
            run_m.has_body = true;
            types_hir.callables.push(run_m);
        }
        files.push(ExtractedFile::new(
            "core/types.go".to_owned(),
            "go",
            false,
            types_hir,
        ));

        let mut fac_hir = hir::File {
            package: Some("core".to_owned()),
            ..hir::File::default()
        };
        let mut make_fn = Callable::new(
            "Make".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            vec![ret_type.to_owned()],
            span(1),
        );
        make_fn.visibility = Visibility::Public;
        make_fn.has_body = true;
        fac_hir.callables.push(make_fn);
        files.push(ExtractedFile::new(
            "core/factory.go".to_owned(),
            "go",
            false,
            fac_hir,
        ));

        for idx in 0_u32..6 {
            let mut file_hir = hir::File {
                package: Some("core".to_owned()),
                ..hir::File::default()
            };
            let mut callable = Callable::new(
                format!("Consumer{idx}"),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Span::new(1, 10, 0, 200),
            );
            callable.visibility = Visibility::Public;
            callable.has_body = true;
            file_hir.callables.push(callable);
            file_hir.bindings.push(Binding::new(
                "e".to_owned(),
                BindingSource::CallReturn {
                    expr: "Make()".to_owned(),
                    return_index: 0,
                },
                Some(0),
                Span::new(1, 10, 0, 200),
                Span::new(2, 2, 10, 30),
            ));
            file_hir.calls.push(CallSite::new(
                "Make".to_owned(),
                None,
                Vec::new(),
                Some(0),
                Span::new(2, 2, 15, 25),
            ));
            file_hir.calls.push(CallSite::new(
                "Run".to_owned(),
                Some("e".to_owned()),
                Vec::new(),
                Some(0),
                Span::new(3, 3, 35, 45),
            ));
            files.push(ExtractedFile::new(
                format!("core/consumer_{idx:02}.go"),
                "go",
                false,
                file_hir,
            ));
        }

        for idx in 0_u32..4 {
            let mut file_hir = hir::File {
                package: Some(format!("util{idx}")),
                ..hir::File::default()
            };
            let mut leaf = Callable::new(
                format!("Leaf{idx}"),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span(1),
            );
            leaf.visibility = Visibility::Public;
            leaf.has_body = true;
            file_hir.callables.push(leaf);
            let mut caller = Callable::new(
                format!("Caller{idx}"),
                CallableKind::Function,
                None,
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Span::new(5, 10, 40, 100),
            );
            caller.visibility = Visibility::Public;
            caller.has_body = true;
            file_hir.callables.push(caller);
            file_hir.calls.push(CallSite::new(
                format!("Leaf{idx}"),
                None,
                Vec::new(),
                Some(1),
                span(6),
            ));
            files.push(ExtractedFile::new(
                format!("util{idx}/u.go"),
                "go",
                false,
                file_hir,
            ));
        }
        files.sort_by(|left, right| left.rel_path.cmp(&right.rel_path));
        files
    };

    let registry = Registry::new();
    let opts = DagOptions::new(true);
    let base_files = make_files("EngineA");
    let head_files = make_files("EngineB");

    let head_by_path: BTreeMap<String, ExtractedFile> = head_files
        .iter()
        .cloned()
        .map(|file| (file.rel_path.clone(), file))
        .collect();

    let (mut dd_session, _init_res) = DemandDrivenSession::from_extracted(
        base_files.clone(),
        WorkspaceMeta::default(),
        &registry,
        true,
    );

    let mut edits: BTreeMap<String, Option<ExtractedFile>> = BTreeMap::new();
    drop(edits.insert(
        "core/factory.go".to_owned(),
        head_by_path.get("core/factory.go").cloned(),
    ));

    let load_calls = AtomicUsize::new(0);
    let (dd_head, stats, _inc_timing, dd_timing) = dd_session.update_with_edits(
        &edits,
        |rel_path| {
            assert!(
                !rel_path.starts_with("util"),
                "unrelated file {rel_path} must never be lazily hydrated"
            );
            _ = load_calls.fetch_add(1, Ordering::Relaxed);
            head_by_path.get(rel_path).cloned()
        },
        &registry,
        &opts,
    );

    let (_cold_base, cold_head) = build_dual_dags_cold(
        base_files,
        WorkspaceMeta::default(),
        head_files.clone(),
        WorkspaceMeta::default(),
        &registry,
        &opts,
    );

    assert_eq!(dd_head.nodes, cold_head.nodes);
    assert_eq!(dd_head.edges, cold_head.edges);
    assert_eq!(dd_head.external_boundaries, cold_head.external_boundaries);
    assert_eq!(dd_head.intra_scc_edges, cold_head.intra_scc_edges);
    assert_eq!(dd_head.unresolved_internal, cold_head.unresolved_internal);
    assert_eq!(dd_head.stats, cold_head.stats);

    assert_eq!(dd_timing.hydrated_dependents, 6);
    assert_eq!(load_calls.load(Ordering::Relaxed), 6);
    assert_eq!(stats.dirty_files, 7);
    assert_eq!(stats.reused_files, 5);

    let full_ws = Workspace::build(head_files, WorkspaceMeta::default(), true);
    let sub = calls::resolve_subgraph(&full_ws, &registry, &[0, 1]);
    assert_ne!(sub.edges.len(), 0);
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "exercises end-to-end skeleton mmap roundtrip and in-place nominal signature patching"
)]
fn demand_driven_in_place_nominal_signature_edit_and_skeleton_mmap_roundtrip() {
    use crate::pipeline::{DagOptions, DemandDrivenSession, build_dual_dags_cold};
    use std::{env, fs, process};
    use uhdiff_hir::hir::{Binding, File as HirFile, Visibility};
    use uhdiff_hir::language::Subtyping;
    use uhdiff_report::Dag;

    let make_nominal_files = |factory_ret: &str| -> Vec<ExtractedFile> {
        let mut files = Vec::new();
        // Nominal class file with a factory method whose return type changes between revisions.
        let mut factory_hir = HirFile {
            package: Some("app".to_owned()),
            ..HirFile::default()
        };
        factory_hir.types.push(TypeDecl::new(
            "EngineA".to_owned(),
            TypeKind::Class,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            Span::new(1, 5, 0, 50),
        ));
        factory_hir.types.push(TypeDecl::new(
            "EngineB".to_owned(),
            TypeKind::Class,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            Span::new(6, 10, 51, 100),
        ));
        let mut run_a = Callable::new(
            "Run".to_owned(),
            CallableKind::Method,
            Some("EngineA".to_owned()),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Span::new(2, 4, 10, 40),
        );
        run_a.visibility = Visibility::Public;
        run_a.has_body = true;
        factory_hir.callables.push(run_a);

        let mut run_b = Callable::new(
            "Run".to_owned(),
            CallableKind::Method,
            Some("EngineB".to_owned()),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Span::new(7, 9, 60, 90),
        );
        run_b.visibility = Visibility::Public;
        run_b.has_body = true;
        factory_hir.callables.push(run_b);

        let mut make_fn = Callable::new(
            "MakeEngine".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            vec![factory_ret.to_owned()],
            Span::new(11, 13, 101, 150),
        );
        make_fn.visibility = Visibility::Public;
        make_fn.has_body = true;
        factory_hir.callables.push(make_fn);
        files.push(
            ExtractedFile::new("app/Factory.java".to_owned(), "java", false, factory_hir)
                .with_subtyping(Subtyping::Nominal),
        );

        let mut caller_hir = HirFile {
            package: Some("app".to_owned()),
            ..HirFile::default()
        };
        let mut caller = Callable::new(
            "Start".to_owned(),
            CallableKind::Function,
            None,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Span::new(1, 10, 0, 120),
        );
        caller.visibility = Visibility::Public;
        caller.has_body = true;
        caller_hir.callables.push(caller);
        caller_hir.bindings.push(Binding::new(
            "eng".to_owned(),
            BindingSource::CallReturn {
                expr: "MakeEngine".to_owned(),
                return_index: 0,
            },
            Some(0),
            Span::new(1, 10, 0, 120),
            Span::new(2, 2, 10, 30),
        ));
        caller_hir.calls.push(CallSite::new(
            "MakeEngine".to_owned(),
            None,
            Vec::new(),
            Some(0),
            Span::new(2, 2, 15, 29),
        ));
        caller_hir.calls.push(CallSite::new(
            "Run".to_owned(),
            Some("eng".to_owned()),
            Vec::new(),
            Some(0),
            Span::new(3, 3, 35, 45),
        ));
        files.push(
            ExtractedFile::new("app/Caller.java".to_owned(), "java", false, caller_hir)
                .with_subtyping(Subtyping::Nominal),
        );
        files.sort_by(|left, right| left.rel_path.cmp(&right.rel_path));
        files
    };

    let registry = Registry::new();
    let opts = DagOptions::new(true);
    let rev1 = make_nominal_files("EngineA");
    let rev2 = make_nominal_files("EngineB");
    let rev2_by_path: BTreeMap<String, ExtractedFile> = rev2
        .iter()
        .cloned()
        .map(|file| (file.rel_path.clone(), file))
        .collect();

    let (mut session, _) = DemandDrivenSession::from_extracted(
        rev1.clone(),
        WorkspaceMeta::default(),
        &registry,
        true,
    );

    // Verify `.uhdm` skeleton archive persists & restores flat StringInterner + builds Workspace.
    let skel_path = env::temp_dir().join(format!("uhdiff_skel_int_test_{}.uhdm", process::id()));
    session.save_skeleton_mmap(&skel_path).expect("save skel");
    let archive = DemandDrivenSession::open_skeleton_mmap(&skel_path).expect("open skel");
    let loaded_int = archive.load_interner().expect("persisted interner");
    assert!(loaded_int.get("EngineA").is_some());
    assert!(loaded_int.get("MakeEngine").is_some());
    let rebuilt_ws = archive.build_workspace(WorkspaceMeta::default(), true);
    assert_eq!(rebuilt_ws.files.len(), 2);
    assert_eq!(rebuilt_ws.types.len(), 2);
    drop(fs::remove_file(&skel_path));

    let mut edits: BTreeMap<String, Option<ExtractedFile>> = BTreeMap::new();
    drop(edits.insert(
        "app/Factory.java".to_owned(),
        rev2_by_path.get("app/Factory.java").cloned(),
    ));
    let (dd_dag, stats, _, dd_timing) = session.update_with_edits(
        &edits,
        |rel| rev2_by_path.get(rel).cloned(),
        &registry,
        &opts,
    );
    let (_, cold_dag) = build_dual_dags_cold(
        rev1,
        WorkspaceMeta::default(),
        rev2,
        WorkspaceMeta::default(),
        &registry,
        &opts,
    );
    assert_eq!(dd_dag, cold_dag);
    assert_eq!(dd_timing.hydrated_dependents, 1);
    assert_eq!(stats.dirty_files, 2);

    // Verify lossless binary DAG round-trip matches the owned Dag 100%.
    let mut bin_bytes = Vec::new();
    dd_dag.write_binary(&mut bin_bytes).expect("write_binary");
    let decoded = Dag::read_binary(&bin_bytes).expect("read_binary");
    assert_eq!(decoded, dd_dag);
}
