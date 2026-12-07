//! Synthetic rust end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_hir::edge::Confidence;
use uhdiff_hir::language::Registry;
use uhdiff_report::Dag;
use uhdiff_rust::RustAdapter;
use uhdiff_test_harness::{
    assert_edge, assert_edge_confidence, assert_external_edge, assert_no_certain_edge,
    assert_no_edge_any_confidence, assert_unresolved_call,
};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(RustAdapter::default());
    reg
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

/// Custom `[lib] path = "lib/lib.rs"` and nested workspace member directories resolving cross-crate function and method calls.
#[test]
fn rust_custom_lib_path_and_nested_workspace() {
    let dag = build_calls_dag(
        "rust_custom_lib_path_and_nested_workspace",
        &[
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"app/core_lib\", \"tools/fmt\"]\n",
            ),
            (
                "app/core_lib/Cargo.toml",
                "[package]\nname = \"core_lib\"\nversion = \"0.1.0\"\n\n[lib]\npath = \"lib/lib.rs\"\n",
            ),
            (
                "app/core_lib/lib/lib.rs",
                "pub struct Engine;\n\nimpl Engine {\n    pub fn start(&self) {}\n}\n\npub fn init() {}\n",
            ),
            (
                "tools/fmt/Cargo.toml",
                "[package]\nname = \"fmt_tool\"\nversion = \"0.1.0\"\n\n[dependencies]\ncore_lib = { path = \"../../app/core_lib\" }\n",
            ),
            (
                "tools/fmt/src/main.rs",
                "use core_lib::{Engine, init};\n\npub fn run(engine: &Engine) {\n    init();\n    engine.start();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "tools/fmt/src/main.rs::run",
        "app/core_lib/lib/lib.rs::init",
    );
    assert_edge(
        &dag,
        "tools/fmt/src/main.rs::run",
        "app/core_lib/lib/lib.rs::Engine.start",
    );
}

/// `Cargo.toml` `[dependencies]` renamed package alias (`my_alias = { package = "inner_core", ... }`) resolving cross-crate calls.
#[test]
fn rust_renamed_dependency_package_call() {
    let dag = build_calls_dag(
        "rust_renamed_dependency_package_call",
        &[
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"inner_core\", \"app\"]\n",
            ),
            (
                "inner_core/Cargo.toml",
                "[package]\nname = \"inner_core\"\nversion = \"0.1.0\"\n",
            ),
            (
                "inner_core/src/lib.rs",
                "pub struct Store;\n\nimpl Store {\n    pub fn open(&self) {}\n}\n\npub fn helper() {}\n",
            ),
            (
                "app/Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\nmy_alias = { package = \"inner_core\", path = \"../inner_core\" }\n",
            ),
            (
                "app/src/lib.rs",
                "use my_alias::{Store, helper};\n\npub fn run(store: &Store) {\n    helper();\n    store.open();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "app/src/lib.rs::run", "inner_core/src/lib.rs::helper");
    assert_edge(
        &dag,
        "app/src/lib.rs::run",
        "inner_core/src/lib.rs::Store.open",
    );
}

/// `NonNull<Chunk>::as_ref()` and `as_mut()` unwrapping to call workspace methods on `Chunk`.
#[test]
fn rust_nonnull_as_ref_and_as_mut() {
    let dag = build_calls_dag(
        "rust_nonnull_as_ref_and_as_mut",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"arena_demo\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "use core::ptr::NonNull;\n\npub struct Chunk {\n    pub size: usize,\n}\n\nimpl Chunk {\n    pub fn capacity(&self) -> usize {\n        self.size\n    }\n\n    pub fn reset(&mut self) {\n        self.size = 0;\n    }\n}\n\npub unsafe fn inspect(ptr: NonNull<Chunk>) -> usize {\n    let chunk = unsafe { ptr.as_ref() };\n    chunk.capacity()\n}\n\npub unsafe fn clear(mut ptr: NonNull<Chunk>) {\n    let chunk = unsafe { ptr.as_mut() };\n    chunk.reset();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::inspect", "src/lib.rs::Chunk.capacity");
    assert_edge(&dag, "src/lib.rs::clear", "src/lib.rs::Chunk.reset");
}

/// In-repo `collections::String` and `collections::Vec` shadowing stdlib types and calling their own in-repo methods.
#[test]
fn rust_in_repo_collections_shadowing_stdlib() {
    let dag = build_calls_dag(
        "rust_in_repo_collections_shadowing_stdlib",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"custom_col\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/collections/mod.rs",
                "pub struct String {\n    len: usize,\n}\n\nimpl String {\n    pub fn new_in() -> Self {\n        Self { len: 0 }\n    }\n\n    pub fn push_char(&mut self) {\n        self.len += 1;\n    }\n}\n\npub struct Vec<T> {\n    len: usize,\n    _marker: core::marker::PhantomData<T>,\n}\n\nimpl<T> Vec<T> {\n    pub fn with_capacity_in() -> Self {\n        Self {\n            len: 0,\n            _marker: core::marker::PhantomData,\n        }\n    }\n\n    pub fn push_item(&mut self) {\n        self.len += 1;\n    }\n}\n",
            ),
            (
                "src/lib.rs",
                "pub mod collections;\n\nuse crate::collections::{String, Vec};\n\npub fn build() {\n    let mut s = String::new_in();\n    s.push_char();\n    let mut v: Vec<u8> = Vec::with_capacity_in();\n    v.push_item();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::build",
        "src/collections/mod.rs::String.new_in",
    );
    assert_edge(
        &dag,
        "src/lib.rs::build",
        "src/collections/mod.rs::String.push_char",
    );
    assert_edge(
        &dag,
        "src/lib.rs::build",
        "src/collections/mod.rs::Vec.with_capacity_in",
    );
    assert_edge(
        &dag,
        "src/lib.rs::build",
        "src/collections/mod.rs::Vec.push_item",
    );
}

/// `impl Hash for Deref<Target = str>` and `Deref<Target = [T]>` delegating to `(**self).hash(state)` must not emit a self-edge.
#[test]
fn rust_deref_hash_delegation_no_self_edge() {
    let dag = build_calls_dag(
        "rust_deref_hash_delegation_no_self_edge",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"deref_hash\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "use core::hash::{Hash, Hasher};\nuse core::ops::Deref;\n\npub struct MyString {\n    buf: &'static str,\n}\n\nimpl Deref for MyString {\n    type Target = str;\n\n    fn deref(&self) -> &str {\n        self.buf\n    }\n}\n\nimpl Hash for MyString {\n    fn hash<H: Hasher>(&self, state: &mut H) {\n        (**self).hash(state);\n    }\n}\n\npub struct MyVec<T> {\n    items: &'static [T],\n}\n\nimpl<T> Deref for MyVec<T> {\n    type Target = [T];\n\n    fn deref(&self) -> &[T] {\n        self.items\n    }\n}\n\nimpl<T: Hash> Hash for MyVec<T> {\n    fn hash<H: Hasher>(&self, state: &mut H) {\n        (**self).hash(state);\n    }\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(
        &dag,
        "src/lib.rs::MyString.hash",
        "src/lib.rs::MyString.hash",
    );
    assert_no_certain_edge(&dag, "src/lib.rs::MyVec.hash", "src/lib.rs::MyVec.hash");
}

/// Custom type `MyResult<T> = Result<T, MyError>` unwrapped with `?` operator calling a method on `T`.
#[test]
fn rust_custom_result_alias_try_operator() {
    let dag = build_calls_dag(
        "rust_custom_result_alias_try_operator",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"alias_result\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub struct MyError;\npub type MyResult<T> = Result<T, MyError>;\n\npub struct Token;\n\nimpl Token {\n    pub fn finish(&self) {}\n}\n\npub fn make_token() -> MyResult<Token> {\n    Ok(Token)\n}\n\npub fn process() -> MyResult<()> {\n    let tok = make_token()?;\n    tok.finish();\n    Ok(())\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::process", "src/lib.rs::make_token");
    assert_edge(&dag, "src/lib.rs::process", "src/lib.rs::Token.finish");
}

/// Type alias `AstExpr = ExprP<()>` resolving a method call directly on `ExprP`.
#[test]
fn rust_parameterized_ast_type_alias_method() {
    let dag = build_calls_dag(
        "rust_parameterized_ast_type_alias_method",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"ast_alias\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub struct ExprP<P> {\n    pub payload: P,\n}\n\nimpl<P> ExprP<P> {\n    pub fn eval(&self) {}\n}\n\npub type AstExpr = ExprP<()>;\n\npub fn visit(expr: &AstExpr) {\n    expr.eval();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::visit", "src/lib.rs::ExprP.eval");
}

/// Struct with `#[derive(Clone, Serialize)]` and custom `Dupe` trait calling both `dupe()` and inherent methods.
#[test]
fn rust_derive_struct_with_dupe_trait() {
    let dag = build_calls_dag(
        "rust_derive_struct_with_dupe_trait",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"dupe_derive\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub trait Dupe {\n    fn dupe(&self) -> Self;\n}\n\n#[derive(Clone, Serialize)]\npub struct Node {\n    pub id: u32,\n}\n\nimpl Dupe for Node {\n    fn dupe(&self) -> Self {\n        Self { id: self.id }\n    }\n}\n\nimpl Node {\n    pub fn label(&self) -> u32 {\n        self.id\n    }\n}\n\npub fn clone_and_read(node: &Node) -> u32 {\n    let copy = node.dupe();\n    copy.label()\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::clone_and_read", "src/lib.rs::Node.dupe");
    assert_edge(&dag, "src/lib.rs::clone_and_read", "src/lib.rs::Node.label");
}

/// `Option::map_or_else` and `Result::and_then` combinators preserving inner workspace type across closures.
#[test]
fn rust_option_result_combinators_preserve_type() {
    let dag = build_calls_dag(
        "rust_option_result_combinators_preserve_type",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"combinators\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "#[derive(Clone, Copy)]\npub struct Item;\n\nimpl Item {\n    pub fn default_val(&self) -> usize {\n        0\n    }\n\n    pub fn score(&self) -> usize {\n        1\n    }\n\n    pub fn validate(&self) -> Result<Self, ()> {\n        Ok(Item)\n    }\n}\n\npub fn measure_opt(opt: Option<Item>, fallback: &Item) -> usize {\n    opt.map_or_else(|| fallback.default_val(), |item| item.score())\n}\n\npub fn chain_res(res: Result<Item, ()>) -> usize {\n    let _ = res.and_then(|item| item.validate());\n    res.map_err(|_| ())\n        .map_or_else(|_| 0, |ok_item| ok_item.score())\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::measure_opt",
        "src/lib.rs::Item.default_val",
    );
    assert_edge(&dag, "src/lib.rs::measure_opt", "src/lib.rs::Item.score");
    assert_edge(&dag, "src/lib.rs::chain_res", "src/lib.rs::Item.validate");
    assert_edge(&dag, "src/lib.rs::chain_res", "src/lib.rs::Item.score");
}

/// Generic associated-type fields (`singleton: C::Singleton`) and parameters resolving through trait associated-type bounds (`type Singleton: Choice`) to `Choice.with_scope`.
#[test]
fn rust_generic_assoc_type_field_and_param() {
    let dag = build_calls_dag(
        "rust_generic_assoc_type_field_and_param",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"assoc_bounds\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub trait Choice {\n    fn with_scope(&self) {}\n}\n\npub trait Config {\n    type Singleton: Choice;\n}\n\npub struct Impl<C: Config> {\n    pub singleton: C::Singleton,\n}\n\nimpl<C: Config> Impl<C> {\n    pub fn enter(&self) {\n        self.singleton.with_scope();\n    }\n}\n\npub fn enter_param<C: Config>(singleton: C::Singleton) {\n    singleton.with_scope();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Impl.enter",
        "src/lib.rs::Choice.with_scope",
    );
    assert_edge(
        &dag,
        "src/lib.rs::enter_param",
        "src/lib.rs::Choice.with_scope",
    );
}

/// Inherent `Option::as_ref()` shadows an in-repo foreign-type trait impl (`impl MyTrait for Option<T> { fn as_ref(&self) }`), so `opt.as_ref()` preserves `Option<Item>` and must not resolve to `Option.as_ref`.
#[test]
fn rust_option_as_ref_shadows_foreign_trait_impl() {
    let dag = build_calls_dag(
        "rust_option_as_ref_shadows_foreign_trait_impl",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"option_shadow\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub trait MyTrait {\n    fn as_ref(&self);\n}\n\nimpl<T> MyTrait for Option<T> {\n    fn as_ref(&self) {}\n}\n\npub struct Item;\n\nimpl Item {\n    pub fn inspect(&self) {}\n}\n\npub fn check(opt: Option<Item>) {\n    if let Some(inner) = opt.as_ref() {\n        inner.inspect();\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::check", "src/lib.rs::Item.inspect");
    assert_no_certain_edge(&dag, "src/lib.rs::check", "src/lib.rs::Option.as_ref");
}

/// `Option<Value>` and `&[AtomicRevision]` receivers unwrapping and iterating to invoke workspace methods `val.assert_validated()` and `rev.load()`.
#[test]
fn rust_option_value_and_slice_atomic_revision_receivers() {
    let dag = build_calls_dag(
        "rust_option_value_and_slice_atomic_revision_receivers",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"opt_slice_receivers\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub struct Value;\n\nimpl Value {\n    pub fn assert_validated(&self) {}\n}\n\npub struct AtomicRevision;\n\nimpl AtomicRevision {\n    pub fn load(&self) -> usize {\n        0\n    }\n}\n\npub fn verify_value(opt: Option<Value>) {\n    if let Some(val) = opt {\n        val.assert_validated();\n    }\n}\n\npub fn verify_revs(revs: &[AtomicRevision]) -> usize {\n    let mut total = 0;\n    for rev in revs {\n        total += rev.load();\n    }\n    total\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::verify_value",
        "src/lib.rs::Value.assert_validated",
    );
    assert_edge(
        &dag,
        "src/lib.rs::verify_revs",
        "src/lib.rs::AtomicRevision.load",
    );
}

/// Type alias `SharedMut<T> = Rc<RefCell<T>>` inherits the in-file trait impl `impl<T> ShareableMut<T> for Rc<RefCell<T>>` in the type DAG.
#[test]
fn rust_alias_inheriting_external_trait_impl() {
    let dag = build_types_dag(
        "rust_alias_inheriting_external_trait_impl",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"alias_trait\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "use core::cell::RefCell;\nuse std::rc::Rc;\n\npub trait ShareableMut<T> {\n    fn read_val(&self) -> &T;\n}\n\npub type SharedMut<T> = Rc<RefCell<T>>;\n\nimpl<T> ShareableMut<T> for Rc<RefCell<T>> {\n    fn read_val(&self) -> &T {\n        todo!()\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::SharedMut", "src/lib.rs::ShareableMut");
}

/// Concrete generic-struct alias type `SyntaxObj = RawObj<Token<Interned>>` instantiates its field type so `obj.ty.resolve()` resolves to `Token.resolve`.
#[test]
fn rust_concrete_generic_struct_alias_field_methods() {
    let dag = build_calls_dag(
        "rust_concrete_generic_struct_alias_field_methods",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"generic_alias_fields\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub struct Interned;\n\npub struct Token<T> {\n    pub inner: T,\n}\n\nimpl<T> Token<T> {\n    pub fn resolve(&self) {}\n}\n\npub struct RawObj<T> {\n    pub ty: T,\n}\n\npub type SyntaxObj = RawObj<Token<Interned>>;\n\npub fn inspect(obj: &SyntaxObj) {\n    obj.ty.resolve();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::inspect", "src/lib.rs::Token.resolve");
}

/// `impl Deref for VecWrapper { type Target = [Instr]; }` enables indexed field access `self.instrs[ip].payload.to_usize()` to resolve to `Payload.to_usize`.
#[test]
fn rust_deref_target_slice_indexed_field_call() {
    let dag = build_calls_dag(
        "rust_deref_target_slice_indexed_field_call",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"deref_slice_index\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "use core::ops::Deref;\n\npub struct Payload;\n\nimpl Payload {\n    pub fn to_usize(&self) -> usize {\n        0\n    }\n}\n\npub struct Instr {\n    pub payload: Payload,\n}\n\npub struct VecWrapper {\n    inner: Vec<Instr>,\n}\n\nimpl Deref for VecWrapper {\n    type Target = [Instr];\n\n    fn deref(&self) -> &[Instr] {\n        &self.inner\n    }\n}\n\npub struct Machine {\n    instrs: VecWrapper,\n}\n\nimpl Machine {\n    pub fn decode(&self, ip: usize) -> usize {\n        self.instrs[ip].payload.to_usize()\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Machine.decode",
        "src/lib.rs::Payload.to_usize",
    );
}

/// Slice pattern (`[x, rest @ ..]`) and captured pattern (`n @ Val::Int(_)`) bindings propagate receiver types to method calls.
#[test]
fn rust_slice_and_captured_pattern_bindings() {
    let dag = build_calls_dag(
        "rust_slice_and_captured_pattern_bindings",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"pattern_bindings\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub struct Inner;\n\nimpl Inner {\n    pub fn eval(&self) {}\n}\n\npub enum Val {\n    Int(Inner),\n}\n\nimpl Val {\n    pub fn tag(&self) {}\n}\n\npub fn process(items: &[Inner], val: Val) {\n    if let [x, rest @ ..] = items {\n        x.eval();\n        for item in rest {\n            item.eval();\n        }\n    }\n    if let n @ Val::Int(_) = val {\n        n.tag();\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::process", "src/lib.rs::Inner.eval");
    assert_edge(&dag, "src/lib.rs::process", "src/lib.rs::Val.tag");
}

/// Uninitialized local (`let mut x; x = make_item(); x.run()`) binds its type from the later assignment RHS.
#[test]
fn rust_delayed_assignment_binding() {
    let dag = build_calls_dag(
        "rust_delayed_assignment_binding",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"delayed_assign\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub struct Item;\n\nimpl Item {\n    pub fn run(&self) {}\n}\n\npub fn make_item() -> Item {\n    Item\n}\n\npub fn exec() {\n    let mut x;\n    x = make_item();\n    x.run();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::exec", "src/lib.rs::make_item");
    assert_edge(&dag, "src/lib.rs::exec", "src/lib.rs::Item.run");
}

/// Extension trait method on a primitive literal receiver (`true.into_val()`) resolves to `bool.into_val`.
#[test]
fn rust_primitive_extension_trait_call() {
    let dag = build_calls_dag(
        "rust_primitive_extension_trait_call",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"prim_ext\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub trait IntoVal {\n    fn into_val(self);\n}\n\nimpl IntoVal for bool {\n    fn into_val(self) {}\n}\n\npub fn convert() {\n    true.into_val();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::convert", "src/lib.rs::bool.into_val");
}

/// Verify calls through unsafe block return binding and trait object source method return type resolution.
#[test]
fn rust_unsafe_block_trait_object_source() {
    let dag = build_calls_dag(
        "rust_unsafe_block_trait_object_source",
        &[
            (
                "src/lib.rs",
                "pub trait StdError {\n    fn source(&self) -> Option<&(dyn StdError + Send + Sync + 'static)> {\n        None\n    }\n}\n",
            ),
            (
                "src/error.rs",
                "use crate::StdError;\n\npub struct ErrorImpl;\n\nimpl ErrorImpl {\n    pub fn error(self) -> &(dyn StdError + Send + Sync + 'static) {\n        panic!()\n    }\n    pub fn source(&self) -> Option<&(dyn StdError + Send + Sync + 'static)> {\n        self.error().source()\n    }\n}\n",
            ),
            (
                "src/fmt.rs",
                "use crate::error::ErrorImpl;\n\npub struct ErrorImpl;\n\nimpl ErrorImpl {\n    pub fn debug(this: crate::error::ErrorImpl) {\n        let error = unsafe { crate::error::ErrorImpl::error(this) };\n        error.source();\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/fmt.rs::ErrorImpl.debug",
        "src/lib.rs::StdError.source",
    );
    assert_edge(
        &dag,
        "src/error.rs::ErrorImpl.source",
        "src/lib.rs::StdError.source",
    );
}

/// Multi-file binary crate structure with cross-module function and method calls for application setup and output handling.
#[test]
fn rust_multi_file_app_module_calls() {
    let dag = build_calls_dag(
        "rust_multi_file_app_module_calls",
        &[
            (
                "src/app.rs",
                "pub mod cli_app;\npub mod controller;\npub mod output;\n\npub struct App;\n\nimpl App {\n    pub fn matches(&self) {\n        crate::cli_app::build_app();\n    }\n}\n\npub fn env_no_color() {}\n",
            ),
            (
                "src/cli_app.rs",
                "pub fn build_app() {\n    crate::app::env_no_color();\n}\n",
            ),
            (
                "src/controller.rs",
                "pub struct Controller;\n\nimpl Controller {\n    pub fn run_with_error_handler(&self) {\n        crate::output::OutputType::stdout();\n    }\n}\n",
            ),
            (
                "src/output.rs",
                "pub struct OutputType;\n\nimpl OutputType {\n    pub fn stdout() {}\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/app.rs::App.matches", "src/cli_app.rs::build_app");
    assert_edge(
        &dag,
        "src/cli_app.rs::build_app",
        "src/app.rs::env_no_color",
    );
    assert_edge(
        &dag,
        "src/controller.rs::Controller.run_with_error_handler",
        "src/output.rs::OutputType.stdout",
    );
}

/// Tests `self.data.with_mut(..)` on `AtomicPtr` calling `with_mut` method through trait import.
#[test]
fn rust_atomic_ptr_with_mut() {
    let dag = build_calls_dag(
        "rust_atomic_ptr_with_mut",
        &[
            (
                "src/sync_ptr.rs",
                "pub struct AtomicPtr<T>(T);\npub trait AtomicMut<T> {\n    fn with_mut<F, R>(&mut self, f: F) -> R where F: FnOnce(&mut T) -> R;\n}\nimpl<T> AtomicMut<T> for AtomicPtr<T> {\n    fn with_mut<F, R>(&mut self, f: F) -> R where F: FnOnce(&mut T) -> R { f(&mut self.0) }\n}\n",
            ),
            (
                "src/chunk.rs",
                "use crate::sync_ptr::AtomicMut;\npub struct Chunk {\n    data: super::sync_ptr::AtomicPtr<()>,\n}\nimpl Chunk {\n    pub fn data_mut(&mut self) {\n        self.data.with_mut(|_| {});\n    }\n}\n",
            ),
            (
                "Cargo.toml",
                "[package]\nname = \"sync_buf_demo\"\nversion = \"0.1.0\"\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/chunk.rs::Chunk.data_mut",
        "src/sync_ptr.rs::AtomicPtr.with_mut",
    );
}

/// Tests trait bound generic `B: Buf` forwarding method calls to `advance`.
#[test]
fn rust_buf_trait_advance() {
    let dag = build_calls_dag(
        "rust_buf_trait_advance",
        &[
            (
                "src/buf/reader.rs",
                "pub trait Buf {\n    fn advance(&mut self, cnt: usize);\n}\npub struct Reader<B> {\n    buf: B,\n}\nimpl<B: Buf + Sized> Reader<B> {\n    pub fn consume(&mut self, amt: usize) {\n        self.buf.advance(amt);\n    }\n}\n",
            ),
            (
                "Cargo.toml",
                "[package]\nname = \"buf_reader_demo\"\nversion = \"0.1.0\"\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/buf/reader.rs::Reader.consume",
        "src/buf/reader.rs::Buf.advance",
    );
}

/// Tests trait bound generic `B: BufMut` forwarding method calls to `remaining_mut`.
#[test]
fn rust_buf_mut_remaining() {
    let dag = build_calls_dag(
        "rust_buf_mut_remaining",
        &[
            (
                "src/buf/writer.rs",
                "pub trait BufMut {\n    fn remaining_mut(&self) -> usize;\n}\npub struct Writer<B> {\n    buf: B,\n}\nimpl<B: BufMut + Sized> Writer<B> {\n    pub fn write(&self) -> usize {\n        self.buf.remaining_mut()\n    }\n}\n",
            ),
            (
                "Cargo.toml",
                "[package]\nname = \"buf_writer_demo\"\nversion = \"0.1.0\"\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/buf/writer.rs::Writer.write",
        "src/buf/writer.rs::BufMut.remaining_mut",
    );
}

/// Tests function-pointer struct fields naming types creating type edges.
#[test]
fn rust_vtable_function_pointers() {
    let dag = build_types_dag(
        "rust_vtable_function_pointers",
        &[
            (
                "src/chunk.rs",
                "use crate::chunk_mut::ChunkMut;\npub struct Chunk;\npub struct Vtable {\n    pub clone: unsafe fn(&super::sync_ptr::AtomicPtr<()>, *const u8, usize) -> Chunk,\n    pub into_mut: unsafe fn() -> ChunkMut,\n}\n",
            ),
            ("src/chunk_mut.rs", "pub struct ChunkMut;\n"),
            (
                "Cargo.toml",
                "[package]\nname = \"vtable_demo\"\nversion = \"0.1.0\"\n",
            ),
        ],
    );
    assert_edge(&dag, "src/chunk.rs::Vtable", "src/chunk.rs::Chunk");
    assert_edge(&dag, "src/chunk.rs::Vtable", "src/chunk_mut.rs::ChunkMut");
}

/// Tests `unsafe impl BufMut` on slice calling `advance_mut`.
#[test]
fn rust_unsafe_impl_buf_mut() {
    let dag = build_calls_dag(
        "rust_unsafe_impl_buf_mut",
        &[
            (
                "src/buf/buf_mut.rs",
                "pub trait BufMut {\n    fn advance_mut(&mut self, cnt: usize);\n}\nunsafe impl BufMut for &mut [u8] {\n    fn advance_mut(&mut self, cnt: usize) {}\n}\npub fn put_slice(b: &mut [u8], amt: usize) {\n    b.advance_mut(amt);\n}\n",
            ),
            (
                "Cargo.toml",
                "[package]\nname = \"slice_buf_demo\"\nversion = \"0.1.0\"\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/buf/buf_mut.rs::put_slice",
        "src/buf/buf_mut.rs::slice_u8.advance_mut",
    );
}

/// Generic trait method dispatches and non-ambiguous inherent receiver calls in Rust.
#[test]
fn rust_generic_trait_bound_dispatch() {
    let dag = build_calls_dag(
        "rust_generic_trait_bound_dispatch",
        &[
            (
                "src/iter.rs",
                "pub trait StreamIter {\n    fn drive_unindexed<C>(self, consumer: C);\n}\npub trait IndexedIter: StreamIter {\n    fn with_producer<CB>(self, callback: CB);\n}\npub trait ConsumerCallback {\n    fn callback(self);\n}\npub struct Cloned<I> {\n    pub base: I,\n}\nimpl<I: StreamIter> Cloned<I> {\n    pub fn run<C>(self, consumer: C) {\n        self.base.drive_unindexed(consumer);\n    }\n}\npub struct Callback<CB> {\n    pub callback: CB,\n}\nimpl<CB: ConsumerCallback> Callback<CB> {\n    pub fn callback(self) {\n        self.callback.callback();\n    }\n}\npub struct CallbackA<B> {\n    pub b: B,\n}\nimpl<B: IndexedIter> CallbackA<B> {\n    pub fn callback(self) {\n        self.b.with_producer(());\n    }\n}\n",
            ),
            (
                "src/flat.rs",
                "pub struct ConsumerA;\npub struct ConsumerB;\nimpl ConsumerA {\n    pub fn full(&self) {}\n}\nimpl ConsumerB {\n    pub fn full(&self) {}\n}\npub fn test_fn(c: ConsumerA) {\n    c.full();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/iter.rs::Cloned.run",
        "src/iter.rs::StreamIter.drive_unindexed",
    );
    assert_edge(
        &dag,
        "src/iter.rs::Callback.callback",
        "src/iter.rs::ConsumerCallback.callback",
    );
    assert_edge(
        &dag,
        "src/iter.rs::CallbackA.callback",
        "src/iter.rs::IndexedIter.with_producer",
    );
    assert_edge(&dag, "src/flat.rs::test_fn", "src/flat.rs::ConsumerA.full");
    assert_no_certain_edge(&dag, "src/flat.rs::test_fn", "src/flat.rs::ConsumerB.full");
}

/// Multi-module static-analysis edge cases spanning trait objects, associated error types, `RefCell` borrows, and macro non-calls.
#[test]
fn rust_multi_crate_trait_and_struct_calls() {
    let dag = build_calls_dag(
        "rust_multi_crate_trait_and_struct_calls",
        &[
            (
                "src/lib.rs",
                "pub mod engine;\npub mod flags;\npub mod runner;\npub mod util;\npub mod counter;\npub mod doc;\n",
            ),
            (
                "src/engine.rs",
                "pub trait Engine {\n    fn find_at(&self, haystack: &str, at: usize) -> bool;\n    fn find(&self, haystack: &str) -> bool {\n        self.find_at(haystack, 0)\n    }\n    fn new_captures(&self) {}\n}\n\npub struct Alpha;\nimpl Engine for Alpha {\n    fn find_at(&self, _haystack: &str, _at: usize) -> bool { true }\n}\n",
            ),
            (
                "src/util.rs",
                "use crate::engine::{Alpha, Engine};\npub trait Replacer {\n    fn allocate(&self);\n}\npub struct AlphaReplacer;\nimpl Replacer for AlphaReplacer {\n    fn allocate(&self) {\n        let m: &dyn Engine = &Alpha;\n        m.new_captures();\n    }\n}\n",
            ),
            (
                "src/flags.rs",
                "pub trait Flag {\n    fn name_long(&self) -> &str;\n    fn update(&self, val: &str);\n}\npub fn generate(flag: &dyn Flag) {\n    let _ = flag.name_long();\n}\npub struct ConcreteFlag;\nimpl Flag for ConcreteFlag {\n    fn name_long(&self) -> &str { \"foo\" }\n    fn update(&self, _val: &str) {}\n}\npub struct Parser {\n    pub flag: &'static dyn Flag,\n}\nimpl Parser {\n    pub fn parse(&self) {\n        self.flag.update(\"val\");\n    }\n}\n",
            ),
            (
                "src/runner.rs",
                "pub trait SinkError {\n    fn error_io(&self);\n}\npub struct IoErr;\nimpl SinkError for IoErr {\n    fn error_io(&self) {}\n}\npub trait Sink {\n    type Error: SinkError;\n}\npub struct JsonSink;\nimpl Sink for JsonSink {\n    type Error = IoErr;\n}\npub struct Runner;\nimpl Runner {\n    pub fn run_path<S: Sink>(&self, _sink: &S) {\n        S::Error::error_io(&IoErr);\n    }\n}\n",
            ),
            (
                "src/doc.rs",
                "pub fn write() {}\npub fn generate_doc() {\n    let mut out = String::new();\n    let _ = write!(out, \"test\");\n}\n",
            ),
            (
                "src/counter.rs",
                "pub struct CounterWriter<W>(W);\nimpl<W> CounterWriter<W> {\n    pub fn total_count(&self) -> usize { 0 }\n    pub fn into_inner(self) -> W { self.0 }\n}\npub struct Standard<W> {\n    wtr: core::cell::RefCell<CounterWriter<W>>,\n}\nimpl<W> Standard<W> {\n    pub fn has_written(&self) -> bool {\n        self.wtr.borrow().total_count() > 0\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/engine.rs::Engine.find",
        "src/engine.rs::Engine.find_at",
    );
    assert_edge(
        &dag,
        "src/engine.rs::Engine.find_at",
        "src/engine.rs::Alpha.find_at",
    );
    assert_edge(
        &dag,
        "src/util.rs::AlphaReplacer.allocate",
        "src/engine.rs::Engine.new_captures",
    );
    assert_edge(
        &dag,
        "src/flags.rs::generate",
        "src/flags.rs::Flag.name_long",
    );
    assert_edge(
        &dag,
        "src/flags.rs::Parser.parse",
        "src/flags.rs::Flag.update",
    );
    assert_edge(
        &dag,
        "src/runner.rs::SinkError.error_io",
        "src/runner.rs::IoErr.error_io",
    );
    assert_edge(
        &dag,
        "src/runner.rs::Runner.run_path",
        "src/runner.rs::SinkError.error_io",
    );
    assert_edge(
        &dag,
        "src/counter.rs::Standard.has_written",
        "src/counter.rs::CounterWriter.total_count",
    );
    assert_no_certain_edge(&dag, "src/doc.rs::generate_doc", "src/doc.rs::write");
}

/// Block statement call binding inside methods.
#[test]
fn rust_macro_block_calls() {
    let dag = build_calls_dag(
        "rust_macro_block_calls",
        &[(
            "src/de.rs",
            "pub struct MapAccess;\nimpl MapAccess {\n    pub fn new(_d: &Reader) -> Self { Self }\n}\npub struct Reader;\nimpl Reader {\n    pub fn eat_char(&self) {}\n    pub fn deserialize_map(&self) {\n        self.eat_char();\n        let _ret = MapAccess::new(self);\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "src/de.rs::Reader.deserialize_map",
        "src/de.rs::Reader.eat_char",
    );
    assert_edge(
        &dag,
        "src/de.rs::Reader.deserialize_map",
        "src/de.rs::MapAccess.new",
    );
}

/// Private inline module path-qualified function calls vs sibling module shadowing.
#[test]
fn rust_private_inline_module_calls() {
    let dag = build_calls_dag(
        "rust_private_inline_module_calls",
        &[(
            "src/arith/math.rs",
            "mod small {\n    pub fn iadd() {}\n}\nmod large {\n    pub fn iadd() {}\n}\nmod scalar {\n    pub fn iadd() {}\n}\npub struct Math;\nimpl Math {\n    pub fn iadd_small(&self) {\n        small::iadd();\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "src/arith/math.rs::Math.iadd_small",
        "src/arith/math.rs::small.iadd",
    );
    assert_no_certain_edge(
        &dag,
        "src/arith/math.rs::Math.iadd_small",
        "src/arith/math.rs::large.iadd",
    );
    assert_no_certain_edge(
        &dag,
        "src/arith/math.rs::Math.iadd_small",
        "src/arith/math.rs::scalar.iadd",
    );
}

/// Trait impl dispatch and path-imported struct method calls across modules.
#[test]
fn rust_trait_impl_override_calls() {
    let dag = build_calls_dag(
        "rust_trait_impl_override_calls",
        &[
            ("src/lib.rs", "pub mod float;\npub mod cached;\n"),
            (
                "src/float.rs",
                "pub struct FloatVal;\nimpl FloatVal {\n    pub fn get_powers(&self) {}\n}\n",
            ),
            (
                "src/cached.rs",
                "use super::float::FloatVal;\npub trait PathCache {\n    fn get_powers(&self);\n}\nimpl PathCache for FloatVal {\n    fn get_powers(&self) {\n        self.get_powers();\n    }\n}\npub fn use_cache<C: PathCache>(c: &C) {\n    c.get_powers();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/cached.rs::use_cache",
        "src/cached.rs::PathCache.get_powers",
    );
    assert_edge(
        &dag,
        "src/cached.rs::PathCache.get_powers",
        "src/cached.rs::FloatVal.get_powers",
    );
}

/// Type alias resolution vs module import disambiguation.
#[test]
fn rust_type_alias_and_import_types() {
    let dag = build_types_dag(
        "rust_type_alias_and_import_types",
        &[
            (
                "src/error.rs",
                "pub struct Error;\npub type Result<T> = Result<T, Error>;\npub struct Adapter;\n",
            ),
            (
                "src/ser.rs",
                "use crate::error::Error;\npub struct Adapter;\n",
            ),
        ],
    );
    assert_edge(&dag, "src/error.rs::Result", "src/error.rs::Error");
    assert_no_certain_edge(&dag, "src/ser.rs::Adapter", "src/error.rs::Error");
}

/// Primitive inherent method shadowing vs trait method without import.
#[test]
fn rust_primitive_inherent_shadowing() {
    let dag = build_calls_dag(
        "rust_primitive_inherent_shadowing",
        &[
            (
                "src/num_ext.rs",
                "pub trait NumExt {\n    fn to_bits(self) -> u64;\n}\nimpl NumExt for f64 {\n    fn to_bits(self) -> u64 { 0 }\n}\n",
            ),
            (
                "src/number.rs",
                "pub struct N;\nimpl N {\n    pub fn hash(&self) {\n        let f: f64 = 1.0;\n        let _ = f.to_bits();\n    }\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "src/number.rs::N.hash", "src/num_ext.rs::f64.to_bits");
}

/// Associated function resolution on lowercase struct names.
#[test]
fn rust_lowercase_struct_associated_fn() {
    let dag = build_calls_dag(
        "rust_lowercase_struct_associated_fn",
        &[
            (
                "src/instructions.rs",
                "pub struct data24;\nimpl data24 {\n    pub fn from_usize(_n: usize) -> Self { data24 }\n}\n",
            ),
            (
                "src/labels.rs",
                "use crate::instructions::data24;\npub struct ItemInstruction;\nimpl ItemInstruction {\n    pub fn payload(&self) -> data24 {\n        data24::from_usize(10)\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/labels.rs::ItemInstruction.payload",
        "src/instructions.rs::data24.from_usize",
    );
}

/// Method resolution with smart pointer auto-deref preferring inherent method over trait method.
#[test]
fn rust_smart_pointer_autoderef_method() {
    let dag = build_calls_dag(
        "rust_smart_pointer_autoderef_method",
        &[
            (
                "src/values.rs",
                "pub struct InnerVal;\nimpl InnerVal {\n    pub fn compute(&self) {}\n}\npub struct Ptr<T>(pub T);\nimpl<T> std::ops::Deref for Ptr<T> {\n    type Target = T;\n    fn deref(&self) -> &Self::Target { &self.0 }\n}\n",
            ),
            (
                "src/meta_ops.rs",
                "use crate::values::{InnerVal, Ptr};\npub trait CustomTrait {\n    fn compute(&self);\n}\nimpl CustomTrait for InnerVal {\n    fn compute(&self) {}\n}\npub struct Analyzer;\nimpl Analyzer {\n    pub fn inspect(&self, l: &Ptr<InnerVal>) {\n        l.compute();\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/meta_ops.rs::Analyzer.inspect",
        "src/values.rs::InnerVal.compute",
    );
    assert_no_certain_edge(
        &dag,
        "src/meta_ops.rs::Analyzer.inspect",
        "src/meta_ops.rs::CustomTrait.compute",
    );
}

/// Verify that multi-file binary crate roots under `src/bin/<name>/` correctly resolve internal module paths and function calls.
#[test]
fn rust_bin_crate_roots() {
    let dag = build_calls_dag(
        "rust_bin_crate_roots",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            (
                "src/bin/alpha/main.rs",
                "mod helper;\n\nfn main() {\n    helper::run();\n}\n",
            ),
            (
                "src/bin/alpha/helper.rs",
                "pub fn run() {\n    sub();\n}\n\nfn sub() {}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/bin/alpha/main.rs::main",
        "src/bin/alpha/helper.rs::run",
    );
    assert_edge(
        &dag,
        "src/bin/alpha/helper.rs::run",
        "src/bin/alpha/helper.rs::sub",
    );
}

/// Cargo `[lib]` name resolution and cross-crate auto-deref element fallback.
#[test]
fn rust_cargo_lib_name_and_deref_elem() {
    let dag = build_calls_dag(
        "rust_cargo_lib_name_and_deref_elem",
        &[
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"store-pkg\", \"app\"]\n",
            ),
            (
                "store-pkg/Cargo.toml",
                "[package]\nname = \"store-pkg\"\nversion = \"0.1.0\"\n\n[lib]\nname = \"store\"\n",
            ),
            (
                "store-pkg/src/lib.rs",
                "pub struct Alpha;\nimpl Alpha {\n    pub fn run(&self) {}\n}\npub struct Store<T>(pub T);\nimpl<T> core::ops::Deref for Store<T> {\n    type Target = T;\n    fn deref(&self) -> &T { &self.0 }\n}\n",
            ),
            (
                "app/Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\nstore-pkg = { path = \"../store-pkg\" }\n",
            ),
            (
                "app/src/main.rs",
                "use store::{Alpha, Store};\n\nfn main(s: &Store<Alpha>) {\n    s.run();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "app/src/main.rs::main",
        "store-pkg/src/lib.rs::Alpha.run",
    );
}

/// Dereferencing an `Rc<Beta>` field resolves calls to `Beta` methods.
#[test]
fn rust_rc_deref_unwrap() {
    let dag = build_calls_dag(
        "rust_rc_deref_unwrap",
        &[(
            "src/lib.rs",
            "struct Beta;\nimpl Beta {\n    fn helper(&self) {}\n}\nstruct Alpha {\n    val: std::rc::Rc<Beta>,\n}\nimpl Alpha {\n    fn run(&self) {\n        (*self.val).helper();\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "src/lib.rs::Alpha.run", "src/lib.rs::Beta.helper");
}

/// Quote-aware call arg stripping and bounded method type-param returns.
#[test]
fn rust_quote_aware_and_bounded_return() {
    let dag = build_calls_dag(
        "rust_quote_aware_and_bounded_return",
        &[(
            "main.rs",
            "pub struct Alpha<T> {\n    pub value: T,\n}\nimpl<T: Default> Alpha<T> {\n    pub fn run(&self) -> T {\n        self.value\n    }\n}\npub fn helper() {\n    let a = Alpha { value: 0 };\n    let _ = a.run();\n}\n",
        )],
    );
    assert_edge(&dag, "main.rs::helper", "main.rs::Alpha.run");
}

/// Handle arbitrary self receivers like `Pin<&mut Self>` and `Pin::new` wrapper derefs.
#[test]
fn rust_arbitrary_self_pin() {
    let dag = build_calls_dag(
        "rust_arbitrary_self_pin",
        &[(
            "lib.rs",
            "use std::pin::Pin;\nstruct Alpha {\n    beta: Beta,\n}\nstruct Beta;\nimpl Beta {\n    fn helper(&mut self) {}\n}\nimpl Alpha {\n    fn run(self: Pin<&mut Self>) {\n        Pin::new(&mut self.beta).helper();\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "lib.rs::Alpha.run", "lib.rs::Beta.helper");
}

/// Handle slice impls (`[u8]`) and method receiver resolution for slice owners.
#[test]
fn rust_slice_impl_method() {
    let dag = build_calls_dag(
        "rust_slice_impl_method",
        &[(
            "lib.rs",
            "impl [u8] {\n    fn helper(&self) {}\n    fn run(&self) {\n        self.helper();\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "lib.rs::slice_u8.run", "lib.rs::slice_u8.helper");
}

/// A chain passing a method of a workspace trait that the workspace implements for a type it does not declare stays unresolved rather than being labelled an external boundary.
#[test]
fn rust_foreign_implemented_workspace_trait() {
    let dag = build_calls_dag(
        "rust_foreign_implemented_workspace_trait",
        &[(
            "src/lib.rs",
            "pub trait MyIterExt {\n    fn par_iter_mut(&mut self) -> Self;\n    fn zip<B>(self, b: B) -> Self;\n    fn for_each<F>(self, op: F);\n}\n\nimpl<T> MyIterExt for [T] {\n    fn par_iter_mut(&mut self) -> Self { self }\n    fn zip<B>(self, _b: B) -> Self { self }\n    fn for_each<F>(self, _op: F) {}\n}\n\npub fn run(dest: &mut [i32]) {\n    dest.par_iter_mut().zip(0..10).for_each(|_| {});\n}\n",
        )],
    );
    assert_no_certain_edge(
        &dag,
        "src/lib.rs::run",
        "ext::iter_ext::prelude.crate::par_iter_mut.zip.for_each",
    );
}

/// An alias in an inline module names its item only within that module.
#[test]
fn rust_inline_mod_alias_isolation() {
    let dag = build_calls_dag(
        "rust_inline_mod_alias_isolation",
        &[
            (
                "src/x.rs",
                "pub struct Thing;\nimpl Thing {\n    pub fn make() {}\n}\n",
            ),
            (
                "src/y.rs",
                "pub struct Run;\nimpl Run {\n    pub fn make() {}\n}\n",
            ),
            (
                "src/lib.rs",
                "pub mod x;\npub mod y;\nuse crate::y::Run;\nmod a {\n    use crate::x::Thing as Run;\n    pub fn g() {\n        Run::make();\n    }\n}\npub fn f() {\n    Run::make();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::g", "src/x.rs::Thing.make");
    assert_edge(&dag, "src/lib.rs::f", "src/y.rs::Run.make");
    assert_no_certain_edge(&dag, "src/lib.rs::f", "src/x.rs::Thing.make");
}

/// A `use` inside an inline module (`mod tests { use super::streaming::Beta; }`) resolves paths relative to the file module.
#[test]
fn rust_inline_mod_super_use_spelling() {
    let dag = build_calls_dag(
        "rust_inline_mod_super_use_spelling",
        &[
            (
                "src/lib.rs",
                "pub mod streaming;\nmod tests {\n    use super::streaming::Beta;\n    pub fn helper() {\n        Beta::run();\n    }\n}\n",
            ),
            (
                "src/streaming.rs",
                "pub struct Beta;\nimpl Beta {\n    pub fn run() {}\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::helper", "src/streaming.rs::Beta.run");
}

/// Verify that a `use` inside an inline Rust module binds only within that module and does not leak to child modules or file top-level.
#[test]
fn rust_inline_mod_use_scope_isolation() {
    let dag = build_calls_dag(
        "rust_inline_mod_use_scope_isolation",
        &[
            (
                "src/lib.rs",
                "mod m {\n    use crate::a::helper;\n    pub fn run() {\n        helper();\n    }\n    mod n {\n        pub fn sub() {\n            helper();\n        }\n    }\n}\npub fn top() {\n    helper();\n}\n",
            ),
            ("src/a.rs", "pub fn helper() {}\n"),
        ],
    );
    assert_edge(&dag, "src/lib.rs::run", "src/a.rs::helper");
    assert_no_certain_edge(&dag, "src/lib.rs::sub", "src/a.rs::helper");
    assert_no_certain_edge(&dag, "src/lib.rs::top", "src/a.rs::helper");
}

/// Test that a workspace glob binds a bare call ahead of workspace-unique name guesses, turning it into a certain edge.
#[test]
fn rust_workspace_glob_binds_bare_call() {
    let dag = build_calls_dag(
        "rust_workspace_glob_binds_bare_call",
        &[
            (
                "src/vec.rs",
                "use crate::iter::plumbing::*;\n\nfn drive() {\n    bridge();\n}\n",
            ),
            ("src/iter/plumbing/mod.rs", "pub fn bridge() {}\n"),
        ],
    );
    assert_edge(
        &dag,
        "src/vec.rs::drive",
        "src/iter/plumbing/mod.rs::bridge",
    );
}

/// An untyped closure parameter (`|string| string(1)`) shadows a same-named top-level fn item, preventing a false certain edge from the closure body.
#[test]
fn rust_untyped_closure_shadows_fn_item() {
    let dag = build_calls_dag(
        "rust_untyped_closure_shadows_fn_item",
        &[(
            "src/lib.rs",
            "fn string() -> String { String::new() }\n\npub fn g() {\n    let _f = |string| string(1);\n}\n\npub fn caller() {\n    string();\n}\n",
        )],
    );
    assert_no_certain_edge(&dag, "src/lib.rs::g", "src/lib.rs::string");
    assert_edge(&dag, "src/lib.rs::caller", "src/lib.rs::string");
}

/// Test that a method on a Rust fn item runs the trait its blanket impl gives it, and chained methods like `.parse` on the returned map also resolve.
#[test]
fn rust_fn_item_blanket_trait_method() {
    let dag = build_calls_dag(
        "rust_fn_item_blanket_trait_method",
        &[
            (
                "src/traits.rs",
                "use crate::internal::Map;\npub trait Parser<I> {\n    fn map<F, O>(self, f: F) -> Map<Self, F> where Self: Sized;\n    fn parse(&self, input: I);\n}\n",
            ),
            (
                "src/number/complete.rs",
                "use crate::traits::Parser;\n\nfn be_u8(_input: ()) -> Result<((), u8), ()> {\n    Ok(((), 0))\n}\n\nfn be_i8() {\n    be_u8.map(|x| x as i8).parse(());\n}\n",
            ),
            (
                "src/internal.rs",
                "use crate::traits::Parser;\n\npub struct Map<S, F> {}\n\nimpl<S, F, I> Parser<I> for Map<S, F> {\n    fn map<G, P>(self, _f: G) -> Map<Self, G> {\n        Map {}\n    }\n    fn parse(&self, _input: I) {}\n}\n\nimpl<I, O, E, F> Parser<I> for F\nwhere\n    F: Fn(I) -> Result<(I, O), E>,\n{\n    fn map<G, P>(self, _f: G) -> Map<Self, G> {\n        Map {}\n    }\n    fn parse(&self, _input: I) {}\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/number/complete.rs::be_i8",
        "src/traits.rs::Parser.map",
    );
    assert_edge(
        &dag,
        "src/number/complete.rs::be_i8",
        "src/internal.rs::Map.parse",
    );
}

/// A bare call whose name only another function imports is resolved when a glob binds at the call site.
#[test]
fn rust_glob_call_binding() {
    let dag = build_calls_dag(
        "rust_glob_call_binding",
        &[
            (
                "src/lib.rs",
                "mod common;\nmod other;\n\npub fn alpha() {\n    helper();\n}\n",
            ),
            ("src/other.rs", "use crate::common::helper;\n"),
            ("src/common.rs", "pub fn helper() {}\n"),
        ],
    );
    assert_edge(&dag, "src/lib.rs::alpha", "src/common.rs::helper");
}

/// The adapter's synthesized `core::primitive::char` import does not shadow bare `char(...)` calls, allowing them to resolve to local glob imports.
#[test]
fn rust_primitive_char_shadowing() {
    let dag = build_calls_dag(
        "rust_primitive_char_shadowing",
        &[
            (
                "src/lib.rs",
                "mod common;\n\npub fn run() {\n    use crate::common::*;\n    char('x');\n}\n",
            ),
            ("src/common.rs", "pub fn char(_c: char) {}\n"),
        ],
    );
    assert_edge(&dag, "src/lib.rs::run", "src/common.rs::char");
    assert_no_certain_edge(&dag, "src/lib.rs::run", "core::primitive::char");
}

/// Verify that private crate-module glob imports (`use crate::traits::*`) bring module items into scope for call resolution.
#[test]
fn rust_private_crate_module_glob() {
    let dag = build_calls_dag(
        "rust_private_crate_module_glob",
        &[
            ("src/traits.rs", "pub fn helper() {}\n"),
            (
                "src/lib.rs",
                "mod traits;\nfn run() {\n    use crate::traits::*;\n    helper();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::run", "src/traits.rs::helper");
}

/// A crate-relative Rust path never resolves through an external glob, and a scoped `crate::x` callee is never joined onto an external glob's prefix.
#[test]
fn rust_crate_relative_glob_never_resolves_external() {
    let dag = build_calls_dag(
        "rust_crate_relative_glob_never_resolves_external",
        &[
            (
                "src/lib.rs",
                "use ext_crate::prelude::*;\nmod m;\nfn run() {\n    crate::m::helper();\n}\n",
            ),
            ("src/m.rs", "pub fn helper() {}\n"),
        ],
    );
    assert_edge(&dag, "src/lib.rs::run", "src/m.rs::helper");
    assert_no_certain_edge(
        &dag,
        "src/lib.rs::run",
        "ext::ext_crate::prelude.crate::helper",
    );
}

/// Verify that a function-local `use` in Rust binds calls inside that function but not outside in other functions.
#[test]
fn rust_fn_local_use_scope() {
    let dag = build_calls_dag(
        "rust_fn_local_use_scope",
        &[
            ("src/provider.rs", "pub fn helper() {}\n"),
            (
                "src/main.rs",
                "mod provider;\nfn lazy() {\n    use crate::provider::helper;\n    helper();\n}\nfn other() {\n    helper();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/main.rs::lazy", "src/provider.rs::helper");
    assert_no_certain_edge(&dag, "src/main.rs::other", "src/provider.rs::helper");
}

/// A primitive's inherent method shadows the trait impl for method calls, while unshadowed trait methods remain resolved.
#[test]
fn rust_primitive_shadows_trait_impl() {
    let dag = build_calls_dag(
        "rust_primitive_shadows_trait_impl",
        &[
            (
                "src/num.rs",
                "pub trait Float {\n    fn to_bits(self) -> u64;\n    fn exponent(self) -> i32;\n}\n\nimpl Float for f64 {\n    fn to_bits(self) -> u64 {\n        f64::to_bits(self)\n    }\n    fn exponent(self) -> i32 {\n        0\n    }\n}\n",
            ),
            (
                "src/main.rs",
                "mod num;\nuse num::Float;\n\npub fn run(f: f64) {\n    f.to_bits();\n    f.exponent();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/main.rs::run", "src/num.rs::f64.exponent");
    assert_no_certain_edge(&dag, "src/main.rs::run", "src/num.rs::f64.to_bits");
}

/// A non-path qualifier naming an imported module in Rust is a value, preventing wrong external module call resolution.
#[test]
fn rust_imported_module_value() {
    let dag = build_calls_dag(
        "rust_imported_module_value",
        &[(
            "src/lib.rs",
            "use std::io;\n\npub fn run() {\n    io.read();\n}\n",
        )],
    );
    assert_no_certain_edge(&dag, "src/lib.rs::run", "ext::std.read");
}

/// A non-path qualifier naming an imported submodule in Rust is a value, avoiding incorrect external member calls.
#[test]
fn rust_imported_subpath_module_value() {
    let dag = build_calls_dag(
        "rust_imported_subpath_module_value",
        &[(
            "src/lib.rs",
            "use net::header::{self};\n\npub fn run() {\n    header.name.len();\n}\n",
        )],
    );
    assert_no_certain_edge(&dag, "src/lib.rs::run", "ext::net.len");
}

/// A call through a bounded associated type resolves to the bound trait.
#[test]
fn rust_bounded_associated_type_path() {
    let dag = build_calls_dag(
        "rust_bounded_associated_type_path",
        &[(
            "src/lib.rs",
            "#![allow(dead_code)]\n\npub trait Mode {\n    fn bind();\n}\n\npub trait OutputMode {\n    type Output: Mode;\n}\n\npub fn run<OM: OutputMode>() {\n    OM::Output::bind();\n}\n",
        )],
    );
    assert_edge(&dag, "src/lib.rs::run", "src/lib.rs::Mode.bind");
}

/// Test that a macro invocation runs macros in its textual scope (file-local macros do not reach sibling modules).
#[test]
fn rust_macro_textual_scope() {
    let dag = build_calls_dag(
        "rust_macro_textual_scope",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            ("src/lib.rs", "mod alpha;\nmod beta;\n"),
            (
                "src/alpha.rs",
                "macro_rules! helper {\n    () => {};\n}\npub fn run() {\n    helper!();\n}\n",
            ),
            ("src/beta.rs", "pub fn run() {\n    helper!();\n}\n"),
        ],
    );
    assert_edge(&dag, "src/alpha.rs::run", "src/alpha.rs::helper");
    assert_no_certain_edge(&dag, "src/beta.rs::run", "src/alpha.rs::helper");
}

/// A call through a bounded associated type names the bound trait's associated type and resolves to the bound trait's method.
#[test]
fn rust_bounded_assoc_type_method_call() {
    let dag = build_calls_dag(
        "rust_bounded_assoc_type_method_call",
        &[(
            "main.rs",
            "pub trait Mode {\n    fn helper();\n}\npub trait OutputMode {\n    type Output: Mode;\n}\nfn run<OM: OutputMode>() {\n    OM::Output::helper();\n}\n",
        )],
    );
    assert_edge(&dag, "main.rs::run", "main.rs::Mode.helper");
}

/// Verifies that an inline test module's path in Rust reaches its enclosing file's own declaration of a type (e.g. `use crate::tests::TempDir;` reaching `lib.rs`'s own `TempDir::new`).
#[test]
fn rust_inline_test_module_path() {
    let dag = build_calls_dag(
        "rust_inline_test_module_path",
        &[
            (
                "src/dir.rs",
                "use crate::tests::TempDir;\n\nfn tmpdir() {\n    TempDir::new();\n}\n",
            ),
            (
                "src/lib.rs",
                "pub struct TempDir;\n\nimpl TempDir {\n    pub fn new() {}\n}\n\n#[cfg(test)]\nmod tests {\n    // inline module\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/dir.rs::tmpdir", "src/lib.rs::TempDir.new");
}

/// Tests that a `pub use self::sub::*` in a crate root re-exports a module's item so a crate-root type/use path (`use crate::Item`) resolves correctly through the glob, while non-pub uses remain private.
#[test]
fn rust_pub_use_glob_reexport() {
    let dag = build_calls_dag(
        "rust_pub_use_glob_reexport",
        &[
            (
                "src/lib.rs",
                "pub mod sub;\npub use self::sub::*;\n\npub struct RootUser;\nimpl RootUser {\n    pub fn run() {\n        let _x: Item = Item;\n        _x.action();\n    }\n}\n",
            ),
            (
                "src/sub.rs",
                "pub struct Item;\nimpl Item {\n    pub fn action(&self) {}\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::RootUser.run", "src/sub.rs::Item.action");
}

/// A method call on a generic receiver bounded by multiple traits resolves to the bound declaring the method rather than an external supertrait of an earlier bound.
#[test]
fn rust_trait_bound_ownership() {
    let dag = build_calls_dag(
        "rust_trait_bound_ownership",
        &[(
            "src/main.rs",
            "fn tag<I: Input + Compare<u8>>(i: I) {\n    i.compare(1);\n}\n\ntrait Input: Clone {}\ntrait Compare<T> {\n    fn compare(&self, val: T);\n}\n",
        )],
    );
    assert_edge(&dag, "src/main.rs::tag", "src/main.rs::Compare.compare");
}

/// Test that an inline-module path does not reach its enclosing file's re-exports.
#[test]
fn rust_inline_module_path_reexports() {
    let dag = build_types_dag(
        "rust_inline_module_path_reexports",
        &[
            (
                "src/internal.rs",
                "pub struct Into;\nimpl Into {\n    pub fn into() {}\n}\nuse crate::lib::std::convert::Into as QualifiedInto;\n\npub fn convert() {\n    QualifiedInto::into();\n}\n",
            ),
            (
                "src/lib.rs",
                "pub mod lib {\n    pub mod std {\n        // pub use core::convert;\n    }\n}\npub use self::internal::*;\nmod internal;\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "src/internal.rs::Into::into", "src/internal.rs::Into");
}

/// Verify that a method call on a receiver whose binding has multiple bounds (`T: Read + Write`) dispatches through secondary bounds (`Write`) that declare the callee method.
#[test]
fn rust_multibound_dispatch() {
    let dag = build_calls_dag(
        "rust_multibound_dispatch",
        &[(
            "src/lib.rs",
            "pub trait Read {}\npub trait Write {\n    fn helper(&self) {}\n}\npub struct Store;\nimpl Read for Store {}\nimpl Write for Store {\n    fn helper(&self) {}\n}\n\npub fn run<T: Read + Write>(io: T) {\n    io.helper();\n}\n",
        )],
    );
    assert_edge(&dag, "src/lib.rs::run", "src/lib.rs::Store.helper");
}

/// Verify items inside item-position macro invocations are emitted and resolved.
#[test]
fn rust_macro_item_expansion() {
    let dag = build_types_dag(
        "rust_macro_item_expansion",
        &[(
            "src/lib.rs",
            "macro_rules! my_macro { ($($item:item)*) => { $($item)* }; }\nmy_macro! {\n    pub struct Beta;\n    pub struct Alpha {\n        pub beta: Beta,\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "src/lib.rs::Alpha", "src/lib.rs::Beta");
}

/// Verify path call type resolves through the whole imported path alias (`proto::Conn`).
#[test]
fn rust_imported_path_reexport_call() {
    let dag = build_calls_dag(
        "rust_imported_path_reexport_call",
        &[
            (
                "src/proto.rs",
                "pub mod h1 {\n    pub struct Conn;\n    impl Conn {\n        pub fn new(_io: ()) -> Self { Self }\n        pub fn set_x(&self) {}\n    }\n}\npub use self::h1::Conn;\n",
            ),
            (
                "src/main.rs",
                "use crate::proto;\npub fn run(io: ()) {\n    let c = proto::Conn::new(io);\n    c.set_x();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/main.rs::run", "src/proto.rs::h1.Conn.new");
    assert_edge(&dag, "src/main.rs::run", "src/proto.rs::h1.Conn.set_x");
}

/// Verify glob re-export chain resolution for re-exported structs across modules.
#[test]
fn rust_glob_reexport_union() {
    let dag = build_calls_dag(
        "rust_glob_reexport_union",
        &[
            (
                "src/internal.rs",
                "pub struct Parser {}\nimpl Parser { pub fn new() -> Self { Self {} } }\n",
            ),
            (
                "src/traits.rs",
                "pub use crate::internal::*;\npub struct Input {}\n",
            ),
            (
                "src/lib.rs",
                "pub mod internal;\npub mod traits;\npub use crate::internal::*;\npub use crate::traits::*;\n",
            ),
            (
                "src/app.rs",
                "use crate::Parser;\npub fn some_func() {\n    Parser::new();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/app.rs::some_func", "src/internal.rs::Parser.new");
}

/// Trait impl away from type is recorded in the type DAG.
#[test]
fn rust_trait_impl_away_from_type() {
    let dag = build_types_dag(
        "rust_trait_impl_away_from_type",
        &[
            (
                "src/traits.rs",
                "pub trait Alpha { fn run(&self); }\npub struct Beta;\n",
            ),
            (
                "src/impls.rs",
                "use crate::traits::{Alpha, Beta};\nimpl Alpha for Beta { fn run(&self) {} }\n",
            ),
        ],
    );
    assert_edge(&dag, "src/traits.rs::Beta", "src/traits.rs::Alpha");
}

/// Multi-bound `impl Marker + FnOnce(&mut T)` and module-qualified HOFs infer closure parameter types.
#[test]
fn rust_hof_multi_bound_and_module_scoped_closure_params() {
    let dag = build_calls_dag(
        "rust_hof_multi_bound_and_module_scoped_closure_params",
        &[
            (
                "src/ctx.rs",
                concat!(
                    "use std::panic::UnwindSafe;\n",
                    "pub struct State;\n",
                    "impl State { pub fn touch(&mut self) {} }\n",
                    "pub struct Runner;\n",
                    "impl Runner {\n",
                    "    pub fn with_state<R>(&self, f: impl UnwindSafe + FnOnce(&mut State) -> R) -> R { todo!() }\n",
                    "}\n",
                    "pub fn with_global<R>(f: impl FnOnce(&mut State) -> R) -> R { todo!() }\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "pub mod ctx;\n",
                    "use crate::ctx::Runner;\n",
                    "pub fn drive(r: &Runner) {\n",
                    "    r.with_state(|s| s.touch());\n",
                    "    crate::ctx::with_global(|g| g.touch());\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::drive", "src/ctx.rs::State.touch");
}

/// Calls inside `matches!(..., Pat if guard)` and semicolon-less `thread_local!(...)` are lowered.
#[test]
fn rust_matches_guard_and_thread_local_macro_calls() {
    let dag = build_calls_dag(
        "rust_matches_guard_and_thread_local_macro_calls",
        &[(
            "src/lib.rs",
            concat!(
                "pub struct ErrKind;\n",
                "impl ErrKind { pub fn is_retryable(&self) -> bool { true } }\n",
                "pub struct Latch;\n",
                "impl Latch { pub const fn new() -> Self { Self } }\n",
                "pub fn check(res: Result<(), ErrKind>) -> bool {\n",
                "    thread_local!(static LOCAL: Latch = const { Latch::new() });\n",
                "    matches!(res, Err(e) if e.is_retryable())\n",
                "}\n",
            ),
        )],
    );
    assert_edge(
        &dag,
        "src/lib.rs::check",
        "src/lib.rs::ErrKind.is_retryable",
    );
    assert_edge(&dag, "src/lib.rs::check", "src/lib.rs::Latch.new");
}

/// `impl Future` associated `Output = crate::Result<Event>` and enum match arms resolve cleanly.
#[test]
fn rust_future_output_result_enum_match() {
    let dag = build_calls_dag(
        "rust_future_output_result_enum_match",
        &[
            (
                "src/types.rs",
                concat!(
                    "pub type Result<T> = std::result::Result<T, ()>;\n",
                    "pub struct Pending;\n",
                    "impl Pending { pub fn finish(self) {} }\n",
                    "pub enum Event { Done, Upgrade(Pending) }\n",
                ),
            ),
            (
                "src/driver.rs",
                concat!(
                    "use std::future::Future;\n",
                    "use std::pin::Pin;\n",
                    "use std::task::{Context, Poll};\n",
                    "use crate::types::{Event, Result};\n",
                    "pub struct Driver;\n",
                    "impl Future for Driver {\n",
                    "    type Output = Result<Event>;\n",
                    "    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Self::Output> { todo!() }\n",
                    "}\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "pub mod types;\n",
                    "pub mod driver;\n",
                    "use std::future::Future;\n",
                    "use std::pin::Pin;\n",
                    "use std::task::{Context, Poll};\n",
                    "use crate::driver::Driver;\n",
                    "use crate::types::Event;\n",
                    "pub struct Conn { inner: Driver }\n",
                    "impl Conn {\n",
                    "    pub fn step(&mut self, cx: &mut Context<'_>) -> Poll<crate::types::Result<()>> {\n",
                    "        match ready!(Pin::new(&mut self.inner).poll(cx))? {\n",
                    "            Event::Done => Poll::Ready(Ok(())),\n",
                    "            Event::Upgrade(pending) => {\n",
                    "                pending.finish();\n",
                    "                Poll::Ready(Ok(()))\n",
                    "            }\n",
                    "        }\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Conn.step",
        "src/types.rs::Pending.finish",
    );
}

/// `Arc::clone`, range `.map` -> `Vec<_>`, and `Vec::push(Enum::Variant)` infer element types.
#[test]
fn rust_arc_clone_range_map_and_push_enum_elem() {
    let dag = build_calls_dag(
        "rust_arc_clone_range_map_and_push_enum_elem",
        &[(
            "src/lib.rs",
            concat!(
                "use std::sync::Arc;\n",
                "pub struct Worker;\n",
                "impl Worker { pub fn run(&self) {} }\n",
                "pub struct Job;\n",
                "impl Job {\n",
                "    pub fn new() -> Self { Self }\n",
                "    pub fn execute(&self) {}\n",
                "}\n",
                "pub enum Entry { Item(u32) }\n",
                "impl Entry { pub fn rank(&self) -> u32 { 0 } }\n",
                "pub fn dispatch(w: &Arc<Worker>, n: usize) -> bool {\n",
                "    let cloned = Arc::clone(w);\n",
                "    cloned.run();\n",
                "    let jobs: Vec<_> = (0..n).map(|_| Job::new()).collect();\n",
                "    jobs.iter().for_each(|j| j.execute());\n",
                "    let mut entries = Vec::new();\n",
                "    entries.push(Entry::Item(1));\n",
                "    entries.last().map(|e| e.rank() > 0).unwrap_or(false)\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "src/lib.rs::dispatch", "src/lib.rs::Worker.run");
    assert_edge(&dag, "src/lib.rs::dispatch", "src/lib.rs::Job.execute");
    assert_edge(&dag, "src/lib.rs::dispatch", "src/lib.rs::Entry.rank");
}

/// Imported free functions shadowed by a method on `Self`, `let &mut Self { ref mut field } = self`,
/// and explicit turbofish `slot.get::<Memo>()` resolve cleanly.
#[test]
fn rust_bare_shadowed_ref_pattern_and_turbofish_get() {
    let dag = build_calls_dag(
        "rust_bare_shadowed_ref_pattern_and_turbofish_get",
        &[
            ("src/ops.rs", "pub fn join<A, B>(_a: A, _b: B) {}\n"),
            (
                "src/lib.rs",
                concat!(
                    "pub mod ops;\n",
                    "use crate::ops::join;\n",
                    "pub struct Map;\n",
                    "impl Map { pub fn clear(&mut self) {} }\n",
                    "pub struct Memo;\n",
                    "impl Memo { pub fn verify(&self) {} }\n",
                    "pub struct Slot;\n",
                    "impl Slot { pub fn get<T>(&self) -> Option<&T> { None } }\n",
                    "pub struct Pool { map: Map }\n",
                    "impl Pool {\n",
                    "    fn install(&self, f: impl FnOnce()) { f(); }\n",
                    "    pub fn join<A, B>(&self, a: A, b: B) {\n",
                    "        self.install(|| join(a, b));\n",
                    "    }\n",
                    "    pub fn reset(&mut self, slot: &Slot) {\n",
                    "        let &mut Self { ref mut map } = self;\n",
                    "        map.clear();\n",
                    "        if let Some(m) = slot.get::<Memo>() { m.verify(); }\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::Pool.join", "src/ops.rs::join");
    assert_edge(&dag, "src/lib.rs::Pool.reset", "src/lib.rs::Map.clear");
    assert_edge(&dag, "src/lib.rs::Pool.reset", "src/lib.rs::Memo.verify");
}

/// Public extension traits with default methods on `str` / `[T]` resolve even alongside
/// `use core::slice;` and `impl Trait for Box<[T]>`, and `.filter_map(Result::ok)` preserves
/// `Iterator<Item = core::result::Result<T, E>>` elements.
#[test]
fn rust_primitive_slice_ext_traits_and_filter_map_result_ok() {
    let dag = build_calls_dag(
        "rust_primitive_slice_ext_traits_and_filter_map_result_ok",
        &[
            (
                "src/ext.rs",
                concat!(
                    "pub struct Chunks;\n",
                    "impl Chunks { pub fn drive(self) {} }\n",
                    "pub trait SliceExt<T> {\n",
                    "    fn par_chunks_mut(&mut self) -> Chunks { Chunks }\n",
                    "}\n",
                    "impl<T> SliceExt<T> for [T] {}\n",
                    "pub trait StrExt {\n",
                    "    fn par_lines(&self) -> Chunks { Chunks }\n",
                    "}\n",
                    "impl StrExt for str {}\n",
                    "pub struct Lines<'a>(&'a str);\n",
                    "impl<'a> Lines<'a> {\n",
                    "    pub fn run(self) { self.0.par_lines().drive(); }\n",
                    "}\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "pub mod ext;\n",
                    "use core::slice;\n",
                    "use crate::ext::SliceExt;\n",
                    "pub trait IntoIter { fn into_iter_ext(self); }\n",
                    "impl<T> IntoIter for Box<[T]> { fn into_iter_ext(self) {} }\n",
                    "pub struct Token;\n",
                    "impl Token { pub fn span(&self) -> usize { 0 } }\n",
                    "pub struct Stream;\n",
                    "impl Iterator for Stream {\n",
                    "    type Item = core::result::Result<Token, ()>;\n",
                    "    fn next(&mut self) -> Option<Self::Item> { None }\n",
                    "}\n",
                    "pub fn work<T>(v: &mut [T], s: Stream) {\n",
                    "    let _ = slice::from_ref;\n",
                    "    v.par_chunks_mut().drive();\n",
                    "    let _ = s.filter_map(Result::ok).find_map(|tok| Some(tok.span()));\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/ext.rs::Lines.run",
        "src/ext.rs::StrExt.par_lines",
    );
    assert_edge(&dag, "src/ext.rs::Lines.run", "src/ext.rs::Chunks.drive");
    assert_edge(
        &dag,
        "src/lib.rs::work",
        "src/ext.rs::SliceExt.par_chunks_mut",
    );
    assert_edge(&dag, "src/lib.rs::work", "src/ext.rs::Chunks.drive");
    assert_edge(&dag, "src/lib.rs::work", "src/lib.rs::Token.span");
}

/// Generic fields under glob imports (`Param#generic`), specialized tuple/array fields
/// (`Wrapper<(A,)>` / `Wrapper<[A; N]>`), 4-arg `*Result<Mode, I, O, E>`, nested
/// `Err(Err::Error(e))`, and `combine(a, b, |x, y| ...)` resolve cleanly.
#[test]
fn rust_specialized_fields_four_arg_result_and_nested_err() {
    let dag = build_calls_dag(
        "rust_specialized_fields_four_arg_result_and_nested_err",
        &[
            (
                "src/traits.rs",
                "pub trait Input { fn len_ext(&self) -> usize; }\n",
            ),
            (
                "src/lib.rs",
                concat!(
                    "pub mod traits;\n",
                    "use crate::traits::*;\n",
                    "pub trait ParseErr { fn merge(self, other: Self) -> Self; }\n",
                    "pub trait Mode {\n",
                    "    fn combine<T, U, V, F: FnOnce(T, U) -> V>(a: T, b: U, f: F) -> V { f(a, b) }\n",
                    "}\n",
                    "pub enum Err<E> { Error(E) }\n",
                    "pub type PResult<M, I, O, E> = Result<(I, O), Err<E>>;\n",
                    "pub trait Parser<Input> {\n",
                    "    type Output;\n",
                    "    type Error: ParseErr;\n",
                    "    fn process<M: Mode>(&mut self, input: Input) -> PResult<M, Input, Self::Output, Self::Error>;\n",
                    "}\n",
                    "pub struct Single<List> { parser: List }\n",
                    "impl<I: Input, O, E: ParseErr, A: Parser<I, Output = O, Error = E>> Single<(A,)> {\n",
                    "    pub fn run_one<M: Mode>(&mut self, input: I) -> PResult<M, I, O, E> {\n",
                    "        self.parser.0.process::<M>(input)\n",
                    "    }\n",
                    "}\n",
                    "pub struct Multi<List> { parser: List }\n",
                    "impl<const N: usize, I: Input, O, E: ParseErr, A: Parser<I, Output = O, Error = E>> Multi<[A; N]> {\n",
                    "    pub fn run_all<M: Mode>(&mut self, input: I) -> PResult<M, I, O, E> {\n",
                    "        let mut first: Option<E> = None;\n",
                    "        for branch in &mut self.parser {\n",
                    "            match branch.process::<M>(input) {\n",
                    "                Err(Err::Error(e)) => {\n",
                    "                    if let Some(prev) = first {\n",
                    "                        let _ = M::combine(prev, e, |e1, e2| e1.merge(e2));\n",
                    "                    }\n",
                    "                }\n",
                    "                Ok((rest, _)) => { let _ = rest.len_ext(); }\n",
                    "            }\n",
                    "        }\n",
                    "        todo!()\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Single.run_one",
        "src/lib.rs::Parser.process",
    );
    assert_edge(
        &dag,
        "src/lib.rs::Multi.run_all",
        "src/lib.rs::Parser.process",
    );
    assert_edge(
        &dag,
        "src/lib.rs::Multi.run_all",
        "src/traits.rs::Input.len_ext",
    );
    assert_edge(
        &dag,
        "src/lib.rs::Multi.run_all",
        "src/lib.rs::ParseErr.merge",
    );
}

/// Foreign stdlib derive macros (`fmt_macros::Display`) do not shadow workspace traits, and
/// unconstrained-generic derive macros (`CheapCopy_`) map to their underlying trait (`CheapCopy`).
#[test]
fn rust_derive_filtering_and_unconstrained_trait_derive() {
    let dag = build_calls_dag(
        "rust_derive_filtering_and_unconstrained_trait_derive",
        &[
            (
                "src/cheap.rs",
                concat!(
                    "pub trait CheapCopy {\n",
                    "    fn cheap_copy(&self) -> Self;\n",
                    "}\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "pub mod cheap;\n",
                    "use crate::cheap::CheapCopy;\n",
                    "#[derive(CheapCopy_, fmt_macros::Display)]\n",
                    "pub struct TokenId<T>(T);\n",
                    "pub fn clone_id<T>(id: &TokenId<T>) -> TokenId<T> {\n",
                    "    id.cheap_copy()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::clone_id",
        "src/cheap.rs::CheapCopy.cheap_copy",
    );
}

/// Cross-file bounded associated types as parameters (`db: &'a C::View`), GAT `where` bounds
/// (`where C::Input<'a>: Keyed`), and inline-module tuple-struct destructuring resolve cleanly.
#[test]
fn rust_cross_file_assoc_bounds_gat_where_and_tuple_struct_destructure() {
    let dag = build_calls_dag(
        "rust_cross_file_assoc_bounds_gat_where_and_tuple_struct_destructure",
        &[
            (
                "src/db.rs",
                concat!(
                    "pub struct Store;\n",
                    "impl Store { pub fn lookup(&self) {} }\n",
                    "pub trait Db { fn store(&self) -> &Store; }\n",
                    "pub trait Keyed { fn make_key() -> u32; }\n",
                ),
            ),
            (
                "src/cfg.rs",
                concat!(
                    "pub trait Config {\n",
                    "    type View: ?Sized + crate::db::Db;\n",
                    "    type Input<'a>;\n",
                    "}\n",
                    "pub struct Engine<C>(core::marker::PhantomData<C>);\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "pub mod db;\n",
                    "pub mod cfg;\n",
                    "use crate::cfg::{Config, Engine};\n",
                    "use crate::db::{Keyed, Store};\n",
                    "impl<C: Config> Engine<C> {\n",
                    "    pub fn run<'a>(&self, view: &'a C::View)\n",
                    "    where\n",
                    "        C::Input<'a>: Keyed,\n",
                    "    {\n",
                    "        let _ = <C::Input<'a>>::make_key();\n",
                    "        view.store().lookup();\n",
                    "    }\n",
                    "}\n",
                    "mod inner {\n",
                    "    use super::Store;\n",
                    "    pub struct Wrap<'a>(&'a Store);\n",
                    "    impl Wrap<'_> {\n",
                    "        pub fn ping(&self) {\n",
                    "            let Wrap(store) = self;\n",
                    "            store.lookup();\n",
                    "        }\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::Engine.run", "src/db.rs::Db.store");
    assert_edge(&dag, "src/lib.rs::Engine.run", "src/db.rs::Store.lookup");
    assert_edge(&dag, "src/lib.rs::Engine.run", "src/db.rs::Keyed.make_key");
    assert_edge(
        &dag,
        "src/lib.rs::inner.Wrap.ping",
        "src/db.rs::Store.lookup",
    );
}

/// Destructured struct and tuple function parameters, turbofish `slot.get::<Concrete>()?`,
/// and conditional `#[cfg]` aliases over std/external guard wrappers resolve cleanly.
#[test]
fn rust_destructured_params_turbofish_get_and_cfg_guard_aliases() {
    let dag = build_calls_dag(
        "rust_destructured_params_turbofish_get_and_cfg_guard_aliases",
        &[
            (
                "src/guards.rs",
                concat!(
                    "use core::cell::RefMut;\n",
                    "use lock_lib::MappedRwLockWriteGuard;\n",
                    "#[cfg(not(feature = \"sync\"))]\n",
                    "pub type WriteGuard<'a, T> = RefMut<'a, T>;\n",
                    "#[cfg(feature = \"sync\")]\n",
                    "pub type WriteGuard<'a, T> = MappedRwLockWriteGuard<'a, T>;\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "pub mod guards;\n",
                    "use crate::guards::WriteGuard;\n",
                    "pub struct Alpha;\n",
                    "impl Alpha { pub fn ping(&self) {} }\n",
                    "pub struct Beta;\n",
                    "impl Beta { pub fn pong(&self) {} }\n",
                    "pub struct Args<'a> { pub alpha: &'a Alpha, pub beta: &'a Beta }\n",
                    "pub struct Slot;\n",
                    "pub trait Entry {}\n",
                    "impl Entry for Alpha {}\n",
                    "impl Slot { pub fn get<E: Entry>(&self) -> Option<&E> { None } }\n",
                    "pub fn handle_struct(Args { alpha, beta }: Args<'_>, slot: &Slot) -> Option<()> {\n",
                    "    alpha.ping();\n",
                    "    beta.pong();\n",
                    "    let found = slot.get::<Alpha>()?;\n",
                    "    found.ping();\n",
                    "    Some(())\n",
                    "}\n",
                    "pub fn handle_tuple((first, second): &(Alpha, Beta), guard: WriteGuard<'_, Beta>) {\n",
                    "    first.ping();\n",
                    "    second.pong();\n",
                    "    guard.pong();\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::handle_struct", "src/lib.rs::Alpha.ping");
    assert_edge(&dag, "src/lib.rs::handle_struct", "src/lib.rs::Beta.pong");
    assert_edge(&dag, "src/lib.rs::handle_tuple", "src/lib.rs::Alpha.ping");
    assert_edge(&dag, "src/lib.rs::handle_tuple", "src/lib.rs::Beta.pong");
}

/// `Result` and `bool` extension traits, `Option::map` closure return propagation, and nested
/// plus key-value macro argument expressions resolve cleanly.
#[test]
fn rust_result_bool_ext_optional_map_and_nested_kv_macros() {
    let dag = build_calls_dag(
        "rust_result_bool_ext_optional_map_and_nested_kv_macros",
        &[(
            "src/lib.rs",
            concat!(
                "pub struct Token;\n",
                "impl Token { pub fn label(&self) -> &'static str { \"tok\" } }\n",
                "pub struct Holder { pub tok: Token }\n",
                "pub trait BoolExt { fn to_val(self) -> u8; }\n",
                "impl BoolExt for bool { fn to_val(self) -> u8 { 0 } }\n",
                "pub trait ResultExt<T> { fn with_ctx(self, msg: &str) -> Result<T, ()>; }\n",
                "impl<T, E> ResultExt<T> for Result<T, E> {\n",
                "    fn with_ctx(self, _msg: &str) -> Result<T, ()> { Err(()) }\n",
                "}\n",
                "pub fn drive(opt: Option<Holder>, res: Result<u8, ()>) -> Result<u8, ()> {\n",
                "    let _ = res.is_ok().to_val();\n",
                "    if let Some(tok) = opt.as_ref().map(|h| &h.tok) {\n",
                "        fail!(Bad => format!(\"{}\", tok.label()); 0);\n",
                "        let _ = kv!({ \"name\": tok.label() });\n",
                "    }\n",
                "    Ok(1).with_ctx(\"step\")\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "src/lib.rs::drive", "src/lib.rs::bool.to_val");
    assert_edge(&dag, "src/lib.rs::drive", "src/lib.rs::Token.label");
    assert_edge(&dag, "src/lib.rs::drive", "src/lib.rs::Result.with_ctx");
}

/// Generic `Deref<Target = T>` / type-parameter supertype substitution resolves methods and
/// field chains through generic wrappers, nested wrappers, and parameterized type aliases.
#[test]
fn rust_generic_deref_type_param_substitution_and_aliases() {
    let dag = build_calls_dag(
        "rust_generic_deref_type_param_substitution_and_aliases",
        &[(
            "src/lib.rs",
            concat!(
                "use core::ops::Deref;\n",
                "pub struct Boxed<T> { pub inner: T }\n",
                "impl<T> Deref for Boxed<T> {\n",
                "    type Target = T;\n",
                "    fn deref(&self) -> &Self::Target { &self.inner }\n",
                "}\n",
                "pub struct Outer<T> { pub inner: T }\n",
                "impl<T> Deref for Outer<T> {\n",
                "    type Target = T;\n",
                "    fn deref(&self) -> &Self::Target { &self.inner }\n",
                "}\n",
                "pub struct Leaf;\n",
                "impl Leaf { pub fn emit(&self) {} }\n",
                "pub struct Tag;\n",
                "pub struct Node<P> { pub leaf: Leaf, pub payload: P }\n",
                "impl<P> Node<P> {\n",
                "    pub fn visit(&self) {}\n",
                "    pub fn consume(self) {}\n",
                "}\n",
                "pub type WrappedNode<P> = Boxed<Node<P>>;\n",
                "pub type ConcreteNode = WrappedNode<Tag>;\n",
                "pub fn drive(\n",
                "    direct: &Boxed<Node<Tag>>,\n",
                "    aliased: &ConcreteNode,\n",
                "    nested: &Outer<Boxed<Node<Tag>>>,\n",
                "    owned: Boxed<Node<Tag>>,\n",
                ") {\n",
                "    direct.visit();\n",
                "    direct.leaf.emit();\n",
                "    aliased.visit();\n",
                "    nested.visit();\n",
                "    owned.consume();\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "src/lib.rs::drive", "src/lib.rs::Node.visit");
    assert_edge(&dag, "src/lib.rs::drive", "src/lib.rs::Leaf.emit");
    assert_no_certain_edge(&dag, "src/lib.rs::drive", "src/lib.rs::Node.consume");
}

/// Unconstrained blanket impls (`impl<T> Trait for T {}`) resolve method calls on arbitrary
/// receivers only when the trait is in scope at the call site.
#[test]
fn rust_unconstrained_blanket_impl_in_scope_gating() {
    let dag = build_calls_dag(
        "rust_unconstrained_blanket_impl_in_scope_gating",
        &[
            (
                "src/lib.rs",
                concat!(
                    "pub mod ext;\n",
                    "pub mod with_import;\n",
                    "pub mod without_import;\n",
                    "pub struct Item;\n",
                ),
            ),
            (
                "src/ext.rs",
                concat!(
                    "pub struct Tagged<T>(pub T);\n",
                    "pub trait TagExt: Sized {\n",
                    "    fn tag(self) -> Tagged<Self> { Tagged(self) }\n",
                    "}\n",
                    "impl<T> TagExt for T {}\n",
                ),
            ),
            (
                "src/with_import.rs",
                concat!(
                    "use crate::Item;\n",
                    "use crate::ext::TagExt;\n",
                    "pub fn run(item: Item) { let _ = item.tag(); }\n",
                ),
            ),
            (
                "src/without_import.rs",
                concat!(
                    "use crate::Item;\n",
                    "pub fn run(item: Item) { let _ = item.tag(); }\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/with_import.rs::run", "src/ext.rs::TagExt.tag");
    assert_no_certain_edge(&dag, "src/without_import.rs::run", "src/ext.rs::TagExt.tag");
}

/// Cross-crate `pub use` re-exports resolve methods and field chains on `self` when an external
/// crate's type is implemented in a downstream workspace crate (`[lib] name` mismatching dir).
#[test]
fn rust_cross_crate_reexport_self_chain_and_lib_name() {
    let dag = build_calls_dag(
        "rust_cross_crate_reexport_self_chain_and_lib_name",
        &[
            (
                "crates/engine-core/Cargo.toml",
                concat!(
                    "[package]\n",
                    "name = \"engine-core\"\n",
                    "[lib]\n",
                    "name = \"engine\"\n",
                ),
            ),
            (
                "crates/engine-core/src/lib.rs",
                concat!("mod api;\n", "pub use crate::api::state::State;\n",),
            ),
            ("crates/engine-core/src/api/mod.rs", "pub mod state;\n"),
            (
                "crates/engine-core/src/api/state.rs",
                concat!(
                    "pub struct Store;\n",
                    "impl Store { pub fn put(&mut self) {} }\n",
                    "pub struct State { pub store: Store }\n",
                    "impl State { pub fn reset(&mut self) {} }\n",
                ),
            ),
            ("crates/app/Cargo.toml", "[package]\nname = \"app\"\n"),
            (
                "crates/app/src/lib.rs",
                concat!(
                    "use engine::State;\n",
                    "pub trait Init { fn init(&mut self); }\n",
                    "impl Init for State {\n",
                    "    fn init(&mut self) {\n",
                    "        self.store.put();\n",
                    "        self.reset();\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "crates/app/src/lib.rs::State.init",
        "crates/engine-core/src/api/state.rs::Store.put",
    );
    assert_edge(
        &dag,
        "crates/app/src/lib.rs::State.init",
        "crates/engine-core/src/api/state.rs::State.reset",
    );
}

/// Stdlib-bounded blanket extension traits (`impl<T: Iterator> IterExt for T {}`) resolve on
/// iterator chains when the trait is in scope.
#[test]
fn rust_stdlib_iterator_blanket_ext_trait() {
    let dag = build_calls_dag(
        "rust_stdlib_iterator_blanket_ext_trait",
        &[(
            "src/lib.rs",
            concat!(
                "pub trait IterExt: Iterator {\n",
                "    fn join_all(self, sep: &str) -> String { String::new() }\n",
                "}\n",
                "impl<T> IterExt for T where T: Iterator {}\n",
                "pub fn render(items: impl Iterator<Item = String>) -> String {\n",
                "    items.join_all(\",\")\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "src/lib.rs::render", "src/lib.rs::IterExt.join_all");
}

/// Generic guard type aliases (`type Guard<'a, T> = RefMut<'a, T>`) returned from blanket/trait
/// methods with `Self` (`fn borrow_mut_self() -> Result<Guard<'_, Self>, ()>`) substitute `Self`
/// with the concrete receiver and deref through the alias target.
#[test]
fn rust_generic_guard_alias_self_substitution() {
    let dag = build_calls_dag(
        "rust_generic_guard_alias_self_substitution",
        &[(
            "src/lib.rs",
            concat!(
                "use core::cell::RefMut;\n",
                "pub type WriteGuard<'a, T> = RefMut<'a, T>;\n",
                "pub trait Managed {}\n",
                "pub trait AsMutManaged: Sized {\n",
                "    fn as_mut_managed() -> Result<WriteGuard<'static, Self>, ()>;\n",
                "}\n",
                "impl<T: Managed> AsMutManaged for T {\n",
                "    fn as_mut_managed() -> Result<WriteGuard<'static, Self>, ()> { Err(()) }\n",
                "}\n",
                "pub struct Runner;\n",
                "impl Managed for Runner {}\n",
                "impl Runner {\n",
                "    pub fn launch(&mut self) -> Result<TaskHandle, ()> { Ok(TaskHandle) }\n",
                "}\n",
                "pub struct TaskHandle;\n",
                "impl TaskHandle { pub fn finish(self) {} }\n",
                "pub fn run() -> Result<(), ()> {\n",
                "    let mut guard = Runner::as_mut_managed()?;\n",
                "    guard.launch()?.finish();\n",
                "    Ok(())\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "src/lib.rs::run", "src/lib.rs::Runner.launch");
    assert_edge(&dag, "src/lib.rs::run", "src/lib.rs::TaskHandle.finish");
}

/// `Option<&GenericEntry<C>>` return values preserve `GenericEntry<C>` as the option payload
/// (rather than extracting `C`), and `.collect::<Vec<_>>()` preserves iterator element types.
#[test]
fn rust_option_generic_struct_and_wildcard_collect() {
    let dag = build_calls_dag(
        "rust_option_generic_struct_and_wildcard_collect",
        &[(
            "src/lib.rs",
            concat!(
                "pub trait Config { fn should_keep(&self) -> bool; }\n",
                "pub struct Header;\n",
                "impl Header { pub fn stamp(&self) -> u32 { 0 } }\n",
                "pub struct Entry<C: Config> { pub header: Header, pub _cfg: core::marker::PhantomData<C> }\n",
                "pub struct Store<C: Config>(core::marker::PhantomData<C>);\n",
                "impl<C: Config> Store<C> {\n",
                "    pub fn lookup(&self) -> Option<&Entry<C>> { None }\n",
                "    pub fn inspect(&self) -> bool {\n",
                "        self.lookup().filter(|entry| entry.header.stamp() > 0).is_some()\n",
                "    }\n",
                "}\n",
                "pub struct Item;\n",
                "impl Item { pub fn rank(&self) -> u32 { 0 } }\n",
                "pub fn sort_items(iter: impl Iterator<Item = Item>) {\n",
                "    let mut list = iter.filter(|it| it.rank() > 0).collect::<Vec<_>>();\n",
                "    list.sort_by_key(|it| it.rank());\n",
                "}\n",
            ),
        )],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Store.inspect",
        "src/lib.rs::Header.stamp",
    );
    assert_edge(&dag, "src/lib.rs::sort_items", "src/lib.rs::Item.rank");
}

/// Stdlib extension traits on `Option`, `Vec` (via `slice` deref), static `String::decode`,
/// UFCS associated-type field bounds, `Index::Output`, multi-bound generic returns, lock-alias
/// guards, and `&|...|` closures all resolve cleanly.
#[test]
fn rust_stdlib_ext_assoc_index_multibound_and_lock_alias() {
    let dag = build_calls_dag(
        "rust_stdlib_ext_assoc_index_multibound_and_lock_alias",
        &[(
            "src/lib.rs",
            concat!(
                "use core::ops::Index;\n",
                "pub trait OptExt<T> {\n",
                "    fn require_msg(self, msg: &str) -> Result<T, ()> { self.ok_or(()) }\n",
                "}\n",
                "impl<T> OptExt<T> for Option<T> {}\n",
                "pub trait SliceExt<T> { fn try_map_all(&self) -> usize; }\n",
                "impl<T> SliceExt<T> for [T] { fn try_map_all(&self) -> usize { self.len() } }\n",
                "pub trait Decode: Sized { fn decode_val(raw: &str) -> Result<Self, ()>; }\n",
                "impl Decode for String { fn decode_val(raw: &str) -> Result<Self, ()> { Ok(raw.to_owned()) } }\n",
                "pub trait IndexMap { fn lookup_id(&self) -> u32; }\n",
                "pub trait Entity { type Map: IndexMap; }\n",
                "pub struct Holder<E: Entity> { pub map: <E as Entity>::Map }\n",
                "impl<E: Entity> Holder<E> { pub fn id(&self) -> u32 { self.map.lookup_id() } }\n",
                "pub struct Page;\n",
                "impl Page { pub fn mark(&self) {} }\n",
                "pub struct Pages(Vec<Page>);\n",
                "impl Index<usize> for Pages {\n",
                "    type Output = Page;\n",
                "    fn index(&self, i: usize) -> &Self::Output { &self.0[i] }\n",
                "}\n",
                "pub trait Marker {}\n",
                "pub trait Producer { type Out: View; fn produce() -> Result<Self::Out, ()>; }\n",
                "pub trait View { fn inspect_view(&self); }\n",
                "pub fn use_multibound<P: Marker + Producer>() -> Result<(), ()> {\n",
                "    let v = P::produce()?;\n",
                "    v.inspect_view();\n",
                "    Ok(())\n",
                "}\n",
                "pub struct Node;\n",
                "impl Node { pub fn alive(&self) -> bool { true } }\n",
                "pub type SharedLock<T> = parking_lot::RwLock<T>;\n",
                "pub type NodeSlot = SharedLock<Node>;\n",
                "pub fn check_all(opt: Option<u32>, items: Vec<u32>, pages: &Pages, slot: &NodeSlot) -> Result<(), ()> {\n",
                "    let _ = opt.require_msg(\"missing\")?;\n",
                "    let _ = items.try_map_all();\n",
                "    let _ = String::decode_val(\"ok\")?;\n",
                "    pages[0].mark();\n",
                "    let _ = slot.read().alive();\n",
                "    Ok(())\n",
                "}\n",
            ),
        )],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Holder.id",
        "src/lib.rs::IndexMap.lookup_id",
    );
    assert_edge(
        &dag,
        "src/lib.rs::use_multibound",
        "src/lib.rs::View.inspect_view",
    );
    assert_edge(
        &dag,
        "src/lib.rs::check_all",
        "src/lib.rs::OptExt.require_msg",
    );
    assert_edge(
        &dag,
        "src/lib.rs::check_all",
        "src/lib.rs::slice.try_map_all",
    );
    assert_edge(
        &dag,
        "src/lib.rs::check_all",
        "src/lib.rs::String.decode_val",
    );
    assert_edge(&dag, "src/lib.rs::check_all", "src/lib.rs::Page.mark");
    assert_edge(&dag, "src/lib.rs::check_all", "src/lib.rs::Node.alive");
}

/// Fixture for [`rust_iter17_wrappers_deref_thread_local_and_assoc_returns`].
const ITER17_LIB_RS: &str = concat!(
    "pub mod cheap;\n",
    "use core::cell::RefCell;\n",
    "use core::ops::Deref;\n",
    "use core::ptr::NonNull;\n",
    "use std::rc::Rc;\n",
    "use std::sync::Arc;\n",
    "use crate::cheap::CheapClone;\n",
    "\n",
    "pub struct Guard<T>(T);\n",
    "impl<T> Deref for Guard<T> {\n",
    "    type Target = T;\n",
    "    fn deref(&self) -> &Self::Target { &self.0 }\n",
    "}\n",
    "pub trait BorrowGuard: Sized {\n",
    "    fn borrow_guard() -> Result<Guard<Self>, ()>;\n",
    "}\n",
    "pub struct Config { pub entry: Entry }\n",
    "pub struct Entry;\n",
    "impl Default for Entry { fn default() -> Self { Entry } }\n",
    "pub struct Cached;\n",
    "impl Cached { pub fn refresh(&mut self) {} }\n",
    "pub struct Engine;\n",
    "impl Engine { pub fn step(&mut self) {} }\n",
    "pub struct Token;\n",
    "impl Token { pub fn emit(&self) {} }\n",
    "pub trait SliceView { fn view_slice(&self); }\n",
    "pub trait UnsizedRead {\n",
    "    type Output: SliceView;\n",
    "    fn read_unsized() -> Result<Self::Output, ()>;\n",
    "}\n",
    "pub trait ExtraBound {}\n",
    "\n",
    "pub fn use_forward_tl() {\n",
    "    FORWARD_CACHE.with(|c| c.borrow_mut().refresh());\n",
    "}\n",
    "thread_local! {\n",
    "    static FORWARD_CACHE: RefCell<Cached> = RefCell::new(Cached);\n",
    "}\n",
    "\n",
    "pub fn use_local_tl() {\n",
    "    thread_local! {\n",
    "        static LOCAL_CACHE: RefCell<Cached> = RefCell::new(Cached);\n",
    "    }\n",
    "    LOCAL_CACHE.with(|c| c.borrow_mut().refresh());\n",
    "}\n",
    "\n",
    "pub fn exercise_all<U: ExtraBound + UnsizedRead>(\n",
    "    text: &str,\n",
    "    tokens: &[Token],\n",
    "    ptr: NonNull<Token>,\n",
    "    eng: &mut Engine,\n",
    ") -> Result<(), ()> {\n",
    "    let shared = Arc::new(text.to_owned());\n",
    "    let _dup = shared.cheap_clone();\n",
    "    let _cfg = Config { entry: Default::default() };\n",
    "    let _raw = &*(std::net::TcpListener::borrow_guard()?);\n",
    "    let out = U::read_unsized()?;\n",
    "    out.view_slice();\n",
    "    let cell = Rc::new(RefCell::new(eng));\n",
    "    let copy = Rc::clone(&cell);\n",
    "    copy.borrow_mut().step();\n",
    "    if let Some((last, rest)) = tokens.split_last() {\n",
    "        last.emit();\n",
    "        for item in rest.iter() {\n",
    "            item.emit();\n",
    "        }\n",
    "    }\n",
    "    unsafe { ptr.as_ref().emit(); }\n",
    "    Ok(())\n",
    "}\n",
);

/// Smart-pointer wrapper trait impls, proc-macro re-exports sharing a local trait name,
/// explicit `*expr` deref, struct literal `Default::default()`, function-local & forward
/// `thread_local!`, `Self::Assoc` trait return bounds, `Rc::new(RefCell::new(..))` clones,
/// `slice::split_last`, `NonNull::as_ref`, and tuple-map chains all resolve cleanly.
#[test]
fn rust_iter17_wrappers_deref_thread_local_and_assoc_returns() {
    let dag = build_calls_dag(
        "rust_iter17_wrappers_deref_thread_local_and_assoc_returns",
        &[
            (
                "src/cheap.rs",
                concat!(
                    "pub use fake_derive::CheapClone;\n",
                    "pub trait CheapClone: Clone {\n",
                    "    fn cheap_clone(&self) -> Self { self.clone() }\n",
                    "}\n",
                    "impl<T: ?Sized> CheapClone for &T {}\n",
                    "impl<T: ?Sized> CheapClone for std::sync::Arc<T> {}\n",
                ),
            ),
            ("src/lib.rs", ITER17_LIB_RS),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::use_forward_tl",
        "src/lib.rs::Cached.refresh",
    );
    assert_edge(
        &dag,
        "src/lib.rs::use_local_tl",
        "src/lib.rs::Cached.refresh",
    );
    assert_edge(
        &dag,
        "src/lib.rs::exercise_all",
        "src/cheap.rs::CheapClone.cheap_clone",
    );
    assert_edge(
        &dag,
        "src/lib.rs::exercise_all",
        "src/lib.rs::Entry.default",
    );
    assert_edge(&dag, "src/lib.rs::exercise_all", "src/lib.rs::Guard.deref");
    assert_edge(
        &dag,
        "src/lib.rs::exercise_all",
        "src/lib.rs::SliceView.view_slice",
    );
    assert_edge(&dag, "src/lib.rs::exercise_all", "src/lib.rs::Engine.step");
    assert_edge(&dag, "src/lib.rs::exercise_all", "src/lib.rs::Token.emit");
}

/// Fixture for [`rust_result_alias_ext_turbofish_assoc_index_and_tuple_receivers`].
const RESULT_ALIAS_MAIN_RS: &str = concat!(
    "use std::ops::Index;\n",
    "use std::sync::atomic::{AtomicUsize, Ordering};\n",
    "use err_crate::{Result, ResultExt};\n",
    "use io_crate::ops;\n",
    "pub trait Slot {}\n",
    "pub struct Item;\n",
    "impl Slot for Item {}\n",
    "impl Item { pub fn touch(&self) {} }\n",
    "pub struct Store;\n",
    "impl Store {\n",
    "    pub fn get<T: Slot>(&self, _id: usize) -> &T { todo!() }\n",
    "    pub fn slots_of<T: Slot>(&self) -> impl Iterator<Item = (usize, &T)> {\n",
    "        core::iter::empty()\n",
    "    }\n",
    "}\n",
    "pub struct Stamp;\n",
    "impl Stamp { pub fn bump(&self) {} }\n",
    "pub trait Config {\n",
    "    type Revisions: Send + Index<usize, Output = Stamp>;\n",
    "    fn new_revisions() -> Self::Revisions;\n",
    "}\n",
    "pub trait View { fn inspect(&self); }\n",
    "pub trait Extract<T> {\n",
    "    type Output: View;\n",
    "    fn extract() -> Result<Self::Output>;\n",
    "}\n",
    "impl<T> Extract<T> for T {\n",
    "    type Output = Vec<T>;\n",
    "    fn extract() -> Result<Self::Output> { Ok(Vec::new()) }\n",
    "}\n",
    "pub trait Encode { fn encode(self); }\n",
    "impl<A, B> Encode for (A, B) { fn encode(self) {} }\n",
    "impl Encode for usize { fn encode(self) {} }\n",
    "static COUNTER: AtomicUsize = AtomicUsize::new(0);\n",
    "pub fn run<C: Config, U: Extract<U>>(store: &Store, item: &Item) -> Result<()> {\n",
    "    let _ = ops::read_bytes().annotate(\"bytes\")?;\n",
    "    let _ = ops::read_checked().annotate(\"checked\")?;\n",
    "    let _ = Err(()).annotate(\"err\");\n",
    "    store.get::<Item>(0).touch();\n",
    "    let _ = store.slots_of::<Item>().map(|(_, it)| it.touch());\n",
    "    let revs = C::new_revisions();\n",
    "    revs[0].bump();\n",
    "    let extracted = U::extract().map_err(|e| e.mark())?;\n",
    "    extracted.inspect();\n",
    "    (1_usize, 2_usize).encode();\n",
    "    COUNTER.fetch_add(1, Ordering::Relaxed).encode();\n",
    "    let mut pairs = Vec::new();\n",
    "    pairs.push((0_usize, item));\n",
    "    for (_, entry) in pairs { entry.touch(); }\n",
    "    Ok(())\n",
    "}\n",
);

/// Workspace `Result` aliases alongside `impl Ext for std::result::Result<T, E>`, sibling-crate
/// imports, bounded method turbofish substitution (`get::<Item>` / `slots_of::<Item>`),
/// `Index<_, Output = T>` associated types, trait + blanket-impl associated-type bounds,
/// tuple receivers, and `AtomicUsize` primitive returns all resolve cleanly.
#[test]
fn rust_result_alias_ext_turbofish_assoc_index_and_tuple_receivers() {
    let dag = build_calls_dag(
        "rust_result_alias_ext_turbofish_assoc_index_and_tuple_receivers",
        &[
            (
                "app/err_crate/src/lib.rs",
                concat!(
                    "pub struct ErrVal;\n",
                    "impl ErrVal { pub fn mark(self) -> Self { self } }\n",
                    "pub type Result<T> = std::result::Result<T, ErrVal>;\n",
                    "pub trait ResultExt<T> { fn annotate(self, msg: &str) -> Result<T>; }\n",
                    "impl<T, E> ResultExt<T> for std::result::Result<T, E> {\n",
                    "    fn annotate(self, _msg: &str) -> Result<T> { todo!() }\n",
                    "}\n",
                ),
            ),
            (
                "app/io_crate/src/ops.rs",
                concat!(
                    "use err_crate::Result;\n",
                    "pub fn read_bytes() -> std::result::Result<Vec<u8>, ()> { Ok(Vec::new()) }\n",
                    "pub fn read_checked() -> Result<Vec<u8>> { Ok(Vec::new()) }\n",
                ),
            ),
            ("app/main_crate/src/lib.rs", RESULT_ALIAS_MAIN_RS),
        ],
    );
    assert_edge(
        &dag,
        "app/main_crate/src/lib.rs::run",
        "app/err_crate/src/lib.rs::Result.annotate",
    );
    assert_edge(
        &dag,
        "app/main_crate/src/lib.rs::run",
        "app/main_crate/src/lib.rs::Item.touch",
    );
    assert_edge(
        &dag,
        "app/main_crate/src/lib.rs::run",
        "app/main_crate/src/lib.rs::Stamp.bump",
    );
    assert_edge(
        &dag,
        "app/main_crate/src/lib.rs::run",
        "app/main_crate/src/lib.rs::View.inspect",
    );
    assert_edge(
        &dag,
        "app/main_crate/src/lib.rs::run",
        "app/main_crate/src/lib.rs::tuple.encode",
    );
    assert_edge(
        &dag,
        "app/main_crate/src/lib.rs::run",
        "app/main_crate/src/lib.rs::usize.encode",
    );
}

const CHAINED_UNWRAP_AND_REEXPORT_LIB_RS: &str = concat!(
    "pub mod sync { pub use parking_lot::MutexGuard; pub use std::sync::Arc; }\n",
    "pub mod attach;\n",
    "pub mod inner;\n",
    "pub mod plumbing { pub use crate::inner::Spec; }\n",
    "pub use attach::with_ctx;\n",
    "pub use derive_crate::Decode;\n",
    "pub use inner::Decode;\n",
);

const CHAINED_UNWRAP_AND_REEXPORT_MAIN_RS: &str = concat!(
    "use crate::inner::{Container, Deck, Entry, Guarded, Leaf, Node, Wrapper};\n",
    "use crate::plumbing::Spec;\n",
    "use crate::sync::{Arc, MutexGuard};\n",
    "use crate::Decode;\n",
    "pub fn check_spec<T: Spec>() { T::probe(); }\n",
    "pub fn check_decode<T: Decode>() { T::decode_one(); }\n",
    "pub fn run(\n",
    "    root: &Node,\n",
    "    mut shared: Arc<Leaf>,\n",
    "    guard: MutexGuard<'_, Guarded>,\n",
    "    deck: &Deck,\n",
    "    cont: &Container,\n",
    "    opt_a: Option<Leaf>,\n",
    "    opt_b: Option<Leaf>,\n",
    "    mut opt_c: Option<Leaf>,\n",
    "    new_leaf: Leaf,\n",
    "    flag: bool,\n",
    ") {\n",
    "    let step1 = root.as_ref_node().expect(\"step1\");\n",
    "    let _ = step1.entry().is_none_or(|e| e.leaf().ping());\n",
    "    let _ = root.pairs().map(|(_, entry)| entry.leaf().ping());\n",
    "    let mut collected = root.nodes().collect::<Vec<_>>();\n",
    "    collected.sort_by_key(|n| n.tag());\n",
    "    for n in collected { n.tag(); }\n",
    "    if let Some(inner) = Arc::get_mut(&mut shared) { inner.ping(); }\n",
    "    guard.work();\n",
    "    if let Some(top) = deck.last() { top.ping(); }\n",
    "    if let Some(first) = cont.first() { first.ping(); }\n",
    "    crate::with_ctx(|ctx| { ctx.finish(); });\n",
    "    if let (Some(a), Some(_)) = (opt_a, opt_b) { a.ping(); }\n",
    "    if let Some(old) = opt_c.replace(new_leaf) { old.ping(); }\n",
    "    let (_, matched) = match flag {\n",
    "        true => (0_usize, Wrapper::make()),\n",
    "        false => return,\n",
    "    };\n",
    "    matched.ping();\n",
    "}\n",
);

/// Deep chained `Option` unwraps (>6 hops), wildcard tuple patterns (`|(_, x)|`), re-exported
/// `Arc::get_mut` and `MutexGuard`, custom `.last()` vs `Deref`-slice `.first()`, wildcard
/// `.collect::<Vec<_>>()`, re-exported package closure params (`crate::with_ctx`), duplicate
/// derive-macro + trait re-exports, `if let (Some(a), Some(b)) = (x, y)`, `Option::replace`,
/// and `let (_, x) = match ... { ... => (a, b) }` all resolve cleanly.
#[test]
fn rust_chained_unwraps_wildcard_tuples_reexports_and_guards() {
    let dag = build_calls_dag(
        "rust_chained_unwraps_wildcard_tuples_reexports_and_guards",
        &[
            ("derive_crate/src/lib.rs", "pub fn Decode() {}\n"),
            ("app/src/lib.rs", CHAINED_UNWRAP_AND_REEXPORT_LIB_RS),
            (
                "app/src/attach.rs",
                concat!(
                    "pub struct Ctx;\n",
                    "impl Ctx { pub fn finish(&self) {} }\n",
                    "pub fn with_ctx<R>(op: impl FnOnce(&Ctx) -> R) -> Option<R> { todo!() }\n",
                ),
            ),
            (
                "app/src/inner.rs",
                concat!(
                    "use std::ops::Deref;\n",
                    "pub trait Spec { fn probe(); }\n",
                    "pub trait Decode { fn decode_one(); }\n",
                    "pub struct Leaf;\n",
                    "impl Leaf { pub fn ping(&self) -> bool { true } }\n",
                    "pub struct Entry;\n",
                    "impl Entry { pub fn leaf(&self) -> &Leaf { todo!() } }\n",
                    "pub struct Node;\n",
                    "impl Node {\n",
                    "    pub fn as_ref_node(&self) -> Option<&Node> { None }\n",
                    "    pub fn entry(&self) -> Option<&Entry> { None }\n",
                    "    pub fn tag(&self) -> u32 { 0 }\n",
                    "    pub fn pairs(&self) -> impl Iterator<Item = (usize, &Entry)> { std::iter::empty() }\n",
                    "    pub fn nodes(&self) -> impl Iterator<Item = &Node> { std::iter::empty() }\n",
                    "}\n",
                    "pub struct Guarded;\n",
                    "impl Guarded { pub fn work(&self) {} }\n",
                    "pub struct Deck;\n",
                    "impl Deck { pub fn last(&self) -> Option<&Leaf> { None } }\n",
                    "pub struct Container(Vec<Leaf>);\n",
                    "impl Deref for Container {\n",
                    "    type Target = [Leaf];\n",
                    "    fn deref(&self) -> &[Leaf] { &self.0 }\n",
                    "}\n",
                    "pub struct Wrapper;\n",
                    "impl Wrapper { pub fn make() -> Leaf { Leaf } }\n",
                ),
            ),
            ("app/src/main.rs", CHAINED_UNWRAP_AND_REEXPORT_MAIN_RS),
        ],
    );
    assert_edge(
        &dag,
        "app/src/main.rs::check_spec",
        "app/src/inner.rs::Spec.probe",
    );
    assert_edge(
        &dag,
        "app/src/main.rs::check_decode",
        "app/src/inner.rs::Decode.decode_one",
    );
    assert_edge(&dag, "app/src/main.rs::run", "app/src/inner.rs::Leaf.ping");
    assert_edge(&dag, "app/src/main.rs::run", "app/src/inner.rs::Entry.leaf");
    assert_edge(&dag, "app/src/main.rs::run", "app/src/inner.rs::Node.tag");
    assert_edge(
        &dag,
        "app/src/main.rs::run",
        "app/src/inner.rs::Guarded.work",
    );
    assert_edge(&dag, "app/src/main.rs::run", "app/src/inner.rs::Deck.last");
    assert_edge(
        &dag,
        "app/src/main.rs::run",
        "app/src/attach.rs::Ctx.finish",
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "multi-crate fixture verifying static macro template, cross-crate deref, and dyn ext"
)]
fn macro_static_template_and_cross_crate_deref_and_dyn_ext() {
    let dag = build_calls_dag(
        "macro_static_template_and_cross_crate_deref_and_dyn_ext",
        &[
            (
                "holder/Cargo.toml",
                "[package]\nname = \"holder\"\nversion = \"0.1.0\"\n",
            ),
            (
                "holder/src/lib.rs",
                concat!(
                    "pub struct Store<T>(T);\n",
                    "impl<T> Store<T> {\n",
                    "    pub const fn make(v: T) -> Self { Self(v) }\n",
                    "    pub fn get(&self) -> &T { &self.0 }\n",
                    "}\n",
                    "pub struct InnerMap;\n",
                    "impl InnerMap {\n",
                    "    pub fn count(&self) -> usize { 0 }\n",
                    "}\n",
                    "pub struct AbsTarget;\n",
                    "impl AbsTarget {\n",
                    "    pub fn normalize(&self) -> usize { 1 }\n",
                    "}\n",
                    "pub trait ResExt<T> {\n",
                    "    fn attach_note(self, msg: &str) -> Result<T, String>;\n",
                    "}\n",
                    "impl<T, E> ResExt<T> for Result<T, E> {\n",
                    "    fn attach_note(self, _msg: &str) -> Result<T, String> { Err(String::new()) }\n",
                    "}\n",
                    "#[macro_export]\n",
                    "macro_rules! define_store {\n",
                    "    ($vis:vis $name:ident : $T:ty = $val:expr) => {\n",
                    "        $vis static $name: $crate::Store<$T> = $crate::Store::make($val);\n",
                    "    };\n",
                    "}\n",
                ),
            ),
            (
                "mid/Cargo.toml",
                "[package]\nname = \"mid\"\nversion = \"0.1.0\"\n[dependencies]\nholder = { path = \"../holder\" }\n",
            ),
            (
                "mid/src/lib.rs",
                concat!(
                    "use std::ops::Deref;\n",
                    "use holder::InnerMap;\n",
                    "pub struct WrapMap(InnerMap);\n",
                    "impl Deref for WrapMap {\n",
                    "    type Target = InnerMap;\n",
                    "    fn deref(&self) -> &InnerMap { &self.0 }\n",
                    "}\n",
                    "pub struct Tx;\n",
                    "impl Tx { pub fn commit(&self) {} }\n",
                    "pub trait BaseCtx { fn root(&self) -> usize; }\n",
                    "pub trait CtxExt {\n",
                    "    fn with_tx<F: FnOnce(&dyn BaseCtx, Tx)>(&self, f: F);\n",
                    "}\n",
                    "impl CtxExt for dyn BaseCtx + '_ {\n",
                    "    fn with_tx<F: FnOnce(&dyn BaseCtx, Tx)>(&self, f: F) { f(self, Tx); }\n",
                    "}\n",
                ),
            ),
            (
                "app/Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\nholder = { path = \"../holder\" }\nmid = { path = \"../mid\" }\n",
            ),
            (
                "app/src/lib.rs",
                concat!(
                    "use holder::{AbsTarget, ResExt};\n",
                    "use mid::{BaseCtx, CtxExt, WrapMap};\n",
                    "holder::define_store!(GLOBAL_ITEM: u32 = 42);\n",
                    "pub struct Outer;\n",
                    "pub struct Inner;\n",
                    "impl Outer { pub fn as_inner(&self) -> Option<Inner> { Some(Inner) } }\n",
                    "impl Inner { pub fn touch(&self) {} }\n",
                    "pub fn read_global(w: &WrapMap, ctx: &dyn BaseCtx, x: Outer) -> Result<usize, String> {\n",
                    "    let _ = GLOBAL_ITEM.get();\n",
                    "    let _ = w.count();\n",
                    "    ctx.with_tx(|base, tx| {\n",
                    "        let _ = base.root();\n",
                    "        tx.commit();\n",
                    "    });\n",
                    "    if let Some(x) = x.as_inner() {\n",
                    "        x.touch();\n",
                    "    }\n",
                    "    std::fs::read_to_string(\"a\").attach_note(\"boom\")?;\n",
                    "    Ok(0)\n",
                    "}\n",
                    "pub fn use_as_ref<P: AsRef<AbsTarget>>(p: P) -> usize {\n",
                    "    p.as_ref().normalize()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "holder/src/lib.rs::Store.get",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "holder/src/lib.rs::InnerMap.count",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "mid/src/lib.rs::CtxExt.with_tx",
    );
    assert_edge(
        &dag,
        "mid/src/lib.rs::CtxExt.with_tx",
        "mid/src/lib.rs::dyn BaseCtx.with_tx",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "mid/src/lib.rs::BaseCtx.root",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "mid/src/lib.rs::Tx.commit",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "app/src/lib.rs::Outer.as_inner",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "app/src/lib.rs::Inner.touch",
    );
    // `std::fs::read_to_string` is typed (`Result`) by the stdlib table, so the call reaches
    // the workspace impl of the trait for `Result` directly.
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "holder/src/lib.rs::Result.attach_note",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::use_as_ref",
        "holder/src/lib.rs::AbsTarget.normalize",
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "multi-crate fixture verifying Iter 21 general Rust resolution improvements"
)]
fn hof_generic_return_reexport_glob_param_alias_and_std_patterns() {
    let dag = build_calls_dag(
        "hof_generic_return_reexport_glob_param_alias_and_std_patterns",
        &[
            (
                "core_lib/Cargo.toml",
                "[package]\nname = \"core_lib\"\nversion = \"0.1.0\"\n",
            ),
            (
                "core_lib/src/lib.rs",
                concat!(
                    "pub struct Engine;\n",
                    "impl Engine {\n",
                    "    pub fn run_step(&self) {}\n",
                    "    pub fn finish(&self) {}\n",
                    "}\n",
                    "pub struct Item;\n",
                    "impl Item { pub fn inspect(&self) {} }\n",
                    "pub struct Leaf;\n",
                    "pub enum TreeEntry<D, L> { Dir(D), Leaf(L) }\n",
                    "pub type ConcreteEntry<D> = TreeEntry<D, Leaf>;\n",
                    "pub struct ErrType;\n",
                    "pub type Result<T> = std::result::Result<T, ErrType>;\n",
                    "pub trait ErrCtx<T> {\n",
                    "    fn note(self, msg: &str) -> Result<T>;\n",
                    "}\n",
                    "impl<T, E> ErrCtx<T> for std::result::Result<T, E> {\n",
                    "    fn note(self, _msg: &str) -> Result<T> { Err(ErrType) }\n",
                    "}\n",
                ),
            ),
            (
                "mid_lib/Cargo.toml",
                "[package]\nname = \"mid_lib\"\nversion = \"0.1.0\"\n[dependencies]\ncore_lib = { path = \"../core_lib\" }\n",
            ),
            (
                "mid_lib/src/lib.rs",
                concat!(
                    "use core_lib::{Engine, Result};\n",
                    "pub mod reexp {\n",
                    "    pub use core_lib::*;\n",
                    "}\n",
                    "pub struct Runner;\n",
                    "impl Runner {\n",
                    "    pub fn with_engine<R>(&self, f: impl FnOnce(&mut Engine, bool) -> Result<R>) -> Result<R> {\n",
                    "        let mut e = Engine;\n",
                    "        f(&mut e, true)\n",
                    "    }\n",
                    "    pub fn with_boxed<R>(&self, f: Box<dyn Fn(&mut Engine) -> R + Send>) -> R {\n",
                    "        let mut e = Engine;\n",
                    "        f(&mut e)\n",
                    "    }\n",
                    "}\n",
                ),
            ),
            (
                "app/Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[dependencies]\ncore_lib = { path = \"../core_lib\" }\nmid_lib = { path = \"../mid_lib\" }\n",
            ),
            (
                "app/src/lib.rs",
                concat!(
                    "use std::cell::UnsafeCell;\n",
                    "use std::collections::{HashMap, VecDeque};\n",
                    "use std::fmt::{self, Display};\n",
                    "use std::sync::Arc;\n",
                    "use core_lib::{ConcreteEntry, ErrCtx, Item, Result, TreeEntry};\n",
                    "use mid_lib::reexp::Engine;\n",
                    "use mid_lib::Runner;\n",
                    "pub struct Holder { pub eng: Arc<Engine>, pub cell: UnsafeCell<Item> }\n",
                    "pub fn make_engine() -> Result<Engine> { Ok(Engine) }\n",
                    "pub struct Displayable;\n",
                    "impl Display for Displayable {\n",
                    "    fn fmt(&self, _f: &mut fmt::Formatter<'_>) -> fmt::Result { Ok(()) }\n",
                    "}\n",
                    "pub fn wrap_fmt(d: &Displayable, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n",
                    "    Display::fmt(d, f)\n",
                    "}\n",
                    "pub fn exercise(\n",
                    "    runner: &Runner,\n",
                    "    h: &Holder,\n",
                    "    entry: ConcreteEntry<Engine>,\n",
                    "    mut q: VecDeque<Item>,\n",
                    "    slice: &mut [Item],\n",
                    "    map: &HashMap<Item, usize>,\n",
                    ") -> Result<()> {\n",
                    "    let e = make_engine().note(\"ctx\")?;\n",
                    "    e.run_step();\n",
                    "    h.eng.finish();\n",
                    "    unsafe { (*h.cell.get()).inspect(); }\n",
                    "    runner.with_engine(|eng, _| { eng.run_step(); Ok(()) })?;\n",
                    "    runner.with_boxed(Box::new(|eng| eng.finish()));\n",
                    "    if let TreeEntry::Dir(dir) = entry { dir.run_step(); }\n",
                    "    while let Some(it) = q.pop_front() { it.inspect(); }\n",
                    "    let (left, _right) = slice.split_at_mut(1);\n",
                    "    for it in left { it.inspect(); }\n",
                    "    for k in map.keys().filter(|_| true) { k.inspect(); }\n",
                    "    Ok(())\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::wrap_fmt",
        "app/src/lib.rs::Displayable.fmt",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::exercise",
        "core_lib/src/lib.rs::Engine.run_step",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::exercise",
        "core_lib/src/lib.rs::Engine.finish",
    );
    assert_edge(
        &dag,
        "app/src/lib.rs::exercise",
        "core_lib/src/lib.rs::Item.inspect",
    );
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "multi-crate fixture verifying Iter 22 general Rust resolution improvements"
)]
fn rust_iter22_cross_crate_traits_chained_deref_and_combinators() {
    let dag = build_calls_dag(
        "rust_iter22_cross_crate_traits_chained_deref_and_combinators",
        &[
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"base_lib\", \"ext_lib\", \"app_bin\"]\n",
            ),
            (
                "base_lib/Cargo.toml",
                "[package]\nname = \"base_lib\"\nversion = \"0.1.0\"\n",
            ),
            (
                "base_lib/src/lib.rs",
                concat!(
                    "use std::marker::PhantomData;\n",
                    "use std::ops::Deref;\n",
                    "pub struct Ctx;\n",
                    "pub struct Options;\n",
                    "pub struct Output;\n",
                    "impl Output { pub fn summarize(&self) {} }\n",
                    "impl Options { pub fn get(&self, _ctx: &Ctx) -> Result<Output, ()> { Ok(Output) } }\n",
                    "pub trait Marker {}\n",
                    "pub struct Leaf;\n",
                    "impl Leaf { pub fn leaf_op(&self) {} }\n",
                    "pub struct Boxed<T>(pub T);\n",
                    "impl<T> Marker for Boxed<T> {}\n",
                    "impl<T> Deref for Boxed<T> { type Target = T; fn deref(&self) -> &T { &self.0 } }\n",
                    "pub struct Handle<'a, T: Marker>(PhantomData<&'a T>);\n",
                    "impl<'a, T: Marker> Deref for Handle<'a, T> { type Target = T; fn deref(&self) -> &T { todo!() } }\n",
                    "pub struct Expr;\n",
                    "impl Expr { pub fn eval(&self) {} }\n",
                    "pub enum Node { Pair(Box<(Expr, Expr)>) }\n",
                ),
            ),
            (
                "ext_lib/Cargo.toml",
                "[package]\nname = \"ext_lib\"\nversion = \"0.1.0\"\n[dependencies]\nbase_lib = { path = \"../base_lib\" }\n",
            ),
            (
                "ext_lib/src/lib.rs",
                concat!(
                    "use base_lib::Ctx;\n",
                    "pub trait CtxExt {\n",
                    "    fn helper_step(&self);\n",
                    "    fn default_step(&self) { self.helper_step(); }\n",
                    "}\n",
                    "impl CtxExt for Ctx {\n",
                    "    fn helper_step(&self) {}\n",
                    "}\n",
                ),
            ),
            (
                "app_bin/Cargo.toml",
                "[package]\nname = \"app_bin\"\nversion = \"0.1.0\"\n[dependencies]\nbase_lib = { path = \"../base_lib\" }\next_lib = { path = \"../ext_lib\" }\n",
            ),
            (
                "app_bin/src/lib.rs",
                concat!(
                    "use std::cell::RefCell;\n",
                    "use std::sync::Mutex;\n",
                    "use base_lib::{Boxed, Ctx, Expr, Handle, Leaf, Node, Options};\n",
                    "use ext_lib::CtxExt;\n",
                    "pub struct Guard<T>(pub T);\n",
                    "impl<T> Guard<T> {\n",
                    "    pub fn when_enabled(&self, f: impl FnOnce(&T) -> ()) { f(&self.0); }\n",
                    "}\n",
                    "pub struct Inner;\n",
                    "impl Inner { pub fn verify(&self) {} }\n",
                    "pub trait FreezeLike { fn freeze_val(self); }\n",
                    "impl<T: FreezeLike> FreezeLike for RefCell<T> {\n",
                    "    fn freeze_val(self) { self.into_inner().freeze_val(); }\n",
                    "}\n",
                    "pub trait TraceLike { fn trace_val(&mut self); }\n",
                    "impl<T: TraceLike> TraceLike for Mutex<T> {\n",
                    "    fn trace_val(&mut self) { self.lock().unwrap().trace_val(); }\n",
                    "}\n",
                    "pub trait DefaultSource { fn default_val(self); }\n",
                    "pub trait Binder { fn apply_default(self); }\n",
                    "impl<D: DefaultSource> Binder for D {\n",
                    "    fn apply_default(self) { self.default_val(); }\n",
                    "}\n",
                    "pub struct StepA;\n",
                    "pub struct StepB;\n",
                    "impl StepA { pub fn find_b(&self) -> Option<StepB> { Some(StepB) } }\n",
                    "impl StepB { pub fn check(&self) -> Option<()> { Some(()) } }\n",
                    "pub struct Item;\n",
                    "impl Item { pub fn inspect(&self) {} }\n",
                    "pub struct GraphNode;\n",
                    "impl GraphNode {\n",
                    "    pub fn visit(&self) {}\n",
                    "    pub fn walk(&self) {\n",
                    "        let mut pending = vec![self];\n",
                    "        while let Some(cur) = pending.pop() { cur.visit(); }\n",
                    "    }\n",
                    "}\n",
                    "pub fn run_all(\n",
                    "    ctx: &Ctx,\n",
                    "    opts: &Options,\n",
                    "    handle: Handle<'_, Boxed<Leaf>>,\n",
                    "    node: &Node,\n",
                    "    start: Option<StepA>,\n",
                    "    items: &[Item],\n",
                    ") {\n",
                    "    ctx.default_step();\n",
                    "    if let Ok(out) = opts.get(ctx) { out.summarize(); }\n",
                    "    handle.leaf_op();\n",
                    "    if let Node::Pair(pair) = node {\n",
                    "        let (lhs, rhs) = &**pair;\n",
                    "        lhs.eval();\n",
                    "        rhs.eval();\n",
                    "    }\n",
                    "    let _ = start.and_then(|a| a.find_b()).and_then(|b| b.check());\n",
                    "    if let Some(sub) = items.get(0..1) {\n",
                    "        for it in sub.iter() { it.inspect(); }\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "app_bin/src/lib.rs::run_all",
        "ext_lib/src/lib.rs::CtxExt.default_step",
    );
    assert_edge(
        &dag,
        "app_bin/src/lib.rs::run_all",
        "base_lib/src/lib.rs::Output.summarize",
    );
    assert_edge(
        &dag,
        "app_bin/src/lib.rs::run_all",
        "base_lib/src/lib.rs::Leaf.leaf_op",
    );
    assert_edge(
        &dag,
        "app_bin/src/lib.rs::run_all",
        "base_lib/src/lib.rs::Expr.eval",
    );
    assert_edge(
        &dag,
        "app_bin/src/lib.rs::run_all",
        "app_bin/src/lib.rs::StepB.check",
    );
    assert_edge(
        &dag,
        "app_bin/src/lib.rs::run_all",
        "app_bin/src/lib.rs::Item.inspect",
    );
    assert_edge(
        &dag,
        "app_bin/src/lib.rs::GraphNode.walk",
        "app_bin/src/lib.rs::GraphNode.visit",
    );
    assert!(
        dag.intra_scc_edges.iter().any(|edge| {
            edge.from.contains("RefCell.freeze_val") && edge.to.contains("FreezeLike.freeze_val")
        }),
        "expected RefCell::freeze_val -> FreezeLike::freeze_val in intra_scc_edges"
    );
    assert!(
        dag.intra_scc_edges.iter().any(|edge| {
            edge.from.contains("Mutex.trace_val") && edge.to.contains("TraceLike.trace_val")
        }),
        "expected Mutex::trace_val -> TraceLike::trace_val in intra_scc_edges"
    );
    assert!(
        dag.edges.iter().any(|edge| {
            edge.from.contains("Binder.apply_default")
                && edge.to == "app_bin/src/lib.rs::DefaultSource.default_val"
        }),
        "expected Binder::apply_default -> DefaultSource::default_val"
    );
}

#[test]
fn custom_lib_path_crate_root_and_tuple_option_find() {
    let dag = build_calls_dag(
        "custom_lib_path_crate_root",
        &[
            (
                "crates/widget/Cargo.toml",
                "[package]\nname = \"widget\"\n\n[lib]\npath = \"src/widget.rs\"\n",
            ),
            (
                "crates/widget/src/widget.rs",
                concat!(
                    "mod helper;\n",
                    "pub struct Store<T>(T);\n",
                    "impl<T> Store<T> {\n",
                    "    pub fn find<D, K>(&self, _a: (), _k: &K) -> (D, D, Option<&T>) { todo!() }\n",
                    "}\n",
                    "pub struct Item;\n",
                    "impl Item { pub fn inspect(&self) -> bool { true } }\n",
                    "pub struct Widget { store: Store<Item> }\n",
                    "impl Widget {\n",
                    "    pub fn check(&self, idx: usize) -> bool {\n",
                    "        let (_start, _, found) = self.store.find::<usize, _>((), &idx);\n",
                    "        found.map(|item| item.inspect()).unwrap_or(false)\n",
                    "    }\n",
                    "}\n",
                    "pub fn root_op() {}\n",
                    "pub fn run_all(w: &Widget) { helper::step(w); }\n",
                ),
            ),
            (
                "crates/widget/src/helper.rs",
                concat!(
                    "use crate::Widget;\n",
                    "pub fn step(w: &Widget) {\n",
                    "    super::root_op();\n",
                    "    let _ = w.check(0);\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "crates/widget/src/widget.rs::run_all",
        "crates/widget/src/helper.rs::step",
    );
    assert_edge(
        &dag,
        "crates/widget/src/helper.rs::step",
        "crates/widget/src/widget.rs::root_op",
    );
    assert_edge(
        &dag,
        "crates/widget/src/helper.rs::step",
        "crates/widget/src/widget.rs::Widget.check",
    );
    assert_edge(
        &dag,
        "crates/widget/src/widget.rs::Widget.check",
        "crates/widget/src/widget.rs::Item.inspect",
    );
}

#[test]
fn generic_arc_alias_dyn_impl_and_field_cells() {
    let dag = build_calls_dag(
        "rust_general_semantics_wave_cells",
        &[(
            "src/lib.rs",
            concat!(
                "use std::cell::RefCell;\n",
                "use std::sync::{Arc as StdArc, Arc, Mutex, OnceLock};\n",
                "pub trait Handler { fn handle(&self); }\n",
                "pub trait BaseCtx { fn base_op(&self) {} }\n",
                "pub trait ExtCtx { fn ext_op(&self); }\n",
                "impl ExtCtx for dyn BaseCtx + '_ {\n",
                "    fn ext_op(&self) { self.base_op(); }\n",
                "}\n",
                "pub struct Engine;\n",
                "impl Engine { pub fn tick(&self) {} }\n",
                "pub struct Registry;\n",
                "impl Registry { pub fn lookup(&self) {} }\n",
                "pub struct State;\n",
                "impl State { pub fn advance(&self) {} }\n",
                "pub struct Meta;\n",
                "impl Meta { pub fn describe(&self) {} }\n",
                "pub struct Service<T> {\n",
                "    handler: Arc<T>,\n",
                "    engine: StdArc<Engine>,\n",
                "    reg: RefCell<Registry>,\n",
                "    state: Mutex<State>,\n",
                "    meta: OnceLock<Meta>,\n",
                "}\n",
                "impl<T: Handler> Service<T> {\n",
                "    pub fn run(&self) {\n",
                "        self.handler.handle();\n",
                "        self.engine.tick();\n",
                "        self.reg.borrow().lookup();\n",
                "        self.state.lock().expect(\"ok\").advance();\n",
                "        self.meta.get().expect(\"ok\").describe();\n",
                "    }\n",
                "}\n",
            ),
        )],
    );
    assert_edge(
        &dag,
        "src/lib.rs::dyn BaseCtx.ext_op",
        "src/lib.rs::BaseCtx.base_op",
    );
    assert_edge(
        &dag,
        "src/lib.rs::Service.run",
        "src/lib.rs::Handler.handle",
    );
    assert_edge(&dag, "src/lib.rs::Service.run", "src/lib.rs::Engine.tick");
    assert_edge(
        &dag,
        "src/lib.rs::Service.run",
        "src/lib.rs::Registry.lookup",
    );
    assert_edge(&dag, "src/lib.rs::Service.run", "src/lib.rs::State.advance");
    assert_edge(&dag, "src/lib.rs::Service.run", "src/lib.rs::Meta.describe");
}

#[test]
fn closure_macro_explicit_closure_return_and_trait_const() {
    let dag = build_calls_dag(
        "rust_general_semantics_wave_macros",
        &[(
            "src/lib.rs",
            concat!(
                "pub struct Engine;\n",
                "impl Engine { pub fn tick(&self) {} }\n",
                "pub struct Meta;\n",
                "impl Meta { pub fn describe(&self) {} }\n",
                "pub trait Described {\n",
                "    const META: Option<Meta> = None;\n",
                "}\n",
                "pub struct LeafA;\n",
                "impl LeafA { pub fn act(&self) {} }\n",
                "pub struct LeafB;\n",
                "impl LeafB { pub fn act(&self) {} }\n",
                "pub enum Repr { A(LeafA), B(LeafB) }\n",
                "macro_rules! with_repr {\n",
                "    ($r:expr, |$x:ident| $e:expr) => {\n",
                "        match $r {\n",
                "            Repr::A($x) => { $e }\n",
                "            Repr::B($x) => { $e }\n",
                "        }\n",
                "    };\n",
                "}\n",
                "pub fn dispatch_repr(r: Repr) { with_repr!(r, |leaf| leaf.act()); }\n",
                "pub fn check_closure_and_const<D: Described>() -> Result<(), ()> {\n",
                "    let next_engine = || -> Result<Engine, ()> { Ok(Engine) };\n",
                "    next_engine()?.tick();\n",
                "    D::META.expect(\"meta\").describe();\n",
                "    Ok(())\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "src/lib.rs::dispatch_repr", "src/lib.rs::LeafA.act");
    assert_edge(&dag, "src/lib.rs::dispatch_repr", "src/lib.rs::LeafB.act");
    assert_edge(
        &dag,
        "src/lib.rs::check_closure_and_const",
        "src/lib.rs::Engine.tick",
    );
    assert_edge(
        &dag,
        "src/lib.rs::check_closure_and_const",
        "src/lib.rs::Meta.describe",
    );
}

#[test]
fn rust_qualified_struct_patterns_macro_types_char_and_slice_combinators() {
    let dag = build_calls_dag(
        "rust_qualified_struct_patterns_macro_types_char_and_slice_combinators",
        &[
            (
                "src/nodes.rs",
                concat!(
                    "pub trait Measure { fn measure(self) -> usize; }\n",
                    "impl Measure for char { fn measure(self) -> usize { 1 } }\n",
                    "pub struct Leaf;\n",
                    "impl Leaf { pub fn ping(&self) {} }\n",
                    "pub struct Wrapper { pub inner: Leaf }\n",
                    "pub enum Kind { Wrap(Wrapper) }\n",
                    "pub struct Tag;\n",
                    "impl Tag { pub fn is_valid(self) -> bool { true } }\n",
                    "pub struct Item { pub offset: usize }\n",
                    "impl Item {\n",
                    "    pub fn start(&self) -> usize { self.offset }\n",
                    "    pub fn tag(&self) -> Tag { Tag }\n",
                    "}\n",
                    "declare_flags! {\n",
                    "    pub struct Mask: u16 {\n",
                    "        const BIT_A = 1;\n",
                    "    }\n",
                    "}\n",
                    "impl Mask { pub fn is_set(self) -> bool { true } }\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "mod nodes;\n",
                    "use nodes::{Item, Kind, Mask, Measure, Wrapper};\n",
                    "pub fn use_patterns(w: &Wrapper, k: &Kind, m: Mask) -> usize {\n",
                    "    let nodes::Wrapper { inner, .. } = w;\n",
                    "    inner.ping();\n",
                    "    if let Kind::Wrap(nodes::Wrapper { inner: leaf, .. }) = k {\n",
                    "        leaf.ping();\n",
                    "    }\n",
                    "    let _ = m.is_set();\n",
                    "    'x'.measure()\n",
                    "}\n",
                    "pub fn use_combinators(items: &[Item], opt: Option<Option<&Item>>) -> Result<usize, ()> {\n",
                    "    let _ = items.partition_point(|it| it.start() < 10);\n",
                    "    let _ = items.iter().map(Item::tag).find(|t| t.is_valid());\n",
                    "    for (_i, it) in items.iter().enumerate().rev() {\n",
                    "        let _ = it.start();\n",
                    "    }\n",
                    "    let found = opt.flatten().ok_or(())?;\n",
                    "    Ok(found.start())\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::use_patterns", "src/nodes.rs::Leaf.ping");
    assert_edge(
        &dag,
        "src/lib.rs::use_patterns",
        "src/nodes.rs::Mask.is_set",
    );
    assert_edge(
        &dag,
        "src/lib.rs::use_patterns",
        "src/nodes.rs::char.measure",
    );
    assert_edge(
        &dag,
        "src/lib.rs::use_combinators",
        "src/nodes.rs::Item.start",
    );
    assert_edge(
        &dag,
        "src/lib.rs::use_combinators",
        "src/nodes.rs::Tag.is_valid",
    );
}

#[test]
fn rust_default_tuple_return_map_retain_array_and_private_mod_reexport() {
    let dag = build_calls_dag(
        "rust_default_tuple_return_map_retain_array_and_private_mod_reexport",
        &[
            (
                "src/backend.rs",
                concat!(
                    "#[cfg(unix)]\n",
                    "mod imp {\n",
                    "    pub struct Handle;\n",
                    "    impl Handle { pub fn open() -> Self { Self } pub fn close(&self) {} }\n",
                    "    pub fn probe() {}\n",
                    "}\n",
                    "#[cfg(not(unix))]\n",
                    "mod imp {\n",
                    "    pub struct Handle;\n",
                    "    impl Handle { pub fn open() -> Self { Self } pub fn close(&self) {} }\n",
                    "    pub fn probe() {}\n",
                    "}\n",
                    "pub use imp::Handle;\n",
                    "pub use imp::probe;\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "mod backend;\n",
                    "use std::collections::HashMap;\n",
                    "pub struct Inner;\n",
                    "impl Default for Inner { fn default() -> Self { Self } }\n",
                    "pub struct Boxed(Inner);\n",
                    "impl Default for Boxed { fn default() -> Self { Self(Default::default()) } }\n",
                    "impl Boxed { pub fn zero() -> Self { Default::default() } }\n",
                    "pub struct Key;\n",
                    "impl Key { pub fn rank(&self) -> u32 { 0 } }\n",
                    "pub struct Entry;\n",
                    "impl Entry { pub fn active(&self) -> bool { true } }\n",
                    "pub struct Store { entries: HashMap<Key, Entry> }\n",
                    "impl Store {\n",
                    "    pub fn prune(&mut self) {\n",
                    "        let map = &mut self.entries;\n",
                    "        map.retain(|k, v| k.rank() > 0 && v.active());\n",
                    "    }\n",
                    "}\n",
                    "pub enum Stage { Init, Done }\n",
                    "impl Stage { pub fn label(&self) {} }\n",
                    "pub struct Active;\n",
                    "impl Active { pub fn start(&self) {} }\n",
                    "pub struct Holder<M, K> { mode: M, kind: K }\n",
                    "impl<K> Holder<Active, K> { pub fn run(&self) { self.mode.start(); } }\n",
                    "pub fn drive() {\n",
                    "    backend::probe();\n",
                    "    let h = backend::Handle::open();\n",
                    "    h.close();\n",
                    "    for s in [Stage::Init, Stage::Done] {\n",
                    "        s.label();\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Boxed.default",
        "src/lib.rs::Inner.default",
    );
    assert_edge(&dag, "src/lib.rs::Boxed.zero", "src/lib.rs::Boxed.default");
    assert_edge(&dag, "src/lib.rs::Store.prune", "src/lib.rs::Key.rank");
    assert_edge(&dag, "src/lib.rs::Store.prune", "src/lib.rs::Entry.active");
    assert_edge(&dag, "src/lib.rs::Holder.run", "src/lib.rs::Active.start");
    assert_edge(&dag, "src/lib.rs::drive", "src/backend.rs::probe#5");
    assert_edge(&dag, "src/lib.rs::drive", "src/backend.rs::probe#11");
    assert_edge(&dag, "src/lib.rs::drive", "src/backend.rs::Handle.open#4");
    assert_edge(&dag, "src/lib.rs::drive", "src/backend.rs::Handle.close#4");
    assert_edge(&dag, "src/lib.rs::drive", "src/lib.rs::Stage.label");
}

#[test]
fn rust_path_mod_alias_collision_macro_impl_and_generic_smart_ptr() {
    let dag = build_calls_dag(
        "rust_path_mod_alias_collision_macro_impl_and_generic_smart_ptr",
        &[
            (
                "src/alt.rs",
                "pub struct Engine;\nimpl Engine { pub fn tick(&self) {} }\n",
            ),
            (
                "src/posix/mod.rs",
                concat!(
                    "pub struct Pipe;\n",
                    "impl Pipe { pub fn flush_raw(&self) {} }\n",
                    "pub fn make_pipe() -> Pipe { Pipe }\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "mod alt;\n",
                    "#[path = \"posix/mod.rs\"]\n#[cfg(unix)]\nmod backend;\n",
                    "#[path = \"win.rs\"]\n#[cfg(windows)]\nmod backend;\n",
                    "use crate::alt::Engine as AltEngine;\n",
                    "use std::sync::Arc;\n",
                    "pub struct Engine { inner: AltEngine }\n",
                    "impl Engine { pub fn tick(&self) { self.inner.tick(); } }\n",
                    "pub struct Pipe { inner: backend::Pipe }\n",
                    "impl Pipe {\n",
                    "    pub fn flush(&self) {\n",
                    "        let _ = backend::make_pipe();\n",
                    "        self.inner.flush_raw();\n",
                    "    }\n",
                    "}\n",
                    "pub struct Shared<T> { val: T }\n",
                    "impl<T> Shared<T> { pub fn ping(&self) {} }\n",
                    "pub struct Handle<T> { shared: Arc<Shared<T>> }\n",
                    "impl<T> Handle<T> {\n",
                    "    cfg_block! { pub fn notify(&self) { self.shared.ping(); } }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::Engine.tick", "src/alt.rs::Engine.tick");
    assert_edge(
        &dag,
        "src/lib.rs::Pipe.flush",
        "src/posix/mod.rs::Pipe.flush_raw",
    );
    assert_edge(
        &dag,
        "src/lib.rs::Pipe.flush",
        "src/posix/mod.rs::make_pipe",
    );
    assert_edge(&dag, "src/lib.rs::Handle.notify", "src/lib.rs::Shared.ping");
}

#[test]
fn rust_pin_projection_atomic_ptr_tls_and_zero_arg_get_mut() {
    let dag = build_calls_dag(
        "rust_pin_projection_atomic_ptr_tls_and_zero_arg_get_mut",
        &[(
            "src/lib.rs",
            concat!(
                "use std::pin::Pin;\n",
                "use std::sync::OnceLock;\n",
                "use std::sync::atomic::{AtomicPtr, Ordering};\n",
                "pub struct Leaf;\n",
                "impl Leaf { pub fn step(&mut self) {} }\n",
                "pin_project! { pub struct Wrapper<T> { #[pin] leaf: Leaf, item: T } }\n",
                "impl<T> Wrapper<T> {\n",
                "    pub fn helper(self: Pin<&mut Self>) {}\n",
                "    pub fn drive(mut self: Pin<&mut Self>) {\n",
                "        self.as_mut().helper();\n",
                "        self.project().leaf.step();\n",
                "    }\n",
                "}\n",
                "pub struct Node<T> { data: T }\n",
                "impl<T> Node<T> { pub fn inspect(&self) {} }\n",
                "pub struct List<T> { head: AtomicPtr<Node<T>> }\n",
                "impl<T> List<T> {\n",
                "    pub fn peek(&self) {\n",
                "        let ptr = self.head.load(Ordering::Acquire);\n",
                "        let node = unsafe { &*ptr };\n",
                "        node.inspect();\n",
                "    }\n",
                "}\n",
                "pub struct LocalState;\n",
                "impl LocalState { pub fn touch(&self) {} }\n",
                "custom_tls! { static TLS_STATE: LocalState = const { LocalState }; }\n",
                "pub fn use_tls() { TLS_STATE.with(|s| s.touch()); }\n",
                "pub struct InnerLock<T>(T);\n",
                "impl<T> InnerLock<T> { pub fn get_mut(&mut self) -> &mut T { &mut self.0 } }\n",
                "pub struct BoxedState { lock: InnerLock<Leaf>, once: OnceLock<Leaf> }\n",
                "impl BoxedState {\n",
                "    pub fn run(self: Pin<&mut Self>) {\n",
                "        let me = self.get_mut();\n",
                "        me.lock.get_mut().step();\n",
                "        if let Some(l) = me.once.get() { let _ = l; }\n",
                "    }\n",
                "}\n",
            ),
        )],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Wrapper.drive",
        "src/lib.rs::Wrapper.helper",
    );
    assert_edge(&dag, "src/lib.rs::Wrapper.drive", "src/lib.rs::Leaf.step");
    assert_edge(&dag, "src/lib.rs::List.peek", "src/lib.rs::Node.inspect");
    assert_edge(&dag, "src/lib.rs::use_tls", "src/lib.rs::LocalState.touch");
    assert_edge(
        &dag,
        "src/lib.rs::BoxedState.run",
        "src/lib.rs::InnerLock.get_mut",
    );
    assert_edge(&dag, "src/lib.rs::BoxedState.run", "src/lib.rs::Leaf.step");
}

/// Verify glob-reexported inline modules (`pub(crate) use self::inner::*;` where `inner/mod.rs`
/// declares nested inline `mod cell { .. }` and `mod sync { mod atomic { .. } }`) resolve types
/// and method calls without leaking top-level globs into unrelated inline modules.
#[test]
fn rust_glob_reexported_inline_modules() {
    let dag = build_calls_dag(
        "rust_glob_reexported_inline_modules",
        &[
            ("src/lib.rs", "mod pkg;\npub mod caller;\n"),
            (
                "src/pkg/mod.rs",
                "mod inner;\npub(crate) use self::inner::*;\n",
            ),
            (
                "src/pkg/inner/mod.rs",
                concat!(
                    "mod raw_cell;\n",
                    "mod lock;\n",
                    "mod atomic_val;\n",
                    "pub(crate) mod cell {\n",
                    "    pub(crate) use super::raw_cell::Cell;\n",
                    "}\n",
                    "pub(crate) mod sync {\n",
                    "    pub(crate) use crate::pkg::inner::lock::Lock;\n",
                    "    pub(crate) mod atomic {\n",
                    "        pub(crate) use crate::pkg::inner::atomic_val::AtomicVal;\n",
                    "    }\n",
                    "}\n",
                ),
            ),
            (
                "src/pkg/inner/raw_cell.rs",
                "pub(crate) struct Cell<T>(T);\nimpl<T> Cell<T> { pub(crate) fn new(v: T) -> Self { Self(v) } pub(crate) fn get(&self) {} }\n",
            ),
            (
                "src/pkg/inner/lock.rs",
                "pub(crate) struct Lock;\nimpl Lock { pub(crate) fn new() -> Self { Self } pub(crate) fn acquire(&self) {} }\n",
            ),
            (
                "src/pkg/inner/atomic_val.rs",
                "pub(crate) struct AtomicVal;\nimpl AtomicVal { pub(crate) fn new() -> Self { Self } pub(crate) fn load(&self) {} }\n",
            ),
            (
                "src/caller.rs",
                concat!(
                    "use crate::pkg::cell::Cell;\n",
                    "use crate::pkg::sync::Lock;\n",
                    "use crate::pkg::sync::atomic::AtomicVal;\n",
                    "pub struct Holder { cell: Cell<u32>, lock: Lock, atom: AtomicVal }\n",
                    "impl Holder {\n",
                    "    pub fn build() -> Self {\n",
                    "        Self { cell: Cell::new(1), lock: Lock::new(), atom: AtomicVal::new() }\n",
                    "    }\n",
                    "    pub fn run(&self) {\n",
                    "        self.cell.get();\n",
                    "        self.lock.acquire();\n",
                    "        self.atom.load();\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/caller.rs::Holder.build",
        "src/pkg/inner/raw_cell.rs::Cell.new",
    );
    assert_edge(
        &dag,
        "src/caller.rs::Holder.build",
        "src/pkg/inner/lock.rs::Lock.new",
    );
    assert_edge(
        &dag,
        "src/caller.rs::Holder.build",
        "src/pkg/inner/atomic_val.rs::AtomicVal.new",
    );
    assert_edge(
        &dag,
        "src/caller.rs::Holder.run",
        "src/pkg/inner/raw_cell.rs::Cell.get",
    );
    assert_edge(
        &dag,
        "src/caller.rs::Holder.run",
        "src/pkg/inner/lock.rs::Lock.acquire",
    );
    assert_edge(
        &dag,
        "src/caller.rs::Holder.run",
        "src/pkg/inner/atomic_val.rs::AtomicVal.load",
    );
}

#[test]
fn closure_param_through_arc_generic_field_and_pin_fn_once() {
    let dag = build_calls_dag(
        "closure_param_through_arc_generic_field_and_pin_fn_once",
        &[(
            "src/lib.rs",
            concat!(
                "use std::pin::Pin;\n",
                "use std::sync::Arc;\n",
                "pub trait Stream { fn read_chunk(&mut self); }\n",
                "pub struct Half<T> { inner: Arc<Inner<T>> }\n",
                "struct Inner<T> { stream: T }\n",
                "impl<T> Inner<T> {\n",
                "    fn with_lock<R>(&self, f: impl FnOnce(Pin<&mut T>) -> R) -> R { loop {} }\n",
                "}\n",
                "impl<T: Stream> Half<T> {\n",
                "    fn poll_next(&mut self) {\n",
                "        self.inner.with_lock(|stream| stream.read_chunk());\n",
                "    }\n",
                "}\n",
            ),
        )],
    );
    assert_edge(
        &dag,
        "src/lib.rs::Half.poll_next",
        "src/lib.rs::Stream.read_chunk",
    );
}

#[test]
fn cfg_gated_multi_reexport_resolves_all_branches() {
    let dag = build_calls_dag(
        "cfg_gated_multi_reexport_resolves_all_branches",
        &[
            ("src/lib.rs", "mod sync;\nmod worker;\n"),
            (
                "src/sync/mod.rs",
                concat!(
                    "mod fast;\n",
                    "mod fallback;\n",
                    "#[cfg(feature = \"fast\")]\n",
                    "pub(crate) use self::fast::Gate;\n",
                    "#[cfg(not(feature = \"fast\"))]\n",
                    "pub(crate) use self::fallback::Gate;\n",
                ),
            ),
            (
                "src/sync/fast.rs",
                "pub(crate) struct Gate;\nimpl Gate { pub(crate) fn open() -> Self { Self } }\n",
            ),
            (
                "src/sync/fallback.rs",
                "pub(crate) struct Gate;\nimpl Gate { pub(crate) fn open() -> Self { Self } }\n",
            ),
            (
                "src/worker.rs",
                concat!(
                    "use crate::sync::Gate;\n",
                    "pub fn start() { let _ = Gate::open(); }\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/worker.rs::start", "src/sync/fast.rs::Gate.open");
    assert_edge(
        &dag,
        "src/worker.rs::start",
        "src/sync/fallback.rs::Gate.open",
    );
}

#[test]
fn impl_trait_for_module_qualified_same_name_struct() {
    let dag = build_calls_dag(
        "impl_trait_for_module_qualified_same_name_struct",
        &[
            ("src/lib.rs", "mod quota;\nmod channel;\n"),
            (
                "src/quota.rs",
                concat!(
                    "use crate::channel::Limiter;\n",
                    "pub struct Counter;\n",
                    "impl Counter { pub fn release(&self) {} }\n",
                    "pub struct Limiter { pub(crate) inner: Counter }\n",
                    "pub fn reset(l: &Limiter) { l.release_one(); }\n",
                ),
            ),
            (
                "src/channel.rs",
                concat!(
                    "use crate::quota;\n",
                    "pub trait Limiter { fn release_one(&self); }\n",
                    "impl Limiter for quota::Limiter {\n",
                    "    fn release_one(&self) { self.inner.release(); }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/channel.rs::quota.Limiter.release_one",
        "src/quota.rs::Counter.release",
    );
    assert_edge(
        &dag,
        "src/quota.rs::reset",
        "src/channel.rs::quota.Limiter.release_one",
    );
}

#[test]
fn pin_as_pin_mut_nonnull_cast_mem_take_and_get_unchecked() {
    let dag = build_calls_dag(
        "pin_as_pin_mut_nonnull_cast_mem_take_and_get_unchecked",
        &[(
            "src/lib.rs",
            concat!(
                "use std::pin::Pin;\n",
                "use std::ptr::NonNull;\n",
                "pub struct Engine;\n",
                "impl Engine { pub fn tick(&mut self) {} pub fn reset(&self) {} }\n",
                "pub struct Holder { slot: Option<Engine>, items: Box<[Engine]> }\n",
                "impl Holder {\n",
                "    pub fn drive(mut self: Pin<&mut Self>) {\n",
                "        if let Some(mut eng) = self.slot.as_mut().as_pin_mut() {\n",
                "            eng.as_mut().tick();\n",
                "        }\n",
                "        unsafe { self.items.get_unchecked(0).reset(); }\n",
                "    }\n",
                "    pub fn drain(&mut self) {\n",
                "        std::mem::take(self).finish();\n",
                "    }\n",
                "    pub fn finish(self) {}\n",
                "}\n",
                "pub unsafe fn from_raw(raw: *const ()) {\n",
                "    let p = raw as *const Engine;\n",
                "    (*p).reset();\n",
                "    let nn = NonNull::new_unchecked(raw as *mut Engine);\n",
                "    nn.as_ref().reset();\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "src/lib.rs::Holder.drive", "src/lib.rs::Engine.tick");
    assert_edge(&dag, "src/lib.rs::Holder.drive", "src/lib.rs::Engine.reset");
    assert_edge(
        &dag,
        "src/lib.rs::Holder.drain",
        "src/lib.rs::Holder.finish",
    );
    assert_edge(&dag, "src/lib.rs::from_raw", "src/lib.rs::Engine.reset");
}

#[test]
fn super_static_raw_ptr_closure_and_std_type_self_call() {
    let dag = build_calls_dag(
        "super_static_raw_ptr_closure_and_std_type_self_call",
        &[
            (
                "src/lib.rs",
                "mod sub;\npub struct Registry;\nimpl Registry { pub fn lookup(&self) {} }\nstatic REG: Registry = Registry;\n",
            ),
            (
                "src/sub.rs",
                concat!(
                    "use std::io::Cursor;\n",
                    "pub struct Cell<T>(T);\n",
                    "impl<T> Cell<T> {\n",
                    "    pub fn with<R>(&self, f: impl FnOnce(*const T) -> R) -> R { loop {} }\n",
                    "}\n",
                    "pub struct State;\n",
                    "impl State { pub fn ping(&self) {} }\n",
                    "pub struct Service { state: Cell<State> }\n",
                    "impl Service {\n",
                    "    pub fn run(&self) {\n",
                    "        super::REG.lookup();\n",
                    "        self.state.with(|ptr| {\n",
                    "            let st = unsafe { &*ptr };\n",
                    "            st.ping();\n",
                    "        });\n",
                    "    }\n",
                    "}\n",
                    "pub trait Codec {\n",
                    "    fn flush_out(&mut self);\n",
                    "    fn close_out(&mut self);\n",
                    "}\n",
                    "impl Codec for Cursor<Vec<u8>> {\n",
                    "    fn flush_out(&mut self) {}\n",
                    "    fn close_out(&mut self) { self.flush_out(); }\n",
                    "}\n",
                    "pub struct ReadDir;\n",
                    "impl ReadDir { pub fn next_batch() {} }\n",
                    "pub fn scan() { ReadDir::next_batch(); }\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/sub.rs::Service.run",
        "src/lib.rs::Registry.lookup",
    );
    assert_edge(&dag, "src/sub.rs::Service.run", "src/sub.rs::State.ping");
    assert_edge(
        &dag,
        "src/sub.rs::Cursor.close_out",
        "src/sub.rs::Cursor.flush_out",
    );
    assert_edge(&dag, "src/sub.rs::scan", "src/sub.rs::ReadDir.next_batch");
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "multi-crate fixture verifying Iter 24 general Rust resolution improvements"
)]
fn rust_iter24_src_target_mod_in_scope_traits_smart_ptrs_and_combinators() {
    let dag = build_calls_dag(
        "rust_iter24_src_target_mod_in_scope_traits_smart_ptrs_and_combinators",
        &[
            (
                "Cargo.toml",
                "[workspace]\nmembers = [\"core_crate\", \"ext_crate\", \"app_crate\"]\n",
            ),
            (
                "core_crate/Cargo.toml",
                "[package]\nname = \"core_crate\"\nversion = \"0.1.0\"\n",
            ),
            (
                "core_crate/src/lib.rs",
                concat!(
                    "pub mod target;\n",
                    "pub struct Arc<T>(std::sync::Arc<T>);\n",
                    "pub struct ErrInfo;\n",
                    "pub type Result<T> = std::result::Result<T, ErrInfo>;\n",
                    "pub trait Annotate<T> {\n",
                    "    fn annotate(self, msg: &str) -> Result<T>;\n",
                    "}\n",
                    "impl<T, E> Annotate<T> for std::result::Result<T, E> {\n",
                    "    fn annotate(self, _msg: &str) -> Result<T> { Err(ErrInfo) }\n",
                    "}\n",
                    "pub trait FastCopy: Clone {\n",
                    "    fn fast_copy(&self) -> Self { self.clone() }\n",
                    "}\n",
                    "impl<T: ?Sized> FastCopy for std::sync::Arc<T> {}\n",
                    "pub trait ServiceTrait {\n",
                    "    fn ping(&self);\n",
                    "}\n",
                    "pub trait ServiceExt {\n",
                    "    fn with_worker<F: FnOnce(&Worker)>(&self, f: F);\n",
                    "}\n",
                    "pub struct Worker;\n",
                    "impl Worker { pub fn step(&self) {} }\n",
                    "pub struct KeyRef;\n",
                    "pub struct OwnedKey;\n",
                    "impl OwnedKey {\n",
                    "    pub fn borrow(&self) -> KeyRef { KeyRef }\n",
                    "    pub fn push_seg(&mut self) {}\n",
                    "}\n",
                    "impl KeyRef {\n",
                    "    pub fn inspect_ref(&self) {}\n",
                    "    pub fn to_owned(&self) -> OwnedKey { OwnedKey }\n",
                    "}\n",
                ),
            ),
            (
                "core_crate/src/target/mod.rs",
                concat!(
                    "pub struct TargetId;\n",
                    "impl TargetId {\n",
                    "    pub fn label(&self) {}\n",
                    "}\n",
                ),
            ),
            (
                "ext_crate/Cargo.toml",
                "[package]\nname = \"ext_crate\"\nversion = \"0.1.0\"\n[dependencies]\ncore_crate = { path = \"../core_crate\" }\n",
            ),
            (
                "ext_crate/src/lib.rs",
                concat!(
                    "use core_crate::{Result, Worker};\n",
                    "pub type CustomMap<K, V> = std::collections::HashMap<K, V>;\n",
                    "pub fn make_worker() -> Result<Worker> { Ok(Worker) }\n",
                ),
            ),
            (
                "app_crate/Cargo.toml",
                "[package]\nname = \"app_crate\"\nversion = \"0.1.0\"\n[dependencies]\ncore_crate = { path = \"../core_crate\" }\next_crate = { path = \"../ext_crate\" }\n",
            ),
            (
                "app_crate/src/lib.rs",
                concat!(
                    "use std::sync::{Arc as StdArc, Weak};\n",
                    "use core_crate::target::TargetId;\n",
                    "use core_crate::{Annotate, FastCopy, KeyRef, OwnedKey, Result, ServiceExt, ServiceTrait, Worker};\n",
                    "use ext_crate::{make_worker, CustomMap};\n",
                    "pub struct Config { pub flag: bool }\n",
                    "impl Default for Config {\n",
                    "    fn default() -> Self { Self { flag: false } }\n",
                    "}\n",
                    "pub struct ImplSvc;\n",
                    "impl ServiceTrait for ImplSvc { fn ping(&self) {} }\n",
                    "pub struct Holder {\n",
                    "    svc: ImplSvc,\n",
                    "    weak: Option<Weak<Worker>>,\n",
                    "    std_arc: StdArc<Worker>,\n",
                    "}\n",
                    "impl Holder {\n",
                    "    pub fn run(\n",
                    "        &self,\n",
                    "        tid: &TargetId,\n",
                    "        owned: &OwnedKey,\n",
                    "        kref: &KeyRef,\n",
                    "        svc_ext: &dyn ServiceTrait,\n",
                    "        mut map: CustomMap<u32, Worker>,\n",
                    "    ) -> Result<()> {\n",
                    "        tid.label();\n",
                    "        let _cfg = Config { flag: true, ..Default::default() };\n",
                    "        (&self.svc as &dyn ServiceTrait).ping();\n",
                    "        self.std_arc.fast_copy().step();\n",
                    "        let w = make_worker().annotate(\"ctx\")?;\n",
                    "        w.step();\n",
                    "        owned.borrow().inspect_ref();\n",
                    "        let mut k = kref.to_owned();\n",
                    "        k.push_seg();\n",
                    "        if let Some(up) = self.weak.as_ref().and_then(Weak::upgrade) {\n",
                    "            up.step();\n",
                    "        }\n",
                    "        if let Some(removed) = map.remove(&1) {\n",
                    "            removed.step();\n",
                    "        }\n",
                    "        svc_ext.with_worker(|wrk: &_| wrk.step());\n",
                    "        Ok(())\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "app_crate/src/lib.rs::Holder.run",
        "core_crate/src/target/mod.rs::TargetId.label",
    );
    assert_edge(
        &dag,
        "app_crate/src/lib.rs::Holder.run",
        "app_crate/src/lib.rs::Config.default",
    );
    assert_edge(
        &dag,
        "app_crate/src/lib.rs::Holder.run",
        "core_crate/src/lib.rs::ServiceTrait.ping",
    );
    assert_edge(
        &dag,
        "app_crate/src/lib.rs::Holder.run",
        "core_crate/src/lib.rs::Worker.step",
    );
    assert_edge(
        &dag,
        "app_crate/src/lib.rs::Holder.run",
        "core_crate/src/lib.rs::KeyRef.inspect_ref",
    );
    assert_edge(
        &dag,
        "app_crate/src/lib.rs::Holder.run",
        "core_crate/src/lib.rs::OwnedKey.push_seg",
    );
}

/// A registry with the languages the cross-language fallback tests mix.
fn polyglot_registry() -> Registry {
    let mut reg = registry();
    reg.register(uhdiff_cpp::CppAdapter::default());
    reg.register(uhdiff_go::GoAdapter::default());
    reg.register(uhdiff_python::PythonAdapter::default());
    reg.register(uhdiff_ts::TsAdapter::default());
    reg
}

/// RUST-15 / RES-5: a name an external glob brings into scope (`use rayon::*; join(..)`) is
/// the glob's, never a same-named workspace function no import names, in Rust or in Python.
#[test]
fn rust_external_glob_outranks_name_only_fallbacks() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "rust_external_glob_outranks_name_only_fallbacks",
        &polyglot_registry(),
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"g\"\nversion = \"0.1.0\"\n\n[dependencies]\nrayon = \"1\"\n",
            ),
            (
                "src/lib.rs",
                "mod util;\nuse rayon::*;\npub fn par() -> (i32, i32) { join(|| 1, || 2) }\n",
            ),
            (
                "src/util.rs",
                "pub fn join(a: fn() -> i32, b: fn() -> i32) -> (i32, i32) { (a(), b()) }\n",
            ),
            ("scripts/tool.py", "def join(a, b):\n    return a\n"),
        ],
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::par", "src/util.rs::join");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::par", "scripts/tool.py::join");
    assert_external_edge(&dag, "src/lib.rs::par", "rayon");
}

/// RES-5 / XL-4: the workspace-unique bare-call fallback stays in the caller's language; a
/// TS, Go or Python function is never reached by a bare Rust or C++ call, while the C ABI
/// bridge (Rust calling a C definition, C calling a Rust export) still links, possibly.
#[test]
fn rust_global_unique_fallback_stays_in_language_except_c_abi() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "rust_global_unique_fallback_stays_in_language_except_c_abi",
        &polyglot_registry(),
        &[
            (
                "rs/Cargo.toml",
                "[package]\nname = \"rs\"\nversion = \"0.1.0\"\n",
            ),
            (
                "rs/src/lib.rs",
                "extern \"C\" {\n    fn c_add(a: i32, b: i32) -> i32;\n}\n\
                 #[no_mangle]\npub extern \"C\" fn rs_helper(a: i32) -> i32 {\n    unsafe { c_add(a, 2) }\n}\n\
                 pub fn uses_others() {\n    helper_only_ts();\n    go_only();\n    py_only();\n}\n",
            ),
            (
                "csrc/mathx.h",
                "int c_add(int a, int b);\nint rs_helper(int a);\n",
            ),
            (
                "csrc/mathx.c",
                "#include \"mathx.h\"\nint c_add(int a, int b) { return a + b; }\n\
                 int c_mul(int a, int b) { return rs_helper(a) * b; }\n\
                 void c_others(void) { helper_only_ts(); go_only(); }\n",
            ),
            ("lib/store.ts", "export function helper_only_ts() {}\n"),
            ("lib/conn.go", "package lib\n\nfunc go_only() {}\n"),
            ("tools/build.py", "def py_only():\n    pass\n"),
        ],
    );
    assert_edge_confidence(
        &dag,
        "rs/src/lib.rs::rs_helper",
        "csrc/mathx.c::c_add",
        Confidence::Possible,
    );
    assert_edge_confidence(
        &dag,
        "csrc/mathx.c::c_mul",
        "rs/src/lib.rs::rs_helper",
        Confidence::Possible,
    );
    for target in [
        "lib/store.ts::helper_only_ts",
        "lib/conn.go::lib.go_only",
        "tools/build.py::py_only",
    ] {
        assert_no_edge_any_confidence(&dag, "rs/src/lib.rs::uses_others", target);
        assert_no_edge_any_confidence(&dag, "csrc/mathx.c::c_others", target);
    }
}

/// XL-1: a directory scope never crosses languages: a Go bare call sees only the Go files of
/// its package, not a Python function in the same directory.
#[test]
fn go_same_directory_fallback_ignores_other_languages() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_same_directory_fallback_ignores_other_languages",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/m\n\ngo 1.21\n"),
            (
                "tool/main.go",
                "package tool\n\nfunc Run() { normalize(\"x\") }\n",
            ),
            ("tool/helpers.py", "def normalize(s):\n    return s\n"),
            ("tool/run.c", "void run_c(void) { tidy(1); }\n"),
            ("tool/tidy.ts", "export function tidy(x: number) {}\n"),
        ],
    );
    assert_no_edge_any_confidence(&dag, "tool/main.go::tool.Run", "tool/helpers.py::normalize");
    assert_no_edge_any_confidence(&dag, "tool/run.c::run_c", "tool/tidy.ts::tidy");
    assert_unresolved_call(&dag, "tool/main.go", "normalize()");
}

/// RUST-14: `use super::foo` in an inline `mod tests` names the very `foo` the file declares:
/// one certain edge, not two `alternative-definition` ones.
#[test]
fn rust_use_super_of_same_fn_is_no_alternative() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "rust_use_super_of_same_fn_is_no_alternative",
        &registry(),
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"s\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub fn foo() -> i32 { 1 }\n#[cfg(test)]\nmod tests {\n    use super::foo;\n    \
                 #[test]\n    fn t() { assert_eq!(foo(), 1); }\n}\n",
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::t",
        "src/lib.rs::foo",
        Confidence::Certain,
    );
}

/// RUST-3: Rust method lookup finds an inherent method before a trait method of the same
/// name, in the same file or another one.
#[test]
fn rust_inherent_method_shadows_trait_method() {
    let dag = build_calls_dag(
        "rust_inherent_method_shadows_trait_method",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"p\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "mod display;\npub trait Render { fn render(&self) -> String; }\npub struct Page;\n\
                 impl Page {\n    pub fn render(&self) -> String { String::new() }\n}\n\
                 impl Render for Page {\n    fn render(&self) -> String { String::new() }\n}\n\
                 pub fn inherent(p: &Page) -> String { p.render() }\n\
                 pub fn other_file(p: &Page) -> usize { p.len() }\n",
            ),
            (
                "src/display.rs",
                "use crate::Page;\npub trait Len { fn len(&self) -> usize; }\n\
                 impl Len for Page { fn len(&self) -> usize { 1 } }\n\
                 impl Page { pub fn len(&self) -> usize { 2 } }\n",
            ),
        ],
    );
    let node_at = |file: &str, name: &str, line: u32| {
        dag.nodes
            .iter()
            .find(|node| {
                node.id.starts_with(file) && node.id.contains(name) && node.start_line == line
            })
            .map_or_else(
                || panic!("no node {name} at {file}:{line}"),
                |node| node.id.clone(),
            )
    };
    let inherent_render = node_at("src/lib.rs", "Page.render", 5);
    let trait_render = node_at("src/lib.rs", "Page.render", 8);
    let inherent_len = node_at("src/display.rs", "Page.len", 4);
    let trait_len = node_at("src/display.rs", "Page.len", 3);
    assert_edge_confidence(
        &dag,
        "src/lib.rs::inherent",
        &inherent_render,
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::inherent", &trait_render);
    assert_edge_confidence(
        &dag,
        "src/lib.rs::other_file",
        &inherent_len,
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::other_file", &trait_len);
}

/// RES-9: a trait method is callable only where its trait is in scope (`r.context(..)` with
/// `anyhow::Context` imported is anyhow's, not an unimported workspace `ResultExt`), and a
/// standard type's inherent method (`Vec::len`) wins over a blanket trait in scope.
#[test]
fn rust_trait_methods_need_scope_and_lose_to_std_inherent() {
    let dag = build_calls_dag(
        "rust_trait_methods_need_scope_and_lose_to_std_inherent",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"t\"\nversion = \"0.1.0\"\n\n[dependencies]\nanyhow = \"1\"\n",
            ),
            (
                "src/ext.rs",
                "pub trait ResultExt<T> {\n    fn context(self, msg: &str) -> Result<T, String>;\n}\n\
                 impl<T, E> ResultExt<T> for Result<T, E> {\n    \
                 fn context(self, msg: &str) -> Result<T, String> { self.map_err(|_| msg.to_string()) }\n}\n\
                 pub trait Describe {\n    fn len(&self) -> usize;\n}\n\
                 impl<T> Describe for T {\n    fn len(&self) -> usize { 0 }\n}\n",
            ),
            (
                "src/work.rs",
                "use anyhow::Context;\n\npub fn run() -> anyhow::Result<()> {\n    \
                 let r: Result<u8, std::io::Error> = Ok(1);\n    let _v = r.context(\"reading\")?;\n    \
                 Ok(())\n}\n",
            ),
            (
                "src/scoped.rs",
                "use crate::ext::ResultExt;\n\npub fn scoped() -> Result<u8, String> {\n    \
                 let r: Result<u8, std::io::Error> = Ok(1);\n    r.context(\"x\")\n}\n",
            ),
            (
                "src/main.rs",
                "mod ext;\nmod scoped;\nmod work;\nuse ext::Describe;\n\nfn main() {\n    \
                 let v: Vec<u8> = Vec::new();\n    let _n = v.len();\n    let _ = work::run();\n    \
                 let _ = scoped::scoped();\n}\n",
            ),
        ],
    );
    assert_no_edge_any_confidence(&dag, "src/work.rs::run", "src/ext.rs::Result.context");
    assert_edge(&dag, "src/scoped.rs::scoped", "src/ext.rs::Result.context");
    let describe_len = dag
        .nodes
        .iter()
        .filter(|node| node.id.starts_with("src/ext.rs") && node.id.contains("Describe.len"))
        .map(|node| node.id.clone())
        .collect::<Vec<_>>();
    assert!(!describe_len.is_empty(), "no Describe.len node");
    for target in &describe_len {
        assert_no_edge_any_confidence(&dag, "src/main.rs::main", target);
    }
}

/// RUST-5: a struct in an inline `mod` named like a file-level struct is another type: the
/// bare `S` of the enclosing module is never `inner::S`, and inside `inner` it is never the
/// outer `S`.
#[test]
fn inline_mod_type_with_same_name_is_distinct() {
    let dag = build_calls_dag(
        "inline_mod_type_with_same_name_is_distinct",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"p\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            (
                "src/lib.rs",
                "pub struct S;\nimpl S {\n    pub fn m(&self) -> i32 { 1 }\n}\npub fn outer_s(s: S) -> i32 { s.m() }\n\nmod inner {\n    pub struct S;\n    impl S {\n        pub fn m(&self) -> i32 { 2 }\n        pub fn only_inner(&self) -> i32 { 3 }\n    }\n    pub fn inner_s(s: S) -> i32 { s.m() }\n}\npub fn wrong(s: S) -> i32 { s.only_inner() }\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::outer_s", "src/lib.rs::S.m");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::outer_s", "src/lib.rs::inner.S.m");
    assert_edge(&dag, "src/lib.rs::inner_s", "src/lib.rs::inner.S.m");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::inner_s", "src/lib.rs::S.m");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::wrong", "src/lib.rs::inner.S.only_inner");
}

/// RES-8 / RUST-16 / RUST-8 / RUST-9: a std boundary names the module and type that declare
/// what is called (`ext::std::collections.HashMap.insert`, `ext::std::fs.read_to_string`),
/// through a type alias (`Map` -> `HashMap`) and for a derived or blanket trait method
/// (`ext::core::default.Default.default`), never the bare crate root (`ext::std.new`).
#[test]
fn rust_external_ids_name_module_type_and_method() {
    let dag = build_calls_dag(
        "rust_external_ids_name_module_type_and_method",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            (
                "src/main.rs",
                concat!(
                    "use std::collections::{BTreeMap, HashMap};\n",
                    "use std::fmt;\n",
                    "pub type Map<K, V> = HashMap<K, V>;\n",
                    "pub type Names = Vec<String>;\n",
                    "pub type Result<T> = std::result::Result<T, String>;\n",
                    "#[derive(Default, Clone)]\n",
                    "struct DerivedOnly;\n",
                    "#[derive(Default, Clone)]\n",
                    "struct Conn;\n",
                    "impl From<u16> for Conn { fn from(_: u16) -> Self { Conn } }\n",
                    "impl fmt::Display for Conn { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { Ok(()) } }\n",
                    "fn load() -> Result<u8> { Ok(1) }\n",
                    "fn main() {\n",
                    "    let mut h: HashMap<u8, u8> = HashMap::new();\n",
                    "    let mut t: BTreeMap<u8, u8> = BTreeMap::new();\n",
                    "    h.insert(1, 2);\n",
                    "    t.insert(1, 2);\n",
                    "    let a = std::sync::OnceLock::<u8>::new();\n",
                    "    let b: BTreeMap<u8, u8> = std::collections::BTreeMap::new();\n",
                    "    let c = std::iter::once(1);\n",
                    "    let d = std::fs::read_to_string(\"x\");\n",
                    "    let mut v = Vec::new();\n",
                    "    v.push(1);\n",
                    "    let mut w: Vec<u8> = Vec::with_capacity(1);\n",
                    "    w.push(1);\n",
                    "    let m: Map<u8, u8> = Map::new();\n",
                    "    m.get(&1);\n",
                    "    let n: Names = Vec::new();\n",
                    "    n.len();\n",
                    "    load().map(|x| x + 1);\n",
                    "    let o: Option<u8> = None;\n",
                    "    o.map(|x| x);\n",
                    "    let k = Conn::default();\n",
                    "    k.to_string();\n",
                    "    DerivedOnly::default().to_string();\n",
                    "}\n",
                ),
            ),
        ],
    );
    let main = "src/main.rs::main";
    for id in [
        "ext::std::collections.HashMap.insert",
        "ext::std::collections.BTreeMap.insert",
        "ext::std::collections.BTreeMap.new",
        "ext::std::collections.HashMap.get",
        "ext::std::sync.OnceLock.new",
        "ext::std::iter.once",
        "ext::std::fs.read_to_string",
        "ext::alloc::vec.Vec.push",
        "ext::alloc::vec.Vec.len",
        "ext::core::result.Result.map",
        "ext::core::option.Option.map",
        "ext::core::default.Default.default",
        "ext::alloc::string.ToString.to_string",
        "src/main.rs::Conn.fmt",
    ] {
        assert_edge(&dag, main, id);
    }
    for id in [
        "ext::std.new",
        "ext::std.insert",
        "ext::std.HashMap.insert",
        "ext::core.Option.map",
        "ext::Option.map",
        "ext::Vec.push",
    ] {
        assert_no_edge_any_confidence(&dag, main, id);
    }
}

/// Receiver typing through std results: `Vec::new()` + `push`, `split_once` halves, a `?`-peeled
/// `fs::read_to_string`, nested `Vec<Vec<T>>` rows, comparisons, `Path` components, arrays,
/// `zip`, and `thread::scope`. Each receiver gets its std boundary instead of an unknown
/// receiver, and the imported std module keeps its path (`ext::std::fs`, not `ext::std.fs`).
#[test]
fn rust_std_result_receivers_are_typed() {
    let dag = build_calls_dag(
        "rust_std_result_receivers_are_typed",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"typing\"\nversion = \"0.1.0\"\n",
            ),
            ("src/lib.rs", SRC_STD_TYPING),
        ],
    );
    let cases = [
        ("grow", "ext::alloc::vec.Vec.push"),
        ("grow", "ext::alloc::vec.Vec.len"),
        ("halves", "ext::core::primitive.str.trim"),
        ("halves", "ext::core::primitive.str.is_empty"),
        ("halves", "ext::core::option.Option.unwrap"),
        ("read", "ext::std::fs.read_to_string"),
        ("read", "ext::alloc::string.String.lines"),
        ("read", "ext::core::iter.Iterator.count"),
        ("nested", "ext::alloc::vec.Vec.len"),
        ("nested", "ext::core::iter.Iterator.sum"),
        ("flag", "ext::core::primitive.bool.then_some"),
        ("names", "ext::std::ffi.OsStr.to_str"),
        ("digits", "ext::core::slice.len"),
        ("same", "ext::core::iter.Iterator.all"),
        ("scoped", "ext::std::thread.Scope.spawn"),
        ("scoped", "ext::std::thread.ScopedJoinHandle.join"),
    ];
    for (from, to) in cases {
        assert_edge(&dag, &format!("src/lib.rs::{from}"), to);
    }
    // Wrong typings seen before: an element of the inner `Vec` (`u32.len`), the unpeeled call
    // (`split_once.unwrap`), and the std module folded into the crate root.
    assert_no_edge_any_confidence(&dag, "src/lib.rs::nested", "ext::core::primitive.u32.len");
    assert_no_edge_any_confidence(
        &dag,
        "src/lib.rs::halves",
        "ext::core::primitive.str.split_once.unwrap",
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::read", "ext::std.fs.read_to_string");
    for expression in [
        "s.spawn()",
        "#t1.all()",
        "name.to_str()",
        "text.lines().count()",
    ] {
        assert!(
            !dag.unresolved_internal
                .iter()
                .any(|unresolved| unresolved.expression == expression),
            "`{expression}` should be typed, not unresolved"
        );
    }
}

const SRC_STD_TYPING: &str = "use std::fs;
use std::path::Path;
pub fn grow() -> usize { let mut v = Vec::new(); v.push(1_u32); v.len() }
pub fn halves(s: &str) -> bool { let (a, b) = s.split_once('=').unwrap(); a.trim().is_empty() && b.is_empty() }
pub fn read(p: &Path) -> std::io::Result<usize> { let text = fs::read_to_string(p)?; Ok(text.lines().count()) }
pub fn nested(rows: Vec<Vec<u32>>) -> usize { rows.iter().map(|row| row.len()).sum() }
pub fn flag(n: u32) -> Option<u32> { (n > 2).then_some(n) }
pub fn names(p: &Path) -> bool { p.file_name().and_then(|name| name.to_str()).is_some() }
pub fn digits() -> usize { let tmp = [0_u8; 20]; tmp.len() }
pub fn same(a: &[u32], b: &[u32]) -> bool { a.iter().zip(b).all(|(x, y)| x == y) }
pub fn scoped() { std::thread::scope(|s| { let h = s.spawn(|| 1); let _ = h.join(); }); }
";

/// RUST-7: destructuring a tuple of `Option`s keeps each `Option`, so its combinators reach the
/// std `Option` boundary (never the element type's same-named method or `ext::provided`), and
/// the closure parameter of `map` is still the element.
#[test]
fn rust_tuple_of_option_destructure_keeps_option() {
    let dag = build_calls_dag(
        "rust_tuple_of_option_destructure_keeps_option",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"pairs\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "#[derive(Clone, Copy)]\npub struct Node;\nimpl Node {\n    pub fn child(self) -> Option<Node> { None }\n    pub fn map(self) -> i32 { 0 }\n    pub fn is_some(self) -> bool { true }\n}\npub fn pair(n: Node) -> (Option<Node>, Option<Node>) { (n.child(), n.child()) }\npub fn use_pair(n: Node) -> bool {\n    let (a, b) = pair(n);\n    let _ = a.map(|x| x.child());\n    a.is_some() && b.is_none()\n}\npub fn peel(n: Node) -> Option<Node> {\n    let (a, _b) = pair(n);\n    a?.child()\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/lib.rs::use_pair", "ext::core::option.Option.map");
    assert_edge(
        &dag,
        "src/lib.rs::use_pair",
        "ext::core::option.Option.is_some",
    );
    assert_edge(
        &dag,
        "src/lib.rs::use_pair",
        "ext::core::option.Option.is_none",
    );
    assert_edge(&dag, "src/lib.rs::use_pair", "src/lib.rs::Node.child");
    assert_edge(&dag, "src/lib.rs::peel", "src/lib.rs::Node.child");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::use_pair", "src/lib.rs::Node.map");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::use_pair", "src/lib.rs::Node.is_some");
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.starts_with("ext::provided.")),
        "no `ext::provided.Node.*` boundary expected"
    );
}

/// RUST-4: `get`/`pop`/`first` declared on a workspace generic type (in the same file or
/// imported) are those methods, whose results type the next call; they are not container
/// element accesses that make the value an `Option` (`ext::core::option.Option.work`).
#[test]
fn rust_workspace_generic_get_pop_are_own_methods() {
    let dag = build_calls_dag(
        "rust_workspace_generic_get_pop_are_own_methods",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"wrap\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/cell.rs",
                "pub struct Node;\nimpl Node { pub fn work(&self) -> i32 { 1 } }\npub struct Cell<T> { v: T }\nimpl<T: Clone> Cell<T> { pub fn get(&self) -> T { self.v.clone() } }\n",
            ),
            (
                "src/lib.rs",
                "mod cell;\nuse cell::{Cell, Node};\npub struct Stack<T> { items: Vec<T> }\nimpl<T> Stack<T> {\n    pub fn pop(&mut self) -> T { self.items.pop().unwrap() }\n    pub fn first(&self) -> &T { &self.items[0] }\n}\npub fn cell_get(c: Cell<Node>) -> i32 { c.get().work() }\npub fn stack_pop(mut s: Stack<Node>) -> i32 { s.pop().work() }\npub fn stack_first(s: Stack<Node>) -> i32 { s.first().work() }\n",
            ),
        ],
    );
    for name in ["cell_get", "stack_pop", "stack_first"] {
        let from = format!("src/lib.rs::{name}");
        assert_edge(&dag, &from, "src/cell.rs::Node.work");
        assert_no_edge_any_confidence(&dag, &from, "ext::core::option.Option.work");
    }
    assert_edge(&dag, "src/lib.rs::cell_get", "src/cell.rs::Cell.get");
    assert_edge(&dag, "src/lib.rs::stack_pop", "src/lib.rs::Stack.pop");
}

/// RUST-6: `impl Describe for crate::a::Config` in a file importing another `Config` keeps the
/// impl's path, so each call reaches only the impl for its own `Config`.
#[test]
fn rust_impl_for_path_qualified_type_keeps_module() {
    let dag = build_calls_dag(
        "rust_impl_for_path_qualified_type_keeps_module",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"impls\"\nversion = \"0.1.0\"\n",
            ),
            ("src/a.rs", "pub struct Config;\n"),
            ("src/b.rs", "pub struct Config;\n"),
            (
                "src/impls.rs",
                "use crate::b::Config;\npub trait Describe { fn describe(&self) -> i32; }\nimpl Describe for crate::a::Config { fn describe(&self) -> i32 { 10 } }\nimpl Describe for Config { fn describe(&self) -> i32 { 20 } }\n",
            ),
            (
                "src/lib.rs",
                "pub mod a;\npub mod b;\nmod impls;\nuse impls::Describe;\npub fn call_b(c: &b::Config) -> i32 { c.describe() }\npub fn call_a(c: &a::Config) -> i32 { c.describe() }\n",
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::call_a",
        "src/impls.rs::a.Config.describe",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::call_b",
        "src/impls.rs::Config.describe",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(
        &dag,
        "src/lib.rs::call_b",
        "src/impls.rs::a.Config.describe",
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::call_a", "src/impls.rs::Config.describe");
}

/// RUST-1: a `#[cfg(test)]` or private inline module's function sharing a file-level name is
/// its own node, so production code never reaches the test helper, and `super::helper()` from
/// an inline module names the file-level `helper`, not the module's own.
#[test]
fn rust_inline_mod_fn_same_name_scoping() {
    let dag = build_calls_dag(
        "rust_inline_mod_fn_same_name_scoping",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"mods\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub fn setup() -> i32 { 1 }\npub fn prod() -> i32 { setup() }\n#[cfg(test)]\nmod tests {\n    use super::prod;\n    fn setup() -> i32 { 9 }\n    #[test]\n    fn t() { assert_eq!(prod(), setup()); }\n}\npub fn helper() -> i32 { 1 }\nmod imp {\n    pub fn helper() -> i32 { 2 }\n    pub fn up() -> i32 { super::helper() }\n    pub fn own() -> i32 { self::helper() }\n}\npub fn call_up() -> i32 { imp::up() + imp::own() }\n",
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::prod",
        "src/lib.rs::setup",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::prod", "src/lib.rs::tests.setup");
    assert_edge_confidence(
        &dag,
        "src/lib.rs::up",
        "src/lib.rs::helper",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::up", "src/lib.rs::imp.helper");
    assert_edge(&dag, "src/lib.rs::own", "src/lib.rs::imp.helper");
}

/// RUST-13: `crate::exported!()` from another module reaches the crate's `#[macro_export]`
/// macro even before its textual scope; it is no longer silently dropped.
#[test]
fn rust_crate_path_macro_call() {
    let dag = build_calls_dag(
        "rust_crate_path_macro_call",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"macs\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "mod user;\npub fn helper() -> i32 { 1 }\n#[macro_export]\nmacro_rules! exported { () => { $crate::helper() }; }\n",
            ),
            (
                "src/user.rs",
                "pub fn uses() -> i32 { crate::exported!() }\n",
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/user.rs::uses",
        "src/lib.rs::exported",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/user.rs::uses", "src/lib.rs::helper");
}

/// RUST-2: `use b::Error as BError` / `use b::make as bmake` keep the identity of the item
/// they name: calls through the alias reach `b`'s items, never `a`'s same-named ones.
#[test]
fn rust_use_as_rename_keeps_module() {
    let dag = build_calls_dag(
        "rust_use_as_rename_keeps_module",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"ren\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub mod a;\npub mod b;\nuse a::Error;\nuse b::Error as BError;\nuse b::make as bmake;\npub fn use_b() -> i32 { BError::new().code() }\npub fn param_b(e: &BError) -> i32 { e.code() }\npub fn fn_b() -> i32 { bmake() }\npub fn use_a(e: &Error) -> i32 { e.code() + a::make() }\nmod inner {\n    use crate::b::Error as E2;\n    pub fn t5() -> i32 { E2::new().code() }\n}\n",
            ),
            (
                "src/a.rs",
                "pub struct Error;\nimpl Error { pub fn new() -> Self { Error } pub fn code(&self) -> i32 { 1 } }\npub fn make() -> i32 { 1 }\n",
            ),
            (
                "src/b.rs",
                "pub struct Error;\nimpl Error { pub fn new() -> Self { Error } pub fn code(&self) -> i32 { 2 } }\npub fn make() -> i32 { 2 }\n",
            ),
        ],
    );
    for (from, to) in [
        ("src/lib.rs::use_b", "src/b.rs::Error.new"),
        ("src/lib.rs::use_b", "src/b.rs::Error.code"),
        ("src/lib.rs::param_b", "src/b.rs::Error.code"),
        ("src/lib.rs::fn_b", "src/b.rs::make"),
        ("src/lib.rs::t5", "src/b.rs::Error.new"),
        ("src/lib.rs::use_a", "src/a.rs::Error.code"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    for (from, to) in [
        ("src/lib.rs::use_b", "src/a.rs::Error.new"),
        ("src/lib.rs::use_b", "src/a.rs::Error.code"),
        ("src/lib.rs::param_b", "src/a.rs::Error.code"),
        ("src/lib.rs::fn_b", "src/a.rs::make"),
        ("src/lib.rs::t5", "src/a.rs::Error.new"),
    ] {
        assert_no_edge_any_confidence(&dag, from, to);
    }
}

/// RUST-3: `<Page as Other>::render(p)` runs that trait's impl only; `Page::render(p)` the
/// inherent method; an inherent method named like a trait's default method is no override.
#[test]
fn rust_ufcs_selects_trait_impl_and_path_prefers_inherent() {
    let dag = build_calls_dag(
        "rust_ufcs_selects_trait_impl_and_path_prefers_inherent",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"ufcs\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub struct Page;\npub trait Render { fn render(&self) -> i32; fn title(&self) -> i32 { 0 } }\npub trait Other { fn render(&self) -> i32; }\nimpl Page { pub fn render(&self) -> i32 { 1 } pub fn title(&self) -> i32 { 5 } }\nimpl Render for Page { fn render(&self) -> i32 { 2 } }\nimpl Other for Page { fn render(&self) -> i32 { 3 } }\npub fn a(p: &Page) -> i32 { Page::render(p) }\npub fn b(p: &Page) -> i32 { <Page as Other>::render(p) }\npub fn c(p: &Page) -> i32 { <Page as Render>::title(p) }\npub fn d(p: &Page) -> i32 { <Page as crate::Render>::render(p) }\n",
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::a",
        "src/lib.rs::Page.render#4",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::a", "src/lib.rs::Page.render#5");
    assert_edge_confidence(
        &dag,
        "src/lib.rs::b",
        "src/lib.rs::Page.render#6",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::b", "src/lib.rs::Page.render#4");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::b", "src/lib.rs::Page.render#5");
    assert_edge_confidence(
        &dag,
        "src/lib.rs::d",
        "src/lib.rs::Page.render#5",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::d", "src/lib.rs::Page.render#4");
    assert_edge(&dag, "src/lib.rs::c", "src/lib.rs::Render.title");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::c", "src/lib.rs::Page.title");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::Render.title", "src/lib.rs::Page.title");
}

/// RUST-10: a local bound to a fn item (`let f = a::helper; f()`) and a `static` fn pointer
/// (`HOOK()`) call what they hold.
#[test]
fn rust_fn_item_value_calls() {
    let dag = build_calls_dag(
        "rust_fn_item_value_calls",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"fnv\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub mod a;\nfn local_helper() -> i32 { 1 }\nstatic HOOK: fn() -> i32 = local_helper;\nstatic AHOOK: fn() -> i32 = a::helper;\npub fn via_path_value() -> i32 { let f = a::helper; f() }\npub fn via_local_value() -> i32 { let g = local_helper; g() }\npub fn via_static() -> i32 { HOOK() + AHOOK() }\npub fn via_param(h: fn() -> i32) -> i32 { h() }\n",
            ),
            ("src/a.rs", "pub fn helper() -> i32 { 2 }\n"),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::via_path_value",
        "src/a.rs::helper",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::via_local_value",
        "src/lib.rs::local_helper",
        Confidence::Certain,
    );
    assert_edge(&dag, "src/lib.rs::via_static", "src/lib.rs::local_helper");
    assert_edge(&dag, "src/lib.rs::via_static", "src/a.rs::helper");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::via_param", "src/lib.rs::local_helper");
}

/// RUST-1: a `pub mod` function sharing a name with a file-level one is its own node, and
/// module paths from other files (`crate::v2::setup()`, `use crate::tests::setup`,
/// `crate::util::v1::parse()`) reach into the inline module, never the file-level function.
#[test]
fn rust_inline_mod_paths_reach_into_module() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "rust_inline_mod_paths_reach_into_module",
        &registry(),
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"inl\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "pub mod util;\npub mod other;\npub fn setup() -> i32 { 1 }\npub fn prod() -> i32 { setup() }\npub mod v2 {\n    pub fn setup() -> i32 { 2 }\n    pub fn run() -> i32 { setup() }\n    pub mod deep { pub fn setup() -> i32 { 3 } }\n}\n#[cfg(test)]\npub mod tests {\n    pub fn setup() -> i32 { 9 }\n}\n",
            ),
            (
                "src/util.rs",
                "pub fn parse() -> i32 { 1 }\npub mod v1 { pub fn parse() -> i32 { 2 } }\n",
            ),
            (
                "src/other.rs",
                "use crate::v2::setup as v2setup;\npub fn a() -> i32 { crate::v2::setup() }\npub fn b() -> i32 { v2setup() }\npub fn c() -> i32 { crate::setup() }\npub fn d() -> i32 { crate::util::v1::parse() }\npub fn e() -> i32 { crate::util::parse() }\npub fn f() -> i32 { crate::v2::deep::setup() }\n#[cfg(test)]\nmod t {\n    use crate::tests::setup;\n    #[test]\n    fn g() { setup(); }\n}\n",
            ),
        ],
    );
    for (from, to) in [
        ("src/lib.rs::prod", "src/lib.rs::setup"),
        ("src/lib.rs::run", "src/lib.rs::v2.setup"),
        ("src/other.rs::a", "src/lib.rs::v2.setup"),
        ("src/other.rs::b", "src/lib.rs::v2.setup"),
        ("src/other.rs::c", "src/lib.rs::setup"),
        ("src/other.rs::d", "src/util.rs::v1.parse"),
        ("src/other.rs::e", "src/util.rs::parse"),
        ("src/other.rs::f", "src/lib.rs::v2.deep.setup"),
        ("src/other.rs::g", "src/lib.rs::tests.setup"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    for (from, to) in [
        ("src/lib.rs::prod", "src/lib.rs::v2.setup"),
        ("src/lib.rs::prod", "src/lib.rs::tests.setup"),
        ("src/lib.rs::run", "src/lib.rs::setup"),
        ("src/other.rs::a", "src/lib.rs::setup"),
        ("src/other.rs::d", "src/util.rs::parse"),
        ("src/other.rs::f", "src/lib.rs::setup"),
        ("src/other.rs::g", "src/lib.rs::setup"),
    ] {
        assert_no_edge_any_confidence(&dag, from, to);
    }
}

/// RUST-12: overloaded operators on workspace types call their trait impls (`x + y` ->
/// `Add::add`, `x == y` -> `PartialEq::eq`, `g[0]` -> `Index::index`, `x += y`, `-x`,
/// `x < y` through `partial_cmp`); a derived impl, an inherent method named like the
/// operator, or a primitive operand gets no edge.
#[test]
fn rust_operator_trait_impls_are_called() {
    let dag = build_calls_dag(
        "rust_operator_trait_impls_are_called",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"ops\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "use std::cmp::Ordering;\nuse std::ops::{Add, AddAssign, Index, Neg};\n#[derive(Clone, Copy)]\npub struct V(pub i32);\nimpl Add for V { type Output = V; fn add(self, o: V) -> V { V(self.0 + o.0) } }\nimpl AddAssign for V { fn add_assign(&mut self, o: V) { self.0 += o.0; } }\nimpl Neg for V { type Output = V; fn neg(self) -> V { V(-self.0) } }\nimpl PartialEq for V { fn eq(&self, o: &V) -> bool { self.0 == o.0 } }\nimpl PartialOrd for V { fn partial_cmp(&self, o: &V) -> Option<Ordering> { self.0.partial_cmp(&o.0) } }\npub struct Grid(Vec<i32>);\nimpl Index<usize> for Grid { type Output = i32; fn index(&self, i: usize) -> &i32 { &self.0[i] } }\n#[derive(PartialEq)]\npub struct D(pub i32);\nimpl D { pub fn add(&self, o: &D) -> i32 { self.0 + o.0 } }\npub fn sum(x: V, y: V) -> V { x + y }\npub fn same(x: V, y: V) -> bool { x == y }\npub fn cell(g: &Grid) -> i32 { g[0] }\npub fn acc(mut x: V, y: V) -> V { x += y; x }\npub fn negate(x: V) -> V { -x }\npub fn less(x: V, y: V) -> bool { x < y }\npub fn derived(a: D, b: D) -> bool { a == b }\npub fn prim(a: i32, b: i32) -> i32 { a + b }\n",
            ),
        ],
    );
    for (from, to) in [
        ("src/lib.rs::sum", "src/lib.rs::V.add"),
        ("src/lib.rs::same", "src/lib.rs::V.eq"),
        ("src/lib.rs::cell", "src/lib.rs::Grid.index"),
        ("src/lib.rs::acc", "src/lib.rs::V.add_assign"),
        ("src/lib.rs::negate", "src/lib.rs::V.neg"),
        ("src/lib.rs::less", "src/lib.rs::V.partial_cmp"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    assert_no_edge_any_confidence(&dag, "src/lib.rs::derived", "src/lib.rs::D.add");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::prim", "src/lib.rs::V.add");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::prim", "src/lib.rs::D.add");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::V.add", "src/lib.rs::V.add");
}

/// PIPE-10: a function's outer attributes are part of its span (as Python decorators and
/// Java annotations are), so an edit to `#[inline]` marks the function changed; a comment
/// between `#[test]` and the function keeps it a test.
#[test]
fn rust_attributes_are_part_of_the_function_span() {
    let files = [
        (
            "Cargo.toml",
            "[package]\nname = \"attrs\"\nversion = \"0.1.0\"\n",
        ),
        (
            "src/lib.rs",
            "/// doc\n#[inline]\n#[must_use]\npub fn f() -> i32 {\n    1\n}\npub fn g() -> i32 { f() }\n",
        ),
    ];
    let dag = build_calls_dag("rust_attribute_span", &files);
    let fn_node = uhdiff_test_harness::node(&dag, "src/lib.rs::f");
    assert_eq!((fn_node.start_line, fn_node.end_line), (2, 6));
    let patch = "--- a/src/lib.rs\n+++ b/src/lib.rs\n@@ -2 +2 @@\n-#[inline(always)]\n+#[inline]\n";
    let diffed = uhdiff_test_harness::build_calls_dag_with_diff(
        "rust_attribute_span_diff",
        &registry(),
        &files,
        patch,
        false,
    );
    assert_eq!(uhdiff_test_harness::changed_ids(&diffed), ["src/lib.rs::f"]);
    let tests = uhdiff_test_harness::build_calls_dag_with_tests(
        "rust_attribute_span_test_comment",
        &registry(),
        &[(
            "src/lib.rs",
            "pub fn f() -> i32 { 1 }\n#[test]\n// note\nfn t() { f(); }\n",
        )],
    );
    assert!(uhdiff_test_harness::node(&tests, "src/lib.rs::t").is_test);
}

/// RES-9: iterator closures are typed from the element: `filter_map(|x| x.child())` yields
/// the closure's `Option` payload, `flatten()` the elements of each element, and a
/// `(_, v)` pattern over a map's `iter()` binds the value.
#[test]
fn rust_iterator_closure_elements_are_typed() {
    let dag = build_calls_dag(
        "rust_iterator_closure_elements_are_typed",
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"iters\"\nversion = \"0.1.0\"\n",
            ),
            (
                "src/lib.rs",
                "use std::collections::HashMap;\npub struct Node { pub kids: Vec<Node> }\nimpl Node {\n    pub fn work(&self) -> i32 { 1 }\n    pub fn child(&self) -> Option<&Node> { self.kids.first() }\n}\npub fn b(v: Vec<Node>) -> Vec<i32> { v.iter().filter_map(|x| x.child()).map(|c| c.work()).collect() }\npub fn fm(v: Vec<Node>) -> i32 { v.iter().find_map(|x| x.child()).map_or(0, |c| c.work()) }\npub fn i(m: &HashMap<String, Vec<Node>>) -> i32 { m.values().flatten().map(|k| k.work()).sum() }\npub fn k(m: &HashMap<String, Node>) -> i32 { m.iter().map(|(_, v)| v.work()).sum() }\n#[derive(Clone, Copy, PartialEq)]\npub struct Id(u32);\nimpl Id { pub fn idx(self) -> usize { self.0 as usize } }\npub struct W { pub by: HashMap<String, Vec<Id>> }\nimpl W { pub fn named(&self, n: &str) -> Option<&Vec<Id>> { self.by.get(n) } }\npub fn ids(w: &W, nodes: &[Node], base: Id) -> usize { w.named(\"x\").into_iter().flatten().copied().filter(|id| *id != base).filter_map(|id| nodes.get(id.idx())).count() }\n",
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::ids",
        "src/lib.rs::Id.idx",
        Confidence::Certain,
    );
    for from in ["b", "fm", "i", "k"] {
        assert_edge_confidence(
            &dag,
            &format!("src/lib.rs::{from}"),
            "src/lib.rs::Node.work",
            Confidence::Certain,
        );
    }
    assert_no_edge_any_confidence(&dag, "src/lib.rs::i", "ext::alloc::vec.Vec.work");
}

const PKG: (&str, &str) = (
    "Cargo.toml",
    "[package]\nname = \"p\"\nversion = \"0.1.0\"\n",
);

/// RUST3-R2: a function of a nested inline module reached from another file through a
/// `pub use inner::deep;` re-export of the module resolves to that module's function, never
/// to the same-named function at the top of the file.
#[test]
fn rust_inline_mod_reexport_reached_across_files() {
    let dag = build_calls_dag(
        "rust_inline_mod_reexport_reached_across_files",
        &[
            PKG,
            (
                "src/lib.rs",
                "pub mod m;\npub mod user;\npub fn f() -> i32 { 0 }\n",
            ),
            (
                "src/m.rs",
                "pub fn f() -> i32 { 1 }\npub mod inner {\n    pub fn f() -> i32 { 2 }\n    pub mod deep { pub fn f() -> i32 { 4 } }\n}\npub use inner::deep;\n",
            ),
            (
                "src/user.rs",
                "use crate::m::deep;\nuse crate::m::deep::f as deep_f;\npub fn v1() -> i32 { crate::m::deep::f() }\npub fn v2() -> i32 { deep::f() }\npub fn v3() -> i32 { deep_f() }\npub fn v4() -> i32 { crate::m::f() }\npub fn v5() -> i32 { crate::m::inner::f() }\n",
            ),
        ],
    );
    for from in ["v1", "v2", "v3"] {
        let caller = format!("src/user.rs::{from}");
        assert_edge_confidence(&dag, &caller, "src/m.rs::inner.deep.f", Confidence::Certain);
        assert_no_edge_any_confidence(&dag, &caller, "src/m.rs::f");
        assert_no_edge_any_confidence(&dag, &caller, "src/m.rs::inner.f");
        assert_no_edge_any_confidence(&dag, &caller, "src/lib.rs::f");
    }
    assert_edge(&dag, "src/user.rs::v4", "src/m.rs::f");
    assert_no_edge_any_confidence(&dag, "src/user.rs::v4", "src/m.rs::inner.deep.f");
    assert_edge(&dag, "src/user.rs::v5", "src/m.rs::inner.f");
    assert_no_edge_any_confidence(&dag, "src/user.rs::v5", "src/m.rs::f");
}

/// RUST3-R1: `use` aliases written inside nested inline modules (`super::super::x::Thing as
/// B`, `self::things::K as K2`, a depth-2 single `super`) name the type the path leads to.
#[test]
fn rust_aliases_inside_nested_inline_mods() {
    let dag = build_calls_dag(
        "rust_aliases_inside_nested_inline_mods",
        &[
            PKG,
            (
                "src/x.rs",
                "pub struct Thing;\nimpl Thing { pub fn new() -> Self { Thing } pub fn run(&self) -> i32 { 1 } }\n",
            ),
            (
                "src/y.rs",
                "pub struct Thing;\nimpl Thing { pub fn new() -> Self { Thing } pub fn run(&self) -> i32 { 2 } }\n",
            ),
            (
                "src/lib.rs",
                "pub mod x;\npub mod y;\nmod one {\n    use super::x::Thing as A;\n    pub fn u1() -> i32 { A::new().run() }\n    pub mod two {\n        use super::super::x::Thing as B;\n        pub fn u2() -> i32 { B::new().run() }\n        use super::super::x as xm;\n        pub fn u5() -> i32 { xm::Thing::new().run() }\n    }\n}\nmod outer {\n    pub mod things { pub struct K; impl K { pub fn kk(&self) -> i32 { 1 } } }\n    pub mod user {\n        use super::things::K as Kay;\n        pub fn u6() -> i32 { Kay.kk() }\n    }\n    use self::things::K as K2;\n    pub fn u7() -> i32 { K2.kk() }\n}\n",
            ),
        ],
    );
    for from in ["u1", "u2", "u5"] {
        let caller = format!("src/lib.rs::{from}");
        assert_edge_confidence(&dag, &caller, "src/x.rs::Thing.new", Confidence::Certain);
        assert_edge_confidence(&dag, &caller, "src/x.rs::Thing.run", Confidence::Certain);
        assert_no_edge_any_confidence(&dag, &caller, "src/y.rs::Thing.run");
    }
    for from in ["u6", "u7"] {
        assert_edge_confidence(
            &dag,
            &format!("src/lib.rs::{from}"),
            "src/lib.rs::outer.things.K.kk",
            Confidence::Certain,
        );
    }
}

/// RUST3-6: inside `mod tests { use super::*; }`, `simd::find()` and `super::pipeline::build()`
/// name the parent's child modules, not a same-named function of another file.
#[test]
fn rust_child_module_path_inside_inline_test_mod() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "rust_child_module_path_inside_inline_test_mod",
        &registry(),
        &[
            PKG,
            (
                "src/lib.rs",
                "mod simd;\nmod pipeline;\nmod other;\npub fn api() -> i32 { simd::find(1) + pipeline::build(2) }\n#[cfg(test)]\nmod tests {\n    use super::*;\n    #[test]\n    fn t() { assert_eq!(simd::find(1), super::pipeline::build(2)); }\n}\n",
            ),
            ("src/simd.rs", "pub fn find(x: i32) -> i32 { x }\n"),
            ("src/pipeline.rs", "pub fn build(x: i32) -> i32 { x }\n"),
            (
                "src/other.rs",
                "pub fn find(x: i32) -> i32 { x + 1 }\npub fn build(x: i32) -> i32 { x + 1 }\n",
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::t",
        "src/simd.rs::find",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::t",
        "src/pipeline.rs::build",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::t", "src/other.rs::find");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::t", "src/other.rs::build");
}

/// Sources of [`rust_opaque_external_chains_are_not_unresolved`] and
/// [`rust_workspace_types_passing_through_external_code_get_possible_edges`].
const OPAQUE_CHAIN_SOURCES: &[(&str, &str)] = &[
    (
        "Cargo.toml",
        "[package]\nname = \"probe\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    ),
    (
        "src/lib.rs",
        concat!(
            "use actix_web::web;\n",
            "use thirdparty::Client;\n",
            "\n",
            "pub struct Pet;\n",
            "\n",
            "impl Pet {\n",
            "    pub fn feed(&self) {}\n",
            "}\n",
            "\n",
            "pub fn data(pet: web::Data<Pet>) {\n", // 10
            "    pet.get_ref().feed();\n",          // 11
            "    pet.into_inner().feed();\n",       // 12
            "}\n",
            "\n",
            "pub fn decode(text: &str) {\n", // 15
            "    let pet = serde_json::from_str::<Pet>(text).unwrap();\n", // 16
            "    pet.feed();\n",             // 17
            "    serde_json::from_str::<Pet>(text).unwrap().feed();\n", // 18
            "}\n",
            "\n",
            "pub fn chain(client: &Client) {\n",          // 21
            "    let resp = client.get(\"u\").send();\n", // 22
            "    resp.status().is_success();\n",          // 23
            "    let body = thirdparty::fetch(\"u\").text();\n", // 24
            "    body.go();\n",                           // 25
            "}\n",
            "\n",
            "pub fn untyped(x: impl Sized) {\n", // 28
            "    let y = x;\n",
            "    y.feed();\n", // 30
            "}\n",
        ),
    ),
];

/// A method call on a value third-party code produced is a step of an opaque external chain
/// with one outcome along the chain: through an element accessor (`client.get(..)`), a
/// local bound to the result, and further calls on it. An untyped workspace value stays an
/// unresolved call.
#[test]
fn rust_opaque_external_chains_are_not_unresolved() {
    use uhdiff_test_harness::{ExternalKind, assert_no_opaque_chain, assert_opaque_chain};

    let dag = build_calls_dag(
        "rust_opaque_external_chains_are_not_unresolved",
        OPAQUE_CHAIN_SOURCES,
    );
    for (expression, head) in [
        ("client.get().send()", "ext::thirdparty.Client.get"),
        ("resp.status().is_success()", "ext::thirdparty.Client.get"),
        ("body.go()", "ext::thirdparty.fetch"),
    ] {
        assert_opaque_chain(
            &dag,
            "src/lib.rs",
            expression,
            head,
            ExternalKind::Dependency,
        );
    }
    assert_external_edge(&dag, "src/lib.rs::chain", "thirdparty.Client.get");
    // `y.feed()` on an untyped workspace value (line 30) is the workspace's own gap.
    assert_unresolved_call(&dag, "src/lib.rs", ".feed()");
    assert_no_opaque_chain(&dag, "src/lib.rs", ".feed()");
    assert_eq!(
        dag.unresolved_internal
            .iter()
            .map(|call| call.line)
            .collect::<Vec<_>>(),
        vec![30],
        "{:?}",
        dag.unresolved_internal
    );
}

/// A workspace type named by a type argument of a third-party wrapper's declared type
/// (`web::Data<Pet>`) or of a third-party generic call (`from_str::<Pet>`) gets a possible
/// `external-passthrough` edge for its method called on what the wrapper hands back.
#[test]
fn rust_workspace_types_passing_through_external_code_get_possible_edges() {
    use uhdiff_test_harness::{PossibleReason, assert_possible_edge};

    let dag = build_calls_dag(
        "rust_workspace_types_passing_through_external_code_get_possible_edges",
        OPAQUE_CHAIN_SOURCES,
    );
    for (from, lines) in [
        ("src/lib.rs::data", [11, 12]),
        ("src/lib.rs::decode", [17, 18]),
    ] {
        assert_possible_edge(
            &dag,
            from,
            "src/lib.rs::Pet.feed",
            PossibleReason::ExternalPassthrough,
        );
        assert_no_certain_edge(&dag, from, "src/lib.rs::Pet.feed");
        let found = dag
            .edges
            .iter()
            .find(|edge| edge.from.ends_with(from) && edge.to.ends_with("Pet.feed"))
            .map(|edge| edge.call_lines.clone());
        assert_eq!(found, Some(lines.to_vec()), "{:?}", dag.edges);
    }
    assert_no_edge_any_confidence(&dag, "src/lib.rs::untyped", "src/lib.rs::Pet.feed");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::chain", "src/lib.rs::Pet.feed");
}

/// Every external id `from` reaches.
fn ext_ids<'dag>(dag: &'dag Dag, from: &str) -> Vec<&'dag str> {
    dag.edges
        .iter()
        .filter(|edge| edge.from.ends_with(from) && edge.to.starts_with("ext::"))
        .map(|edge| edge.to.as_str())
        .collect()
}

const STD_CHAIN_SOURCES: &[(&str, &str)] = &[
    PKG,
    (
        "src/lib.rs",
        concat!(
            "use std::collections::HashMap;\n",
            "use std::path::Path;\n",
            "pub mod ws;\n",
            "use ws::Far;\n",
            "pub struct Id(u32);\n",
            "impl Id { pub fn idx(&self) -> usize { self.0 as usize } }\n",
            "pub struct Node { pub name: String, pub kids: Vec<Node> }\n",
            "impl Node {\n",
            "    pub fn work(&self) -> i32 { 1 }\n",
            "    pub fn label(&self) -> Option<&Node> { self.kids.first() }\n",
            "    pub fn all(&self) -> Vec<Node> { Vec::new() }\n",
            "}\n",
            "pub struct W { pub by_file: HashMap<String, Vec<Id>>, pub nodes: Vec<Node>, pub grid: Vec<Vec<Node>> }\n",
            "pub fn a(w: &W) -> usize { w.by_file.get(\"x\").into_iter().flatten().map(|id| id.idx()).sum() }\n",
            "pub fn b(w: &mut W) { let ids = w.by_file.entry(String::new()).or_default(); for id in ids.iter() { id.idx(); } }\n",
            "pub fn c(w: &W) -> i32 { if let Some(first) = w.nodes.first() { first.work() } else { 0 } }\n",
            "pub fn d(w: &W) -> i32 { match w.grid.get(0) { Some(row) => row.iter().map(|n| n.work()).sum(), None => 0 } }\n",
            "pub fn e(w: &W) -> i32 { let last = w.nodes.last().unwrap(); let again = last.kids.iter().rev().next(); again.map_or(0, |n| n.work()) }\n",
            "pub fn f(w: &W) -> usize { let mut n = 0; for (_name, ids) in &w.by_file { for id in ids { n += id.idx(); } } n }\n",
            "pub fn g(w: &W) -> usize { let n = w.nodes.len(); n.min(3).saturating_add(1) }\n",
            "pub fn h(text: &str) -> usize { let slash = text.find('/').unwrap_or(0); let (head, tail) = text.split_at(slash); head.trim().len() + tail.len().saturating_sub(1) }\n",
            "pub fn i(p: &Path) -> String { p.to_string_lossy().into_owned() }\n",
            "pub fn j(w: &W) -> i32 { w.nodes.iter().filter(|n| n.name.is_empty()).filter_map(|n| n.label()).map(Node::work).sum() }\n",
            "pub fn k(w: &W) -> i32 { let made = Node { name: String::new(), kids: Vec::new() }; let all = made.all(); all.iter().map(|n| n.work()).sum::<i32>() + w.nodes[0].kids[1].work() }\n",
            "pub fn l(far: &Far) -> usize { far.by.get(\"x\").into_iter().flatten().map(|id| id.idx()).sum::<usize>() }\n",
            "pub fn m(far: &Far) -> usize { let mut n = 0; for id in far.by.get(\"z\").unwrap() { n += id.idx(); } n }\n",
            "pub fn o(v: Vec<Option<Node>>) -> i32 { v.into_iter().flatten().map(|n| n.work()).sum() }\n",
            "pub fn q(r: Result<Node, String>) -> usize { r.map_err(|e| e.len()).map(|n| n.work()).unwrap_or(0) as usize }\n",
            "pub fn r(n: usize) -> Vec<usize> { (0..n).map(|i| i.saturating_add(1)).rev().collect() }\n",
            "pub fn s(n: usize) -> bool { (0..n).contains(&3) }\n",
            "pub fn t(m: &HashMap<String, Node>) -> i32 { m.iter().map(|(_, v)| v.work()).sum() }\n",
            "pub fn u(path: &Path) -> bool { match std::fs::read_to_string(path) { Ok(raw) => raw.is_empty(), Err(err) => err.kind() == std::io::ErrorKind::NotFound } }\n",
        ),
    ),
    (
        "src/ws.rs",
        concat!(
            "use std::collections::HashMap;\n",
            "pub struct FarId(pub u32);\n",
            "impl FarId { pub fn idx(&self) -> usize { self.0 as usize } }\n",
            "pub struct Far { pub by: HashMap<String, Vec<FarId>> }\n",
        ),
    ),
];

/// Item 1 / RUST3-R3 / RUST3-1: a receiver built from std generics is typed level by level
/// (a map of vectors yields vectors, whose elements are the ids), through `entry().or_default()`,
/// `if let`, `match`, tuple patterns with a `_`, closures and function paths, in this file
/// and through a field of a type declared in another one.
#[test]
fn rust_std_chains_reach_workspace_methods_through_every_container_level() {
    let dag = build_calls_dag(
        "rust_std_chains_reach_workspace_methods_through_every_container_level",
        STD_CHAIN_SOURCES,
    );
    for from in ["a", "b", "f"] {
        assert_edge_confidence(
            &dag,
            &format!("src/lib.rs::{from}"),
            "src/lib.rs::Id.idx",
            Confidence::Certain,
        );
    }
    for from in ["c", "d", "e", "j", "k", "o", "q", "t"] {
        assert_edge_confidence(
            &dag,
            &format!("src/lib.rs::{from}"),
            "src/lib.rs::Node.work",
            Confidence::Certain,
        );
    }
    assert_edge_confidence(
        &dag,
        "src/lib.rs::j",
        "src/lib.rs::Node.label",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::k",
        "src/lib.rs::Node.all",
        Confidence::Certain,
    );
    // Across files: the field's type is declared in `ws.rs`.
    for from in ["l", "m"] {
        assert_edge_confidence(
            &dag,
            &format!("src/lib.rs::{from}"),
            "src/ws.rs::FarId.idx",
            Confidence::Certain,
        );
    }
    // Never a method of the container the element came out of, nor of the other file's
    // same-named method.
    for from in ["a", "b", "f", "l", "m"] {
        let ids = ext_ids(&dag, &format!("src/lib.rs::{from}"));
        assert!(
            !ids.iter().any(|id| id.rsplit('.').next() == Some("idx")),
            "{from}: {ids:?}"
        );
    }
    for from in ["a", "b", "f"] {
        assert_no_edge_any_confidence(&dag, &format!("src/lib.rs::{from}"), "src/ws.rs::FarId.idx");
    }
    for from in ["l", "m"] {
        assert_no_edge_any_confidence(&dag, &format!("src/lib.rs::{from}"), "src/lib.rs::Id.idx");
    }
}

/// RUST3-R3 / RUST3-5: no boundary names a method its std type does not have. A receiver
/// the chain model types wrongly (`.and_then(|open| open.saturating_add(1))` on what a
/// cross-file function returns) is reported, not named `ext::..String.saturating_add`; a
/// range of untyped integers is the iterator or the range it is, never `ext::core.rev`; a
/// closure called where it is written is no call of its own; a byte string is a slice.
#[test]
fn rust_std_boundaries_name_only_methods_the_type_has() {
    let files: &[(&str, &str)] = &[
        PKG,
        (
            "src/lib.rs",
            concat!(
                "pub mod far;\n",
                "pub fn a(cp: u32) -> bool { (0x10000..=0x10_FFFF).contains(&cp) }\n",
                "pub fn b() -> usize { let mut n = 0_usize; for j in (0..16).rev() { n = n.saturating_add(j); } n }\n",
                "pub fn c() -> i32 { let r = (|| -> Result<i32, ()> { Ok(d()) })(); r.unwrap_or(0) }\n",
                "pub fn d() -> i32 { 1 }\n",
                "pub fn e() -> usize { b\"abc\".as_slice().len() }\n",
                "pub fn f(lo: u8, hi: u8, x: u8) -> bool { (lo..hi).contains(&x) }\n",
                "pub fn g() -> usize { far::name().saturating_add(1) }\n",
                "pub fn h() -> usize { far::names().idx() }\n",
            ),
        ),
        (
            "src/far.rs",
            "pub fn name() -> String { String::new() }\npub fn names() -> Vec<String> { Vec::new() }\n",
        ),
    ];
    let dag = build_calls_dag("rust_std_boundaries_name_only_methods_the_type_has", files);
    for (from, id) in [
        ("a", "ext::core::ops.RangeInclusive.contains"),
        ("b", "ext::core::iter.Iterator.rev"),
        ("c", "ext::core::result.Result.unwrap_or"),
        ("e", "ext::core::slice.as_slice"),
        ("f", "ext::core::ops.Range.contains"),
    ] {
        let ids = ext_ids(&dag, &format!("src/lib.rs::{from}"));
        assert!(ids.contains(&id), "{from} should reach {id}: {ids:?}");
    }
    assert_edge_confidence(&dag, "src/lib.rs::c", "src/lib.rs::d", Confidence::Certain);
    let all = ext_ids(&dag, "");
    for wrong in [
        "ext::core.contains",
        "ext::core.rev",
        "__call__",
        "str.as_slice",
        "String.saturating_add",
        "Vec.idx",
    ] {
        assert!(
            !all.iter().any(|id| id.ends_with(wrong)),
            "no id should end with {wrong}: {all:?}"
        );
    }
    for expression in ["far::name().saturating_add()", "far::names().idx()"] {
        uhdiff_test_harness::assert_unresolved_reason(
            &dag,
            "src/lib.rs",
            expression,
            "method not found on receiver type",
        );
    }
    let audit = uhdiff_test_harness::audit_calls(
        "rust_std_boundaries_name_only_methods_the_type_has_audit",
        &registry(),
        files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// The file of `#[cfg(test)] mod name;` is test code, as are the files of the modules it
/// declares in turn; `cfg(all(test, ..))` is test-only, `cfg(any(test, ..))` is not, and a
/// file some declaration compiles outside tests is not.
#[test]
fn rust_cfg_test_module_files_are_test_code() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "rust_cfg_test_module_files_are_test_code",
        &registry(),
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "#[cfg(test)]\nmod checks;\n",
                    "#[cfg(all(test, feature = \"slow\"))]\nmod slow;\n",
                    "#[cfg(any(test, feature = \"util\"))]\nmod util;\n",
                    "mod prod;\n",
                    "pub fn real() -> i32 { prod::run() }\n",
                ),
            ),
            (
                "src/checks.rs",
                "mod deep;\npub fn helper() -> i32 { deep::inner() + crate::real() }\n",
            ),
            ("src/checks/deep.rs", "pub fn inner() -> i32 { 1 }\n"),
            ("src/slow.rs", "pub fn crawl() -> i32 { 1 }\n"),
            ("src/util.rs", "pub fn shared() -> i32 { 1 }\n"),
            ("src/prod.rs", "pub fn run() -> i32 { 1 }\n"),
        ],
    );
    for (id, is_test) in [
        ("src/checks.rs::helper", true),
        ("src/checks/deep.rs::inner", true),
        ("src/slow.rs::crawl", true),
        ("src/util.rs::shared", false),
        ("src/prod.rs::run", false),
        ("src/lib.rs::real", false),
    ] {
        assert_eq!(uhdiff_test_harness::node(&dag, id).is_test, is_test, "{id}");
    }
    assert_edge_confidence(
        &dag,
        "src/checks.rs::helper",
        "src/checks/deep.rs::inner",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/checks.rs::helper",
        "src/lib.rs::real",
        Confidence::Certain,
    );
}

/// An unsuffixed integer literal takes its type from how the variable is used afterwards
/// (an index into a std sequence, the other operand of arithmetic), and stays untyped when
/// no use decides it or the use is an argument of a workspace method. Paths through an
/// imported std module are named as the fully spelled path is.
#[test]
fn rust_integer_literals_are_typed_by_their_uses() {
    let dag = build_calls_dag(
        "rust_integer_literals_are_typed_by_their_uses",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "use std::fs;\nuse std::io;\n",
                    "pub fn a(bytes: &[u8]) -> usize { let mut idx = 0; while let Some(&b) = bytes.get(idx) { if b == 0 { break; } idx = idx.saturating_add(1); } idx }\n",
                    "pub fn b(n: u32) -> u32 { let mut acc = 0; acc += n; acc.saturating_mul(2) }\n",
                    "pub fn c(line: &str) -> usize { let start = 0; let _ = line.get(start..); start.saturating_add(1) }\n",
                    "pub fn d() -> i64 { let x = 0; x.saturating_add(1) }\n",
                    "pub struct Mine; impl Mine { pub fn get(&self, _i: u32) -> u32 { 0 } }\n",
                    "pub fn e(m: &Mine) -> u32 { let k = 0; let _ = m.get(k); k.saturating_add(1) }\n",
                    "pub fn f(v: &[u8], n: u64) -> u64 { let idx = 0; { let idx = n; let _ = idx.saturating_add(1); } let _ = v[idx]; 0 }\n",
                    "pub fn p() -> io::Result<fs::File> { fs::File::open(\"a\") }\n",
                    "pub fn q() -> io::Error { io::Error::other(\"x\") }\n",
                ),
            ),
        ],
    );
    for (from, id) in [
        ("a", "ext::core::primitive.usize.saturating_add"),
        ("b", "ext::core::primitive.u32.saturating_mul"),
        ("c", "ext::core::primitive.usize.saturating_add"),
        ("f", "ext::core::primitive.u64.saturating_add"),
        ("p", "ext::std::fs.File.open"),
        ("q", "ext::std::io.Error.other"),
    ] {
        let ids = ext_ids(&dag, &format!("src/lib.rs::{from}"));
        assert!(ids.contains(&id), "{from} should reach {id}: {ids:?}");
    }
    for from in ["d", "e"] {
        let ids = ext_ids(&dag, &format!("src/lib.rs::{from}"));
        assert!(
            !ids.iter().any(|id| id.ends_with(".saturating_add")),
            "{from}: the literal's type is not decided, so its method is not named: {ids:?}"
        );
    }
    let all = ext_ids(&dag, "");
    assert!(
        !all.iter().any(|id| id.starts_with("ext::std.")),
        "a std path is named by its `::` module path: {all:?}"
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::e",
        "src/lib.rs::Mine.get",
        Confidence::Certain,
    );
}

/// RUST3-1 / RUST3-5: a std method is named by the type of its receiver, not guessed from
/// the method's name: `usize::min`, `str::find`, the iterator a range is, `Cow::into_owned`,
/// and nothing at all on an error whose type is not known.
#[test]
fn rust_std_methods_are_named_by_the_receiver_type() {
    let dag = build_calls_dag(
        "rust_std_methods_are_named_by_the_receiver_type",
        STD_CHAIN_SOURCES,
    );
    for (from, id) in [
        ("g", "ext::core::primitive.usize.min"),
        ("g", "ext::core::primitive.usize.saturating_add"),
        ("h", "ext::core::primitive.str.find"),
        ("h", "ext::core::primitive.str.split_at"),
        ("h", "ext::core::primitive.usize.saturating_sub"),
        ("i", "ext::alloc::borrow.Cow.into_owned"),
        ("q", "ext::alloc::string.String.len"),
        ("r", "ext::core::iter.Iterator.map"),
        ("r", "ext::core::iter.Iterator.rev"),
        ("r", "ext::core::primitive.usize.saturating_add"),
        ("s", "ext::core::ops.Range.contains"),
    ] {
        let ids = ext_ids(&dag, &format!("src/lib.rs::{from}"));
        assert!(ids.contains(&id), "{from} should reach {id}: {ids:?}");
    }
    let all = ext_ids(&dag, "");
    for wrong in [
        "Option.min",
        "Option.saturating_add",
        "Option.saturating_sub",
        "String.find",
        "Result.kind",
        "ext::core.map",
        "ext::core.rev",
        "ext::core.contains",
        "ext::core.saturating_add",
        "str.into_owned",
        "String.into_owned",
    ] {
        assert!(
            !all.iter().any(|id| id.ends_with(wrong)),
            "no id should end with {wrong}: {all:?}"
        );
    }
}

/// RUST3-2: a call of a function value is never dropped. A local holding one function
/// reaches it; one of several (an `if`/`match` value, a reassignment) reaches each
/// possibly; a table, a field or a parameter is an unresolved call through that value; and
/// a function named as a value (an array element, a callback) is a `function_ref` edge.
#[test]
fn rust_function_values_are_called_or_reported() {
    use uhdiff_hir::edge::DispatchKind;
    use uhdiff_test_harness::{PossibleReason, assert_possible_edge, assert_unresolved_reason};

    let files = &[
        PKG,
        (
            "src/lib.rs",
            concat!(
                "pub fn add(a: i32) -> i32 { a + 1 }\n",
                "pub fn sub(a: i32) -> i32 { a - 1 }\n",
                "pub fn process(_x: &i32) {}\n",
                "pub struct H { pub f: fn(i32) -> i32, pub cb: Box<dyn Fn(i32) -> i32> }\n",
                "impl H {\n",
                "    fn helper(x: i32) -> i32 { x }\n",
                "    pub fn call_field(&self, x: i32) -> i32 { (self.f)(x) + (self.cb)(x) }\n",
                "    pub fn refs(&self, v: Vec<i32>) -> Vec<i32> { v.iter().for_each(process); v.into_iter().map(Self::helper).collect() }\n",
                "}\n",
                "pub fn branchy(c: bool, x: i32) -> i32 { let op = if c { add } else { sub }; op(x) }\n",
                "pub fn table(x: i32) -> i32 { let t: [fn(i32) -> i32; 2] = [add, sub]; t[0](x) }\n",
                "pub fn by_match(k: u8, x: i32) -> i32 { let f = match k { 0 => add, _ => sub }; f(x) }\n",
                "pub fn make_adder() -> impl Fn(i32) -> i32 { |x| add(x) }\n",
                "pub fn use_adder() -> i32 { make_adder()(1) }\n",
                "pub fn typed_local(x: i32) -> i32 { let g: fn(i32) -> i32 = add; g(x) }\n",
                "pub const OPS: [fn(i32) -> i32; 2] = [add, sub];\n",
                "pub fn const_table(x: i32) -> i32 { OPS[1](x) }\n",
                "pub fn shadowed(add: fn(i32) -> i32, x: i32) -> i32 { add(x) }\n",
                "pub const F: fn(i32) -> i32 = add;\n",
                "pub fn const_ptr(x: i32) -> i32 { F(x) }\n",
                "pub fn reassigned(c: bool, x: i32) -> i32 { let mut g = add; if c { g = sub; } g(x) }\n",
                "pub fn closure_param(v: Vec<i32>) -> Vec<i32> { let run = |sub: fn(i32) -> i32| sub(1); v.into_iter().map(|x| x + run(add)).collect() }\n",
            ),
        ),
    ];
    let dag = build_calls_dag("rust_function_values_are_called_or_reported", files);
    assert_edge_confidence(
        &dag,
        "src/lib.rs::typed_local",
        "src/lib.rs::add",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::typed_local", "src/lib.rs::sub");
    assert_edge_confidence(
        &dag,
        "src/lib.rs::const_ptr",
        "src/lib.rs::add",
        Confidence::Certain,
    );
    for from in ["branchy", "by_match", "reassigned"] {
        for to in ["add", "sub"] {
            assert_possible_edge(
                &dag,
                &format!("src/lib.rs::{from}"),
                &format!("src/lib.rs::{to}"),
                PossibleReason::ReassignableBinding,
            );
        }
    }
    // A parameter named like a function shadows it: the call goes through the value.
    assert_no_edge_any_confidence(&dag, "src/lib.rs::shadowed", "src/lib.rs::add");
    assert_no_edge_any_confidence(&dag, "src/lib.rs::closure_param", "src/lib.rs::sub");
    for (expression, reason) in [
        ("self.f()", "call through a function-typed field"),
        ("self.cb()", "call through a function-typed field"),
        ("t()", "call through a local value"),
        ("add()", "call through a function-typed value"),
        ("sub()", "call through a function-typed value"),
    ] {
        assert_unresolved_reason(&dag, "src/lib.rs", expression, reason);
    }
    assert_unresolved_call(&dag, "src/lib.rs", "make_adder()()");
    assert_unresolved_call(&dag, "src/lib.rs", "OPS");
    for (from, to) in [
        ("H.refs", "process"),
        ("H.refs", "H.helper"),
        ("table", "add"),
        ("table", "sub"),
        ("module-init", "add"),
        ("module-init", "sub"),
    ] {
        let edge = dag
            .edges
            .iter()
            .find(|edge| {
                edge.from.ends_with(&format!("src/lib.rs::{from}"))
                    && edge.to.ends_with(&format!("src/lib.rs::{to}"))
            })
            .unwrap_or_else(|| panic!("{from} -> {to} missing: {:?}", dag.edges));
        assert_eq!(edge.dispatch, DispatchKind::FunctionRef, "{from} -> {to}");
    }
    let audit = uhdiff_test_harness::audit_calls("rust_function_values_audit", &registry(), files);
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// RUST3-3 / item 4: the calls in the initializers of statics, constants, lazies,
/// `thread_local!`s and associated constants have a caller: the file's one `module-init`
/// initializer node. A file whose constants call nothing has none.
#[test]
fn rust_static_and_const_initializers_have_a_caller() {
    let dag = build_calls_dag(
        "rust_static_and_const_initializers_have_a_caller",
        &[
            PKG,
            ("src/lib.rs", "pub mod plain;\npub mod inits;\n"),
            (
                "src/inits.rs",
                concat!(
                    "use std::cell::RefCell;\n",
                    "use std::sync::LazyLock;\n",
                    "pub const fn cfn() -> u32 { 3 }\n",
                    "pub fn build() -> Vec<u32> { Vec::new() }\n",
                    "pub fn mk() -> u32 { 7 }\n",
                    "pub fn tl() -> u32 { 8 }\n",
                    "pub fn unused() -> u32 { 9 }\n",
                    "pub struct Reg;\n",
                    "impl Reg { pub fn new() -> Self { Reg } pub fn get(&self) -> u32 { 1 } }\n",
                    "pub const C: u32 = cfn() + 1;\n",
                    "pub static S: u32 = cfn();\n",
                    "pub static L: LazyLock<Vec<u32>> = LazyLock::new(|| build());\n",
                    "pub static R: LazyLock<Reg> = LazyLock::new(Reg::new);\n",
                    "thread_local! { static TL: RefCell<u32> = RefCell::new(tl()); }\n",
                    "pub struct Cfg;\n",
                    "impl Cfg { pub const N: u32 = mk(); }\n",
                    "pub fn use_r() -> u32 { R.get() + C + S }\n",
                ),
            ),
            (
                "src/plain.rs",
                "pub const LIMIT: usize = 3;\npub static NAME: &str = \"x\";\npub fn f() -> usize { LIMIT }\n",
            ),
        ],
    );
    for to in ["cfn", "build", "mk", "tl", "Reg.new"] {
        assert_edge_confidence(
            &dag,
            "src/inits.rs::module-init",
            &format!("src/inits.rs::{to}"),
            Confidence::Certain,
        );
    }
    assert_no_edge_any_confidence(&dag, "src/inits.rs::module-init", "src/inits.rs::unused");
    assert_no_edge_any_confidence(&dag, "src/inits.rs::module-init", "src/inits.rs::Reg.get");
    assert_edge_confidence(
        &dag,
        "src/inits.rs::use_r",
        "src/inits.rs::Reg.get",
        Confidence::Certain,
    );
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.from.contains("src/plain.rs::module-init")),
        "constants that call nothing need no initializer node: {:?}",
        dag.edges
    );
}

/// RUST3-4: the alias an expression path is lowered through (`crate__x__Gone`) is never
/// part of what is reported: neither an unresolved call's text nor an external id.
#[test]
fn rust_path_aliases_never_reach_reported_text() {
    let dag = build_calls_dag(
        "rust_path_aliases_never_reach_reported_text",
        &[
            PKG,
            ("src/lib.rs", "pub mod x;\npub mod user;\n"),
            (
                "src/x.rs",
                "pub struct Thing;\nimpl Thing { pub fn new() -> Self { Thing } }\n",
            ),
            (
                "src/user.rs",
                concat!(
                    "pub fn u1() { crate::x::Gone::make(); }\n",
                    "pub fn u2() { crate::x::Thing::nope(); }\n",
                    "pub fn u3() -> u32 { crate::x::Thing::new().missing().len() }\n",
                    "pub fn u4() { let _ = tokio::runtime::Builder::new_multi_thread().enable_all().build(); }\n",
                ),
            ),
        ],
    );
    for call in &dag.unresolved_internal {
        assert!(!call.expression.contains("__"), "{call:?}");
    }
    for edge in &dag.edges {
        assert!(
            !edge.to.contains("__") && !edge.from.contains("__"),
            "{edge:?}"
        );
    }
    assert_unresolved_call(&dag, "src/user.rs", "crate::x::Gone.make()");
    assert_edge_confidence(
        &dag,
        "src/user.rs::u3",
        "src/x.rs::Thing.new",
        Confidence::Certain,
    );
}

/// A re-export under another name (`pub use inner::rf as rfn;`, `pub use Orig as Renamed;`)
/// reaches the function and the type it renames from another file.
#[test]
fn rust_renamed_reexports_reach_the_original() {
    let dag = build_calls_dag(
        "rust_renamed_reexports_reach_the_original",
        &[
            PKG,
            ("src/lib.rs", "pub mod re;\npub mod user;\n"),
            (
                "src/re.rs",
                concat!(
                    "mod inner {\n",
                    "    pub fn rfn() -> i32 { 1 }\n",
                    "    pub fn other() -> i32 { 2 }\n",
                    "    pub struct Orig;\n",
                    "    impl Orig { pub fn new() -> Self { Orig } pub fn work(&self) {} }\n",
                    "}\n",
                    "pub use inner::rfn as rf;\n",
                    "pub use inner::Orig as Renamed;\n",
                ),
            ),
            (
                "src/user.rs",
                concat!(
                    "use crate::re;\n",
                    "use crate::re::Renamed;\n",
                    "pub fn a() -> i32 { re::rf() }\n",
                    "pub fn b() { Renamed::new().work(); }\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/user.rs::a",
        "src/re.rs::rfn",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/user.rs::a", "src/re.rs::other");
    assert_edge_confidence(
        &dag,
        "src/user.rs::b",
        "src/re.rs::Orig.new",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/user.rs::b",
        "src/re.rs::Orig.work",
        Confidence::Certain,
    );
}

/// The declarations of the cross-file typing tests: a generic alias of a std map, a tuple
/// returned by a function, and a same-named decoy type in another module.
const TYPING_FILES: [(&str, &str); 4] = [
    PKG,
    (
        "src/lib.rs",
        "pub mod fx;\npub mod model;\npub mod other;\npub mod user;\n",
    ),
    (
        "src/fx.rs",
        concat!(
            "use std::collections::HashMap;\n",
            "use std::hash::BuildHasherDefault;\n",
            "pub struct Hasher;\n",
            "pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<Hasher>>;\n",
        ),
    ),
    (
        "src/model.rs",
        concat!(
            "use crate::fx::FxMap;\n",
            "pub struct Id(pub u32);\n",
            "pub struct Entry { pub label: String, pub id: Id }\n",
            "impl Entry {\n",
            "    pub fn label(&self) -> &str { &self.label }\n",
            "    pub fn touch(&mut self) {}\n",
            "}\n",
            "pub struct Index {\n",
            "    pub files: Vec<Entry>,\n",
            "    pub groups: FxMap<u32, Vec<Entry>>,\n",
            "}\n",
            "impl Index {\n",
            "    pub fn each(&self, mut visit: impl FnMut(&Entry, usize)) {\n",
            "        for (idx, entry) in self.files.iter().enumerate() { visit(entry, idx); }\n",
            "    }\n",
            "}\n",
            "pub fn two(index: &Index) -> (Option<&Entry>, Option<&Entry>) {\n",
            "    (index.files.first(), None)\n",
            "}\n",
            "pub fn build() -> Index { todo!() }\n",
            "pub fn opaque() -> impl Sized { 0_u8 }\n",
        ),
    ),
];

/// A receiver whose type takes another file's declarations to finish (the tuple a workspace
/// function returns, a generic alias of a std map) is typed by the workspace: the std
/// boundary is named, and nothing is left an opaque chain. A value no declaration types
/// stays unresolved.
#[test]
fn rust_receiver_typed_through_another_files_declarations() {
    let mut files = TYPING_FILES.to_vec();
    files.push((
        "src/other.rs",
        "pub struct Entry;\nimpl Entry { pub fn label(&self) -> u8 { 0 } }\n",
    ));
    files.push((
        "src/user.rs",
        concat!(
            "use crate::model::{build, opaque, two};\n",
            "pub fn tuple_return() {\n",
            "    let index = build();\n",
            "    let (_first, second) = two(&index);\n",
            "    let labels = second.map_or_else(Vec::new, |entry| vec![entry.label()]);\n",
            "    let _ = labels.len();\n",
            "}\n",
            "pub fn alias_generic() {\n",
            "    let mut index = build();\n",
            "    index.groups.entry(1).or_default().clear();\n",
            "}\n",
            "pub fn stays_unknown() {\n",
            "    let thing = opaque();\n",
            "    let _ = thing.label();\n",
            "}\n",
        ),
    ));
    let dag = build_calls_dag(
        "rust_receiver_typed_through_another_files_declarations",
        &files,
    );
    assert_edge_confidence(
        &dag,
        "src/user.rs::tuple_return",
        "src/model.rs::Entry.label",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(
        &dag,
        "src/user.rs::tuple_return",
        "src/other.rs::Entry.label",
    );
    assert_external_edge(&dag, "src/user.rs::tuple_return", "alloc::vec.Vec.len");
    assert_external_edge(
        &dag,
        "src/user.rs::alias_generic",
        "std::collections::hash_map.Entry.or_default",
    );
    assert_external_edge(&dag, "src/user.rs::alias_generic", "alloc::vec.Vec.clear");
    assert!(
        dag.opaque_external_chains.is_empty(),
        "no chain is left opaque: {:?}",
        dag.opaque_external_chains
    );
    assert_unresolved_call(&dag, "src/user.rs", "thing.label()");
    assert_no_edge_any_confidence(
        &dag,
        "src/user.rs::stays_unknown",
        "src/model.rs::Entry.label",
    );
}

/// `let mut kept = None;` and `let mut all = Vec::new();` take their type from what first
/// fills them, inside a closure too; a variable filled with a value of no known type stays
/// untyped.
#[test]
fn rust_container_filled_after_declaration_takes_the_filled_type() {
    let mut files = TYPING_FILES.to_vec();
    files.push((
        "src/user.rs",
        concat!(
            "use crate::model::{build, opaque};\n",
            "pub fn filled_later() {\n",
            "    let mut kept = None;\n",
            "    let mut all = Vec::new();\n",
            "    build().each(|entry, _idx| { all.push(entry.label().len()); });\n",
            "    for found in build().files { kept = Some(found); }\n",
            "    if let Some(mut entry) = kept { entry.touch(); }\n",
            "    let _ = all.len();\n",
            "}\n",
            "pub fn filled_with_unknown() {\n",
            "    let mut kept = None;\n",
            "    kept = Some(opaque());\n",
            "    if let Some(thing) = kept { thing.touch(); }\n",
            "}\n",
        ),
    ));
    let dag = build_calls_dag(
        "rust_container_filled_after_declaration_takes_the_filled_type",
        &files,
    );
    assert_edge_confidence(
        &dag,
        "src/user.rs::filled_later",
        "src/model.rs::Entry.touch",
        Confidence::Certain,
    );
    assert_external_edge(&dag, "src/user.rs::filled_later", "alloc::vec.Vec.len");
    assert_unresolved_call(&dag, "src/user.rs", "thing.touch()");
    assert_no_edge_any_confidence(
        &dag,
        "src/user.rs::filled_with_unknown",
        "src/model.rs::Entry.touch",
    );
}

/// Std values the type tables follow: a raw pointer has the pointer's own methods, a
/// `Command`'s output has the fields std declares (`status` is an `ExitStatus`, never a
/// member path of `Output`), and the error of `duration_since` is a `SystemTimeError`.
#[test]
fn rust_std_pointer_process_and_time_receivers_are_typed() {
    let dag = build_calls_dag(
        "rust_std_pointer_process_and_time_receivers_are_typed",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "use std::process::Command;\n",
                    "use std::time::{SystemTime, UNIX_EPOCH};\n",
                    "pub fn raw(bytes: &[u8]) -> u8 {\n",
                    "    let ptr = bytes.as_ptr();\n",
                    "    unsafe { *ptr.add(1) }\n",
                    "}\n",
                    "pub fn run() -> bool {\n",
                    "    let out = Command::new(\"git\").arg(\"status\").output().expect(\"spawn\");\n",
                    "    out.status.success()\n",
                    "}\n",
                    "pub fn stamp() -> u64 {\n",
                    "    match SystemTime::now().duration_since(UNIX_EPOCH) {\n",
                    "        Ok(dur) => dur.as_secs(),\n",
                    "        Err(err) => err.duration().as_secs(),\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_external_edge(&dag, "src/lib.rs::raw", "core::primitive.pointer.add");
    assert_external_edge(&dag, "src/lib.rs::run", "std::process.ExitStatus.success");
    assert_external_edge(
        &dag,
        "src/lib.rs::stamp",
        "std::time.SystemTimeError.duration",
    );
    assert!(
        dag.external_boundaries
            .iter()
            .all(|boundary| !boundary.id.contains("Output.status")),
        "a field of a std struct is no member path of a boundary id"
    );
    assert!(
        dag.unresolved_internal.is_empty() && dag.opaque_external_chains.is_empty(),
        "every receiver is typed: {:?} {:?}",
        dag.unresolved_internal,
        dag.opaque_external_chains
    );
}

/// RUST3-5: one std API has one boundary id, `ext::<crate>::<module>.<Type>.<member>`,
/// whether the path spells the module in full or goes through an imported one
/// (`use std::io; io::BufWriter::..`). No id joins the crate root and a module with a dot.
#[test]
fn rust_std_boundary_ids_are_canonical() {
    let dag = build_calls_dag(
        "rust_std_boundary_ids_are_canonical",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "use std::collections::BinaryHeap;\n",
                    "use std::fs;\n",
                    "use std::io::{self, Write};\n",
                    "use std::path::Path;\n",
                    "use std::process::Command;\n",
                    "use std::thread;\n",
                    "pub fn writer() -> io::Result<()> {\n",
                    "    let mut out = io::BufWriter::with_capacity(8, io::stdout());\n",
                    "    out.flush()\n",
                    "}\n",
                    "pub fn named() {\n",
                    "    let _ = thread::Builder::new().name(\"x\".to_owned());\n",
                    "}\n",
                    "pub fn open() -> io::Result<u64> {\n",
                    "    let file = fs::File::open(\"a\")?;\n",
                    "    Ok(file.metadata()?.len())\n",
                    "}\n",
                    "pub fn heap() -> Option<u32> {\n",
                    "    let mut heap: BinaryHeap<u32> = BinaryHeap::new();\n",
                    "    heap.push(1);\n",
                    "    heap.pop()\n",
                    "}\n",
                    "pub fn status() -> bool {\n",
                    "    Command::new(\"x\").output().is_ok_and(|out| out.status.success())\n",
                    "}\n",
                    "pub fn child_stdio() {\n",
                    "    if let Ok(mut child) = Command::new(\"x\").spawn() {\n",
                    "        let _ = child.stdin.take();\n",
                    "        let _ = child.stdout.take();\n",
                    "        let _ = child.stderr.take();\n",
                    "    }\n",
                    "}\n",
                    "pub fn iters_and_macros(items: Vec<u8>, path: &Path) -> String {\n",
                    "    let _pkg = std::env!(\"CARGO_PKG_NAME\");\n",
                    "    let mut peek = items.iter().peekable();\n",
                    "    let _ = peek.peek();\n",
                    "    path.display().to_string()\n",
                    "}\n",
                    "pub fn other() -> io::Error { io::Error::other(\"x\") }\n",
                ),
            ),
        ],
    );
    assert_external_edge(&dag, "src/lib.rs::writer", "ext::std::io.BufWriter.flush");
    assert_external_edge(&dag, "src/lib.rs::named", "ext::std::thread.Builder.name");
    assert_external_edge(&dag, "src/lib.rs::open", "ext::std::fs.File.open");
    assert_external_edge(&dag, "src/lib.rs::open", "ext::std::fs.Metadata.len");
    assert_external_edge(
        &dag,
        "src/lib.rs::heap",
        "ext::std::collections.BinaryHeap.pop",
    );
    assert_external_edge(
        &dag,
        "src/lib.rs::status",
        "ext::std::process.ExitStatus.success",
    );
    assert_external_edge(
        &dag,
        "src/lib.rs::child_stdio",
        "ext::core::option.Option.take",
    );
    assert_external_edge(&dag, "src/lib.rs::iters_and_macros", "ext::std.env!");
    assert_external_edge(
        &dag,
        "src/lib.rs::iters_and_macros",
        "ext::core::iter.Peekable.peek",
    );
    assert_external_edge(
        &dag,
        "src/lib.rs::iters_and_macros",
        "ext::alloc::string.ToString.to_string",
    );
    assert_external_edge(&dag, "src/lib.rs::other", "ext::std::io.Error.other");
    for boundary in &dag.external_boundaries {
        let Some(rest) = ["ext::std", "ext::core", "ext::alloc"]
            .iter()
            .find_map(|root| boundary.id.strip_prefix(root))
        else {
            continue;
        };
        let is_canonical_macro =
            rest.starts_with('.') && rest.ends_with('!') && rest.matches('.').count() == 1;
        let path = rest.strip_prefix("::");
        assert!(
            is_canonical_macro || path.is_some_and(|spelled| spelled.split('.').count() <= 3),
            "`{}` is not canonical ext::<crate>::<module>.<Type>.<member> or ext::<crate>.<macro>!",
            boundary.id
        );
    }
}

/// RUST3-7: a path that names the trait (`fmt::Display::fmt(&self.0, f)`) reaches only that
/// trait's impl, and a method two traits give one type is the method of the trait in scope
/// at the call. Where neither trait is imported the call stays ambiguous: both, `possible`.
#[test]
fn rust_named_or_in_scope_trait_selects_its_impl() {
    let dag = build_calls_dag(
        "rust_named_or_in_scope_trait_selects_its_impl",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "use std::fmt;\n",
                    "pub mod ext;\n",
                    "pub mod ext2;\n",
                    "pub mod user;\n",
                    "pub struct A;\n",
                    "pub struct T;\n",
                    "impl fmt::Display for T {\n",
                    "    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(\"d\") }\n",
                    "}\n",
                    "impl fmt::Debug for T {\n",
                    "    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(\"g\") }\n",
                    "}\n",
                    "pub struct W(pub T);\n",
                    "impl fmt::Display for W {\n",
                    "    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n",
                    "        fmt::Display::fmt(&self.0, f)\n",
                    "    }\n",
                    "}\n",
                    "pub fn no_scope(a: &A) -> i32 { a.pretty() }\n",
                ),
            ),
            (
                "src/ext.rs",
                concat!(
                    "pub trait Pretty { fn pretty(&self) -> i32; }\n",
                    "impl Pretty for crate::A { fn pretty(&self) -> i32 { 3 } }\n",
                ),
            ),
            (
                "src/ext2.rs",
                concat!(
                    "pub trait Pretty2 { fn pretty(&self) -> i32; }\n",
                    "impl Pretty2 for crate::A { fn pretty(&self) -> i32 { 4 } }\n",
                ),
            ),
            (
                "src/user.rs",
                concat!(
                    "use crate::ext::Pretty;\n",
                    "use crate::A;\n",
                    "pub fn scoped(a: &A) -> i32 { a.pretty() }\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::W.fmt",
        "src/lib.rs::T.fmt#8",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::W.fmt", "src/lib.rs::T.fmt#11");
    assert_edge_confidence(
        &dag,
        "src/user.rs::scoped",
        "src/ext.rs::A.pretty",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/user.rs::scoped", "src/ext2.rs::A.pretty");
    assert_edge_confidence(
        &dag,
        "src/lib.rs::no_scope",
        "src/ext.rs::A.pretty",
        Confidence::Possible,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::no_scope",
        "src/ext2.rs::A.pretty",
        Confidence::Possible,
    );
}

/// The file of a test-only module is test code wherever the module's name does not give
/// its file: under `#[path = ".."]`, and declared out of line inside an inline
/// `#[cfg(test)] mod`. A file a non-test declaration compiles too stays production code,
/// and a `use super::..` from a `#[path]` module binds to its declaring file.
#[test]
fn rust_cfg_test_modules_by_path_and_nested_are_test_code() {
    let files = [
        PKG,
        (
            "src/lib.rs",
            concat!(
                "pub fn prod() -> i32 { 1 }\n",
                "#[cfg(test)]\n",
                "#[path = \"checks.rs\"]\n",
                "mod foo;\n",
                "#[cfg(test)]\n",
                "mod unit {\n",
                "    mod helpers;\n",
                "}\n",
                "#[path = \"shared/both.rs\"]\n",
                "mod both;\n",
                "#[cfg(test)]\n",
                "#[path = \"shared/both.rs\"]\n",
                "mod both_again;\n",
            ),
        ),
        (
            "src/checks.rs",
            "use super::prod;\npub fn check_helper() -> i32 { prod() }\n",
        ),
        (
            "src/unit/helpers.rs",
            "pub fn make() -> i32 { crate::prod() }\n",
        ),
        ("src/shared/both.rs", "pub fn used_in_prod() -> i32 { 2 }\n"),
    ];
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "rust_cfg_test_modules_by_path_and_nested_are_test_code",
        &registry(),
        &files,
    );
    let is_test = |id: &str| {
        dag.nodes
            .iter()
            .find(|node| node.id == id)
            .map(|node| node.is_test)
    };
    assert_eq!(is_test("src/checks.rs::check_helper"), Some(true));
    assert_eq!(is_test("src/unit/helpers.rs::make"), Some(true));
    assert_eq!(is_test("src/shared/both.rs::used_in_prod"), Some(false));
    assert_eq!(is_test("src/lib.rs::prod"), Some(false));
    assert_edge_confidence(
        &dag,
        "src/checks.rs::check_helper",
        "src/lib.rs::prod",
        Confidence::Certain,
    );

    let prod_only = build_calls_dag(
        "rust_cfg_test_modules_by_path_and_nested_are_test_code_excluded",
        &files,
    );
    let prod_has = |id: &str| prod_only.nodes.iter().any(|node| node.id == id);
    assert!(!prod_has("src/checks.rs::check_helper"));
    assert!(!prod_has("src/unit/helpers.rs::make"));
    assert!(prod_has("src/shared/both.rs::used_in_prod"));
    assert!(prod_has("src/lib.rs::prod"));
}

/// T1 (`RUST4-1`): Block-local types stay isolated from file-level `Config` and other functions'
/// blocks, even when they share the same type and method name.
#[test]
fn rust_fn_local_type_scoped_to_block() {
    let dag = build_calls_dag(
        "rust_fn_local_type_scoped_to_block",
        &[
            PKG,
            (
                "src/disk.rs",
                "pub struct Config;\nimpl Config {\n    pub fn apply(&self) -> u8 { 1 }\n}\n",
            ),
            (
                "src/lib.rs",
                concat!(
                    "mod disk;\n",
                    "use crate::disk::Config;\n",
                    "pub fn outer(c: &Config) -> u8 {\n",
                    "    c.apply()\n",
                    "}\n",
                    "pub fn local() -> u8 {\n",
                    "    struct Config;\n",
                    "    impl Config {\n",
                    "        fn apply(&self) -> u8 { 9 }\n",
                    "    }\n",
                    "    let c = Config;\n",
                    "    c.apply()\n",
                    "}\n",
                    "pub fn sibling_blocks() -> u8 {\n",
                    "    let a = {\n",
                    "        struct Config;\n",
                    "        impl Config {\n",
                    "            fn apply(&self) -> u8 { 2 }\n",
                    "        }\n",
                    "        let x = Config;\n",
                    "        x.apply()\n",
                    "    };\n",
                    "    let b = {\n",
                    "        struct Config;\n",
                    "        impl Config {\n",
                    "            fn apply(&self) -> u8 { 3 }\n",
                    "        }\n",
                    "        let x = Config;\n",
                    "        x.apply()\n",
                    "    };\n",
                    "    a + b\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::outer",
        "src/disk.rs::Config.apply",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::outer", "src/lib.rs::local.Config.apply");
    assert_edge_confidence(
        &dag,
        "src/lib.rs::local",
        "src/lib.rs::local.Config.apply",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::local", "src/disk.rs::Config.apply");
}

/// T1 (`cache.rs:7243`): A function-local `use crate::cache;` paired with a shadowed local name
/// still resolves deferred tuple-index / container chains through `cache::open()`.
#[test]
fn rust_fn_local_use_preserves_deferred_tuple_index_chain() {
    let dag = build_calls_dag(
        "rust_fn_local_use_preserves_deferred_tuple_index_chain",
        &[
            PKG,
            (
                "src/cache.rs",
                concat!(
                    "pub struct Shard;\n",
                    "impl Shard {\n",
                    "    pub fn edges(&self) -> usize { 1 }\n",
                    "}\n",
                    "pub fn open() -> Result<(Vec<Shard>, usize), ()> {\n",
                    "    Ok((vec![Shard], 1))\n",
                    "}\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "mod cache;\n",
                    "pub fn run() -> usize {\n",
                    "    use crate::cache;\n",
                    "    let (opened, _n) = cache::open().expect(\"open\");\n",
                    "    opened[0].edges()\n",
                    "}\n",
                    "pub fn shadowed_use_open() -> usize {\n",
                    "    use crate::cache::open;\n",
                    "    let (opened, _n) = open().expect(\"open\");\n",
                    "    opened[0].edges()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::run",
        "src/cache.rs::Shard.edges",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::shadowed_use_open",
        "src/cache.rs::Shard.edges",
        Confidence::Certain,
    );
}

/// T2: Generic function return type inferred from closure return flows through `?` and method chains.
#[test]
fn rust_generic_fn_closure_return_inference() {
    let dag = build_calls_dag(
        "rust_generic_fn_closure_return_inference",
        &[
            PKG,
            (
                "src/parser.rs",
                concat!(
                    "pub struct Tree;\n",
                    "impl Tree { pub fn root_id(&self) -> usize { 42 } }\n",
                    "pub struct Report;\n",
                    "impl Report { pub fn score(&self) -> usize { 7 } }\n",
                    "pub fn parse_with<R, E>(f: impl FnOnce(&Tree) -> R) -> Result<R, E> {\n",
                    "    let tree = Tree;\n",
                    "    Ok(f(&tree))\n",
                    "}\n",
                    "pub fn build_report() -> Report { Report }\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "mod parser;\n",
                    "use crate::parser::{build_report, parse_with};\n",
                    "pub fn run() -> Result<usize, ()> {\n",
                    "    let report = parse_with(|tree| {\n",
                    "        let _ = tree.root_id();\n",
                    "        build_report()\n",
                    "    })?;\n",
                    "    Ok(report.score())\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::run",
        "src/parser.rs::Tree.root_id",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::run",
        "src/parser.rs::build_report",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::run",
        "src/parser.rs::Report.score",
        Confidence::Certain,
    );
    assert!(
        dag.opaque_external_chains.is_empty(),
        "unexpected opaque chains: {:?}",
        dag.opaque_external_chains
    );
}

/// T2: Generic closure parameter inferred from sibling argument, while conflicting sibling types
/// refuse to bind `T`.
#[test]
fn rust_generic_fn_closure_param_from_sibling_arg() {
    let dag = build_calls_dag(
        "rust_generic_fn_closure_param_from_sibling_arg",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "pub struct Item;\n",
                    "impl Item { pub fn keep(&self) -> bool { true } }\n",
                    "pub struct Foo;\n",
                    "impl Foo { pub fn check(&self) -> bool { true } }\n",
                    "pub struct Bar;\n",
                    "impl Bar { pub fn check(&self) -> bool { false } }\n",
                    "pub fn retain_from<T>(items: &mut Vec<T>, mut pred: impl FnMut(&T) -> bool) {\n",
                    "    let _ = (items, &mut pred);\n",
                    "}\n",
                    "pub fn pick<T>(a: T, b: T, mut f: impl FnMut(&T) -> bool) -> bool {\n",
                    "    f(&a) && f(&b)\n",
                    "}\n",
                    "pub fn test_retain(v: &mut Vec<Item>) {\n",
                    "    retain_from(v, |x| x.keep());\n",
                    "}\n",
                    "pub fn test_conflict(foo: Foo, bar: Bar) -> bool {\n",
                    "    pick(foo, bar, |x| x.check())\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::test_retain",
        "src/lib.rs::Item.keep",
        Confidence::Certain,
    );
    assert_no_certain_edge(&dag, "src/lib.rs::test_conflict", "src/lib.rs::Foo.check");
    assert_no_certain_edge(&dag, "src/lib.rs::test_conflict", "src/lib.rs::Bar.check");
}

/// T2: Imported bare function passed as a combinator callback emits a `FunctionRef` edge and
/// propagates its return type across combinators.
#[test]
fn rust_imported_bare_fn_callback_return() {
    use uhdiff_hir::edge::DispatchKind;

    let dag = build_calls_dag(
        "rust_imported_bare_fn_callback_return",
        &[
            PKG,
            (
                "src/ast.rs",
                concat!(
                    "pub struct Node;\n",
                    "impl Node { pub fn kind_id(&self) -> u16 { 1 } }\n",
                    "pub fn first_named_child(_n: &Node) -> Option<Node> { Some(Node) }\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "mod ast;\n",
                    "use crate::ast::{Node, first_named_child};\n",
                    "pub fn inspect(root: Option<Node>) -> Option<u16> {\n",
                    "    root.as_ref().and_then(first_named_child).map(|child| child.kind_id())\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::inspect",
        "src/ast.rs::first_named_child",
        Confidence::Certain,
    );
    let edge = dag
        .edges
        .iter()
        .find(|edge| {
            edge.from.ends_with("src/lib.rs::inspect")
                && edge.to.ends_with("src/ast.rs::first_named_child")
        })
        .unwrap_or_else(|| panic!("missing inspect -> first_named_child: {:?}", dag.edges));
    assert_eq!(edge.dispatch, DispatchKind::FunctionRef);
    assert_edge_confidence(
        &dag,
        "src/lib.rs::inspect",
        "src/ast.rs::Node.kind_id",
        Confidence::Certain,
    );
}

/// T2: `std::thread::scope` passes `Scope` to its closure and `ScopedJoinHandle::join()` unwraps
/// the inner spawn return type.
#[test]
fn rust_std_thread_scope_and_spawn() {
    let dag = build_calls_dag(
        "rust_std_thread_scope_and_spawn",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "pub struct Job;\n",
                    "impl Job { pub fn finish(&self) -> usize { 1 } }\n",
                    "pub fn run() -> usize {\n",
                    "    let job = std::thread::scope(|scope| {\n",
                    "        let handle = scope.spawn(|| Job);\n",
                    "        handle.join().unwrap()\n",
                    "    });\n",
                    "    job.finish()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::run",
        "src/lib.rs::Job.finish",
        Confidence::Certain,
    );
    assert!(
        dag.opaque_external_chains.is_empty(),
        "unexpected opaque chains: {:?}",
        dag.opaque_external_chains
    );
}

/// T2: Explicit turbofish `mk::<Widget>()` types its return value, and trait-bound generics
/// resolve without leaking concrete sibling types.
#[test]
fn rust_generic_turbofish_and_trait_bound_dispatch() {
    let dag = build_calls_dag(
        "rust_generic_turbofish_and_trait_bound_dispatch",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "pub trait Action { fn act(&self) -> u32; }\n",
                    "pub struct Widget;\n",
                    "impl Action for Widget { fn act(&self) -> u32 { 5 } }\n",
                    "pub struct Other;\n",
                    "impl Action for Other { fn act(&self) -> u32 { 6 } }\n",
                    "pub fn mk<T>() -> T { loop {} }\n",
                    "pub fn run_bound<T: Action>(target: &T) -> u32 { target.act() }\n",
                    "pub fn call_turbo() -> u32 {\n",
                    "    let w = mk::<Widget>();\n",
                    "    w.act()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::call_turbo",
        "src/lib.rs::Widget.act",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::call_turbo", "src/lib.rs::Other.act");
    assert_edge_confidence(
        &dag,
        "src/lib.rs::run_bound",
        "src/lib.rs::Action.act",
        Confidence::Certain,
    );
}

/// T3 (`RUST4-3`): Module-level and function-local `thread_local!` declarations wrap `LocalKey<T>`,
/// `LocalKey::with_borrow_mut` unwraps `RefCell<Option<Memo>>`, and `Option::get_or_insert_with`
/// types the inserted `&mut Memo` slot cleanly without `untyped_stdlib` or bogus workspace edges.
#[test]
fn rust_thread_local_local_key_with_borrow_mut_option_insert() {
    let dag = build_calls_dag(
        "rust_thread_local_local_key_with_borrow_mut_option_insert",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "use std::cell::RefCell;\n",
                    "pub struct Memo;\n",
                    "impl Memo {\n",
                    "    pub fn new() -> Self { Self }\n",
                    "    pub fn reset(&mut self) {}\n",
                    "}\n",
                    "impl Default for Memo {\n",
                    "    fn default() -> Self { Self::new() }\n",
                    "}\n",
                    "thread_local! {\n",
                    "    /// Cached state with `const { ... }`.\n",
                    "    pub(crate) static M1: RefCell<Option<Memo>> = const { RefCell::new(None) };\n",
                    "    static M2: RefCell<Option<Memo>> = RefCell::new(None);\n",
                    "    static BUF: RefCell<String> = RefCell::new(String::new());\n",
                    "}\n",
                    "pub fn use_module_tl() -> usize {\n",
                    "    M1.with_borrow_mut(|slot| {\n",
                    "        slot.get_or_insert_with(Memo::default).reset();\n",
                    "    });\n",
                    "    M2.with_borrow_mut(|slot| {\n",
                    "        slot.get_or_insert_with(|| Memo::new()).reset();\n",
                    "    });\n",
                    "    M1.with(|cell| {\n",
                    "        let borrowed = cell.borrow();\n",
                    "        if let Some(mut m) = borrowed.as_ref().map(|_| Memo::new()) {\n",
                    "            m.reset();\n",
                    "        }\n",
                    "    });\n",
                    "    BUF.with_borrow(|s| s.len())\n",
                    "}\n",
                    "pub fn use_fn_local_tl() {\n",
                    "    thread_local! {\n",
                    "        static LOCAL_MEMO: RefCell<Option<Memo>> = const { RefCell::new(None) };\n",
                    "    }\n",
                    "    LOCAL_MEMO.with_borrow_mut(|slot| {\n",
                    "        slot.get_or_insert_with(Memo::default).reset();\n",
                    "    });\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::use_module_tl",
        "src/lib.rs::Memo.reset",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::use_fn_local_tl",
        "src/lib.rs::Memo.reset",
        Confidence::Certain,
    );
    assert_external_edge(
        &dag,
        "src/lib.rs::use_module_tl",
        "alloc::string.String.len",
    );
    assert!(
        dag.opaque_external_chains.is_empty(),
        "unexpected opaque chains: {:?}",
        dag.opaque_external_chains
    );
}

/// T4: `$crate::__private::Err` / `$crate::__private::format_args!` inside `macro_rules!`
/// transcribers and nested macro types do not leak `crate____private` unresolved calls.
#[test]
fn rust_macro_transcriber_dollar_crate_private_no_leak() {
    let dag = build_calls_dag(
        "rust_macro_transcriber_dollar_crate_private_no_leak",
        &[
            PKG,
            (
                "src/lib.rs",
                concat!(
                    "#[macro_export]\n",
                    "macro_rules! mk {\n",
                    "    ($x:expr) => {\n",
                    "        if !$x {\n",
                    "            return $crate::__private::Err($crate::__private::format_args!(\"bad\"));\n",
                    "        }\n",
                    "        let values: Vec<String> = Vec::new();\n",
                    "        let _ = values;\n",
                    "    };\n",
                    "}\n",
                    "pub fn caller() -> Result<(), String> {\n",
                    "    mk!(true);\n",
                    "    Ok(())\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::caller",
        "src/lib.rs::mk",
        Confidence::Certain,
    );
    assert!(
        !dag.unresolved_internal.iter().any(
            |call| call.expression.contains("__private") || call.expression.contains("crate::")
        ),
        "unexpected __private unresolved call: {:?}",
        dag.unresolved_internal
    );
}

/// T5: `?` (`try_expression`), `.into()`, `T::from`, `.parse::<T>()`, manual `Display::fmt` for
/// `.to_string()`, `..Default::default()`, and node-free `#[derive(Default)]`.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "verifies ?, From, Into, FromStr, Display, Default, and derive across files"
)]
fn rust_try_question_mark_and_conversions() {
    let dag = build_calls_dag(
        "rust_try_question_mark_and_conversions",
        &[
            PKG,
            (
                "src/error.rs",
                concat!(
                    "pub struct LowErr;\n",
                    "pub struct OtherErr;\n",
                    "pub struct HighErr;\n",
                    "impl From<LowErr> for HighErr {\n",
                    "    fn from(_err: LowErr) -> Self { HighErr }\n",
                    "}\n",
                    "impl From<OtherErr> for HighErr {\n",
                    "    fn from(_err: OtherErr) -> Self { HighErr }\n",
                    "}\n",
                ),
            ),
            (
                "src/lib.rs",
                concat!(
                    "pub mod error;\n",
                    "use std::fmt;\n",
                    "use std::str::FromStr;\n",
                    "use error::{HighErr, LowErr};\n",
                    "pub struct SrcA;\n",
                    "pub struct SrcB;\n",
                    "pub struct Target(i32);\n",
                    "impl From<SrcA> for Target {\n",
                    "    fn from(_src: SrcA) -> Self { Target(1) }\n",
                    "}\n",
                    "impl From<SrcB> for Target {\n",
                    "    fn from(_src: SrcB) -> Self { Target(2) }\n",
                    "}\n",
                    "pub struct Cfg;\n",
                    "impl FromStr for Cfg {\n",
                    "    type Err = HighErr;\n",
                    "    fn from_str(_s: &str) -> Result<Self, Self::Err> { Ok(Cfg) }\n",
                    "}\n",
                    "pub struct Wrk;\n",
                    "impl fmt::Display for Wrk {\n",
                    "    fn fmt(&self, _f: &mut fmt::Formatter<'_>) -> fmt::Result { Ok(()) }\n",
                    "}\n",
                    "#[derive(Default)]\n",
                    "pub struct DerivedCfg;\n",
                    "pub struct ManualCfg { pub x: i32 }\n",
                    "impl Default for ManualCfg {\n",
                    "    fn default() -> Self { ManualCfg { x: 0 } }\n",
                    "}\n",
                    "fn inner_low() -> Result<(), LowErr> { Ok(()) }\n",
                    "pub fn outer_from() -> Result<(), HighErr> {\n",
                    "    inner_low()?;\n",
                    "    Ok(())\n",
                    "}\n",
                    "pub fn convs(a: SrcA, raw: &str, wrk: Wrk) -> Result<(), HighErr> {\n",
                    "    let _t: Target = a.into();\n",
                    "    let _cfg = raw.parse::<Cfg>()?;\n",
                    "    let _s = wrk.to_string();\n",
                    "    let _m = ManualCfg { x: 1, ..Default::default() };\n",
                    "    let _d: DerivedCfg = Default::default();\n",
                    "    Ok(())\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::outer_from",
        "src/error.rs::HighErr.from#5",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(
        &dag,
        "src/lib.rs::outer_from",
        "src/error.rs::HighErr.from#8",
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::convs",
        "src/lib.rs::Target.from#9",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "src/lib.rs::convs", "src/lib.rs::Target.from#12");
    assert_edge_confidence(
        &dag,
        "src/lib.rs::convs",
        "src/lib.rs::Cfg.from_str",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::convs",
        "src/lib.rs::Wrk.fmt",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "src/lib.rs::convs",
        "src/lib.rs::ManualCfg.default",
        Confidence::Certain,
    );
    assert_external_edge(
        &dag,
        "src/lib.rs::convs",
        "ext::core::default.Default.default",
    );
    assert!(
        !dag.nodes
            .iter()
            .any(|node| node.id.contains("DerivedCfg.default")),
        "#[derive(Default)] must stay node-free"
    );
}

/// T10: `extern "C"` blocks with `#[link_name = "..."]` route calls to the C ABI symbol name.
#[test]
fn rust_cabi_link_name_routing() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "rust_cabi_link_name_routing",
        &polyglot_registry(),
        &[
            (
                "rs/Cargo.toml",
                "[package]\nname = \"cabi_test\"\nversion = \"0.1.0\"\n",
            ),
            (
                "csrc/math.c",
                "int c_add(int a, int b) { return a + b; }\nint c_sub(int a, int b) { return a - b; }\n",
            ),
            (
                "rs/src/lib.rs",
                concat!(
                    "unsafe extern \"C\" {\n",
                    "    fn c_add(a: i32, b: i32) -> i32;\n",
                    "    #[link_name = \"c_sub\"]\n",
                    "    fn sub_alias(a: i32, b: i32) -> i32;\n",
                    "}\n",
                    "pub fn run() -> i32 {\n",
                    "    unsafe { c_add(2, 3) + sub_alias(5, 1) }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "rs/src/lib.rs::run", "csrc/math.c::c_add");
    assert_edge(&dag, "rs/src/lib.rs::run", "csrc/math.c::c_sub");
}
