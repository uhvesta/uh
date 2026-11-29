//! Synthetic rust end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_hir::language::Registry;
use uhdiff_report::Dag;
use uhdiff_rust::RustAdapter;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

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
    assert_edge(
        &dag,
        "app/src/lib.rs::read_global",
        "holder/src/lib.rs::ResExt.attach_note",
    );
    assert_edge(
        &dag,
        "holder/src/lib.rs::ResExt.attach_note",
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
        "src/channel.rs::crate::quota::Limiter.release_one",
        "src/quota.rs::Counter.release",
    );
    assert_edge(
        &dag,
        "src/quota.rs::reset",
        "src/channel.rs::crate::quota::Limiter.release_one",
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
