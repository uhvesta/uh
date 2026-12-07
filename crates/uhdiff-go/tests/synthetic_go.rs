//! Synthetic go end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_go::GoAdapter;
use uhdiff_hir::edge::{Confidence, DispatchKind, ExternalKind, PossibleReason};
use uhdiff_hir::language::Registry;
use uhdiff_report::{Dag, DagNodeKind};
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(GoAdapter::default());
    reg
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

/// Tests multi-file Go method resolution across packages with module-qualified imports.
#[test]
fn go_storage_chunk_mapping() {
    let dag = build_calls_dag(
        "go_storage_chunk_mapping",
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "pkg/blobstore/grpcservers/byte_stream_server.go",
                "package blobstore\n\nimport (\n\t\"example.com/app/pkg/blobstore/chunk\"\n)\n\ntype ByteStreamServer struct {\n\tchunkMappingStorage chunk.Mapping\n}\n\nfunc (s *ByteStreamServer) Read(ctx interface{}, digest interface{}) {\n\tchunkMapping, _ := s.chunkMappingStorage.Get(ctx, digest)\n\tchunkMapping.FindChunkOffset()\n}\n",
            ),
            (
                "pkg/blobstore/chunk/mapping.go",
                "package chunk\n\ntype Mapping struct{}\n\nfunc (m *Mapping) Get(ctx interface{}, digest interface{}) (*Mapping, error) {\n\treturn m, nil\n}\n\nfunc (m *Mapping) FindChunkOffset() {}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "pkg/blobstore/grpcservers/byte_stream_server.go::ByteStreamServer.Read",
        "pkg/blobstore/chunk/mapping.go::Mapping.FindChunkOffset",
    );
    assert_no_certain_edge(
        &dag,
        "pkg/blobstore/grpcservers/byte_stream_server.go::ByteStreamServer.Read",
        "ext::example.com/app/pkg/blobstore/chunk.FindChunkOffset",
    );
}

/// Test static-analysis edges for once-wrapped engine initialization and embedded router group / engine method calls.
#[test]
fn go_once_and_embedded_methods() {
    let dag = build_calls_dag(
        "go_once_and_embedded_methods",
        &[(
            "router.go",
            "package router\n\nimport (\n\t\"sync\"\n)\n\ntype RouterGroup struct{}\n\nfunc (*RouterGroup) GET(path string, handlers ...any) {}\n\ntype Engine struct {\n\tRouterGroup\n}\n\nfunc (*Engine) LoadHTMLGlob(pattern string) {}\nfunc (*Engine) Use(handlers ...any) {}\nfunc (*Engine) Run(addr ...string) error { return nil }\n\nvar engine = sync.OnceValue(func() *Engine {\n\treturn &Engine{}\n})\n\nfunc Register() {\n\tengine().GET(\"/path\")\n\tengine().LoadHTMLGlob(\"templates/*\")\n\tengine().Use()\n\t_ = engine().Run(\":8080\")\n}\n",
        )],
    );
    assert_edge(&dag, "router.Register", "RouterGroup.GET");
    assert_edge(&dag, "router.Register", "Engine.LoadHTMLGlob");
    assert_edge(&dag, "router.Register", "Engine.Use");
    assert_edge(&dag, "router.Register", "Engine.Run");
}

/// `LRU[K, V]` implements `LRUCache[K, V]` with nested type parameters in `Keys()` and `Values()`.
#[test]
fn go_lru_generic_interface_types() {
    let dag = build_types_dag(
        "go_lru_generic_interface_types",
        &[
            (
                "simplelru/lru_interface.go",
                "package simplelru\n\ntype LRUCache[K comparable, V any] interface {\n\tKeys() []K\n\tValues() []V\n}\n",
            ),
            (
                "simplelru/lru.go",
                "package simplelru\n\ntype LRU[K comparable, V any] struct{}\n\nfunc (c *LRU[K, V]) Keys() []K { return nil }\nfunc (c *LRU[K, V]) Values() []V { return nil }\n",
            ),
        ],
    );
    assert_edge(&dag, "simplelru.LRU", "simplelru.LRUCache");
}

/// Builtin `new(T)` yields a pointer receiver for generic `LruList[K, V].Init()`.
#[test]
fn go_lru_new_generic_pointer_receiver_init() {
    let dag = build_calls_dag(
        "go_lru_new_generic_pointer_receiver_init",
        &[(
            "internal/list.go",
            "package internal\n\ntype LruList[K, V any] struct{}\n\nfunc (l *LruList[K, V]) Init() *LruList[K, V] { return l }\n\nfunc NewList[K, V any]() *LruList[K, V] {\n\treturn new(LruList[K, V]).Init()\n}\n",
        )],
    );
    assert_edge(&dag, "internal.NewList", "LruList.Init");
}

/// Taking method value `c.onEvicted` binds `NewWithEvict` to `Cache.onEvicted`.
#[test]
fn go_lru_method_value_callback() {
    let dag = build_calls_dag(
        "go_lru_method_value_callback",
        &[(
            "lru.go",
            "package lru\n\ntype Cache struct{}\n\nfunc (c *Cache) onEvicted(k, v any) {}\n\nfunc NewWithEvict() *Cache {\n\tc := &Cache{}\n\t_ = c.onEvicted\n\treturn c\n}\n",
        )],
    );
    assert_edge(&dag, "lru.NewWithEvict", "Cache.onEvicted");
}

/// Channel range loop over pointer elements calling method on element.
#[test]
fn go_channel_range_method_call() {
    let dag = build_calls_dag(
        "go_channel_range_method_call",
        &[(
            "transport.go",
            "package main\n\ntype appendEntry struct{}\n\nfunc (a *appendEntry) Respond() {}\n\ntype pipeline struct {\n\twork chan *appendEntry\n}\n\nfunc (p *pipeline) run() {\n\tfor ap := range p.work {\n\t\tap.Respond()\n\t}\n}\n",
        )],
    );
    assert_edge(&dag, "pipeline.run", "appendEntry.Respond");
}

/// Negative assertion ensuring `report` does not call `newSaturationMetric`.
#[test]
fn go_saturation_report_no_metric_call() {
    let dag = build_calls_dag(
        "go_saturation_report_no_metric_call",
        &[(
            "saturation.go",
            "package main\n\ntype consensus struct{}\n\nfunc newSaturationMetric() {}\n\ntype saturationMetric struct{}\n\nfunc (s *saturationMetric) report() {\n}\n",
        )],
    );
    assert_no_certain_edge(&dag, "saturationMetric.report", "newSaturationMetric");
}

/// Map range loop over pointer keys calling method on key.
#[test]
fn go_map_range_key_method_call() {
    let dag = build_calls_dag(
        "go_map_range_key_method_call",
        &[(
            "replication.go",
            "package main\n\ntype verifyFuture struct{}\n\nfunc (v *verifyFuture) vote() {}\n\ntype followerReplication struct {\n\tnotify map[*verifyFuture]struct{}\n}\n\nfunc (s *followerReplication) notifyAll() {\n\tn := s.notify\n\tfor v := range n {\n\t\tv.vote()\n\t}\n}\n",
        )],
    );
    assert_edge(&dag, "followerReplication.notifyAll", "verifyFuture.vote");
}

/// Method values passed as callbacks or goroutine launchers.
#[test]
fn go_method_value_callback() {
    let dag = build_calls_dag(
        "go_method_value_callback",
        &[
            (
                "api.go",
                "package main\n\ntype Peer struct{}\n\nfunc goFunc(fn func()) {\n\tgo fn()\n}\n\nfunc NewPeer() {\n\tvar p *Peer\n\tgoFunc(p.runFSM)\n\tgoFunc(p.processHeartbeat)\n}\n",
            ),
            ("fsm.go", "package main\n\nfunc (p *Peer) runFSM() {}\n"),
            (
                "heartbeat.go",
                "package main\n\nfunc (p *Peer) processHeartbeat() {}\n",
            ),
        ],
    );
    assert_edge(&dag, "main.NewPeer", "Peer.runFSM");
    assert_edge(&dag, "main.NewPeer", "Peer.processHeartbeat");
}

/// Ranging over named integer type invokes its method.
#[test]
fn go_range_named_integer_method() {
    let dag = build_calls_dag(
        "go_range_named_integer_method",
        &[(
            "compression.go",
            "package compression\n\ntype Algorithm int\n\nfunc (a Algorithm) String() string {\n    return \"algo\"\n}\n\nfunc ParseSetting() {\n    for i := range 3 {\n        var alg Algorithm = Algorithm(i)\n        alg.String()\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "compression.ParseSetting", "Algorithm.String");
}

/// Prevent self-edge false positive on interface method call.
#[test]
fn go_self_edge_interface_fp() {
    let dag = build_calls_dag(
        "go_self_edge_interface_fp",
        &[(
            "compressor.go",
            "package block\n\ntype Compressor interface {\n    Close()\n}\n\nfunc Run(c Compressor) {\n    c.Close()\n}\n",
        )],
    );
    assert_no_certain_edge(&dag, "Compressor.Close", "Compressor.Close");
}

/// Nested range over slice of slices invokes element method.
#[test]
fn go_nested_slice_range_call() {
    let dag = build_calls_dag(
        "go_nested_slice_range_call",
        &[
            (
                "sstable/reader.go",
                "package sstable\n\ntype Reader struct{}\n\nfunc (r *Reader) Close() {}\n",
            ),
            (
                "external_iterator.go",
                "package store\n\nimport \"sstable\"\n\ntype IterState struct {\n    readers [][]*sstable.Reader\n}\n\nfunc (e *IterState) Close() {\n    for _, readers := range e.readers {\n        for _, r := range readers {\n            r.Close()\n        }\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "IterState.Close", "Reader.Close");
}

/// Unexported method in interface prevents cross-package implementation.
#[test]
fn go_unexported_interface_method_check() {
    let dag = build_types_dag(
        "go_unexported_interface_method_check",
        &[
            (
                "log_writer.go",
                "package record\n\ntype pendingSyncsSnapshot interface {\n    empty() bool\n}\n",
            ),
            (
                "mem_table.go",
                "package store\n\nimport \"record\"\n\ntype memTable struct{}\n\nfunc (m *memTable) empty() bool {\n    return true\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "memTable", "pendingSyncsSnapshot");
}

/// Immediately invoked function literal returns type whose method is called.
#[test]
fn go_iife_result_invocation() {
    let dag = build_calls_dag(
        "go_iife_result_invocation",
        &[
            (
                "manifest/version.go",
                "package manifest\n\ntype Version struct{}\n\nfunc (v *Version) Unref() {}\n",
            ),
            (
                "lsm_view.go",
                "package lsm\n\nimport \"manifest\"\n\ntype DB struct{}\n\nfunc (db *DB) LSMViewURL() {\n    v := func() *manifest.Version {\n        return &manifest.Version{}\n    }()\n    v.Unref()\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "DB.LSMViewURL", "Version.Unref");
}

/// Go type assertion in slice iteration correctly resolves slice element method rather than external fallback.
#[test]
fn go_type_assertion_slice_element() {
    let dag = build_calls_dag(
        "go_type_assertion_slice_element",
        &[
            (
                "resolve.go",
                "package resolve\n\nimport \"types\"\n\ntype Resolver struct {}\n\nfunc (r *Resolver) Imports(pkgs interface{}) string {\n    for _, pkg := range pkgs.([]types.ResolvablePackage) {\n        return pkg.String()\n    }\n    return \"\"\n}\n",
            ),
            (
                "types/types.go",
                "package types\n\ntype ResolvablePackage struct{}\n\nfunc (p ResolvablePackage) String() string {\n    return \"pkg\"\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Resolver.Imports", "ResolvablePackage.String");
    assert_no_certain_edge(&dag, "Resolver.Imports", "rule.String");
}

/// Local variable named the same as the enclosing function passed as an argument does not create a false-positive recursive self-edge, while successfully recording the call to `wrapN`.
#[test]
fn go_local_var_shadowing_func() {
    let dag = build_calls_dag(
        "go_local_var_shadowing_func",
        &[(
            "flag.go",
            "package flags\n\nfunc wrapN(n int) {}\n\nfunc wrap() {\n    wrap := 10\n    wrap = wrap - 1\n    wrapN(wrap)\n}\n",
        )],
    );
    assert_edge(&dag, "flag.go::flags.wrap", "flag.go::flags.wrapN");
    assert_no_certain_edge(&dag, "flag.go::flags.wrap", "flag.go::flags.wrap");
}

/// Test nested pointer / receiver binding of generic interface implementation (`ValueCreator[T, C]` implemented by `boolValue` through `*T`).
#[test]
fn go_generic_pointer_value_creator() {
    let dag = build_types_dag(
        "go_generic_pointer_value_creator",
        &[(
            "main.go",
            "package main\n\ntype BoolConfig struct{}\n\ntype ValueCreator[T any, C any] interface {\n\tCreate(val T, p *T, c C) Value\n\tToString(T) string\n}\n\ntype Value interface{}\n\ntype boolValue struct{}\n\nfunc (b *boolValue) Create(val bool, p *bool, c BoolConfig) Value {\n\treturn nil\n}\n\nfunc (b boolValue) ToString(val bool) string {\n\treturn \"true\"\n}\n\nfunc main() {}\n",
        )],
    );
    assert_edge(&dag, "main.boolValue", "main.ValueCreator");
}

/// Test generic `MapBase` binding `T` to `map[string]T` in both `*T` and `T` implementing `ValueCreator`.
#[test]
fn go_generic_map_base_binding() {
    let dag = build_types_dag(
        "go_generic_map_base_binding",
        &[(
            "main.go",
            "package main\n\ntype MapConfig struct{}\n\ntype ValueCreator[T any, C any] interface {\n\tCreate(val T, p *T, c C) interface{}\n}\n\ntype MapBase[T any, C any, VC ValueCreator[T, C]] struct {\n\tcreator VC\n}\n\nfunc (m *MapBase[T, C, VC]) Create(val map[string]T, p *map[string]T, c C) interface{} {\n\treturn m.creator.Create(val, p, c)\n}\n\ntype stringMapValue struct{}\n\nfunc (s stringMapValue) Create(val map[string]string, p *map[string]string, c MapConfig) interface{} {\n\treturn nil\n}\n\nfunc main() {\n\tvar base MapBase[string, MapConfig, stringMapValue]\n\tbase.Create(nil, nil, MapConfig{})\n}\n",
        )],
    );
    assert_edge(&dag, "main.MapBase", "main.ValueCreator");
    assert_edge(&dag, "main.stringMapValue", "main.ValueCreator");
}

/// Test function assignment to struct field (`c.Action = helpCommandAction`).
#[test]
fn go_field_function_assignment() {
    let dag = build_calls_dag(
        "go_field_function_assignment",
        &[(
            "main.go",
            "package main\n\ntype Command struct {\n\tAction func()\n}\n\nfunc helpCommandAction() {}\n\nfunc (c *Command) setupDefaults() {\n\tc.Action = helpCommandAction\n}\n\nfunc main() {\n\tvar c Command\n\tc.setupDefaults()\n\tif c.Action != nil {\n\t\tc.Action()\n\t}\n}\n",
        )],
    );
    assert_edge(&dag, "Command.setupDefaults", "main.helpCommandAction");
}

/// Test passing a method value as a predicate or function argument.
#[test]
fn go_method_value_as_argument() {
    let dag = build_calls_dag(
        "go_method_value_as_argument",
        &[(
            "main.go",
            "package main\n\ntype Command struct{}\n\nfunc (c Command) Bool(name string) bool {\n\treturn true\n}\n\nfunc containsFunc(s string, f func(string) bool) bool {\n\treturn f(s)\n}\n\nfunc (c Command) checkHelp() bool {\n\treturn containsFunc(\"help\", c.Bool)\n}\n\nfunc main() {\n\tvar c Command\n\tc.checkHelp()\n}\n",
        )],
    );
    assert_edge(&dag, "Command.checkHelp", "Command.Bool");
}

/// Test interface type assertion / dynamic dispatch method call.
#[test]
fn go_interface_type_assertion_dispatch() {
    let dag = build_calls_dag(
        "go_interface_type_assertion_dispatch",
        &[(
            "main.go",
            "package main\n\ntype Flag interface {\n\ttakesFile() bool\n}\n\ntype FlagBase struct{}\n\nfunc (f FlagBase) takesFile() bool {\n\treturn true\n}\n\nfunc addFileFlag(flag interface{}) {\n\tif f, ok := flag.(Flag); ok {\n\t\tf.takesFile()\n\t}\n}\n\nfunc main() {\n\taddFileFlag(FlagBase{})\n}\n",
        )],
    );
    assert_edge(&dag, "main.addFileFlag", "Flag.takesFile");
    assert_edge(&dag, "Flag.takesFile", "FlagBase.takesFile");
}

/// Test generic error type assertion calling interface method.
#[test]
fn go_errors_as_type_exit_coder() {
    let dag = build_calls_dag(
        "go_errors_as_type_exit_coder",
        &[(
            "main.go",
            "package main\n\ntype ExitCoder interface {\n\tExitCode() int\n}\n\ntype MyError struct{}\n\nfunc (e MyError) ExitCode() int {\n\treturn 1\n}\n\nfunc AsType[T any](err error) (T, bool) {\n\tvar zero T\n\tif val, ok := err.(T); ok {\n\t\treturn val, true\n\t}\n\treturn zero, false\n}\n\nfunc HandleExitCoder(err error) int {\n\tif exitErr, ok := AsType[ExitCoder](err); ok {\n\t\treturn exitErr.ExitCode()\n\t}\n\treturn 0\n}\n\nfunc handleMultiError(err error) int {\n\tif exitErr, ok := AsType[ExitCoder](err); ok {\n\t\treturn exitErr.ExitCode()\n\t}\n\treturn 0\n}\n\nfunc main() {\n\tHandleExitCoder(MyError{})\n}\n",
        )],
    );
    assert_edge(&dag, "main.HandleExitCoder", "ExitCoder.ExitCode");
    assert_edge(&dag, "main.handleMultiError", "ExitCoder.ExitCode");
}

/// Test Go interface-embedding struct impls and promoted interface overrides with same-file bare call.
#[test]
fn go_interface_embedding() {
    let dag = build_calls_dag(
        "go_interface_embedding",
        &[(
            "pkg/main.go",
            "package pkg\n\ntype Base interface {\n\tRun()\n}\n\ntype Wrapper struct {\n\tBase\n}\n\nfunc (w Wrapper) Run() {\n\tRun()\n}\n\nfunc Run() {}\n",
        )],
    );
    assert_edge(&dag, "pkg/main.go::Wrapper.Run", "pkg/main.go::pkg.Run");
}

/// Type parenthesized call dereference receiver in Go (e.g. `(*p.Load()).Run()`).
#[test]
fn go_parenthesized_call_deref() {
    let dag = build_calls_dag(
        "go_parenthesized_call_deref",
        &[(
            "main.go",
            "package main\n\nimport \"sync/atomic\"\n\ntype Service struct{}\n\nfunc (s *Service) Run() {}\n\nvar p atomic.Pointer[Service]\n\nfunc main() {\n    (*p.Load()).Run()\n}\n",
        )],
    );
    assert_edge(&dag, "main.go::main.main", "main.go::Service.Run");
}

/// Resolve generic struct field constraints in Go methods.
#[test]
fn go_generic_field_constraint() {
    let dag = build_calls_dag(
        "go_generic_field_constraint",
        &[(
            "cli.go",
            "package cli\n\ntype ValueCreator[T any] interface {\n\tCreate(T) Value\n}\n\ntype Value interface {\n\tVal()\n}\n\ntype FlagBase[T any, VC ValueCreator[T]] struct {\n\tValue   T\n\tcreator VC\n}\n\nfunc (f *FlagBase[T, V]) NewValue() Value {\n\treturn f.creator.Create(f.Value)\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "cli.go::FlagBase.NewValue",
        "cli.go::ValueCreator.Create",
    );
}

/// Parenthesized type conversions in Go (e.g. `(*Store)(ptr)`) correctly type their result so method calls bind.
#[test]
fn go_parenthesized_type_conversion() {
    let dag = build_calls_dag(
        "go_parenthesized_type_conversion",
        &[(
            "b/b.go",
            "package b\n\ntype Store struct{}\n\nfunc (s *Store) Path() {}\n\nfunc run(ptr interface{}) {\n\tp := (*Store)(ptr)\n\tp.Path()\n}\n",
        )],
    );
    assert_edge(&dag, "b/b.go::b.run", "b/b.go::Store.Path");
}

/// A call through a function-typed field types its results correctly.
#[test]
fn go_func_typed_field() {
    let dag = build_calls_dag(
        "go_func_typed_field",
        &[(
            "main.go",
            "package main\n\ntype Target struct{}\nfunc (t *Target) Run() {}\n\ntype Service struct {\n    fn func() *Target\n}\n\nfunc (s *Service) Execute() {\n    t := s.fn()\n    t.Run()\n}\n",
        )],
    );
    assert_edge(&dag, "main.go::Service.Execute", "main.go::Target.Run");
}

/// A field of a named func type returns what that one declaration signature says across multiple return values.
#[test]
fn go_named_func_type_field() {
    let dag = build_calls_dag(
        "go_named_func_type_field",
        &[(
            "store.go",
            "package store\n\ntype Result struct{}\nfunc (r *Result) Process() {}\n\ntype Handler func() (*Result, error)\n\ntype Manager struct {\n    get Handler\n}\n\nfunc (m *Manager) Run() {\n    res, err := m.get()\n    res.Process()\n}\n",
        )],
    );
    assert_edge(&dag, "store.go::Manager.Run", "store.go::Result.Process");
}

/// A type assertion in a chain continues from the asserted type, allowing method calls on fields of the asserted type.
#[test]
fn go_type_assertion_chain() {
    let dag = build_calls_dag(
        "go_type_assertion_chain",
        &[(
            "main.go",
            "package main\n\ntype DirLock struct {\n\trefs Counter\n}\n\ntype Counter struct{}\n\nfunc (c *Counter) Load() {}\n\nfunc run(obj interface{}) {\n\tobj.(*DirLock).refs.Load()\n}\n",
        )],
    );
    assert_edge(&dag, "main.run", "Counter.Load");
}

/// Codify that a local never types a use written before its declaration.
#[test]
fn go_local_declared_after_use() {
    let dag = build_calls_dag(
        "go_local_declared_after_use",
        &[(
            "a/x.go",
            "package a\n\ntype User struct {}\nfunc (u User) f() {}\n\ntype Ticker struct {}\nfunc (t Ticker) f() {}\n\nvar u Ticker\n\nfunc run() {\n    u.f()\n    var u User\n    u.f()\n}\n",
        )],
    );
    assert_edge(&dag, "a/x.go::a.run", "a/x.go::Ticker.f");
    assert_edge(&dag, "a/x.go::a.run", "a/x.go::User.f");
}

/// An immediately called function literal returns its declared result type, binding variables correctly for method dispatch.
#[test]
fn go_called_func_literal_binding() {
    let dag = build_calls_dag(
        "go_called_func_literal_binding",
        &[
            (
                "a.go",
                "package a\n\ntype Version struct{}\nfunc (v *Version) Unref() {}\n\nfunc Run() {\n\tv := func() *Version {\n\t\treturn &Version{}\n\t}()\n\tv.Unref()\n}\n",
            ),
            (
                "b.go",
                "package b\n\ntype Beta struct{}\nfunc (b *Beta) Helper() {}\n",
            ),
        ],
    );
    assert_edge(&dag, "a.go::a.Run", "a.go::Version.Unref");
    assert_no_certain_edge(&dag, "a.go::a.Run", "b.go::Beta.Helper");
}

/// Ensure `error.Error()` on a value of type `error` is recognized as a builtin method in Go.
#[test]
fn go_error_builtin_method() {
    let dag = build_calls_dag(
        "go_error_builtin_method",
        &[(
            "main.go",
            "package main\n\nfunc helper() {}\n\nfunc run() {\n\thelper()\n\tvar err error\n\t_ = err.Error()\n}\n",
        )],
    );
    assert_edge(&dag, "main.go::main.run", "main.go::main.helper");
    assert_no_certain_edge(&dag, "main.go::main.run", "main.go::Error");
}

/// An element of a Go fixed-size array type takes its element type or none, never inheriting the collection's own methods.
#[test]
fn go_array_element() {
    let dag = build_calls_dag(
        "go_array_element",
        &[(
            "main.go",
            "package main\n\ntype HM [3]struct{}\n\nfunc (HM) Run() {}\n\nfunc helper() {\n\tvar hm HM\n\tvar v = hm[0]\n\tv.Run()\n}\n",
        )],
    );
    assert_no_certain_edge(&dag, "main.helper", "HM.Run");
}

/// A value of `map[K]V` (where `V` is a named type) correctly takes `V` as its type so its methods are called.
#[test]
fn go_map_value() {
    let dag = build_calls_dag(
        "go_map_value",
        &[(
            "lib.go",
            "package main\n\ntype Store struct{}\n\nfunc (Store) Run() {}\n\nfunc run() {\n\tvar byID map[int]Store\n\tvar val = byID[1]\n\tval.Run()\n}\n",
        )],
    );
    assert_edge(&dag, "main.run", "Store.Run");
}

/// Test uncalled function values acting as function references for call arguments, composite literals, assignments, returns, and generic instantiations.
#[test]
fn go_uncalled_function_values() {
    let dag = build_calls_dag(
        "go_uncalled_function_values",
        &[(
            "app.go",
            "package app\n\nimport (\n\t\"runtime\"\n\t\"time\"\n)\n\ntype Counter struct{}\nfunc (c *Counter) Observe() {}\n\ntype Command struct {\n\tArgs func()\n\tObs  func()\n}\nfunc (c *Command) Get() {}\nfunc (c *Command) Cmd() *Command { return c }\n\nfunc NoArgs() {}\nfunc parseNot[T any]() {}\nfunc defaultUsageFunc() {}\nfunc alwaysRetry() {}\nfunc use(c *Command) {}\nfunc defineFunc(name string, fn func()) {}\n\ntype localDirectory struct{}\nfunc (l *localDirectory) Close() {}\n\ntype worker struct {\n\tcounter *Counter\n}\nfunc (w *worker) tick() {}\n\nfunc (w *worker) start(d time.Duration, dir *localDirectory) func() {\n\ttime.AfterFunc(d, w.tick)\n\tdefineFunc(\"Not\", parseNot[int])\n\truntime.SetFinalizer(dir, (*localDirectory).Close)\n\tc := &Command{Args: NoArgs, Obs: w.counter.Observe}\n\tcb := alwaysRetry\n\t_ = cb\n\tget := c.Get\n\t_ = get\n\tcmd := c.Cmd()\n\tuse(cmd)\n\treturn defaultUsageFunc\n}\n",
        )],
    );
    assert_edge(&dag, "worker.start", "worker.tick");
    assert_edge(&dag, "worker.start", "app.parseNot");
    assert_edge(&dag, "worker.start", "localDirectory.Close");
    assert_edge(&dag, "worker.start", "Command.Get");
    assert_edge(&dag, "worker.start", "app.NoArgs");
    assert_edge(&dag, "worker.start", "Counter.Observe");
    assert_edge(&dag, "worker.start", "app.alwaysRetry");
    assert_edge(&dag, "worker.start", "app.defaultUsageFunc");
}

/// A Go method naming a different declared type does not satisfy the interface under structural identity subtyping.
#[test]
fn go_structural_identical() {
    let dag = build_calls_dag(
        "go_structural_identical",
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "a/a.go",
                "package a\n\ntype Span struct{}\n\ntype Getter interface {\n    Span() *Span\n}\n\nfunc Process(g Getter) {\n    g.Span()\n}\n",
            ),
            (
                "b/b.go",
                "package b\n\nimport \"example.com/app/a\"\n\ntype Span struct{}\n\ntype Wrong struct{}\nfunc (Wrong) Span() *Span {\n    return nil\n}\n\ntype Correct struct{}\nfunc (Correct) Span() *a.Span {\n    return nil\n}\n\nfunc Run() {\n    var w Wrong\n    a.Process(w)\n    var c Correct\n    a.Process(c)\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "a.Process", "Getter.Span");
    assert_edge(&dag, "Getter.Span", "Correct.Span");
    assert_no_certain_edge(&dag, "Getter.Span", "Wrong.Span");
}

/// A type reference with several OS-compatible declarations produces possible alternative definition edges rather than certain edges.
#[test]
fn go_type_reference_several_declarations() {
    let dag = build_types_dag(
        "go_type_reference_several_declarations",
        &[
            ("a/value_x.go", "package a\ntype Value struct{}\n"),
            ("a/value_y.go", "package a\ntype Value struct{}\n"),
            (
                "a/use.go",
                "package a\ntype User struct {\n    v Value\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "a/use.go::a.User", "a/value_x.go::a.Value");
    assert_no_certain_edge(&dag, "a/use.go::a.User", "a/value_y.go::a.Value");
}

/// Verifies that method calls through the address of an addressable operand like `(&h.data).Seek()` correctly select from the method set of the operand.
#[test]
fn go_address_receiver_call() {
    let dag = build_calls_dag(
        "go_address_receiver_call",
        &[
            ("go.mod", "module example.com/test\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype Data struct{}\n\nfunc (d *Data) Seek() {}\n\ntype Holder struct {\n    data Data\n}\n\nfunc Run(h Holder) {\n    (&h.data).Seek()\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "main.Run", "Data.Seek");
}

/// Multi-module Go workspaces with nested `go.mod` files (including longer-prefix nested modules
/// and cross-module imports) resolve internal package imports to their module-relative directories.
#[test]
fn go_multi_module_nested_go_mod() {
    let dag = build_calls_dag(
        "go_multi_module_nested_go_mod",
        &[
            ("go.mod", "module example.com/root/v2\n\ngo 1.22\n"),
            (
                "go.work",
                "go 1.22\n\nuse (\n\t.\n\t./submod\n\t./api\n\t./submod/extra\n)\n",
            ),
            (
                "submod/go.mod",
                "module example.com/root/submod/v2\n\ngo 1.22\n",
            ),
            ("api/go.mod", "module example.com/root/api/v2\n\ngo 1.22\n"),
            (
                "submod/extra/go.mod",
                "module example.com/root/submod/v2/extra\n\ngo 1.22\n",
            ),
            (
                "submod/pkg/errutil/err.go",
                "package errutil\n\nfunc New(msg string) error { return nil }\n",
            ),
            (
                "api/store/store.go",
                "package store\n\ntype Store interface {\n\tGet(key string) string\n}\n",
            ),
            (
                "submod/extra/helper/helper.go",
                "package helper\n\nfunc Format(s string) string { return s }\n",
            ),
            (
                "submod/pkg/worker/worker.go",
                "package worker\n\nimport (\n\t\"example.com/root/api/v2/store\"\n\t\"example.com/root/submod/v2/pkg/errutil\"\n\t\"example.com/root/submod/v2/extra/helper\"\n)\n\nfunc Run(s store.Store) error {\n\tv := helper.Format(s.Get(\"k\"))\n\treturn errutil.New(v)\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "submod/pkg/worker/worker.go::worker.Run",
        "submod/pkg/errutil/err.go::errutil.New",
    );
    assert_edge(
        &dag,
        "submod/pkg/worker/worker.go::worker.Run",
        "api/store/store.go::Store.Get",
    );
    assert_edge(
        &dag,
        "submod/pkg/worker/worker.go::worker.Run",
        "submod/extra/helper/helper.go::helper.Format",
    );
    assert_no_certain_edge(
        &dag,
        "submod/pkg/worker/worker.go::worker.Run",
        "ext::example.com/root/submod/v2/pkg/errutil.New",
    );
}

/// Local `replace` directives in `go.work` and `go.mod` map aliased module paths to local
/// workspace directories.
#[test]
fn go_work_local_replace_resolution() {
    let dag = build_calls_dag(
        "go_work_local_replace_resolution",
        &[
            ("go.mod", "module example.com/main\n\ngo 1.22\n"),
            (
                "go.work",
                "go 1.22\n\nuse .\n\nreplace (\n\texample.com/aliased/lib v1.0.0 => ./local/lib\n)\n",
            ),
            (
                "local/lib/util/util.go",
                "package util\n\nfunc Compute() int { return 42 }\n",
            ),
            (
                "cmd/app/main.go",
                "package main\n\nimport \"example.com/aliased/lib/util\"\n\nfunc Entry() int {\n\treturn util.Compute()\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "cmd/app/main.go::main.Entry",
        "local/lib/util/util.go::util.Compute",
    );
}

/// GO-2: under a `go.mod`, `"errors"` and `"net/http"` are the standard library even when
/// the workspace has `errors/` and `net/http/` directories (those are
/// `example.com/m26/errors` and `example.com/m26/net/http`), while the module-prefixed path
/// still reaches the workspace package.
#[test]
fn go_stdlib_import_never_binds_same_named_workspace_dir() {
    let dag = build_calls_dag(
        "go_stdlib_import_never_binds_same_named_workspace_dir",
        &[
            ("go.mod", "module example.com/m26\n\ngo 1.22\n"),
            (
                "app/app.go",
                "package app\n\nimport (\n\t\"errors\"\n\t\"log\"\n\n\twerr \"example.com/m26/errors\"\n)\n\nfunc Run() {\n\tlog.Printf(\"x\")\n\t_ = errors.New(\"x\")\n\t_ = werr.New(\"y\")\n}\n",
            ),
            (
                "app/b.go",
                "package app\n\nimport \"net/http\"\n\nfunc Run2() { http.Get(\"x\") }\n",
            ),
            ("log/log.go", "package log\n\nfunc Printf() {}\n"),
            (
                "errors/e.go",
                "package errors\n\nfunc New(s string) error { return nil }\n",
            ),
            ("net/http/h.go", "package http\n\nfunc Get(u string) {}\n"),
        ],
    );
    uhdiff_test_harness::assert_external_edge(&dag, "app/app.go::app.Run", "errors.New");
    uhdiff_test_harness::assert_external_edge(&dag, "app/app.go::app.Run", "log.Printf");
    uhdiff_test_harness::assert_external_edge(&dag, "app/b.go::app.Run2", "net/http.Get");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app/b.go::app.Run2",
        "net/http/h.go::http.Get",
    );
    // The module-prefixed import is the workspace package.
    assert_edge(&dag, "app/app.go::app.Run", "errors/e.go::errors.New");
}

/// GO-2: in a module-less (GOPATH) tree an import path is the directory path, but the
/// standard library still wins for its own top-level names.
#[test]
fn go_gopath_import_dir_but_stdlib_first() {
    let dag = build_calls_dag(
        "go_gopath_import_dir_but_stdlib_first",
        &[
            (
                "app/app.go",
                "package app\n\nimport (\n\t\"errors\"\n\t\"myproj/util\"\n)\n\nfunc Run() {\n\t_ = errors.New(\"x\")\n\tutil.Do()\n}\n",
            ),
            (
                "errors/e.go",
                "package errors\n\nfunc New(s string) error { return nil }\n",
            ),
            ("myproj/util/u.go", "package util\n\nfunc Do() {}\n"),
        ],
    );
    uhdiff_test_harness::assert_external_edge(&dag, "app/app.go::app.Run", "errors.New");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app/app.go::app.Run",
        "errors/e.go::errors.New",
    );
    assert_edge(&dag, "app/app.go::app.Run", "myproj/util/u.go::util.Do");
}

/// GO-4: Go interface satisfaction needs identical types: `int` is not `*int`, `string` is
/// not `[]string`, `[]any` is not `...any`, `int` is not `map[string]int`. Exactly matching
/// methods still implement the interface.
#[test]
fn go_interface_identical_types_keep_type_constructors() {
    let dag = build_calls_dag(
        "go_interface_identical_types_keep_type_constructors",
        &[
            ("go.mod", "module example.com/h\n\ngo 1.22\n"),
            (
                "h.go",
                "package h\n\ntype Setter interface{ Set(v *int) }\ntype Lister interface{ Names() []string }\ntype Logger interface{ Log(args ...any) }\ntype Counter interface{ Add(m map[string]int) }\n\ntype ValSetter struct{}\n\nfunc (ValSetter) Set(v int) {}\n\ntype PtrSetter struct{}\n\nfunc (PtrSetter) Set(v *int) {}\n\ntype OneName struct{}\n\nfunc (OneName) Names() string { return \"\" }\n\ntype ManyNames struct{}\n\nfunc (ManyNames) Names() []string { return nil }\n\ntype SliceLog struct{}\n\nfunc (SliceLog) Log(args []any) {}\n\ntype VarLog struct{}\n\nfunc (VarLog) Log(args ...any) {}\n\ntype IntAdd struct{}\n\nfunc (IntAdd) Add(m int) {}\n\ntype MapAdd struct{}\n\nfunc (MapAdd) Add(m map[string]int) {}\n\nfunc Use(s Setter, l Lister, g Logger, c Counter) {\n\ts.Set(nil)\n\tl.Names()\n\tg.Log()\n\tc.Add(nil)\n}\n",
            ),
        ],
    );
    for (iface, wrong, right) in [
        ("Setter.Set", "ValSetter.Set", "PtrSetter.Set"),
        ("Lister.Names", "OneName.Names", "ManyNames.Names"),
        ("Logger.Log", "SliceLog.Log", "VarLog.Log"),
        ("Counter.Add", "IntAdd.Add", "MapAdd.Add"),
    ] {
        let from = format!("h.go::{iface}");
        uhdiff_test_harness::assert_no_edge_any_confidence(&dag, &from, &format!("h.go::{wrong}"));
        assert_edge(&dag, &from, &format!("h.go::{right}"));
    }
}

/// RES-11: a bare Go call names a function of its own `package` clause. An external test
/// package (`foo_test`) and a `package main` file share the directory of `package foo`, not
/// its package, and a non-test file never sees a `_test.go` file's functions.
#[test]
fn go_bare_call_scoped_by_package_clause_not_directory() {
    use Confidence;
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "go_bare_call_scoped_by_package_clause_not_directory",
        &registry(),
        &[
            ("go.mod", "module example.com/m\n\ngo 1.21\n"),
            (
                "foo/fixture.go",
                "package foo\n\nfunc newFixture() int { return 1 }\n",
            ),
            (
                "foo/helpers_test.go",
                "package foo_test\n\nfunc newFixture() int { return 2 }\n",
            ),
            (
                "foo/foo_ext_test.go",
                "package foo_test\n\nimport (\n\t\"testing\"\n\t\"example.com/m/foo\"\n)\n\n\
                 func TestRun(t *testing.T) {\n\tnewFixture()\n\tfoo.Run()\n}\n",
            ),
            (
                "foo/main_cmd.go",
                "package main\n\nfunc main() { newFixture() }\n",
            ),
            (
                "foo/foo.go",
                "package foo\n\nfunc setup() int { return 1 }\nfunc Run() int   { return setup() }\n",
            ),
        ],
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "foo/foo_ext_test.go::foo_test.TestRun",
        "foo/helpers_test.go::foo_test.newFixture",
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "foo/foo_ext_test.go::foo_test.TestRun",
        "foo/fixture.go::foo.newFixture",
    );
    assert_edge(
        &dag,
        "foo/foo_ext_test.go::foo_test.TestRun",
        "foo/foo.go::foo.Run",
    );
    for target in [
        "foo/fixture.go::foo.newFixture",
        "foo/helpers_test.go::foo_test.newFixture",
    ] {
        uhdiff_test_harness::assert_no_edge_any_confidence(
            &dag,
            "foo/main_cmd.go::main.main",
            target,
        );
    }
    uhdiff_test_harness::assert_unresolved_call(&dag, "foo/main_cmd.go", "newFixture()");
}

/// RES-2: a parameter whose name matches a workspace package (`store *Unknown`) is a value:
/// `store.Save(2)` is a method on it, never the unimported package's free function.
#[test]
fn go_value_receiver_named_like_package_is_no_package() {
    let dag = build_calls_dag(
        "go_value_receiver_named_like_package_is_no_package",
        &[
            ("go.mod", "module example.com/m\n\ngo 1.21\n"),
            ("store/store.go", "package store\n\nfunc Save(x int) {}\n"),
            (
                "cmd/main.go",
                "package main\n\nfunc run2(store *Unknown) {\n\tstore.Save(2)\n}\n",
            ),
        ],
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "cmd/main.go::main.run2",
        "store/store.go::store.Save",
    );
}

/// PIPE-2 / GO-6: a decorator implementing the interface it wraps forms a real cycle with the
/// interface declaration. The group is named and located by one member (the declaration), and
/// lists every member with its own lines and kind; a change to any member marks it.
#[test]
fn go_decorator_group_is_named_and_located_by_its_declaration() {
    let store = concat!(
        "package store\n",
        "\n",
        "type Store interface {\n",
        "\tGet(key string) string\n",
        "}\n",
        "\n",
        "type Mem struct{}\n",
        "\n",
        "func (Mem) Get(key string) string { return key }\n",
        "\n",
        "type Logged struct{ next Store }\n",
        "\n",
        "func (l Logged) Get(key string) string {\n",
        "\treturn l.next.Get(key)\n",
        "}\n",
        "\n",
        "func Lookup(s Store) string { return s.Get(\"k\") }\n",
    );
    let files = [
        ("go.mod", "module example.com/store\n"),
        ("store.go", store),
    ];
    let dag = build_calls_dag("go_decorator_group_identity", &files);
    let group = uhdiff_test_harness::node(&dag, "scc::store.go::Store.Get");
    assert_eq!(
        (group.file.as_str(), group.start_line, group.end_line),
        ("store.go", 4, 4)
    );
    let spans: Vec<(&str, DagNodeKind, u32, u32)> = group
        .member_spans
        .iter()
        .map(|member| {
            (
                member.id.as_str(),
                member.kind,
                member.start_line,
                member.end_line,
            )
        })
        .collect();
    assert_eq!(
        spans,
        [
            ("store.go::Logged.Get", DagNodeKind::Callable, 13, 15),
            ("store.go::Store.Get", DagNodeKind::Declaration, 4, 4),
        ]
    );
    assert!(
        !dag.nodes
            .iter()
            .any(|node| node.id.ends_with("::Logged.Get")),
        "the decorator must not name the group"
    );
    assert_edge(&dag, "store.go::store.Lookup", "scc::store.go::Store.Get");

    // Editing the decorator's body (line 14) marks the group, whose own range is line 4.
    let patch = concat!(
        "--- a/store.go\n+++ b/store.go\n@@ -14 +14 @@\n",
        "-\treturn l.next.Get(key + \"\")\n+\treturn l.next.Get(key)\n",
    );
    let diffed = uhdiff_test_harness::build_calls_dag_with_diff(
        "go_decorator_group_diff",
        &registry(),
        &files,
        patch,
        false,
    );
    assert_eq!(
        uhdiff_test_harness::changed_ids(&diffed),
        ["scc::store.go::Store.Get"]
    );
}

/// XL-8: a Go package directory named `target` (no build-output evidence) is source code.
#[test]
fn go_package_named_target_is_indexed() {
    let dag = build_calls_dag(
        "go_package_named_target",
        &[
            ("go.mod", "module example.com/app\n"),
            (
                "internal/target/target.go",
                "package target\n\nfunc Resolve() string { return \"x\" }\n",
            ),
            (
                "cmd/main.go",
                "package main\n\nimport \"example.com/app/internal/target\"\n\nfunc main() { target.Resolve() }\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "cmd/main.go::main.main",
        "internal/target/target.go::target.Resolve",
    );
    assert!(
        !dag.edges.iter().any(|edge| edge.to.starts_with("ext::")),
        "the call must not become an external boundary: {:?}",
        dag.edges
    );
}

/// PIPE-11: a self-referential type keeps its self edge in `intra_scc_edges`, and a type group
/// lists every member with its own lines.
#[test]
fn go_self_referential_types_keep_their_edges() {
    let dag = build_types_dag(
        "go_self_referential_types",
        &[
            ("go.mod", "module example.com/m\n"),
            (
                "m.go",
                "package m\n\ntype List struct {\n\tNext *List\n}\n\ntype Node struct {\n\tTree *Tree\n}\n\ntype Tree struct {\n\tRoot *Node\n}\n",
            ),
        ],
    );
    let intra: Vec<(&str, &str)> = dag
        .intra_scc_edges
        .iter()
        .map(|edge| (edge.from.as_str(), edge.to.as_str()))
        .collect();
    assert!(
        intra.contains(&("m.go::m.List", "m.go::m.List")),
        "{intra:?}"
    );
    assert!(
        intra.contains(&("m.go::m.Node", "m.go::m.Tree")),
        "{intra:?}"
    );
    assert!(
        !dag.edges.iter().any(|edge| edge.from == edge.to),
        "self references never reach the condensed edges"
    );
    let group = uhdiff_test_harness::node(&dag, "type_scc::m.go::m.Node");
    let spans: Vec<(&str, u32, u32)> = group
        .member_spans
        .iter()
        .map(|member| (member.id.as_str(), member.start_line, member.end_line))
        .collect();
    assert_eq!(spans, [("m.go::m.Node", 7, 9), ("m.go::m.Tree", 11, 13)]);
}

/// Returns the dispatch, confidence and lines of the edge `from -> to`, if any.
fn edge_of(dag: &Dag, from: &str, to: &str) -> Option<(DispatchKind, Confidence, Vec<u32>)> {
    dag.edges
        .iter()
        .find(|edge| edge.from == from && edge.to == to)
        .map(|edge| (edge.dispatch, edge.confidence, edge.call_lines.clone()))
}

/// RES-1 / GO-1: a package-level `var` initializer's calls and function references belong to
/// the file's synthetic `module_init` node, spanning only those declarations; a bare call of
/// a function named like the initializer never reaches it.
#[test]
fn go_package_var_initializer_calls_belong_to_module_init() {
    let files = [
        ("go.mod", "module example.com/app\n\ngo 1.22\n"),
        (
            "app/main.go",
            concat!(
                "package app\n",
                "\n",
                "func newClient() int { return 1 }\n",
                "func serve() error { return nil }\n",
                "\n",
                "var client = newClient()\n",
                "var handler = serve\n",
                "var plain = 3\n",
                "\n",
                "func module_init() {}\n",
                "func run() { module_init() }\n",
            ),
        ),
    ];
    let dag = build_calls_dag(
        "go_package_var_initializer_calls_belong_to_module_init",
        &files,
    );
    let init = uhdiff_test_harness::node(&dag, "app/main.go::app.module-init");
    assert!(init.is_initializer, "{init:?}");
    assert_eq!((init.start_line, init.end_line), (6, 7));
    assert_edge(
        &dag,
        "app/main.go::app.module-init",
        "app/main.go::app.newClient",
    );
    assert_eq!(
        edge_of(
            &dag,
            "app/main.go::app.module-init",
            "app/main.go::app.serve"
        )
        .map(|(dispatch, _, lines)| (dispatch, lines)),
        Some((DispatchKind::FunctionRef, vec![7]))
    );
    // The user's own `module_init` is an ordinary function; the synthetic one is never
    // reached by name.
    assert_edge(&dag, "app/main.go::app.run", "app/main.go::app.module_init");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app/main.go::app.run",
        "app/main.go::app.module-init",
    );
    let audit = uhdiff_test_harness::audit_calls(
        "go_package_var_initializer_calls_belong_to_module_init",
        &registry(),
        &files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// A file whose package-level declarations call nothing gets no initializer node.
#[test]
fn go_plain_package_vars_make_no_module_init() {
    let dag = build_calls_dag(
        "go_plain_package_vars_make_no_module_init",
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "app/main.go",
                "package app\n\nvar plain = 3\nconst name = \"x\"\n\nfunc run() {}\n",
            ),
        ],
    );
    assert!(
        !dag.nodes.iter().any(|node| node.is_initializer),
        "{:?}",
        dag.nodes
    );
}

/// GO-7: `clock.Now()` where package `clock` declares `var Now = realNow` runs `realNow`,
/// possibly (a package-level function value may be reassigned); a package value bound to
/// nothing in the workspace stays unresolved.
#[test]
fn go_qualified_call_through_package_function_variable() {
    let dag = build_calls_dag(
        "go_qualified_call_through_package_function_variable",
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "clock/clock.go",
                "package clock\n\nfunc realNow() int { return 0 }\n\nvar Now = realNow\n\nvar Count = 3\n",
            ),
            (
                "app/app.go",
                "package app\n\nimport \"example.com/app/clock\"\n\nfunc Run() int {\n\tclock.Count()\n\treturn clock.Now()\n}\n",
            ),
        ],
    );
    assert_eq!(
        edge_of(&dag, "app/app.go::app.Run", "clock/clock.go::clock.realNow"),
        Some((DispatchKind::Direct, Confidence::Possible, vec![7]))
    );
    uhdiff_test_harness::assert_unresolved_call(&dag, "app/app.go", "clock.Count()");
}

/// RES-13: a function named as a value (`RunE: runRoot`) is a `function_ref` edge at the
/// naming line, not a `direct` call; a call through the stored value is the call.
#[test]
fn go_function_value_reference_is_a_function_ref_edge() {
    let dag = build_calls_dag(
        "go_function_value_reference_is_a_function_ref_edge",
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "app/app.go",
                concat!(
                    "package app\n",
                    "\n",
                    "type Cmd struct{ RunE func() error }\n",
                    "\n",
                    "func runRoot() error { return nil }\n",
                    "\n",
                    "func Build() *Cmd {\n",
                    "\treturn &Cmd{RunE: runRoot}\n",
                    "}\n",
                    "\n",
                    "func Pick() error {\n",
                    "\th := runRoot\n",
                    "\treturn h()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_eq!(
        edge_of(&dag, "app/app.go::app.Build", "app/app.go::app.runRoot")
            .map(|(dispatch, _, lines)| (dispatch, lines)),
        Some((DispatchKind::FunctionRef, vec![8]))
    );
    let pick: Vec<_> = dag
        .edges
        .iter()
        .filter(|edge| edge.from == "app/app.go::app.Pick" && edge.to == "app/app.go::app.runRoot")
        .map(|edge| (edge.dispatch, edge.call_lines.clone()))
        .collect();
    assert!(pick.contains(&(DispatchKind::Direct, vec![13])), "{pick:?}");
}

/// The `Error` method of Go's builtin `error` is the language's own: accounted for as a
/// builtin call on a builtin receiver, never dropped and never unresolved; a method missing
/// on a workspace receiver is reported.
#[test]
fn go_error_method_is_a_named_suppression_and_missing_methods_are_unresolved() {
    let files = [
        ("go.mod", "module example.com/app\n\ngo 1.22\n"),
        (
            "app/app.go",
            "package app\n\ntype T struct{}\n\nfunc Use(err error, t T) string {\n\tt.Missing()\n\treturn err.Error()\n}\n",
        ),
    ];
    let audit = uhdiff_test_harness::audit_calls(
        "go_error_method_is_a_named_suppression_and_missing_methods_are_unresolved",
        &registry(),
        &files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
    assert_eq!(audit.unresolved_total(), 1, "{audit:?}");
}

/// RES-8 / GO-9: an external boundary names the package, type and method it calls
/// (`ext::net/http.Client.Get`), keeps a package function apart (`ext::net/http.Get`), names a
/// method promoted from an embedded external type by that type, and a chain on an external
/// result or field by the type the library gives it.
#[test]
fn go_external_ids_name_package_type_and_method() {
    let dag = build_calls_dag(
        "go_external_ids_name_package_type_and_method",
        &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                concat!(
                    "package main\n\n",
                    "import (\n\t\"net/http\"\n\t\"sync\"\n)\n\n",
                    "type S struct{ mu sync.RWMutex }\n",
                    "type E struct{ sync.RWMutex }\n\n",
                    "type wrapWriter struct {\n\thttp.ResponseWriter\n\tstatus int\n}\n\n",
                    "func (w *wrapWriter) contentType() string {\n\treturn w.Header().Get(\"Content-Type\")\n}\n\n",
                    "func fetch(c *http.Client, r *http.Request, s *S, e *E) {\n",
                    "\tr.Header.Get(\"Accept\")\n",
                    "\tc.Get(\"http://x\")\n",
                    "\thttp.Get(\"http://y\")\n",
                    "\ts.mu.RLock()\n",
                    "\te.RLock()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "main.go::main.fetch", "ext::net/http.Client.Get");
    assert_edge(&dag, "main.go::main.fetch", "ext::net/http.Get");
    // The field `Request.Header` is an `http.Header`: its method is named by that type, not
    // by the access path `Request.Header.Get`.
    assert_edge(&dag, "main.go::main.fetch", "ext::net/http.Header.Get");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "main.go::main.fetch",
        "ext::net/http.Request.Header.Get",
    );
    assert_edge(&dag, "main.go::main.fetch", "ext::sync.RWMutex.RLock");
    // `Header()` returns an `http.Header`, so the chain's next call is that type's method.
    assert_edge(
        &dag,
        "main.go::wrapWriter.contentType",
        "ext::net/http.Header.Get",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "main.go::main.fetch",
        "ext::sync.RLock",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "main.go::wrapWriter.contentType",
        "ext::net/http.Get",
    );
}

/// GO-5: a chain split over lines (`New().\n\tWith("a")`) keeps its type, as on one line.
#[test]
fn go_multiline_chain_binding_keeps_its_type() {
    let dag = build_calls_dag(
        "go_multiline_chain_binding_keeps_its_type",
        &[
            ("go.mod", "module example.com/ml\n\ngo 1.22\n"),
            (
                "p.go",
                concat!(
                    "package p\n\n",
                    "type Router struct{}\n",
                    "type Other struct{}\n\n",
                    "func New() Router { return Router{} }\n",
                    "func (r Router) With(name string) Router { return r }\n",
                    "func (r Router) Handler() {}\n",
                    "func (o Other) Handler() {}\n\n",
                    "func MultiLine() {\n",
                    "\tr := New(). // first\n",
                    "\t\tWith(\"a\").\n",
                    "\t\tWith(\"b\")\n",
                    "\tr.Handler()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "p.go::p.MultiLine", "p.go::Router.Handler");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "p.go::p.MultiLine",
        "p.go::Other.Handler",
    );
}

/// RES-10: an `any` receiver types nothing, so a call on it never reaches a workspace method.
#[test]
fn go_any_receiver_is_unknown() {
    let dag = build_calls_dag(
        "go_any_receiver_is_unknown",
        &[
            ("go.mod", "module example.com/a\n\ngo 1.22\n"),
            (
                "a.go",
                "package a\n\ntype Sink struct{}\n\nfunc (s Sink) Flush() {}\n\nfunc f(c any) {\n\tc.(Sink).Flush()\n\tc.Flush()\n}\n\nfunc g(c Sink) {\n\tc.Flush()\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "a.go::a.g", "a.go::Sink.Flush");
    assert_no_certain_edge(&dag, "a.go::a.f", "ext::any.Flush");
    uhdiff_test_harness::assert_unresolved_call(&dag, "a.go", "c.Flush()");
}

/// GO-3: every local declaration shadows same-named package functions, typed or not:
/// untyped constants (`name := "x"`, `var n = 10`, `const c = 1`), `for`/`if`/`switch`
/// initializers, comma-ok results, type-switch aliases in every case and variadic
/// parameters of function literals. Passing them as values reaches no function.
#[test]
fn go_untyped_locals_shadow_package_functions() {
    let files = [
        ("go.mod", "module example.com/j\n\ngo 1.22\n"),
        (
            "j.go",
            concat!(
                "package j\n",
                "\n",
                "func name() string { return \"pkg\" }\n",
                "func count() int   { return 0 }\n",
                "func limit() int   { return 0 }\n",
                "func ok() bool     { return true }\n",
                "func step() int    { return 0 }\n",
                "func flag() int    { return 0 }\n",
                "func found() bool  { return true }\n",
                "func w() int       { return 0 }\n",
                "func rest() int    { return 0 }\n",
                "func c() int       { return 0 }\n",
                "func use(xs ...any) {}\n",
                "\n",
                "func Report(m map[string]int, v any) {\n",
                "\tname := \"local\"\n",
                "\tcount := 0\n",
                "\tvar limit = 10\n",
                "\tok := true\n",
                "\tconst c = 1\n",
                "\tuse(name, count, limit, ok, c)\n",
                "\tfor step := 0; step < 3; step++ {\n",
                "\t\tuse(step)\n",
                "\t}\n",
                "\tif flag := 1; flag > 0 {\n",
                "\t\tuse(flag)\n",
                "\t}\n",
                "\t_, found := m[\"k\"]\n",
                "\tuse(found)\n",
                "\tswitch w := v.(type) {\n",
                "\tcase int, string:\n",
                "\t\tuse(w)\n",
                "\tdefault:\n",
                "\t\tuse(w)\n",
                "\t}\n",
                "\tf := func(rest ...int) { use(rest) }\n",
                "\tf()\n",
                "}\n",
                "\n",
                "func After() { use(step) }\n",
            ),
        ),
    ];
    let dag = build_calls_dag("go_untyped_locals_shadow_package_functions", &files);
    for function in [
        "name", "count", "limit", "ok", "c", "step", "flag", "found", "w", "rest",
    ] {
        uhdiff_test_harness::assert_no_edge_any_confidence(
            &dag,
            "j.go::j.Report",
            &format!("j.go::j.{function}"),
        );
    }
    assert_edge(&dag, "j.go::j.Report", "j.go::j.use");
    // The `for` clause's `step` ends with its loop: a later function naming `step` means
    // the package function.
    assert_edge(&dag, "j.go::j.After", "j.go::j.step");
}

/// GO-8: a method expression called directly passes the receiver as its first argument,
/// so `Point.Scale(p, 2)` and `(*Point).Reset(&p)` reach the methods.
#[test]
fn go_method_expression_calls_count_the_receiver_argument() {
    let dag = build_calls_dag(
        "go_method_expression_calls_count_the_receiver_argument",
        &[
            ("go.mod", "module example.com/me\n\ngo 1.22\n"),
            (
                "me.go",
                concat!(
                    "package me\n",
                    "\n",
                    "type Point struct{ X int }\n",
                    "\n",
                    "func (p Point) Scale(k int) Point { return p }\n",
                    "func (p *Point) Reset()           {}\n",
                    "\n",
                    "func Use() {\n",
                    "\tp := Point{}\n",
                    "\tPoint.Scale(p, 2)\n",
                    "\t(*Point).Reset(&p)\n",
                    "\tp.Scale(1, 2)\n",
                    "}\n",
                ),
            ),
            (
                "other.go",
                "package me\n\nfunc Other(p Point) { Point.Scale(p, 3) }\n",
            ),
        ],
    );
    assert_edge(&dag, "me.go::me.Use", "me.go::Point.Scale");
    assert_edge(&dag, "me.go::me.Use", "me.go::Point.Reset");
    assert_edge(&dag, "other.go::me.Other", "me.go::Point.Scale");
    // A method value call keeps its count: `p.Scale(1, 2)` passes one argument too many.
    uhdiff_test_harness::assert_unresolved_reason(
        &dag,
        "me.go",
        "p.Scale()",
        "no overload accepts the argument count",
    );
}

/// RES-13 follow-up: a function-valued local reassigned in a branch (`h := a; if fast { h =
/// b }; h()`) reaches both functions, each only possibly; a reassignment of a local that
/// holds no function binds nothing new.
#[test]
fn go_reassigned_function_value_reaches_every_assignment() {
    let dag = build_calls_dag(
        "go_reassigned_function_value_reaches_every_assignment",
        &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "m.go",
                concat!(
                    "package m\n",
                    "\n",
                    "func a() {}\n",
                    "func b() {}\n",
                    "\n",
                    "func pick(fast bool) {\n",
                    "\th := a\n",
                    "\tif fast {\n",
                    "\t\th = b\n",
                    "\t}\n",
                    "\th()\n",
                    "}\n",
                ),
            ),
        ],
    );
    let direct: Vec<_> = dag
        .edges
        .iter()
        .filter(|edge| edge.from == "m.go::m.pick" && edge.dispatch == DispatchKind::Direct)
        .map(|edge| (edge.to.as_str(), edge.confidence, edge.call_lines.clone()))
        .collect();
    assert!(
        direct.contains(&("m.go::m.a", Confidence::Possible, vec![11]))
            && direct.contains(&("m.go::m.b", Confidence::Possible, vec![11])),
        "{direct:?}"
    );
}

/// GO-1: the locals of a function literal stored in a package-level variable belong to the
/// file's `module_init`, which owns the literal's calls; they never become package-level
/// values that shadow functions for the rest of the package.
#[test]
fn go_package_literal_locals_stay_in_the_literal() {
    let dag = build_calls_dag(
        "go_package_literal_locals_stay_in_the_literal",
        &[
            ("go.mod", "module example.com/cmd\n\ngo 1.22\n"),
            (
                "root.go",
                concat!(
                    "package cmd\n",
                    "\n",
                    "type Command struct{ Run func(args []string) }\n",
                    "\n",
                    "var rootCmd = &Command{\n",
                    "\tRun: func(args []string) {\n",
                    "\t\tserve := \"shadowed\"\n",
                    "\t\tlog(serve)\n",
                    "\t},\n",
                    "}\n",
                    "\n",
                    "func log(v any) {}\n",
                ),
            ),
            (
                "serve.go",
                concat!(
                    "package cmd\n",
                    "\n",
                    "func serve() {}\n",
                    "func handler() {}\n",
                    "\n",
                    "func Start(register func(func())) { register(serve) }\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "root.go::cmd.module-init", "root.go::cmd.log");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "root.go::cmd.module-init",
        "serve.go::cmd.serve",
    );
    // `serve` in another function of the package is still the package function.
    assert_edge(&dag, "serve.go::cmd.Start", "serve.go::cmd.serve");
}

/// Several `init` functions in one package (and one file) are each a node with its calls.
#[test]
fn go_every_init_function_is_a_node() {
    let dag = build_calls_dag(
        "go_every_init_function_is_a_node",
        &[
            ("go.mod", "module example.com/i\n\ngo 1.22\n"),
            (
                "a.go",
                "package i\n\nfunc setupA() {}\nfunc setupB() {}\n\nfunc init() { setupA() }\n\nfunc init() { setupB() }\n",
            ),
            ("b.go", "package i\n\nfunc init() { setupA() }\n"),
        ],
    );
    assert_edge(&dag, "a.go::i.init#6", "a.go::i.setupA");
    assert_edge(&dag, "a.go::i.init#8", "a.go::i.setupB");
    assert_edge(&dag, "b.go::i.init", "a.go::i.setupA");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a.go::i.init#6", "a.go::i.setupB");
}

/// GO-10: files the go tool never builds into their package are no alternative definitions:
/// a `//go:build ignore` file (its functions are visible only to itself) and a `_`-prefixed
/// file (not part of the workspace at all).
#[test]
fn go_ignored_files_are_no_alternative_definitions() {
    let dag = build_calls_dag(
        "go_ignored_files_are_no_alternative_definitions",
        &[
            ("go.mod", "module example.com/ig\n\ngo 1.22\n"),
            ("pkg/p.go", "package pkg\n\nfunc Run() { helper() }\n"),
            ("pkg/h.go", "package pkg\n\nfunc helper() {}\n"),
            (
                "pkg/gen.go",
                "//go:build ignore\n\npackage pkg\n\nfunc helper() {}\n\nfunc gen() { helper() }\n",
            ),
            (
                "pkg/legacy.go",
                "// +build ignore\n\npackage pkg\n\nfunc helper() {}\n",
            ),
            ("pkg/_scratch.go", "package pkg\n\nfunc helper() {}\n"),
        ],
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "pkg/p.go::pkg.Run",
        "pkg/h.go::pkg.helper",
        Confidence::Certain,
    );
    for other in ["pkg/gen.go", "pkg/legacy.go", "pkg/_scratch.go"] {
        uhdiff_test_harness::assert_no_edge_any_confidence(
            &dag,
            "pkg/p.go::pkg.Run",
            &format!("{other}::pkg.helper"),
        );
    }
    // The ignored program's own calls still resolve inside it.
    assert_edge(&dag, "pkg/gen.go::pkg.gen", "pkg/gen.go::pkg.helper");
    assert!(
        !dag.nodes.iter().any(|node| node.id.contains("_scratch.go")),
        "a `_`-prefixed file is not part of the package"
    );
}

/// `any` is an alias of `interface{}`: a method taking or returning one implements an
/// interface method spelling the other, and still nothing of a different shape.
#[test]
fn go_any_and_empty_interface_are_identical_types() {
    let dag = build_calls_dag(
        "go_any_and_empty_interface_are_identical_types",
        &[
            ("go.mod", "module example.com/a\n\ngo 1.22\n"),
            (
                "a.go",
                concat!(
                    "package a\n",
                    "\n",
                    "type Logger interface{ Log(v any) interface{} }\n",
                    "type Old interface{ Put(v interface{}, w []interface {}) any }\n",
                    "\n",
                    "type L struct{}\n",
                    "\n",
                    "func (L) Log(v interface{}) any { return v }\n",
                    "func (L) Put(v any, w []any) interface{} { return v }\n",
                    "\n",
                    "type Wrong struct{}\n",
                    "\n",
                    "func (Wrong) Log(v *any) interface{} { return v }\n",
                    "\n",
                    "func Use(l Logger, o Old) { l.Log(1); o.Put(1, nil) }\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "a.go::Logger.Log", "a.go::L.Log");
    assert_edge(&dag, "a.go::Old.Put", "a.go::L.Put");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a.go::Logger.Log", "a.go::Wrong.Log");
}

/// XL-9: a cgo call (`C.c_add()`) is an external boundary of the pseudo-package `C`, which is
/// C code (the preamble's, or a linked library's), never Go's standard library.
#[test]
fn go_cgo_calls_are_no_stdlib_boundary() {
    let dag = build_calls_dag(
        "go_cgo_calls_are_no_stdlib_boundary",
        &[
            ("go.mod", "module example.com/c\n\ngo 1.22\n"),
            (
                "cgo.go",
                "package c\n\n/*\nint c_add(int a, int b);\n*/\nimport \"C\"\n\nimport \"fmt\"\n\nfunc Run() int { fmt.Println(); return int(C.c_add(1, 2)) }\n",
            ),
        ],
    );
    uhdiff_test_harness::assert_external_edge(&dag, "cgo.go::c.Run", "C.c_add");
    let kind_of = |id: &str| {
        dag.external_boundaries
            .iter()
            .find(|boundary| boundary.id == id)
            .map(|boundary| boundary.kind)
    };
    assert_eq!(kind_of("ext::C.c_add"), Some(ExternalKind::Dependency));
    assert_eq!(kind_of("ext::fmt.Println"), Some(ExternalKind::Stdlib));
}

/// Calls through locals holding a method value (`g := p.Scale; g(2)`) or a method expression
/// (`f := Point.Scale; f(p, 3)`, whose receiver is the first argument) reach the method; one
/// holding a member the core cannot follow (`run := ext.Run`) is an unresolved call through
/// the value, never the same-named package function the local shadows.
#[test]
fn go_calls_through_method_values_reach_the_method() {
    let dag = build_calls_dag(
        "go_calls_through_method_values_reach_the_method",
        &[
            ("go.mod", "module example.com/mv\n\ngo 1.22\n"),
            (
                "mv.go",
                concat!(
                    "package mv\n",
                    "\n",
                    "type Point struct{ X int }\n",
                    "\n",
                    "func (p Point) Scale(k int) Point { return p }\n",
                    "func (p *Point) Reset()           {}\n",
                    "\n",
                    "func run() {}\n",
                    "\n",
                    "func Values(p Point) {\n",
                    "\tg := p.Scale\n",
                    "\tg(2)\n",
                    "}\n",
                    "\n",
                    "func Expressions(p Point) {\n",
                    "\tf := Point.Scale\n",
                    "\tf(p, 3)\n",
                    "\tr := (*Point).Reset\n",
                    "\tr(&p)\n",
                    "}\n",
                    "\n",
                    "func Opaque(ext interface{ Run() }) {\n",
                    "\trun := ext.Run\n",
                    "\trun()\n",
                    "}\n",
                ),
            ),
        ],
    );
    let direct_lines = |from: &str, to: &str| {
        dag.edges
            .iter()
            .filter(|edge| {
                edge.from == from && edge.to == to && edge.dispatch == DispatchKind::Direct
            })
            .flat_map(|edge| edge.call_lines.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(direct_lines("mv.go::mv.Values", "mv.go::Point.Scale"), [12]);
    assert_eq!(
        direct_lines("mv.go::mv.Expressions", "mv.go::Point.Scale"),
        [17]
    );
    assert_eq!(
        direct_lines("mv.go::mv.Expressions", "mv.go::Point.Reset"),
        [19]
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "mv.go::mv.Opaque", "mv.go::mv.run");
    uhdiff_test_harness::assert_unresolved_reason(
        &dag,
        "mv.go",
        "run()",
        "call through a function-typed value",
    );
}

/// A local bound to a function literal returns what the literal declares: `h := serve(t)`
/// after `serve := func(t *T) *Header { .. }` is a `*Header`, so `h.Get()` resolves.
#[test]
fn go_call_of_local_closure_has_its_declared_result() {
    let dag = build_calls_dag(
        "go_call_of_local_closure_has_its_declared_result",
        &[
            ("go.mod", "module example.com/cl\n\ngo 1.22\n"),
            (
                "cl.go",
                concat!(
                    "package cl\n",
                    "\n",
                    "type Header struct{}\n",
                    "\n",
                    "func (h *Header) Get(k string) string { return k }\n",
                    "\n",
                    "func Test(n int) {\n",
                    "\tserve := func(n int, opts ...string) (out *Header) { return &Header{} }\n",
                    "\th := serve(n)\n",
                    "\th.Get(\"x\")\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "cl.go::cl.Test", "cl.go::Header.Get");
}

/// GO-9: a chain through a standard-library method whose result the library fixes stays
/// typed: `w.Header().Get(..)` on an embedded or declared `http.ResponseWriter` and on a
/// local bound from `w.Header()` all reach `ext::net/http.Header.Get`, and
/// `r.Context().Value(..)` reaches `ext::context.Context.Value`.
#[test]
fn go_stdlib_results_keep_external_chains_typed() {
    let dag = build_calls_dag(
        "go_stdlib_results_keep_external_chains_typed",
        &[
            ("go.mod", "module example.com/ee\n\ngo 1.22\n"),
            (
                "w.go",
                concat!(
                    "package ee\n",
                    "\n",
                    "import \"net/http\"\n",
                    "\n",
                    "type wrapWriter struct {\n",
                    "\thttp.ResponseWriter\n",
                    "}\n",
                    "\n",
                    "func (w *wrapWriter) contentType() string {\n",
                    "\treturn w.Header().Get(\"Content-Type\")\n",
                    "}\n",
                    "\n",
                    "func direct(rw http.ResponseWriter, r *http.Request) {\n",
                    "\trw.Header().Get(\"A\")\n",
                    "\th := rw.Header()\n",
                    "\th.Set(\"B\", \"c\")\n",
                    "\tr.Context().Value(\"k\")\n",
                    "}\n",
                ),
            ),
        ],
    );
    for from in ["w.go::wrapWriter.contentType", "w.go::ee.direct"] {
        uhdiff_test_harness::assert_external_edge(&dag, from, "net/http.Header.Get");
        uhdiff_test_harness::assert_no_edge_any_confidence(
            &dag,
            from,
            "ext::net/http.ResponseWriter.Header.Get",
        );
    }
    uhdiff_test_harness::assert_external_edge(&dag, "w.go::ee.direct", "net/http.Header.Set");
    uhdiff_test_harness::assert_external_edge(&dag, "w.go::ee.direct", "context.Context.Value");
}

/// A method on the result of an external call is named by the type the stdlib table gives
/// that result (`os.Stdout.Stat()` -> `io/fs.FileInfo`), even in another package; when no
/// table types it (a third-party module), the call is unresolved with its own reason, never
/// a boundary built from the access path (`ext::example.com/lib.Make.Run`).
#[test]
fn go_method_on_untyped_external_result_is_unresolved() {
    let dag = build_calls_dag(
        "go_method_on_untyped_external_result_is_unresolved",
        &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                concat!(
                    "package main\n\n",
                    "import (\n\t\"os\"\n\n\t\"example.com/lib\"\n)\n\n",
                    "func run() {\n",
                    "\tinfo, _ := os.Stdout.Stat()\n",
                    "\tinfo.Name()\n",
                    "\tlib.Make().Run()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "main.go::main.run", "ext::io/fs.FileInfo.Name");
    assert_edge(&dag, "main.go::main.run", "ext::example.com/lib.Make");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "main.go::main.run",
        "ext::example.com/lib.Make.Run",
    );
    // No workspace source could type what `lib.Make()` returns: `Run()` is a step of an
    // opaque external chain headed at that call, not an unresolved call.
    uhdiff_test_harness::assert_opaque_chain(
        &dag,
        "main.go",
        "lib.Make().Run()",
        "ext::example.com/lib.Make",
        ExternalKind::Dependency,
    );
    assert_eq!(dag.stats.unresolved, 0, "{:?}", dag.unresolved_internal);
}

/// Sources of [`go_opaque_external_chains_are_not_unresolved`] and
/// [`go_workspace_types_passing_through_external_code_get_possible_edges`].
const OPAQUE_CHAIN_SOURCES: &[(&str, &str)] = &[
    ("go.mod", "module example.com/m\n\ngo 1.22\n"),
    (
        "codecs.go",
        "package main\n\nimport \"example.com/lib\"\n\nvar codecs = lib.NewCodecFactory()\n",
    ),
    (
        "main.go",
        concat!(
            "package main\n\n",
            "import (\n\t\"os\"\n\n\t\"example.com/lib\"\n\t\"github.com/samber/lo\"\n",
            "\t\"github.com/stretchr/testify/mock\"\n)\n\n",
            "type Pet struct{}\n\n",
            "func (p *Pet) Feed() {}\n\n",
            "type Repo struct{ mock.Mock }\n\n",
            "func run(r *Repo, p *Pet, xs []*Pet, rdb *lib.Client) {\n", // 17
            "\tcodecs.UniversalDecoder().Decode()\n",                    // 18
            "\tr.On(\"Find\", p).Return(p).Once()\n",                    // 19
            "\tlo.ToPtr(p).Feed()\n",                                    // 20
            "\tlo.Filter(xs, nil)[0].Feed()\n",                          // 21
            "\tc := lib.Make()\n",                                       // 22
            "\tc.Wrap(p).Feed()\n",                                      // 23
            "\trdb.Get(1).Result()\n",                                   // 24
            "\tos.Stdout.Fd()\n",                                        // 25
            "}\n\n",
            "func untyped(x any, dyn lib.Any) {\n", // 28
            "\ty := x\n",
            "\ty.Feed()\n",                          // 30
            "\tlib.Wrap(dyn.Value).Get(0).Feed()\n", // 31
            "}\n",
        ),
    ),
];

/// A method call on a value third-party code produced is a step of an opaque external chain,
/// with the same outcome whether the value is a call result, a local, a package variable
/// declared in another file, or the result of an element accessor (`Get`). A workspace
/// reason (an untyped value) stays an unresolved call.
#[test]
fn go_opaque_external_chains_are_not_unresolved() {
    use uhdiff_test_harness::{
        assert_no_opaque_chain, assert_opaque_chain, assert_unresolved_reason,
    };

    let dag = build_calls_dag(
        "go_opaque_external_chains_are_not_unresolved",
        OPAQUE_CHAIN_SOURCES,
    );
    for (expression, head) in [
        (
            "codecs.UniversalDecoder().Decode()",
            "ext::example.com/lib.NewCodecFactory",
        ),
        (
            "r.On(\"Find\", p).Return(p).Once()",
            "ext::github.com/stretchr/testify/mock.Mock.On",
        ),
        ("c.Wrap()", "ext::example.com/lib.Make"),
        ("rdb.Get(1).Result()", "ext::example.com/lib.Client.Get"),
        ("lib.Wrap(dyn.Value).Get()", "ext::example.com/lib.Wrap"),
    ] {
        assert_opaque_chain(&dag, "main.go", expression, head, ExternalKind::Dependency);
    }
    // The chain's head keeps its boundary edge.
    assert_edge(&dag, "main.go::main.run", "ext::example.com/lib.Client.Get");
    assert_edge(
        &dag,
        "codecs.go::main.module-init",
        "ext::example.com/lib.NewCodecFactory",
    );
    // An untyped workspace value is the workspace's own gap.
    assert_unresolved_reason(&dag, "main.go", "y.Feed()", "unknown receiver type");
    assert_no_opaque_chain(&dag, "main.go", "y.Feed()");
    // So is an element taken out of an external value an untyped value flowed into.
    assert_unresolved_reason(&dag, "main.go", ".Get(0).Feed()", "unknown receiver type");
    assert_no_opaque_chain(&dag, "main.go", ".Get(0).Feed()");
    assert_eq!(dag.stats.unresolved, 2, "{:?}", dag.unresolved_internal);
}

/// A workspace type passed into third-party code (`lo.ToPtr(p)`, `lo.Filter(xs, nil)[0]`,
/// `c.Wrap(p)`) whose method is called on what came back gets a possible
/// `external-passthrough` edge; a mock's fluent chain gets none.
#[test]
fn go_workspace_types_passing_through_external_code_get_possible_edges() {
    use uhdiff_test_harness::{PossibleReason, assert_possible_edge};

    let dag = build_calls_dag(
        "go_workspace_types_passing_through_external_code_get_possible_edges",
        OPAQUE_CHAIN_SOURCES,
    );
    assert_possible_edge(
        &dag,
        "main.go::main.run",
        "main.go::Pet.Feed",
        PossibleReason::ExternalPassthrough,
    );
    assert_no_certain_edge(&dag, "main.go::main.run", "main.go::Pet.Feed");
    let lines = dag
        .edges
        .iter()
        .find(|edge| edge.from.ends_with("main.run") && edge.to.ends_with("Pet.Feed"))
        .map(|edge| edge.call_lines.clone());
    assert_eq!(lines, Some(vec![20, 21, 23]), "{:?}", dag.edges);
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "main.go::main.untyped",
        "main.go::Pet.Feed",
    );
}

/// The lines of the `dispatch` edge `from -> to`, if there is one.
fn edge_lines(dag: &Dag, from: &str, to: &str, dispatch: DispatchKind) -> Option<Vec<u32>> {
    dag.edges
        .iter()
        .find(|edge| edge.from == from && edge.to == to && edge.dispatch == dispatch)
        .map(|edge| edge.call_lines.clone())
}

/// Access-path boundary ids (and a wrong-package one) the GO3-1 fixture must never produce.
const ACCESS_PATH_IDS: [(&str, &str); 13] = [
    ("main.go::main.handle", "ext::net/http.Request.Header.Get"),
    ("main.go::main.handle", "ext::net/http.Header.Clone.Get"),
    ("main.go::main.handle", "ext::net/http.Request.URL.Query"),
    (
        "main.go::main.handle",
        "ext::net/http.Request.URL.Query.Get",
    ),
    ("main.go::main.handle", "ext::net/http.Request.Body.Close"),
    ("main.go::main.handle", "ext::net/http.Response.Body.Close"),
    ("main.go::main.handle", "ext::net/http.DefaultClient.Do"),
    ("main.go::main.files", "ext::os.Stdout.Write"),
    ("main.go::main.files", "ext::os.Stdout.Stat"),
    ("main.go::main.files", "ext::errors.Unwrap.Error"),
    ("main.go::main.files", "ext::os.File.Error"),
    (
        "main.go::main.files",
        "ext::net/http/httptest.ResponseRecorder.Body.String",
    ),
    ("main.go::main.files", "ext::text/template.Template.Funcs"),
];

/// GO3-1: a chain through a standard-library field, package variable or method result is
/// typed by the table of what the library declares, so every boundary names a real member of
/// a real type (`ext::net/url.Values.Get`, `ext::io.ReadCloser.Close`, `ext::os.File.Write`),
/// never an access path (`ext::net/http.Request.URL.Query.Get`, `ext::os.Stdout.Write`). One
/// method has one id however it is reached. A call's second result is not its first
/// (`f, err := os.CreateTemp(..)`: `err.Error()` is no `os.File` method), and `error.Error`
/// is the builtin interface's, counted, not a boundary.
#[test]
fn go3_stdlib_fields_vars_and_results_name_real_members() {
    let files = [
        ("go.mod", "module example.com/m\n\ngo 1.22\n"),
        (
            "main.go",
            concat!(
                "package main\n\n",
                "import (\n\t\"errors\"\n\t\"html/template\"\n\t\"net/http\"\n",
                "\t\"net/http/httptest\"\n\t\"os\"\n)\n\n",
                "func handle(w http.ResponseWriter, r *http.Request) {\n",
                "\tr.Header.Get(\"a\")\n",
                "\tw.Header().Get(\"b\")\n",
                "\tr.Header.Clone().Get(\"c\")\n",
                "\tr.URL.Query().Get(\"q\")\n",
                "\tr.Body.Close()\n",
                "\tresp, _ := http.DefaultClient.Do(r)\n",
                "\tresp.Body.Close()\n",
                "\tresp.Header.Get(\"d\")\n",
                "}\n\n",
                "func files(err error) {\n",
                "\tos.Stdout.Write(nil)\n",
                "\tos.Stdout.Stat()\n",
                "\terrors.Unwrap(err).Error()\n",
                "\tf, ferr := os.CreateTemp(\"\", \"x\")\n",
                "\tferr.Error()\n",
                "\tf.Close()\n",
                "\trec := httptest.NewRecorder()\n",
                "\trec.Body.String()\n",
                "\ttemplate.New(\"t\").Funcs(nil).Parse(\"\")\n",
                "}\n",
            ),
        ),
    ];
    let dag = build_calls_dag(
        "go3_stdlib_fields_vars_and_results_name_real_members",
        &files,
    );
    let handle = "main.go::main.handle";
    let header_get: Vec<&str> = dag
        .edges
        .iter()
        .filter(|edge| {
            edge.from == handle && edge.to.ends_with(".Get") && edge.to.contains("Header")
        })
        .map(|edge| edge.to.as_str())
        .collect();
    assert_eq!(
        header_get,
        ["ext::net/http.Header.Get"],
        "one id for Header.Get"
    );
    assert_edge(&dag, handle, "ext::net/http.Header.Clone");
    assert_edge(&dag, handle, "ext::net/url.URL.Query");
    assert_edge(&dag, handle, "ext::net/url.Values.Get");
    assert_edge(&dag, handle, "ext::io.ReadCloser.Close");
    assert_edge(&dag, handle, "ext::net/http.Client.Do");
    let files_fn = "main.go::main.files";
    assert_edge(&dag, files_fn, "ext::os.File.Write");
    assert_edge(&dag, files_fn, "ext::os.File.Stat");
    assert_edge(&dag, files_fn, "ext::os.File.Close");
    assert_edge(&dag, files_fn, "ext::errors.Unwrap");
    assert_edge(&dag, files_fn, "ext::bytes.Buffer.String");
    assert_edge(&dag, files_fn, "ext::html/template.Template.Funcs");
    assert_edge(&dag, files_fn, "ext::html/template.Template.Parse");
    for (from, wrong) in ACCESS_PATH_IDS {
        uhdiff_test_harness::assert_no_edge_any_confidence(&dag, from, wrong);
    }
    let audit = uhdiff_test_harness::audit_calls(
        "go3_stdlib_fields_vars_and_results_name_real_members",
        &registry(),
        &files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
    // `errors.Unwrap(err).Error()` and `ferr.Error()`: both receivers are typed `error`.
    uhdiff_test_harness::assert_suppressed(
        &audit,
        uhdiff_test_harness::Suppression::BuiltinOnBuiltinReceiver,
        2,
    );
    assert!(
        !dag.unresolved_internal
            .iter()
            .any(|call| call.expression.contains("Error")),
        "{:?}",
        dag.unresolved_internal
    );
}

/// GO3-4: a conversion to a named type of another package runs no code, so it is no call:
/// a standard-library type the tables list (`http.HandlerFunc(f)`, `time.Duration(n)`) and a
/// third-party name the file writes in a type position (`pflag.NormalizedName`). The function
/// a conversion wraps keeps its reference edge. An unknown third-party `lib.Make(x)` stays a
/// call.
#[test]
fn go3_conversions_to_package_types_are_not_calls() {
    let dag = build_calls_dag(
        "go3_conversions_to_package_types_are_not_calls",
        &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                concat!(
                    "package main\n\n",
                    "import (\n\t\"net/http\"\n\t\"time\"\n\n",
                    "\t\"example.com/lib\"\n\t\"github.com/spf13/pflag\"\n)\n\n",
                    "func myHandler(w http.ResponseWriter, r *http.Request) {}\n\n",
                    "func normalize(name string) pflag.NormalizedName {\n",
                    "\treturn pflag.NormalizedName(name)\n",
                    "}\n\n",
                    "func run(n int) {\n",
                    "\thttp.Handle(\"/x\", http.HandlerFunc(myHandler))\n",
                    "\t_ = time.Duration(n)\n",
                    "\tlib.Make(n)\n",
                    "}\n",
                ),
            ),
        ],
    );
    let run = "main.go::main.run";
    assert_edge(&dag, run, "ext::net/http.Handle");
    assert_edge(&dag, run, "ext::example.com/lib.Make");
    assert!(
        edge_lines(
            &dag,
            run,
            "main.go::main.myHandler",
            DispatchKind::FunctionRef
        )
        .is_some(),
        "the converted function keeps its reference"
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, run, "ext::net/http.HandlerFunc");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, run, "ext::time.Duration");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "main.go::main.normalize",
        "ext::github.com/spf13/pflag.NormalizedName",
    );
}

/// GO3-2: Go type identity sees through aliases: `type ID = string` is `string`, `byte` is
/// `uint8` and `rune` is `int32`, so an implementer spelling them differently satisfies the
/// interface. A defined type (`type Code string`) is a type of its own and does not.
#[test]
fn go3_interface_satisfaction_expands_aliases() {
    let dag = build_calls_dag(
        "go3_interface_satisfaction_expands_aliases",
        &[
            ("go.mod", "module example.com/al\n\ngo 1.22\n"),
            (
                "al.go",
                concat!(
                    "package al\n\n",
                    "type ID = string\n",
                    "type Bytes = []byte\n",
                    "type Code string\n\n",
                    "type Store interface {\n",
                    "\tGet(id ID) string\n",
                    "\tPut(b Bytes) error\n",
                    "\tRaw(b []uint8) rune\n",
                    "}\n\n",
                    "type Coder interface{ Code() Code }\n\n",
                    "type Mem struct{}\n\n",
                    "func (Mem) Get(id string) string { return id }\n",
                    "func (Mem) Put(b []byte) error  { return nil }\n",
                    "func (Mem) Raw(b []byte) int32  { return 0 }\n",
                    "func (Mem) Code() string        { return \"\" }\n\n",
                    "func Use(s Store, c Coder) {\n",
                    "\ts.Get(\"x\")\n",
                    "\tc.Code()\n",
                    "}\n",
                ),
            ),
        ],
    );
    for method in ["Get", "Put", "Raw"] {
        let lines = edge_lines(
            &dag,
            &format!("al.go::Store.{method}"),
            &format!("al.go::Mem.{method}"),
            DispatchKind::Override,
        );
        assert!(lines.is_some(), "Store.{method} -> Mem.{method} override");
    }
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "al.go::Coder.Code",
        "al.go::Mem.Code",
    );
}

/// GO3-3: a function-valued local declared again in an inner block (`h := b`) is a new
/// variable: a call there reaches only it, certainly, and the outer one is untouched. A
/// method value reassigned in a branch (`m := t.M; if c { m = t.N }`) may hold either.
#[test]
fn go3_function_values_follow_block_scope() {
    let dag = build_calls_dag(
        "go3_function_values_follow_block_scope",
        &[
            ("go.mod", "module example.com/fv\n\ngo 1.22\n"),
            (
                "f.go",
                concat!(
                    "package fv\n\n",
                    "func a() {}\n",
                    "func b() {}\n\n",
                    "type T struct{}\n\n",
                    "func (T) M() {}\n",
                    "func (T) N() {}\n\n",
                    "func Inner(cond bool) {\n",
                    "\th := a\n",
                    "\tif cond {\n",
                    "\t\th := b\n",
                    "\t\th()\n",
                    "\t}\n",
                    "}\n\n",
                    "func Outer(cond bool) {\n",
                    "\th := a\n",
                    "\tif cond {\n",
                    "\t\th := b\n",
                    "\t\t_ = h\n",
                    "\t}\n",
                    "\th()\n",
                    "}\n\n",
                    "func MethodVals(t T, cond bool) {\n",
                    "\tm := t.M\n",
                    "\tif cond {\n",
                    "\t\tm = t.N\n",
                    "\t}\n",
                    "\tm()\n",
                    "}\n",
                ),
            ),
        ],
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "f.go::fv.Inner",
        "f.go::fv.b",
        Confidence::Certain,
    );
    assert_eq!(
        edge_lines(&dag, "f.go::fv.Inner", "f.go::fv.a", DispatchKind::Direct),
        None,
        "the inner call never runs the outer h"
    );
    assert_eq!(
        edge_lines(
            &dag,
            "f.go::fv.Outer",
            "f.go::fv.a",
            DispatchKind::FunctionRef
        ),
        Some(vec![20]),
        "`_ = h` in the block reads the inner h"
    );
    assert_eq!(
        edge_lines(
            &dag,
            "f.go::fv.Outer",
            "f.go::fv.b",
            DispatchKind::FunctionRef
        ),
        Some(vec![22, 23])
    );
    assert_eq!(
        edge_lines(&dag, "f.go::fv.Outer", "f.go::fv.a", DispatchKind::Direct),
        Some(vec![25])
    );
    for method in ["f.go::T.M", "f.go::T.N"] {
        let call = dag.edges.iter().find(|edge| {
            edge.from == "f.go::fv.MethodVals"
                && edge.to == method
                && edge.dispatch == DispatchKind::Direct
        });
        assert_eq!(
            call.map(|edge| edge.confidence),
            Some(Confidence::Possible),
            "m() may run {method}"
        );
    }
}

/// GO3-5: a package-level function variable reassigned in a function (`init`, a test) may
/// hold either value wherever it is called. Reassigning a variable that does not hold a
/// function adds nothing.
#[test]
fn go3_package_function_variable_reassigned_in_init() {
    let dag = build_calls_dag(
        "go3_package_function_variable_reassigned_in_init",
        &[
            ("go.mod", "module example.com/p\n\ngo 1.22\n"),
            (
                "p.go",
                concat!(
                    "package p\n\n",
                    "func a() {}\n",
                    "func c() {}\n\n",
                    "var handler = a\n",
                    "var limit = 1\n\n",
                    "func init() {\n",
                    "\thandler = c\n",
                    "\tlimit = 2\n",
                    "}\n\n",
                    "func Pkg() { handler() }\n",
                ),
            ),
        ],
    );
    for target in ["p.go::p.a", "p.go::p.c"] {
        uhdiff_test_harness::assert_edge_confidence(
            &dag,
            "p.go::p.Pkg",
            target,
            Confidence::Possible,
        );
    }
}

/// GO3-7: the go tool builds no file below a `testdata` directory or a directory whose name
/// starts with `_` or `.`: such files contribute no nodes. A `//go:build ignore` program is
/// still one (its own one-file package).
#[test]
fn go3_ignored_directories_contribute_no_nodes() {
    let dag = build_calls_dag(
        "go3_ignored_directories_contribute_no_nodes",
        &[
            ("go.mod", "module example.com/l\n\ngo 1.22\n"),
            (
                "pkg/h.go",
                "package pkg\n\nfunc helper() {}\n\nfunc Run() { helper() }\n",
            ),
            ("pkg/testdata/h.go", "package pkg\n\nfunc helper() {}\n"),
            ("pkg/_old/h.go", "package pkg\n\nfunc helper() {}\n"),
            ("pkg/.hidden/h.go", "package pkg\n\nfunc helper() {}\n"),
            (
                "pkg/gen.go",
                "//go:build ignore\n\npackage main\n\nfunc gen() {}\n",
            ),
        ],
    );
    let ids: Vec<&str> = dag.nodes.iter().map(|node| node.id.as_str()).collect();
    assert!(ids.contains(&"pkg/h.go::pkg.helper"), "{ids:?}");
    assert!(ids.contains(&"pkg/gen.go::main.gen"), "{ids:?}");
    for dir in ["testdata", "_old", ".hidden"] {
        assert!(
            !ids.iter().any(|id| id.contains(&format!("/{dir}/"))),
            "{dir}: {ids:?}"
        );
    }
}

/// Whether `dag` records an unresolved call in `file` whose expression contains `expression`.
fn has_unresolved(dag: &Dag, file: &str, expression: &str) -> bool {
    dag.unresolved_internal
        .iter()
        .any(|call| call.file.ends_with(file) && call.expression.contains(expression))
}

/// GO4-R1: a conversion `pkg.T(x)` is no call, but its value has the type `pkg.T`: a method
/// called on it (directly, through a local, or after arithmetic on the defined type) reaches
/// that type's method. Holds for the standard library, a third-party type the file writes as
/// a type, and a workspace package's type.
#[test]
fn go4_conversions_type_their_values() {
    let dag = build_calls_dag(
        "go4_conversions_type_their_values",
        &[
            ("go.mod", "module example.com/ct\n\ngo 1.22\n"),
            (
                "mypkg/id.go",
                "package mypkg\n\ntype ID int\n\nfunc (i ID) String() string { return \"\" }\n",
            ),
            (
                "c.go",
                concat!(
                    "package ct\n\n",
                    "import (\n",
                    "\t\"net/http\"\n",
                    "\t\"time\"\n\n",
                    "\t\"example.com/ct/mypkg\"\n",
                    "\t\"github.com/spf13/pflag\"\n",
                    ")\n\n",
                    "func h(w http.ResponseWriter, r *http.Request) {}\n\n",
                    "func norm(s string) pflag.NormalizedName { return pflag.NormalizedName(s) }\n\n",
                    "func ids() mypkg.ID { return 0 }\n\n",
                    "func Use(n int, s string) {\n",
                    "\thf := http.HandlerFunc(h)\n",
                    "\thf.ServeHTTP(nil, nil)\n",
                    "\ttime.Duration(n).Seconds()\n",
                    "\thttp.Header(nil).Get(\"x\")\n",
                    "\tvar d = time.Duration(n) * time.Second\n",
                    "\td.String()\n",
                    "\tmypkg.ID(n).String()\n",
                    "\tpflag.NormalizedName(s).Len()\n",
                    "}\n",
                ),
            ),
        ],
    );
    let from = "c.go::ct.Use";
    for id in [
        "ext::net/http.HandlerFunc.ServeHTTP",
        "ext::time.Duration.Seconds",
        "ext::net/http.Header.Get",
        "ext::time.Duration.String",
        "ext::github.com/spf13/pflag.NormalizedName.Len",
    ] {
        assert_edge(&dag, from, id);
    }
    assert_edge(&dag, from, "mypkg/id.go::ID.String");
    // The function converted is referenced, the conversions are no calls.
    assert_edge(&dag, from, "c.go::ct.h");
    for conversion in [
        "ext::net/http.HandlerFunc",
        "ext::time.Duration",
        "ext::net/http.Header",
        "ext::github.com/spf13/pflag.NormalizedName",
        "ext::example.com/ct/mypkg.ID",
    ] {
        uhdiff_test_harness::assert_no_edge_any_confidence(&dag, from, conversion);
    }
    for expression in ["ServeHTTP", "Seconds", "Get", "String", "Len"] {
        assert!(
            !has_unresolved(&dag, "c.go", expression),
            "{expression}: {:?}",
            dag.unresolved_internal
        );
    }
}

/// GO4-1: a closure captures the variable, not its value, so a call through it inside a func
/// literal may run any value assigned to the variable later; a call in a loop body sees what
/// the previous iteration assigned. Straight-line code before an assignment does not.
#[test]
fn go4_closures_and_loops_see_later_assignments() {
    let dag = build_calls_dag(
        "go4_closures_and_loops_see_later_assignments",
        &[
            ("go.mod", "module example.com/fv\n\ngo 1.22\n"),
            (
                "f.go",
                concat!(
                    "package fv\n\n",
                    "func a() {}\n",
                    "func b() {}\n",
                    "func c() {}\n\n",
                    "func ClosureLater() {\n",
                    "\th := a\n",
                    "\tf := func() { h() }\n",
                    "\th = b\n",
                    "\tf()\n",
                    "}\n\n",
                    "func Loop(xs []int) {\n",
                    "\th := a\n",
                    "\tfor range xs {\n",
                    "\t\th()\n",
                    "\t\th = b\n",
                    "\t}\n",
                    "}\n\n",
                    "func Before() {\n",
                    "\th := a\n",
                    "\tg := func() { h() }\n",
                    "\th()\n",
                    "\th = c\n",
                    "\tg()\n",
                    "}\n\n",
                    "func Deferred() {\n",
                    "\th := a\n",
                    "\tdefer h()\n",
                    "\th = b\n",
                    "\t_ = h\n",
                    "}\n",
                ),
            ),
        ],
    );
    for caller in ["f.go::fv.ClosureLater", "f.go::fv.Loop"] {
        for target in ["f.go::fv.a", "f.go::fv.b"] {
            uhdiff_test_harness::assert_edge_confidence(&dag, caller, target, Confidence::Possible);
        }
    }
    // The closure in `Before` may run `c`; the straight `h()` before `h = c` runs `a` only.
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "f.go::fv.Before",
        "f.go::fv.c",
        Confidence::Possible,
    );
    let before_lines: Vec<u32> = dag
        .edges
        .iter()
        .filter(|edge| {
            edge.from == "f.go::fv.Before"
                && edge.to == "f.go::fv.c"
                && edge.dispatch == DispatchKind::Direct
        })
        .flat_map(|edge| edge.call_lines.clone())
        .collect();
    assert_eq!(before_lines, vec![24], "{before_lines:?}");
    // `defer h()` evaluates `h` at the defer statement.
    assert_edge(&dag, "f.go::fv.Deferred", "f.go::fv.a");
    let deferred_b = dag.edges.iter().any(|edge| {
        edge.from == "f.go::fv.Deferred"
            && edge.to == "f.go::fv.b"
            && edge.dispatch == DispatchKind::Direct
    });
    assert!(!deferred_b, "defer h() runs a only");
}

/// GO4-2: the last result of a standard-library call whose results the table lists is an
/// `error`, also with three results (`os.Pipe`, `Request.FormFile`) or one (`os.Remove`), so
/// `err.Error()` is the builtin method; a `(T, bool)` second result is not.
#[test]
fn go4_last_error_results_are_errors() {
    let audit = uhdiff_test_harness::audit_calls(
        "go4_last_error_results_are_errors",
        &registry(),
        &[
            ("go.mod", "module example.com/sl\n\ngo 1.22\n"),
            (
                "s.go",
                concat!(
                    "package sl\n\n",
                    "import (\n",
                    "\t\"crypto/tls\"\n",
                    "\t\"net\"\n",
                    "\t\"net/http\"\n",
                    "\t\"os\"\n",
                    ")\n\n",
                    "func Slots(req *http.Request) {\n",
                    "\tr, w, err := os.Pipe()\n",
                    "\tr.Close()\n",
                    "\tw.Close()\n",
                    "\terr.Error()\n",
                    "\t_, hdr, err2 := req.FormFile(\"f\")\n",
                    "\thdr.Open()\n",
                    "\terr2.Error()\n",
                    "\tconn, err3 := tls.Dial(\"tcp\", \"x\", nil)\n",
                    "\tconn.Close()\n",
                    "\terr3.Error()\n",
                    "\thost, port, err4 := net.SplitHostPort(\"h:1\")\n",
                    "\t_, _ = host, port\n",
                    "\terr4.Error()\n",
                    "\terr5 := os.Remove(\"x\")\n",
                    "\terr5.Error()\n",
                    "}\n",
                ),
            ),
        ],
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
    let dag = build_calls_dag(
        "go4_last_error_results_are_errors_dag",
        &[
            ("go.mod", "module example.com/sl\n\ngo 1.22\n"),
            (
                "s.go",
                concat!(
                    "package sl\n\n",
                    "import (\n",
                    "\t\"crypto/tls\"\n",
                    "\t\"net\"\n",
                    "\t\"net/http\"\n",
                    "\t\"os\"\n",
                    ")\n\n",
                    "func Slots(req *http.Request) {\n",
                    "\tr, w, err := os.Pipe()\n",
                    "\tr.Close()\n",
                    "\tw.Close()\n",
                    "\terr.Error()\n",
                    "\t_, hdr, err2 := req.FormFile(\"f\")\n",
                    "\thdr.Open()\n",
                    "\terr2.Error()\n",
                    "\tconn, err3 := tls.Dial(\"tcp\", \"x\", nil)\n",
                    "\tconn.Close()\n",
                    "\terr3.Error()\n",
                    "\thost, port, err4 := net.SplitHostPort(\"h:1\")\n",
                    "\t_, _ = host, port\n",
                    "\terr4.Error()\n",
                    "\terr5 := os.Remove(\"x\")\n",
                    "\terr5.Error()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert!(
        !has_unresolved(&dag, "s.go", "Error"),
        "{:?}",
        dag.unresolved_internal
    );
    for id in [
        "ext::os.File.Close",
        "ext::mime/multipart.FileHeader.Open",
        "ext::crypto/tls.Conn.Close",
    ] {
        assert_edge(&dag, "s.go::sl.Slots", id);
    }
    for wrong in ["ext::os.File.Error", "ext::crypto/tls.Conn.Error"] {
        uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "s.go::sl.Slots", wrong);
    }
}

/// GO4-3: a package of the workspace's own module is never an external dependency, even when
/// it is not indexed (below `testdata/`, which the go tool builds only when imported).
#[test]
fn go4_module_local_packages_are_never_external() {
    let dag = build_calls_dag(
        "go4_module_local_packages_are_never_external",
        &[
            ("go.mod", "module example.com/lay\n\ngo 1.22\n"),
            (
                "internal/testdata/t.go",
                "package testdata\n\nfunc Fixture() {}\n",
            ),
            (
                "cmd/main.go",
                concat!(
                    "package main\n\n",
                    "import \"example.com/lay/internal/testdata\"\n\n",
                    "func main() { testdata.Fixture() }\n",
                ),
            ),
        ],
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "cmd/main.go::main.main",
        "ext::example.com/lay/internal/testdata.Fixture",
    );
    uhdiff_test_harness::assert_unresolved_reason(
        &dag,
        "cmd/main.go",
        "testdata.Fixture",
        "package of the workspace module not indexed: internal/testdata/",
    );
}

/// GO4-4: a conversion to any exported type of a listed standard-library package is no call.
#[test]
fn go4_stdlib_type_conversions_are_no_calls() {
    let dag = build_calls_dag(
        "go4_stdlib_type_conversions_are_no_calls",
        &[
            ("go.mod", "module example.com/cm\n\ngo 1.22\n"),
            (
                "c.go",
                concat!(
                    "package cm\n\n",
                    "import (\n",
                    "\t\"database/sql/driver\"\n",
                    "\t\"encoding/xml\"\n",
                    "\t\"go/token\"\n",
                    "\t\"strings\"\n",
                    ")\n\n",
                    "func Use(b []byte, v any) {\n",
                    "\t_ = xml.CharData(b)\n",
                    "\t_ = token.Pos(1)\n",
                    "\t_ = driver.Value(v)\n",
                    "\t_ = strings.ToUpper(\"x\")\n",
                    "}\n",
                ),
            ),
        ],
    );
    for conversion in [
        "ext::encoding/xml.CharData",
        "ext::go/token.Pos",
        "ext::database/sql/driver.Value",
    ] {
        uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "c.go::cm.Use", conversion);
    }
    assert_edge(&dag, "c.go::cm.Use", "ext::strings.ToUpper");
}

/// A function literal stored in a package-level variable is a function of the variable's
/// name: a call of the variable reaches it, from another file too, and the literal's calls are
/// its own, not the package initializer's. Reassigned, the variable may hold either value.
#[test]
fn go4_package_level_function_literals_are_callables() {
    let dag = build_calls_dag(
        "go4_package_level_function_literals_are_callables",
        &[
            ("go.mod", "module example.com/pl\n\ngo 1.22\n"),
            (
                "vars.go",
                concat!(
                    "package pl\n\n",
                    "import \"time\"\n\n",
                    "var noResync = func() time.Duration { return helper() }\n\n",
                    "var swapped = func() {}\n\n",
                    "var conf = load()\n\n",
                    "func helper() time.Duration { return 0 }\n",
                    "func load() int { return 0 }\n",
                    "func other() {}\n\n",
                    "func init() { swapped = other }\n",
                ),
            ),
            (
                "use.go",
                concat!(
                    "package pl\n\n",
                    "func Use() {\n",
                    "\tnoResync().Seconds()\n",
                    "\tswapped()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "use.go::pl.Use", "vars.go::pl.noResync");
    assert_edge(&dag, "use.go::pl.Use", "ext::time.Duration.Seconds");
    assert_edge(&dag, "vars.go::pl.noResync", "vars.go::pl.helper");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "vars.go::pl.module-init",
        "vars.go::pl.helper",
    );
    assert_edge(&dag, "vars.go::pl.module-init", "vars.go::pl.load");
    for target in ["vars.go::pl.swapped", "vars.go::pl.other"] {
        uhdiff_test_harness::assert_edge_confidence(
            &dag,
            "use.go::pl.Use",
            target,
            Confidence::Possible,
        );
    }
    assert!(
        !has_unresolved(&dag, "use.go", "noResync"),
        "{:?}",
        dag.unresolved_internal
    );
}

/// A package-level variable of a function type, or bound to a function, types a call of it by
/// that function's result, from another file of the package too.
#[test]
fn go4_package_function_variables_type_their_calls() {
    let dag = build_calls_dag(
        "go4_package_function_variables_type_their_calls",
        &[
            ("go.mod", "module example.com/p3\n\ngo 1.22\n"),
            (
                "lib/lib.go",
                concat!(
                    "package lib\n\n",
                    "type Thing struct{}\n\n",
                    "func (t *Thing) Run() {}\n\n",
                    "func NewThing() *Thing { return &Thing{} }\n",
                ),
            ),
            (
                "app/vars.go",
                concat!(
                    "package app\n\n",
                    "import \"example.com/p3/lib\"\n\n",
                    "var Make func() *lib.Thing\n",
                    "var Make2 = lib.NewThing\n",
                ),
            ),
            (
                "app/app.go",
                concat!(
                    "package app\n\n",
                    "func Use() {\n",
                    "\tMake().Run()\n",
                    "\tMake2().Run()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "app/app.go::app.Use", "lib/lib.go::Thing.Run");
    assert!(
        !has_unresolved(&dag, "app/app.go", "Run"),
        "{:?}",
        dag.unresolved_internal
    );
}

/// A standard-library alias type has one boundary id: `os.FileInfo` is `io/fs.FileInfo`, and
/// its methods' results are typed alike. A method called on an interface value is named by
/// the value's static type (`io.ReadCloser.Close`), whichever interface it embeds declares it.
#[test]
fn go4_stdlib_alias_types_have_one_id() {
    let dag = build_calls_dag(
        "go4_stdlib_alias_types_have_one_id",
        &[
            ("go.mod", "module example.com/al\n\ngo 1.22\n"),
            (
                "a.go",
                concat!(
                    "package al\n\n",
                    "import (\n",
                    "\t\"io\"\n",
                    "\t\"io/fs\"\n",
                    "\t\"os\"\n",
                    ")\n\n",
                    "func Use(fi os.FileInfo, fi2 fs.FileInfo, rc io.ReadCloser) {\n",
                    "\tfi.Mode()\n",
                    "\tfi2.Mode()\n",
                    "\tfi.ModTime().Unix()\n",
                    "\trc.Close()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "a.go::al.Use", "ext::io/fs.FileInfo.Mode");
    assert_edge(&dag, "a.go::al.Use", "ext::time.Time.Unix");
    assert_edge(&dag, "a.go::al.Use", "ext::io.ReadCloser.Close");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "a.go::al.Use",
        "ext::os.FileInfo.Mode",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "a.go::al.Use",
        "ext::io.Closer.Close",
    );
}

/// Carried-over probes: generic instantiation and generic methods, a constraint's method,
/// method expressions and values as references, promotion through a pointer embedded field
/// and an embedded interface, and function literals and functions passed to library calls.
#[test]
fn go4_generics_embedding_and_callbacks() {
    let dag = build_calls_dag(
        "go4_generics_embedding_and_callbacks",
        &[
            ("go.mod", "module example.com/p3\n\ngo 1.22\n"),
            (
                "lib/lib.go",
                concat!(
                    "package lib\n\n",
                    "type Stack[T any] struct{ items []T }\n\n",
                    "func (s *Stack[T]) Push(v T) {}\n\n",
                    "type Dict[K comparable, V any] struct{}\n\n",
                    "func (d *Dict[K, V]) Get(k K) V { var z V; return z }\n\n",
                    "func Map[K comparable, V any]() *Dict[K, V] { return &Dict[K, V]{} }\n\n",
                    "func Ident[T any](x T) T { return x }\n\n",
                    "type User struct{}\n\n",
                    "func (u *User) Name() string { return \"\" }\n",
                ),
            ),
            (
                "app/app.go",
                concat!(
                    "package app\n\n",
                    "import (\n",
                    "\t\"net/http\"\n",
                    "\t\"sync\"\n",
                    "\t\"testing\"\n\n",
                    "\t\"example.com/p3/lib\"\n",
                    "\t\"golang.org/x/sync/errgroup\"\n",
                    ")\n\n",
                    "type Shape interface{ Area() float64 }\n\n",
                    "type Sq struct{}\n\n",
                    "func (Sq) Area() float64 { return 1 }\n\n",
                    "func Total[T Shape](s T) float64 { return s.Area() }\n\n",
                    "type Base struct{}\n\n",
                    "func (b *Base) Hello() {}\n\n",
                    "type Wrap struct {\n",
                    "\t*Base\n",
                    "\tShape\n",
                    "}\n\n",
                    "func helper() {}\n\n",
                    "func handler(w http.ResponseWriter, r *http.Request) {}\n\n",
                    "func Use(w Wrap) {\n",
                    "\tvar st lib.Stack[int]\n",
                    "\tst.Push(1)\n",
                    "\tm := lib.Map[string, *lib.User]()\n",
                    "\tm.Get(\"k\").Name()\n",
                    "\tlib.Ident[*lib.User](nil).Name()\n",
                    "\tf := Sq.Area\n",
                    "\t_ = f\n",
                    "\tg := w.Hello\n",
                    "\t_ = g\n",
                    "\tw.Hello()\n",
                    "\tw.Area()\n",
                    "\tvar once sync.Once\n",
                    "\tonce.Do(helper)\n",
                    "\thttp.HandleFunc(\"/\", handler)\n",
                    "\tvar eg errgroup.Group\n",
                    "\teg.Go(func() error { helper(); return nil })\n",
                    "}\n\n",
                    "func TestX(t *testing.T) {\n",
                    "\tt.Run(\"x\", func(t *testing.T) { helper() })\n",
                    "}\n",
                ),
            ),
        ],
    );
    let from = "app/app.go::app.Use";
    for target in [
        "lib/lib.go::Stack.Push",
        "lib/lib.go::Dict.Get",
        "lib/lib.go::User.Name",
        "lib/lib.go::lib.Ident",
        "lib/lib.go::lib.Map",
        "app/app.go::Base.Hello",
        "app/app.go::Shape.Area",
        "app/app.go::app.helper",
    ] {
        assert_edge(&dag, from, target);
    }
    let references = |to: &str| {
        dag.edges.iter().any(|edge| {
            edge.from == from && edge.to == to && edge.dispatch == DispatchKind::FunctionRef
        })
    };
    for target in [
        "app/app.go::Sq.Area",
        "app/app.go::Base.Hello",
        "app/app.go::app.helper",
        "app/app.go::app.handler",
    ] {
        assert!(references(target), "no function_ref to {target}");
    }
    // A constraint's method dispatches like an interface's.
    assert_edge(&dag, "app/app.go::app.Total", "app/app.go::Shape.Area");
    assert_edge(&dag, "app/app.go::Shape.Area", "app/app.go::Sq.Area");
    // A literal passed to `t.Run` is the test's code.
    assert_edge(&dag, "app/app.go::app.TestX", "app/app.go::app.helper");
}

const GO5_2_FLOW_SOURCE: &str = concat!(
    "package flow\n\n",
    "func a() {}\n",
    "func b() {}\n",
    "func c() {}\n\n",
    "func StraightLine() {\n",
    "\th := a\n",
    "\th()\n",
    "\th = b\n",
    "\th()\n",
    "\th = c\n",
    "\th()\n",
    "}\n\n",
    "func TwoLater() {\n",
    "\th := a\n",
    "\tf := func() { h() }\n",
    "\th = b\n",
    "\th = c\n",
    "\tf()\n",
    "}\n\n",
    "func LoopClosureLater(xs []int) {\n",
    "\th := a\n",
    "\tvar fs []func()\n",
    "\tfor range xs {\n",
    "\t\tfs = append(fs, func() { h() })\n",
    "\t\th = b\n",
    "\t}\n",
    "\th = c\n",
    "\tfor _, f := range fs {\n",
    "\t\tf()\n",
    "\t}\n",
    "}\n\n",
    "func IfUnknownJoin(cond bool) {\n",
    "\tvar h func()\n",
    "\tif cond {\n",
    "\t\th = a\n",
    "\t}\n",
    "\th()\n",
    "}\n\n",
    "func LabeledBreakAndFallthrough(cond bool) {\n",
    "\tvar h func()\n",
    "\tswitch {\n",
    "\tcase cond:\n",
    "\t\th = a\n",
    "\t\tfallthrough\n",
    "\tdefault:\n",
    "\t\th = b\n",
    "\t}\n",
    "\th()\n",
    "\th2 := a\n",
    "outer:\n",
    "\tfor {\n",
    "\t\tfor {\n",
    "\t\t\th2 = b\n",
    "\t\t\tbreak outer\n",
    "\t\t}\n",
    "\t\th2 = c\n",
    "\t}\n",
    "\th2()\n",
    "}\n\n",
    "func GotoUnion(cond bool) {\n",
    "\th := a\n",
    "\th()\n",
    "\tif cond {\n",
    "\t\tgoto done\n",
    "\t}\n",
    "\th = b\n",
    "done:\n",
    "\th()\n",
    "}\n\n",
    "func ShadowedInBlock(cond bool) {\n",
    "\th := a\n",
    "\tif cond {\n",
    "\t\th := b\n",
    "\t\th()\n",
    "\t}\n",
    "\th()\n",
    "}\n\n",
    "func DeferEvaluatedEarly() {\n",
    "\th := a\n",
    "\tdefer h()\n",
    "\th = b\n",
    "\t_ = h\n",
    "}\n",
);

/// GO5-2: per-callable reaching-assignments flow handles strong updates, closure captures of
/// later reassignments, loop closures, conditional unknown joins, labeled break and
/// fallthrough, goto union, block shadowing, and defer evaluation at the defer statement.
#[test]
fn go5_2_reaching_assignments_flow() {
    let dag = build_calls_dag(
        "go5_2_reaching_assignments_flow",
        &[
            ("go.mod", "module example.com/flow\n\ngo 1.22\n"),
            ("f.go", GO5_2_FLOW_SOURCE),
        ],
    );

    let direct_lines = |from: &str, to: &str| {
        dag.edges
            .iter()
            .filter(|edge| {
                edge.from == from && edge.to == to && edge.dispatch == DispatchKind::Direct
            })
            .flat_map(|edge| edge.call_lines.clone())
            .collect::<Vec<_>>()
    };

    assert_eq!(direct_lines("f.go::flow.StraightLine", "f.go::flow.a"), [9]);
    assert_eq!(
        direct_lines("f.go::flow.StraightLine", "f.go::flow.b"),
        [11]
    );
    assert_eq!(
        direct_lines("f.go::flow.StraightLine", "f.go::flow.c"),
        [13]
    );
    for target in ["f.go::flow.a", "f.go::flow.b", "f.go::flow.c"] {
        uhdiff_test_harness::assert_edge_confidence(
            &dag,
            "f.go::flow.StraightLine",
            target,
            Confidence::Certain,
        );
        uhdiff_test_harness::assert_edge_confidence(
            &dag,
            "f.go::flow.TwoLater",
            target,
            Confidence::Possible,
        );
        uhdiff_test_harness::assert_edge_confidence(
            &dag,
            "f.go::flow.LoopClosureLater",
            target,
            Confidence::Possible,
        );
    }

    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "f.go::flow.IfUnknownJoin",
        "f.go::flow.a",
        Confidence::Possible,
    );

    assert_eq!(
        direct_lines("f.go::flow.LabeledBreakAndFallthrough", "f.go::flow.b"),
        [54, 64]
    );
    assert!(
        direct_lines("f.go::flow.LabeledBreakAndFallthrough", "f.go::flow.c").is_empty(),
        "break outer bypasses h2 = c so c is never called directly"
    );

    for target in ["f.go::flow.a", "f.go::flow.b"] {
        uhdiff_test_harness::assert_edge_confidence(
            &dag,
            "f.go::flow.GotoUnion",
            target,
            Confidence::Possible,
        );
    }

    assert_eq!(
        direct_lines("f.go::flow.ShadowedInBlock", "f.go::flow.b"),
        [82]
    );
    assert_eq!(
        direct_lines("f.go::flow.ShadowedInBlock", "f.go::flow.a"),
        [84]
    );

    assert_edge(&dag, "f.go::flow.DeferEvaluatedEarly", "f.go::flow.a");
    assert!(
        direct_lines("f.go::flow.DeferEvaluatedEarly", "f.go::flow.b").is_empty(),
        "defer h() evaluates a only"
    );
}

/// GO5-1: cross-package package function-variable assignments (`lib.Hook = override`,
/// `lib.Open = openImpl`) emit `{set}` / `{set-in}` bindings; `*_test.go` mutations are
/// excluded when tests are excluded.
///
/// Note: end-to-end cross-package `{set}` / `{set-in}` resolution depends on the concurrent
/// `uhdiff-resolve` pass (`collect_package_var_setters` and `emit_package_function_values`).
#[test]
fn go5_1_cross_package_func_var_assignments() {
    let files = [
        ("go.mod", "module example.com/xp\n\ngo 1.22\n"),
        (
            "lib/l.go",
            concat!(
                "package lib\n\n",
                "func helper() {}\n\n",
                "var Hook = func() { helper() }\n",
                "var Open func()\n\n",
                "func CallHook() { Hook() }\n",
            ),
        ),
        (
            "app/c.go",
            concat!(
                "package app\n\n",
                "import \"example.com/xp/lib\"\n\n",
                "func override() {}\n",
                "func openImpl() {}\n\n",
                "func init() {\n",
                "\tlib.Hook = override\n",
                "\tlib.Open = openImpl\n",
                "}\n\n",
                "func Use() {\n",
                "\tlib.Hook()\n",
                "\tlib.Open()\n",
                "}\n",
            ),
        ),
        (
            "app/app_test.go",
            concat!(
                "package app\n\n",
                "import \"example.com/xp/lib\"\n\n",
                "func fakeHook() {}\n",
                "func init() { lib.Hook = fakeHook }\n",
            ),
        ),
    ];
    let dag = build_calls_dag("go5_1_cross_package_func_var_assignments", &files);
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        "app/c.go::app.Use",
        "lib/l.go::lib.Hook",
        PossibleReason::ReassignableBinding,
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "app/c.go::app.Use",
        "app/c.go::app.override",
        Confidence::Possible,
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "lib/l.go::lib.CallHook",
        "app/c.go::app.override",
        Confidence::Possible,
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        "app/c.go::app.Use",
        "app/c.go::app.openImpl",
        PossibleReason::ReassignableBinding,
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app/c.go::app.Use",
        "app/app_test.go::app.fakeHook",
    );
}

/// GO5-3: interfaces embedding multiple stdlib interfaces (`io.Writer; io.Reader; io.Closer`)
/// and missing stdlib interfaces (`os.FileInfo`, `os.Signal`).
///
/// Note: multi-embed external dispatch on `RC` (`r.Read` -> `ext::io.Reader.Read`, `r.Close` ->
/// `ext::io.Closer.Close`) depends on the concurrent `uhdiff-index` / `uhdiff-resolve` pass
/// (`find_type_methods_matching`).
#[test]
fn go5_3_multiple_external_embedded_interfaces() {
    let dag = build_calls_dag(
        "go5_3_multiple_external_embedded_interfaces",
        &[
            ("go.mod", "module example.com/emb\n\ngo 1.22\n"),
            (
                "e.go",
                concat!(
                    "package emb\n\n",
                    "import (\n",
                    "\t\"io\"\n",
                    "\t\"io/fs\"\n",
                    "\t\"os\"\n",
                    "\t\"time\"\n",
                    ")\n\n",
                    "type RC interface {\n",
                    "\tio.Writer\n",
                    "\tio.Reader\n",
                    "\tio.Closer\n",
                    "}\n\n",
                    "type MyInfo interface {\n",
                    "\tos.FileInfo\n",
                    "\tExtra()\n",
                    "}\n\n",
                    "type Impl struct{}\n",
                    "func (Impl) Name() string      { return \"\" }\n",
                    "func (Impl) Size() int64       { return 0 }\n",
                    "func (Impl) Mode() fs.FileMode { return 0 }\n",
                    "func (Impl) ModTime() time.Time { return time.Time{} }\n",
                    "func (Impl) IsDir() bool       { return false }\n",
                    "func (Impl) Sys() any          { return nil }\n",
                    "func (Impl) Extra()            {}\n\n",
                    "type MySig interface {\n",
                    "\tos.Signal\n",
                    "\tTag()\n",
                    "}\n\n",
                    "type SigImpl struct{}\n",
                    "func (SigImpl) String() string { return \"\" }\n",
                    "func (SigImpl) Signal()        {}\n",
                    "func (SigImpl) Tag()           {}\n\n",
                    "type BadImpl struct{}\n",
                    "func (BadImpl) String() string { return \"\" }\n",
                    "func (BadImpl) Tag()           {}\n\n",
                    "func Use(r RC, info MyInfo, sig MySig) {\n",
                    "\t_, _ = r.Read(nil)\n",
                    "\t_ = r.Close()\n",
                    "\t_, _ = r.Write(nil)\n",
                    "\tinfo.Extra()\n",
                    "\tsig.Tag()\n",
                    "}\n",
                ),
            ),
        ],
    );
    for target in [
        "ext::io.Reader.Read",
        "ext::io.Closer.Close",
        "ext::io.Writer.Write",
    ] {
        assert_edge(&dag, "e.go::emb.Use", target);
    }
    for wrong in ["ext::io.Writer.Read", "ext::io.Writer.Close"] {
        uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "e.go::emb.Use", wrong);
    }
    assert_edge(&dag, "e.go::MyInfo.Extra", "e.go::Impl.Extra");
    assert_edge(&dag, "e.go::MySig.Tag", "e.go::SigImpl.Tag");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "e.go::MySig.Tag",
        "e.go::BadImpl.Tag",
    );
}

/// GO5-4: package-level method values (`T{}.M`, `(&T{}).M`), method expressions (`var me =
/// T.N; me(T{})`), multi-name func-literal vars (`var x1, x2 = func(){...}, func(){...}`), and
/// package var-of-var factory chain (`var H = lib.Factory; H().Do()`).
#[test]
fn go5_4_pkgvar_method_values_expressions_multivar_and_chains() {
    let dag = build_calls_dag(
        "go5_4_pkgvar_method_values_expressions_multivar_and_chains",
        &[
            ("go.mod", "module example.com/mv4\n\ngo 1.22\n"),
            (
                "lib/lib.go",
                concat!(
                    "package lib\n\n",
                    "type Thing struct{}\n",
                    "func (Thing) Do() {}\n",
                    "func NewThing() Thing { return Thing{} }\n",
                    "var Factory = NewThing\n",
                ),
            ),
            (
                "app/app.go",
                concat!(
                    "package app\n\n",
                    "import \"example.com/mv4/lib\"\n\n",
                    "type T struct{}\n",
                    "func (T) M() {}\n",
                    "func (T) N() {}\n\n",
                    "func a() {}\n",
                    "func b() {}\n\n",
                    "var mv = T{}.M\n",
                    "var mv2 = (&T{}).M\n",
                    "var me = T.N\n",
                    "var x1, x2 = func() { a() }, func() { b() }\n",
                    "var H = lib.Factory\n\n",
                    "func Use() {\n",
                    "\tmv()\n",
                    "\tmv2()\n",
                    "\tme(T{})\n",
                    "\tx1()\n",
                    "\tx2()\n",
                    "\tH().Do()\n",
                    "}\n",
                ),
            ),
        ],
    );
    let from = "app/app.go::app.Use";
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        from,
        "app/app.go::T.M",
        PossibleReason::ReassignableBinding,
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        from,
        "app/app.go::T.N",
        PossibleReason::ReassignableBinding,
    );
    assert_edge(&dag, "app/app.go::app.x1", "app/app.go::app.a");
    assert_edge(&dag, "app/app.go::app.x2", "app/app.go::app.b");
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        from,
        "app/app.go::app.x1",
        PossibleReason::ReassignableBinding,
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        from,
        "app/app.go::app.x2",
        PossibleReason::ReassignableBinding,
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app/app.go::app.module-init",
        "app/app.go::app.a",
    );
    assert_edge(&dag, from, "lib/lib.go::Thing.Do");
    uhdiff_test_harness::assert_not_unresolved(&dag, "app/app.go", "Do");
}

/// GO5-4: calling an imported package's func-typed package variable directly in a chain
/// (`lib.Factory().Do()` where `lib` defines `var Factory = NewThing`).
///
/// Depends on the concurrent `uhdiff-resolve` pass (`types.rs`: `ResolvedType::Package` checking
/// `scope_global_binding` when `is_call == true`).
#[test]
fn go5_4_pkgvar_qualified_var_of_var_chain() {
    let dag = build_calls_dag(
        "go5_4_pkgvar_qualified_var_of_var_chain",
        &[
            ("go.mod", "module example.com/mv4q\n\ngo 1.22\n"),
            (
                "lib/lib.go",
                concat!(
                    "package lib\n\n",
                    "type Thing struct{}\n",
                    "func (Thing) Do() {}\n",
                    "func NewThing() Thing { return Thing{} }\n",
                    "var Factory = NewThing\n",
                ),
            ),
            (
                "app/app.go",
                concat!(
                    "package app\n\n",
                    "import \"example.com/mv4q/lib\"\n\n",
                    "func Use() { lib.Factory().Do() }\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "app/app.go::app.Use", "lib/lib.go::Thing.Do");
    uhdiff_test_harness::assert_not_unresolved(&dag, "app/app.go", "Do");
}

/// GO5-5: cgo preamble C function definitions (`add`) are callable via `C.add(...)` instead of
/// falling back to `ext::C.add`.
///
/// Note: linking `C.add -> add` and cross-language `.c` -> `//export` links depend on the
/// concurrent `uhdiff-resolve` pass (`emit_cgo_call` and C-to-Go `//export` lookup).
#[test]
fn go5_5_cgo_preamble_definitions_and_export() {
    let dag = build_calls_dag(
        "go5_5_cgo_preamble_definitions_and_export",
        &[
            ("go.mod", "module example.com/cg\n\ngo 1.22\n"),
            (
                "a/a.go",
                concat!(
                    "package a\n\n",
                    "/* static inline int add(int x, int y) { return helper(x) + y; } */\n",
                    "import \"C\"\n\n",
                    "func Use() int { return int(C.add(1, 2)) }\n\n",
                    "//export GoCallback\n",
                    "func GoCallback(x int) int { return x }\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "a/a.go::a.Use", "a/a.go::a.add");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a/a.go::a.Use", "ext::C.add");
}

/// Returned functions called in place (`Maybe(cond)()`, `Maybe(mw, cond)(h)`) and via locals
/// (`fn := Maybe(true); fn()`), hoisting returned `func_literal`s to `#ret<byte>` callables.
#[test]
fn go5_returned_functions_called_in_place_and_via_local() {
    let dag = build_calls_dag(
        "go5_returned_functions_called_in_place_and_via_local",
        &[
            ("go.mod", "module example.com/ret\n\ngo 1.22\n"),
            (
                "m/m.go",
                concat!(
                    "package m\n\n",
                    "func helper() {}\n",
                    "func fallback() {}\n",
                    "func fixed() {}\n",
                    "func inner() {}\n",
                    "func inner2() {}\n\n",
                    "func Maybe(ok bool) func() {\n",
                    "\tif ok {\n",
                    "\t\treturn helper\n",
                    "\t}\n",
                    "\treturn func() { fallback() }\n",
                    "}\n\n",
                    "func Make() func() { return fixed }\n\n",
                    "func Wrap(mw func(), cond bool) func(int) {\n",
                    "\tif cond {\n",
                    "\t\tg := func(x int) { inner2() }\n",
                    "\t\treturn g\n",
                    "\t}\n",
                    "\treturn func(x int) { inner() }\n",
                    "}\n\n",
                    "func Id(x int) int { return x }\n",
                ),
            ),
            (
                "app/u.go",
                concat!(
                    "package app\n\n",
                    "import \"example.com/ret/m\"\n\n",
                    "func Use(cond bool, mw func(), h int) {\n",
                    "\tm.Maybe(cond)()\n",
                    "\tfn := m.Maybe(true)\n",
                    "\tfn()\n",
                    "\tm.Make()()\n",
                    "\tm.Wrap(mw, cond)(h)\n",
                    "\t_ = m.Id(h)\n",
                    "}\n",
                ),
            ),
        ],
    );
    let from = "app/u.go::app.Use";
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        from,
        "m/m.go::m.helper",
        Confidence::Possible,
    );
    let ret_nodes: Vec<&str> = dag
        .nodes
        .iter()
        .map(|node| node.id.as_str())
        .filter(|id| id.contains("#ret"))
        .collect();
    assert!(!ret_nodes.is_empty(), "{:?}", dag.nodes);
    let maybe_ret = ret_nodes
        .iter()
        .copied()
        .find(|id| id.contains("Maybe#ret"))
        .expect("hoisted Maybe#ret");
    uhdiff_test_harness::assert_edge_confidence(&dag, from, maybe_ret, Confidence::Possible);
    assert_edge(&dag, maybe_ret, "m/m.go::m.fallback");
    uhdiff_test_harness::assert_edge_confidence(&dag, from, "m/m.go::m.fixed", Confidence::Certain);
    for target in ["m/m.go::m.inner", "m/m.go::m.inner2"] {
        assert!(
            ret_nodes.iter().any(|ret_id| dag
                .edges
                .iter()
                .any(|edge| edge.from == *ret_id && edge.to == target)),
            "expected hoisted Wrap closure calling {target}"
        );
    }
}

/// Anonymous struct methods and promoted fields on struct fields, local/package variables,
/// parameters, and composite literal receivers.
#[test]
fn go5_anonymous_struct_methods_and_fields() {
    let dag = build_calls_dag(
        "go5_anonymous_struct_methods_and_fields",
        &[
            ("go.mod", "module example.com/anon\n\ngo 1.22\n"),
            (
                "a.go",
                concat!(
                    "package anon\n\n",
                    "import \"sync\"\n\n",
                    "type Inner struct{}\n",
                    "func (Inner) Ping() {}\n\n",
                    "type DB struct {\n",
                    "\tmu struct {\n",
                    "\t\tInner\n",
                    "\t\tsync.Mutex\n",
                    "\t}\n",
                    "}\n\n",
                    "var globalAnon = struct{ Inner }{}\n\n",
                    "func take(x struct{ Inner }) { x.Ping() }\n\n",
                    "func Use(db *DB) {\n",
                    "\tdb.mu.Ping()\n",
                    "\tdb.mu.Lock()\n",
                    "\ts := struct {\n",
                    "\t\tInner\n",
                    "\t\thelper *Inner\n",
                    "\t}{helper: &Inner{}}\n",
                    "\ts.Ping()\n",
                    "\ts.helper.Ping()\n",
                    "\t(struct{ *Inner }{}).Ping()\n",
                    "\tglobalAnon.Ping()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "a.go::anon.take", "a.go::Inner.Ping");
    assert_edge(&dag, "a.go::anon.Use", "a.go::Inner.Ping");
    assert_edge(&dag, "a.go::anon.Use", "ext::sync.Mutex.Lock");
    uhdiff_test_harness::assert_not_unresolved(&dag, "a.go", "Ping");
}

/// Local map/slice function tables keep their entry targets through flow analysis, including
/// single-entry tables in functions with early returns and tables conditionally reassigned.
#[test]
fn go_local_function_table_dispatch() {
    let dag = build_calls_dag(
        "go_local_function_table_dispatch",
        &[
            ("go.mod", "module example.com/fntable\n\ngo 1.22\n"),
            (
                "flow.go",
                concat!(
                    "package flow\n\n",
                    "func onCreate() {}\n",
                    "func onUpdate() {}\n",
                    "func onDelete() {}\n",
                    "func onSlice() {}\n\n",
                    "func Run(cond bool) {\n",
                    "\tif cond {\n",
                    "\t\treturn\n",
                    "\t}\n",
                    "\thandlers := map[string]func(){\"create\": onCreate}\n",
                    "\thandlers[\"create\"]()\n",
                    "\tvar sliceTbl = []func(){onSlice}\n",
                    "\tsliceTbl[0]()\n",
                    "\tmulti := map[string]func(){\"u\": onUpdate, \"d\": onDelete}\n",
                    "\tif cond {\n",
                    "\t\tmulti = nil\n",
                    "\t}\n",
                    "\tmulti[\"u\"]()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_eq!(dag.stats.unresolved, 0, "{:?}", dag.unresolved_internal);
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "flow.go::flow.Run",
        "flow.go::flow.onCreate",
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "flow.go::flow.Run",
        "flow.go::flow.onSlice",
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "flow.go::flow.Run",
        "flow.go::flow.onUpdate",
        Confidence::Possible,
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "flow.go::flow.Run",
        "flow.go::flow.onDelete",
        Confidence::Possible,
    );
}
