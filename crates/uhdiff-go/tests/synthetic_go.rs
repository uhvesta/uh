//! Synthetic go end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_go::GoAdapter;
use uhdiff_hir::language::Registry;
use uhdiff_report::Dag;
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
