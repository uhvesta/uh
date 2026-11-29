//! Synthetic zig end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_hir::language::Registry;
use uhdiff_report::Dag;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};
use uhdiff_zig::ZigAdapter;

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(ZigAdapter::default());
    reg
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

/// Validates that struct-scoped pub const Union declarations inside separate containers (`DynamicCompletion` vs `DynamicWriteQueue`) resolve locally to their own container and do not cross-leak.
#[test]
fn other_dynamic_union_scoping() {
    let dag = build_types_dag(
        "other_dynamic_union_scoping",
        &[(
            "src/dynamic.zig",
            "pub const DynamicCompletion = struct {\n    pub const Union = union {\n        a: i32,\n    };\n    value: Union,\n};\n\npub const DynamicWriteQueue = struct {\n    pub const Union = union {\n        b: f64,\n    };\n    value: Union,\n};\n",
        )],
    );
    assert_edge(
        &dag,
        "src/dynamic.zig::DynamicCompletion",
        "src/dynamic.zig::DynamicCompletion.Union",
    );
    assert_edge(
        &dag,
        "src/dynamic.zig::DynamicWriteQueue",
        "src/dynamic.zig::DynamicWriteQueue.Union",
    );
    assert_no_certain_edge(
        &dag,
        "src/dynamic.zig::DynamicCompletion",
        "src/dynamic.zig::DynamicWriteQueue.Union",
    );
    assert_no_certain_edge(
        &dag,
        "src/dynamic.zig::DynamicWriteQueue",
        "src/dynamic.zig::DynamicCompletion.Union",
    );
}

/// Validates multi-hop `@import` namespace chaining for both free functions and
/// file-as-struct types (including file-as-structs re-exporting nested file-as-structs).
#[test]
fn multi_hop_import_namespace_chaining() {
    let dag = build_calls_dag(
        "multi_hop_import_namespace_chaining",
        &[
            (
                "src/root.zig",
                "pub const helper = @import(\"helper.zig\");\n\
                 pub const Hub = @import(\"Hub.zig\");\n",
            ),
            (
                "src/helper.zig",
                "pub fn compute() u32 { return 1; }\n\
                 pub const aliasCompute = compute;\n",
            ),
            (
                "src/Hub.zig",
                "const Hub = @This();\n\
                 id: u32,\n\
                 pub const Worker = @import(\"Worker.zig\");\n",
            ),
            (
                "src/Worker.zig",
                "const Worker = @This();\n\
                 count: u32,\n\
                 pub fn init() Worker { return .{ .count = 0 }; }\n\
                 pub fn run(self: *Worker) void { _ = self; }\n",
            ),
            (
                "src/app.zig",
                "const root = @import(\"root.zig\");\n\
                 const helper = root.helper;\n\
                 const compute = helper.compute;\n\
                 const Hub = root.Hub;\n\
                 pub fn main(w: *Hub.Worker) void {\n\
                     _ = compute();\n\
                     _ = helper.aliasCompute();\n\
                     var local = root.Hub.Worker.init();\n\
                     local.run();\n\
                     w.run();\n\
                 }\n",
            ),
        ],
    );
    assert_edge(&dag, "src/app.zig::main", "src/helper.zig::compute");
    assert_edge(&dag, "src/app.zig::main", "src/Worker.zig::Worker.init");
    assert_edge(&dag, "src/app.zig::main", "src/Worker.zig::Worker.run");
}

/// Validates many-item pointer (`[*]Item`) indexing, enum-value method calls,
/// inline containers in comptime `switch` arms, and function-pointer type aliases.
#[test]
fn many_item_pointers_enum_methods_switch_structs_and_fn_ptr_aliases() {
    let dag = build_calls_dag(
        "many_item_pointers_enum_methods_switch_structs_and_fn_ptr_aliases",
        &[(
            "src/core.zig",
            "const Item = struct {\n\
                 pub fn mark(self: *Item) void { _ = self; }\n\
             };\n\
             const Mode = enum {\n\
                 fast,\n\
                 pub fn check(self: Mode) bool { _ = self; return true; }\n\
             };\n\
             const Widget = struct {\n\
                 pub fn draw(self: Widget) void { _ = self; }\n\
             };\n\
             const MakeWidgetFn = *const fn () Widget;\n\
             const Palette = struct {\n\
                 make: MakeWidgetFn,\n\
             };\n\
             pub const Runner = switch (true) {\n\
                 true => struct {\n\
                     const Self = @This();\n\
                     pub fn step(self: *Self) void { self.finish(); }\n\
                     fn finish(self: *Self) void { _ = self; }\n\
                 },\n\
                 false => struct {},\n\
             };\n\
             pub fn drive(items: ?[*]Item, palette: Palette) void {\n\
                 items.?[0].mark();\n\
                 _ = Mode.fast.check();\n\
                 const w = palette.make();\n\
                 w.draw();\n\
             }\n",
        )],
    );
    assert_edge(&dag, "src/core.zig::drive", "src/core.zig::Item.mark");
    assert_edge(&dag, "src/core.zig::drive", "src/core.zig::Mode.check");
    assert_edge(&dag, "src/core.zig::drive", "src/core.zig::Widget.draw");
    assert_edge(
        &dag,
        "src/core.zig::Runner.step",
        "src/core.zig::Runner.finish",
    );
}

/// Validates type-returning wrapper functions and calls inside type expressions
/// (optional/error-union return types, parameter types, and local annotations).
#[test]
fn type_wrapper_functions_and_calls_in_type_expressions() {
    let dag = build_calls_dag(
        "type_wrapper_functions_and_calls_in_type_expressions",
        &[(
            "src/box.zig",
            "const Err = error{Failed};\n\
             pub fn InnerBox(comptime T: type) type {\n\
                 return struct {\n\
                     val: T,\n\
                     pub fn reset(self: *@This()) void { _ = self; }\n\
                 };\n\
             }\n\
             pub fn Box(comptime T: type) type {\n\
                 return InnerBox(T);\n\
             }\n\
             pub fn ResultType(comptime T: type) type {\n\
                 return T;\n\
             }\n\
             pub fn make(arg: ResultType(u32)) Err!?ResultType(u32) {\n\
                 var b: Box(u32) = .{ .val = arg };\n\
                 b.reset();\n\
                 return arg;\n\
             }\n",
        )],
    );
    assert_edge(&dag, "src/box.zig::Box", "src/box.zig::InnerBox");
    assert_edge(&dag, "src/box.zig::make", "src/box.zig::ResultType");
    assert_edge(&dag, "src/box.zig::make", "src/box.zig::Box");
    assert_edge(&dag, "src/box.zig::make", "src/box.zig::InnerBox.reset");
}

/// Validates multi-hop return types & struct fields (even when multiple files declare
/// same-named types), captured comptime value params in type functions, `Err!Generic(T)`
/// return types, comptime `if` field types, and struct-literal receivers.
#[test]
fn multi_hop_return_types_captured_comptime_params_and_error_union_generics() {
    let dag = build_calls_dag(
        "multi_hop_return_types_captured_comptime_params_and_error_union_generics",
        &[
            (
                "src/root.zig",
                "pub const io = @import(\"io.zig\");\n\
                 pub const alt = @import(\"alt.zig\");\n",
            ),
            (
                "src/io.zig",
                "pub const Stream = @import(\"io/Stream.zig\");\n",
            ),
            (
                "src/io/Stream.zig",
                "const Stream = @This();\n\
                 pos: usize,\n\
                 pub fn flush(self: *Stream) void { _ = self; }\n",
            ),
            (
                "src/alt.zig",
                "pub const Stream = struct {\n\
                     pub fn flush(self: *@This()) void { _ = self; }\n\
                 };\n",
            ),
            (
                "src/service.zig",
                "const root = @import(\"root.zig\");\n\
                 const Stream = root.io.Stream;\n\
                 const Err = error{Fail};\n\
                 const Policy = enum {\n\
                     strict,\n\
                     pub fn allow(self: Policy) bool { _ = self; return true; }\n\
                 };\n\
                 fn Holder(comptime T: type) type {\n\
                     return struct {\n\
                         pub fn finish(self: *@This()) void { _ = self; }\n\
                     };\n\
                 }\n\
                 fn Gate(comptime policy: Policy) type {\n\
                     return struct {\n\
                         pub fn check() bool { return policy.allow(); }\n\
                     };\n\
                 }\n\
                 const State = struct {\n\
                     pub fn promote(self: State) void { _ = self; }\n\
                 };\n\
                 const Service = struct {\n\
                     stream: if (false) void else root.io.Stream,\n\
                     pub fn getStream(self: *Service) *Stream { return &self.stream; }\n\
                     pub fn makeHolder() Err!Holder(u8) { return .{}; }\n\
                 };\n\
                 pub fn run(svc: *Service) !void {\n\
                     const s = svc.getStream();\n\
                     s.flush();\n\
                     svc.stream.flush();\n\
                     var h = try Service.makeHolder();\n\
                     h.finish();\n\
                     (State{}).promote();\n\
                 }\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/service.zig::run",
        "src/io/Stream.zig::Stream.flush",
    );
    assert_no_certain_edge(&dag, "src/service.zig::run", "src/alt.zig::Stream.flush");
    assert_edge(
        &dag,
        "src/service.zig::run",
        "src/service.zig::Holder.finish",
    );
    assert_edge(
        &dag,
        "src/service.zig::run",
        "src/service.zig::State.promote",
    );
    assert_edge(
        &dag,
        "src/service.zig::Gate.check",
        "src/service.zig::Policy.allow",
    );
}

/// Validates comptime `if` and labeled-block type expressions, anonymous-struct helper
/// function aliases, and optional inline union fields.
#[test]
fn comptime_type_exprs_anon_helpers_and_optional_inline_unions() {
    let dag = build_calls_dag(
        "comptime_type_exprs_anon_helpers_and_optional_inline_unions",
        &[
            (
                "src/cache.zig",
                "pub fn CacheType(comptime V: type) type {\n\
                     _ = V;\n\
                     return struct {\n\
                         pub fn clear(self: *@This()) void { _ = self; }\n\
                     };\n\
                 }\n",
            ),
            (
                "src/store.zig",
                "pub fn StoreType(comptime V: type) type {\n\
                     _ = V;\n\
                     return struct {\n\
                         pub fn flush(self: *@This()) void { _ = self; }\n\
                     };\n\
                 }\n",
            ),
            (
                "src/engine.zig",
                "const CacheType = @import(\"cache.zig\").CacheType;\n\
                 const StoreType = @import(\"store.zig\").StoreType;\n\
                 pub fn EngineType(comptime Val: type, comptime use_cache: bool) type {\n\
                     const local_check = struct {\n\
                         fn check_val(x: u32) bool { return x > 0; }\n\
                     }.check_val;\n\
                     const LocalHelperType = struct {\n\
                         fn HelperType(comptime tag: u8) type {\n\
                             _ = tag;\n\
                             return struct {\n\
                                 pub fn extract(v: Val) u32 { _ = v; return 1; }\n\
                             };\n\
                         }\n\
                     }.HelperType;\n\
                     const LocalStore = blk: {\n\
                         break :blk StoreType(Val);\n\
                     };\n\
                     const LocalCache: type = if (use_cache) CacheType(Val) else void;\n\
                     return struct {\n\
                         const Self = @This();\n\
                         pub const Store = LocalStore;\n\
                         pub const Cache = LocalCache;\n\
                         pub const Helper = LocalHelperType;\n\
                         store: Store,\n\
                         cache: Cache,\n\
                         phase: ?union(enum) {\n\
                             active: struct {\n\
                                 done: bool,\n\
                                 fn is_done(p: @This()) bool { return p.done; }\n\
                             },\n\
                         } = null,\n\
                         pub fn run(self: *Self, v: Val) bool {\n\
                             self.store.flush();\n\
                             if (Cache != void) self.cache.clear();\n\
                             const H = Helper(0);\n\
                             _ = H.extract(v);\n\
                             _ = local_check(1);\n\
                             return self.phase.?.active.is_done();\n\
                         }\n\
                     };\n\
                 }\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/engine.zig::EngineType.run",
        "src/store.zig::StoreType.flush",
    );
    assert_edge(
        &dag,
        "src/engine.zig::EngineType.run",
        "src/cache.zig::CacheType.clear",
    );
    assert_edge(
        &dag,
        "src/engine.zig::EngineType.run",
        "src/engine.zig::HelperType",
    );
    assert_edge(
        &dag,
        "src/engine.zig::EngineType.run",
        "src/engine.zig::HelperType.extract",
    );
    assert_edge(
        &dag,
        "src/engine.zig::EngineType.run",
        "src/engine.zig::check_val",
    );
    assert_edge(
        &dag,
        "src/engine.zig::EngineType.run",
        "src/engine.zig::EngineType.phase.active.is_done",
    );
}

/// Validates mixin method re-exports, type functions returning `switch`, and `inline else`
/// enum switch captures.
#[test]
fn mixin_reexports_switch_type_fns_and_inline_switch_captures() {
    let dag = build_calls_dag(
        "mixin_reexports_switch_type_fns_and_inline_switch_captures",
        &[(
            "src/ops.zig",
            "const Kind = enum {\n\
                 alpha,\n\
                 beta,\n\
                 pub fn KindType(comptime k: Kind) type {\n\
                     return switch (k) {\n\
                         .alpha => Alpha,\n\
                         .beta => Beta,\n\
                     };\n\
                 }\n\
                 pub fn tag_size(k: Kind) usize {\n\
                     return switch (k) {\n\
                         inline else => |kc| @sizeOf(kc.KindType()),\n\
                     };\n\
                 }\n\
             };\n\
             fn SharedOps(comptime T: type) type {\n\
                 return struct {\n\
                     pub fn verify(self: *const T) bool { _ = self; return true; }\n\
                 };\n\
             }\n\
             const Alpha = struct {\n\
                 pub const verify = SharedOps(@This()).verify;\n\
             };\n\
             const Beta = struct {\n\
                 pub const verify = SharedOps(@This()).verify;\n\
             };\n\
             pub fn check_alpha(a: *const Alpha) bool {\n\
                 return a.verify();\n\
             }\n",
        )],
    );
    assert_edge(
        &dag,
        "src/ops.zig::Kind.tag_size",
        "src/ops.zig::Kind.KindType",
    );
    assert_edge(
        &dag,
        "src/ops.zig::check_alpha",
        "src/ops.zig::SharedOps.verify",
    );
}

/// Validates `snake_case` file-as-struct imports, scoped nested type-function imports,
/// multi-segment inline `@import` type aliases, `bytesAsSlice`/`bytesAsValue`, `.as(T)`,
/// and `std.enums.values(Enum)` loops.
#[test]
fn snake_case_file_structs_scoped_imports_and_typed_casts() {
    let dag = build_calls_dag(
        "snake_case_file_structs_scoped_imports_and_typed_casts",
        &[
            (
                "src/byte_pool.zig",
                "const BytePool = @This();\n\
                 cap: usize,\n\
                 pub fn init(cap: usize) BytePool { return .{ .cap = cap }; }\n\
                 pub fn reset(self: *BytePool) void { _ = self; }\n",
            ),
            (
                "src/gen_box.zig",
                "pub fn GenBoxType(comptime T: type) type {\n\
                     _ = T;\n\
                     return struct {\n\
                         pub fn init() @This() { return .{}; }\n\
                     };\n\
                 }\n",
            ),
            (
                "src/frame_pool.zig",
                "pub const FramePool = struct {\n\
                     pub const Frame = struct {\n\
                         pub fn seal(self: *Frame) void { _ = self; }\n\
                     };\n\
                 };\n",
            ),
            (
                "src/driver.zig",
                "const std = @import(\"std\");\n\
                 const BytePool = @import(\"byte_pool.zig\");\n\
                 const Frame = @import(\"frame_pool.zig\").FramePool.Frame;\n\
                 const Zone = enum {\n\
                     low,\n\
                     high,\n\
                     pub fn start(self: Zone) u64 { _ = self; return 0; }\n\
                 };\n\
                 const AnyEvent = struct {\n\
                     pub fn as(self: AnyEvent, comptime T: type) T { _ = self; return .{}; }\n\
                 };\n\
                 const TraceEvent = struct {\n\
                     pub fn record(self: TraceEvent) void { _ = self; }\n\
                 };\n\
                 pub fn OuterType() type {\n\
                     return struct {\n\
                         const GenBoxType = @import(\"gen_box.zig\").GenBoxType;\n\
                         const Box = GenBoxType(u32);\n\
                         box: Box,\n\
                     };\n\
                 }\n\
                 pub fn drive(raw: []u8, ev: AnyEvent) void {\n\
                     var pool = BytePool.init(16);\n\
                     pool.reset();\n\
                     const frames = std.mem.bytesAsSlice(Frame, raw);\n\
                     for (frames) |*f| f.seal();\n\
                     const tr = ev.as(TraceEvent);\n\
                     tr.record();\n\
                     for (std.enums.values(Zone)) |z| _ = z.start();\n\
                 }\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/driver.zig::OuterType",
        "src/gen_box.zig::GenBoxType",
    );
    assert_no_certain_edge(
        &dag,
        "src/driver.zig::OuterType",
        "src/gen_box.zig::GenBoxType.init",
    );
    assert_edge(
        &dag,
        "src/driver.zig::drive",
        "src/byte_pool.zig::BytePool.init",
    );
    assert_edge(
        &dag,
        "src/driver.zig::drive",
        "src/byte_pool.zig::BytePool.reset",
    );
    assert_edge(
        &dag,
        "src/driver.zig::drive",
        "src/frame_pool.zig::FramePool.Frame.seal",
    );
    assert_edge(
        &dag,
        "src/driver.zig::drive",
        "src/driver.zig::TraceEvent.record",
    );
    assert_edge(&dag, "src/driver.zig::drive", "src/driver.zig::Zone.start");
}
