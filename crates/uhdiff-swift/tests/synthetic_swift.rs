//! Synthetic swift end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_hir::language::Registry;
use uhdiff_report::Dag;
use uhdiff_swift::SwiftAdapter;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(SwiftAdapter::default());
    reg
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

/// Cross-file contextual implicit member calls on method arguments (`headers.add(.contentType(...))`), array literals (`[.contentDisposition(...)]`), and labeled initializers (`Definition(kind: .name(...))`).
#[test]
fn swift_cross_file_contextual_implicit_member_calls() {
    let dag = build_calls_dag(
        "swift_cross_file_contextual_implicit_member_calls",
        &[
            (
                "Sources/Defs.swift",
                "struct Header {\n    static func contentType(_ value: String) -> Header { Header() }\n    static func contentDisposition(_ value: String) -> Header { Header() }\n}\n\nstruct HTTPHeaders {\n    func add(_ header: Header) {}\n}\n\nstruct Kind {\n    static func name(long: String) -> Kind { Kind() }\n}\n\nstruct Definition {\n    init(kind: Kind) {}\n}\n\nfunc send(headers: [Header]) {}\n",
            ),
            (
                "Sources/Use.swift",
                "func run(headers: HTTPHeaders) {\n    headers.add(.contentType(\"json\"))\n    send(headers: [.contentDisposition(\"form\")])\n    _ = Definition(kind: .name(long: \"x\"))\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::run",
        "Sources/Defs.swift::HTTPHeaders.add",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::run",
        "Sources/Defs.swift::Header.contentType",
    );
    assert_edge(&dag, "Sources/Use.swift::run", "Sources/Defs.swift::send");
    assert_edge(
        &dag,
        "Sources/Use.swift::run",
        "Sources/Defs.swift::Header.contentDisposition",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::run",
        "Sources/Defs.swift::Definition.init",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::run",
        "Sources/Defs.swift::Kind.name",
    );
}

/// Cross-file nested typealias chain expansion: `extension Outer { typealias _Inner = Rope<Chunk>; typealias _Storage = _Inner }` in file A resolves `_Storage.Builder()` and `_Inner.join()` in file B.
#[test]
fn swift_cross_file_nested_typealias_chain_expansion() {
    let dag = build_calls_dag(
        "swift_cross_file_nested_typealias_chain_expansion",
        &[
            (
                "Sources/Rope.swift",
                "struct Chunk {}\n\nstruct Rope<Element> {\n    struct Builder {\n        init() {}\n    }\n\n    static func join() -> Rope<Element> { Rope() }\n}\n\nstruct Outer {}\n\nextension Outer {\n    typealias _Inner = Rope<Chunk>\n    typealias _Storage = _Inner\n}\n",
            ),
            (
                "Sources/UseOuter.swift",
                "extension Outer {\n    func build() {\n        _ = _Storage.Builder()\n        _ = _Inner.join()\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/UseOuter.swift::Outer.build",
        "Sources/Rope.swift::Rope~Builder.init",
    );
    assert_edge(
        &dag,
        "Sources/UseOuter.swift::Outer.build",
        "Sources/Rope.swift::Rope.join",
    );
}

/// Stdlib protocol extension method (`extension StringProtocol { func wrapped() }`) resolves when called on both `String` and `Substring` receivers.
#[test]
fn swift_stdlib_protocol_extension_fallback() {
    let dag = build_calls_dag(
        "swift_stdlib_protocol_extension_fallback",
        &[(
            "Sources/StringExt.swift",
            "extension StringProtocol {\n    func wrapped() -> String { \"\" }\n}\n\nfunc formatAll(_ text: String) {\n    _ = text.wrapped()\n    let sub: Substring = text[...]\n    _ = sub.wrapped()\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "Sources/StringExt.swift::formatAll",
        "Sources/StringExt.swift::StringProtocol.wrapped",
    );
}

/// Optional equality (`lhs.opt == rhs.opt` where `opt: Foo?`) dispatches to `Optional.==` and must not emit `Foo.==`, while non-optional `lhs.req == rhs.req` still resolves to `Foo.==`.
#[test]
fn swift_optional_equality_non_fp() {
    let dag = build_calls_dag(
        "swift_optional_equality_non_fp",
        &[(
            "Sources/OptionalEq.swift",
            "struct Foo {\n    static func == (lhs: Foo, rhs: Foo) -> Bool { true }\n}\n\nstruct Holder {\n    let opt: Foo?\n    let req: Foo\n\n    static func compareOpt(_ lhs: Holder, _ rhs: Holder) -> Bool {\n        lhs.opt == rhs.opt\n    }\n\n    static func compareReq(_ lhs: Holder, _ rhs: Holder) -> Bool {\n        lhs.req == rhs.req\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "Sources/OptionalEq.swift::Holder.compareReq",
        "Sources/OptionalEq.swift::Foo.==",
    );
    assert_no_certain_edge(
        &dag,
        "Sources/OptionalEq.swift::Holder.compareOpt",
        "Sources/OptionalEq.swift::Foo.==",
    );
}

/// Stdlib callback reference `items.map(String.init)` must not emit repo `ExpressibleByArg` `String.init`, while user `Custom.init` callback refs still resolve.
#[test]
fn swift_stdlib_callback_ref_non_fp() {
    let dag = build_calls_dag(
        "swift_stdlib_callback_ref_non_fp",
        &[(
            "Sources/CallbackRefs.swift",
            "protocol ExpressibleByArg {\n    init?(argument: String)\n}\n\nextension String: ExpressibleByArg {\n    init?(argument: String) { self = argument }\n}\n\nstruct Custom {\n    init(_ s: String) {}\n}\n\nfunc convertAll(_ items: [Substring]) {\n    let strings = items.map(String.init)\n    let customs = strings.map(Custom.init)\n    _ = customs\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "Sources/CallbackRefs.swift::convertAll",
        "Sources/CallbackRefs.swift::Custom.init",
    );
    assert_no_certain_edge(
        &dag,
        "Sources/CallbackRefs.swift::convertAll",
        "Sources/CallbackRefs.swift::String.init",
    );
}

/// `UnsafeBufferPointer` subscript element typing (`buf[0].resync()`) and legacy `__owned` / `__shared` parameter modifiers preserving parameter types.
#[test]
fn swift_unsafe_buffer_pointer_and_legacy_ownership_params() {
    let dag = build_calls_dag(
        "swift_unsafe_buffer_pointer_and_legacy_ownership_params",
        &[(
            "Sources/BufferOwnership.swift",
            "struct Chunk {\n    func resync() {}\n}\n\nstruct Builder {\n    mutating func append(_ chunk: __owned Chunk, _ other: __shared Chunk) {\n        chunk.resync()\n        other.resync()\n    }\n\n    func scan(_ buf: UnsafeBufferPointer<Chunk>) {\n        buf[0].resync()\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "Sources/BufferOwnership.swift::Builder.append",
        "Sources/BufferOwnership.swift::Chunk.resync",
    );
    assert_edge(
        &dag,
        "Sources/BufferOwnership.swift::Builder.scan",
        "Sources/BufferOwnership.swift::Chunk.resync",
    );
}

/// P1: Closure parameter type inference across files for `inout` cross-file nested handles,
/// trailing closures after defaulted params, and `$0` on parameterized typealiases.
#[test]
fn swift_closure_param_inference_cross_file_and_shorthand() {
    let dag = build_calls_dag(
        "swift_closure_param_inference_cross_file_and_shorthand",
        &[
            (
                "Sources/Container.swift",
                "struct Container {\n    mutating func update(offset: Int = 0, _ body: (inout Handle) -> Void) {}\n}\n\nstruct Chain<Element> {\n    mutating func mutate(at i: Int, _ body: (inout Element) -> Void) {}\n}\n\nstruct Document {\n    typealias Backing = Chain<Segment>\n    var backing: Backing\n}\n",
            ),
            (
                "Sources/Container+Handle.swift",
                "extension Container {\n    struct Handle {\n        mutating func apply() {}\n    }\n}\n\nextension Document {\n    struct Segment {\n        mutating func insert() {}\n    }\n}\n",
            ),
            (
                "Sources/Use.swift",
                "extension Container {\n    mutating func run() {\n        update { handle in\n            handle.apply()\n        }\n    }\n}\n\nextension Document {\n    mutating func edit(at i: Int) {\n        backing.mutate(at: i) { $0.insert() }\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Container.run",
        "Sources/Container+Handle.swift::Container~Handle.apply",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Document.edit",
        "Sources/Container+Handle.swift::Document~Segment.insert",
    );
}

/// P2: Cross-file nested types declared in `extension`, nested type shadowing a top-level type
/// of the same simple name, and cross-file nested method return types.
#[test]
fn swift_cross_file_nested_types_and_shadowing() {
    let dag = build_calls_dag(
        "swift_cross_file_nested_types_and_shadowing",
        &[
            (
                "Sources/OtherNode.swift",
                "struct Node {\n    func unrelated() {}\n}\n",
            ),
            (
                "Sources/Tree.swift",
                "struct Tree {\n    var root: Node?\n    func makeBuilder() -> Builder { Builder() }\n}\n",
            ),
            (
                "Sources/Tree+Nested.swift",
                "extension Tree {\n    struct Node {\n        static func createLeaf() -> Node { Node() }\n    }\n    struct Builder {\n        func finish() {}\n    }\n}\n",
            ),
            (
                "Sources/Tree+Ops.swift",
                "extension Tree {\n    mutating func reset() {\n        root = .createLeaf()\n        let b = self.makeBuilder()\n        b.finish()\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Tree+Ops.swift::Tree.reset",
        "Sources/Tree+Nested.swift::Tree~Node.createLeaf",
    );
    assert_edge(
        &dag,
        "Sources/Tree+Ops.swift::Tree.reset",
        "Sources/Tree+Nested.swift::Tree~Builder.finish",
    );
}

/// P3: Custom `subscript` return type inference when a type declares both an element subscript
/// and a range subscript, including local propagation (`let item = box[i]; item.step()`).
#[test]
fn swift_subscript_element_vs_range_and_local_propagation() {
    let dag = build_calls_dag(
        "swift_subscript_element_vs_range_and_local_propagation",
        &[
            (
                "Sources/Grid.swift",
                "struct Cell {\n    func step() {}\n}\n\nstruct Grid<Element> {\n    subscript(i: Int) -> Element { fatalError() }\n    subscript(bounds: Range<Int>) -> ArraySlice<Element> { fatalError() }\n}\n\nstruct Board {\n    typealias Cells = Grid<Cell>\n    var cells: Cells\n}\n",
            ),
            (
                "Sources/Board+Run.swift",
                "extension Board {\n    func advance(_ i: Int) {\n        cells[i].step()\n        let c = cells[i]\n        c.step()\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Board+Run.swift::Board.advance",
        "Sources/Grid.swift::Cell.step",
    );
}

/// P4: Conditional `#if`/`#else` typealias conformance to an internal protocol, cross-file
/// extension computed properties, `UnsafeMutablePointer<T>.pointee`, and free-function binary operators.
#[test]
fn swift_conditional_alias_pointee_and_free_operators() {
    let dag = build_calls_dag(
        "swift_conditional_alias_pointee_and_free_operators",
        &[
            (
                "Sources/Core/Wrapper.swift",
                "public struct Box<Base> {\n    public let base: Base\n    public init(_ base: Base) { self.base = base }\n}\n\npublic protocol Boxable {}\n\nextension Boxable {\n    public var box: Box<Self> { Box(self) }\n}\n\n#if os(macOS)\npublic typealias PlatformImage = NSImage\n#else\npublic typealias PlatformImage = UIImage\n#endif\n\nextension PlatformImage: Boxable {}\n\npublic protocol Filter {\n    var id: String { get }\n}\n\nfunc ==(lhs: any Filter, rhs: any Filter) -> Bool { lhs.id == rhs.id }\n",
            ),
            (
                "Sources/Core/ImageOps.swift",
                "extension Box where Base: PlatformImage {\n    public func encode() {}\n}\n\nstruct Item {\n    func touch() {}\n}\n\nfunc inspect(_ img: PlatformImage, _ ptr: UnsafeMutablePointer<Item>, _ a: any Filter, _ b: any Filter) -> Bool {\n    img.box.encode()\n    ptr.pointee.touch()\n    return a == b\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Core/ImageOps.swift::inspect",
        "Sources/Core/ImageOps.swift::Box.encode",
    );
    assert_edge(
        &dag,
        "Sources/Core/ImageOps.swift::inspect",
        "Sources/Core/ImageOps.swift::Item.touch",
    );
    assert_edge(
        &dag,
        "Sources/Core/ImageOps.swift::inspect",
        "Sources/Core/Wrapper.swift::==",
    );
}

/// P5: Generic `where` constraints on cross-file extensions (`extension Wrapper where Base: Target`)
/// and associated type protocol bounds (`associatedtype Summary: Metric`).
#[test]
fn swift_generic_where_extension_and_associated_type_bounds() {
    let dag = build_calls_dag(
        "swift_generic_where_extension_and_associated_type_bounds",
        &[
            (
                "Sources/Proto.swift",
                "protocol Metric {\n    mutating func subtract(_ other: Self)\n}\n\nprotocol ElementProto {\n    associatedtype Summary: Metric\n}\n\nstruct Wrapper<Base> {\n    let base: Base\n}\n\nprotocol Renderable {\n    func draw()\n}\n\nstruct Canvas: Renderable {\n    func draw() {}\n}\n\nstruct Store<E: ElementProto> {}\n",
            ),
            (
                "Sources/Ext.swift",
                "extension Wrapper where Base: Renderable {\n    func render(_ item: Base) {\n        item.draw()\n    }\n}\n\nextension Store {\n    typealias Summary = E.Summary\n    func combine(_ a: inout Summary, _ b: Summary) {\n        a.subtract(b)\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Ext.swift::Wrapper.render",
        "Sources/Proto.swift::Renderable.draw",
    );
    assert_edge(
        &dag,
        "Sources/Ext.swift::Store.combine",
        "Sources/Proto.swift::Metric.subtract",
    );
}

/// P9 + FP guard: `SwiftPM` sibling target imports resolve free functions and nested-subdir types,
/// while `fileprivate` initializers and external-protocol `init(from:)` calls never fan out FPs.
#[test]
fn swift_cross_target_imports_and_ctor_dispatch_non_fp() {
    let dag = build_calls_dag(
        "swift_cross_target_imports_and_ctor_dispatch_non_fp",
        &[
            (
                "Sources/CoreUtils/Helpers.swift",
                "public func formatTag(_ x: Int) -> String { \"\" }\n",
            ),
            (
                "Sources/CoreUtils/Bits/BitStorage.swift",
                "public struct BitStorage {\n    public func testBit() -> Bool { true }\n}\n",
            ),
            (
                "Sources/App/Protocols.swift",
                "public protocol Parseable {\n    init?(text: String)\n}\n\npublic protocol Command: Decodable {\n    init()\n}\n",
            ),
            (
                "Sources/App/Impls.swift",
                "struct InternalKind {\n    fileprivate init?(text: String) {}\n}\n\nstruct MyCommand: Command {\n    init() {}\n    init(from decoder: Decoder) throws {}\n}\n",
            ),
            (
                "Sources/App/Main.swift",
                "import CoreUtils\n\nfunc run<T: Parseable>(_ t: T.Type, _ c: Command.Type, _ bits: BitStorage, _ d: Decoder) throws {\n    _ = formatTag(1)\n    _ = bits.testBit()\n    _ = T(text: \"a\")\n    _ = try c.init(from: d)\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/App/Main.swift::run",
        "Sources/CoreUtils/Helpers.swift::formatTag",
    );
    assert_edge(
        &dag,
        "Sources/App/Main.swift::run",
        "Sources/CoreUtils/Bits/BitStorage.swift::BitStorage.testBit",
    );
    assert_no_certain_edge(
        &dag,
        "Sources/App/Main.swift::run",
        "Sources/App/Impls.swift::InternalKind.init",
    );
    assert_no_certain_edge(
        &dag,
        "Sources/App/Main.swift::run",
        "Sources/App/Impls.swift::MyCommand.init#5",
    );
}

/// P7: Calls inside nested local `func` declarations attribute to the enclosing callable, while
/// the nested function's typed parameters remain scoped to its body.
#[test]
fn swift_nested_local_func_attributes_to_enclosing_callable() {
    let dag = build_calls_dag(
        "swift_nested_local_func_attributes_to_enclosing_callable",
        &[(
            "Sources/Worker.swift",
            "struct TaskItem {\n    func finish() {}\n}\n\nstruct Helper {\n    func log() {}\n}\n\nstruct Worker {\n    func process(_ helper: Helper, _ items: [TaskItem]) {\n        func step(_ item: TaskItem) {\n            helper.log()\n            item.finish()\n        }\n        for item in items {\n            step(item)\n        }\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "Sources/Worker.swift::Worker.process",
        "Sources/Worker.swift::Helper.log",
    );
    assert_edge(
        &dag,
        "Sources/Worker.swift::Worker.process",
        "Sources/Worker.swift::TaskItem.finish",
    );
}

/// P8: Protocol-extension `self.init`, parameter default-value implicit members, `callAsFunction`,
/// and Swift 6 `some Sequence<(key: Key, value: Value)>` + `for try await`.
#[test]
fn swift_protocol_init_default_args_call_as_function_and_swift6() {
    let dag = build_calls_dag(
        "swift_protocol_init_default_args_call_as_function_and_swift6",
        &[
            (
                "Sources/Core.swift",
                "protocol Spec {\n    init(code: Int) throws\n}\n\nextension Spec {\n    init(label: String) throws {\n        try self.init(code: 1)\n    }\n}\n\nstruct ConcreteSpec: Spec {\n    init(code: Int) throws {}\n}\n\nstruct Kind {\n    static func flag(_ v: Int) -> Kind { Kind() }\n}\n\nstruct Callback<In> {\n    func callAsFunction(_ value: In) {}\n}\n",
            ),
            (
                "Sources/Use.swift",
                "struct Runner {\n    let onComplete = Callback<Int>()\n\n    func run(kind: Kind = .flag(1), _ pairs: some Sequence<(key: String, value: Int)>) async throws {\n        self.onComplete(1)\n        onComplete(2)\n        let local = Callback<Int>()\n        local(3)\n        for try await _ in stream() {\n            notify()\n        }\n    }\n\n    func stream() -> [Int] { [] }\n    func notify() {}\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Core.swift::Spec.init#6",
        "Sources/Core.swift::Spec.init#2",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Runner.run",
        "Sources/Core.swift::Kind.flag",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Runner.run",
        "Sources/Core.swift::Callback.callAsFunction",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Runner.run",
        "Sources/Use.swift::Runner.notify",
    );
}

/// P6: Binary operator calls with RHS call expressions (`a == b.next()`) and custom infix operator
/// return-type propagation (`(a |> b).process()` and `let p = a |> b; p.process()`).
#[test]
fn swift_binary_operator_rhs_call_and_custom_infix_return_propagation() {
    let dag = build_calls_dag(
        "swift_binary_operator_rhs_call_and_custom_infix_return_propagation",
        &[
            (
                "Sources/Ops.swift",
                "infix operator |>: AdditionPrecedence\n\nstruct Stage {\n    static func == (lhs: Stage, rhs: Stage) -> Bool { true }\n    func next() -> Stage { self }\n    func process() {}\n}\n\nfunc |> (lhs: Stage, rhs: Stage) -> Stage { rhs }\n",
            ),
            (
                "Sources/Pipeline.swift",
                "func execute(_ a: Stage, _ b: Stage) -> Bool {\n    (a |> b).process()\n    let combined = a |> b\n    combined.process()\n    return a == b.next()\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Pipeline.swift::execute",
        "Sources/Ops.swift::|>",
    );
    assert_edge(
        &dag,
        "Sources/Pipeline.swift::execute",
        "Sources/Ops.swift::Stage.process",
    );
    assert_edge(
        &dag,
        "Sources/Pipeline.swift::execute",
        "Sources/Ops.swift::Stage.==",
    );
    assert_edge(
        &dag,
        "Sources/Pipeline.swift::execute",
        "Sources/Ops.swift::Stage.next",
    );
}

/// P10: Swift 6 `OutputSpan`/`MutableSpan` `withUnsafeMutableBufferPointer`,
/// `ContiguousArray(unsafeUninitializedCapacity:)`, `nonisolated(unsafe)`/`__owned` recovery,
/// function-local `typealias`, `guard let x = x` self-shadowing, and `Range.lowerBound`.
#[test]
fn swift_span_buffers_local_typealias_and_shadowing() {
    let dag = build_calls_dag(
        "swift_span_buffers_local_typealias_and_shadowing",
        &[
            (
                "Sources/Buffers.swift",
                "extension UnsafeMutableBufferPointer {\n    func copyPrefix() {}\n}\n\nstruct Pos {\n    static func < (lhs: Pos, rhs: Pos) -> Bool { true }\n}\n\nstruct TreeNode<K, V> {\n    struct Builder {\n        static func empty() -> Builder { Builder() }\n        func finish() {}\n    }\n    static func build() -> TreeNode { TreeNode() }\n    func filter() -> Builder? { Builder() }\n    func check() {}\n}\n",
            ),
            (
                "Sources/Ops.swift",
                "struct Holder {\n    nonisolated(unsafe)\n    var flag: Int\n\n    func drain(_ out: inout OutputSpan<Int>, _ span: inout MutableSpan<Int>) {\n        out.withUnsafeMutableBufferPointer { buf, _ in\n            buf.copyPrefix()\n        }\n        span.withUnsafeMutableBufferPointer { dst in\n            dst.copyPrefix()\n        }\n        let _ = ContiguousArray<Int>(unsafeUninitializedCapacity: 4) { target, _ in\n            target.copyPrefix()\n        }\n    }\n\n    func combine(_ node: TreeNode<Int, Int>, _ range: Range<Pos>) -> Bool {\n        typealias VoidTree = TreeNode<Int, Void>\n        let built = VoidTree.build()\n        built.check()\n        let res = node.filter()\n        guard let res = res else { return false }\n        res.finish()\n        return range.lowerBound < range.upperBound\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Ops.swift::Holder.drain",
        "Sources/Buffers.swift::UnsafeMutableBufferPointer.copyPrefix",
    );
    assert_edge(
        &dag,
        "Sources/Ops.swift::Holder.combine",
        "Sources/Buffers.swift::TreeNode.build",
    );
    assert_edge(
        &dag,
        "Sources/Ops.swift::Holder.combine",
        "Sources/Buffers.swift::TreeNode.check",
    );
    assert_edge(
        &dag,
        "Sources/Ops.swift::Holder.combine",
        "Sources/Buffers.swift::TreeNode~Builder.finish",
    );
    assert_edge(
        &dag,
        "Sources/Ops.swift::Holder.combine",
        "Sources/Buffers.swift::Pos.<",
    );
}

/// P11: Generic static member calls (`Box<Tag>.make`), `SafeList<Frame>` subscripting,
/// `Dictionary.values`, `NSCache.object(forKey:)`, `Array(seq).last`, setter `newValue`,
/// typed closures, capture-list aliases, tuple return `.init(...)`, and protocol-extension `self.init`.
#[test]
fn swift_generic_static_calls_collections_setters_and_protocol_init() {
    let dag = build_calls_dag(
        "swift_generic_static_calls_collections_setters_and_protocol_init",
        &[
            (
                "Sources/Base.swift",
                "protocol DecodeHelper {}\nextension DecodeHelper {\n    init(raw: Int) {}\n}\n\nstruct Wrapper: Decodable, DecodeHelper {\n    let value: Int\n    init(from d: Int) {\n        self.init(raw: d)\n    }\n}\n\nstruct Frame {\n    func render() {}\n}\n\nclass SafeList<Element> {\n    subscript(index: Int) -> Element? { nil }\n}\n\nstruct Box<T> {\n    static func make() -> Frame { Frame() }\n}\n\nstruct Token {\n    func cancel() {}\n}\n\nstruct Coalescer {\n    func done() {}\n}\n\nstruct Indicator {\n    func measure() {}\n}\n\nstruct Origin {\n    init(slot: Int) {}\n}\n",
            ),
            (
                "Sources/Driver.swift",
                "struct Driver {\n    private var tasks = [Int: Token]()\n    private let frames = SafeList<Frame>()\n    private let cache = NSCache<NSString, Token>()\n    private let coalescer = Coalescer()\n\n    var indicator: Indicator? {\n        get { nil }\n        set {\n            if let next = newValue {\n                next.measure()\n            }\n        }\n    }\n\n    func run(_ seq: [Token], _ key: NSString) -> (Origin, Int) {\n        let f = Box<Int>.make()\n        f.render()\n        frames[0]?.render()\n        tasks.values.forEach { $0.cancel() }\n        if let obj = cache.object(forKey: key) {\n            obj.cancel()\n        }\n        Array(seq).last?.cancel()\n        let finish: (Token) -> Void = { tok in\n            tok.cancel()\n        }\n        _ = finish\n        let work: (Int) -> Void = { [alias = coalescer] _ in\n            alias.done()\n        }\n        work(0)\n        return (.init(slot: 1), 0)\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Base.swift::Wrapper.init",
        "Sources/Base.swift::DecodeHelper.init",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.indicator",
        "Sources/Base.swift::Indicator.measure",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.run",
        "Sources/Base.swift::Box.make",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.run",
        "Sources/Base.swift::Frame.render",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.run",
        "Sources/Base.swift::Token.cancel",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.run",
        "Sources/Base.swift::Coalescer.done",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.run",
        "Sources/Base.swift::Origin.init",
    );
}

/// P12: Nested generic type paths (`Store<K, V>.Builder`), constrained generic subscript
/// specialization + associated-type bounds, named tuple returns (including trailing-closure
/// `unsafe` wrappers), `copy` variable receivers, `Optional` & `Slice` extensions, literal
/// initializers, tuple `switch` payloads, closure return types, nil-coalescing call chains,
/// and negated subscript receivers.
#[test]
fn swift_generic_nested_tuples_copy_receivers_optional_slice_and_literals() {
    let dag = build_calls_dag(
        "swift_generic_nested_tuples_copy_receivers_optional_slice_and_literals",
        &[
            (
                "Sources/Primitives.swift",
                "extension Optional {\n    mutating func take() -> Self {\n        let r = self\n        self = nil\n        return r\n    }\n}\n\nextension Slice {\n    func fill<C: Collection>(from source: C) where Base == UnsafeMutableBufferPointer<C.Element> {}\n}\n\nprotocol Metric {\n    mutating func add(_ other: Self)\n}\n\nprotocol Entry {\n    associatedtype Summary: Metric\n    mutating func rebalance() -> Bool\n}\n\nstruct Container<Element: Entry> {\n    typealias Summary = Element.Summary\n    subscript(index: Int) -> Element { fatalError() }\n}\n\nstruct MapBox: ExpressibleByDictionaryLiteral {\n    init(dictionaryLiteral elements: (Int, Int)...) {}\n    mutating func merge(_ other: MapBox) {}\n    func merged(_ other: MapBox) -> MapBox {\n        var copy = self\n        copy.merge(other)\n        return copy\n    }\n    mutating func clear() {\n        self = [:]\n    }\n}\n\nstruct LabelText: ExpressibleByStringLiteral {\n    init(stringLiteral value: String) {}\n}\n\nstruct Config {\n    init(label: LabelText) {}\n}\n\nstruct Rank: Comparable {\n    static func < (lhs: Rank, rhs: Rank) -> Bool { false }\n}\n\nenum Slot {\n    case ranked(Rank)\n    case empty\n    static func < (lhs: Slot, rhs: Slot) -> Bool {\n        switch (lhs, rhs) {\n        case (.ranked(let l), .ranked(let r)):\n            return l < r\n        default:\n            return false\n        }\n    }\n}\n",
            ),
            (
                "Sources/Store.swift",
                "struct Store<K, V> {\n    struct Builder {\n        func finish() -> Store<K, V> { Store() }\n    }\n    func build<T>() -> Store<K, T>.Builder { Store<K, T>.Builder() }\n    static func alloc(_ body: () -> Void) -> (node: Store<K, V>, created: Bool) {\n        body()\n        return (Store(), true)\n    }\n    func verify() {}\n}\n\nstruct Doc {\n    typealias _Store = Container<_Leaf>\n    var _store: _Store\n    var pending: _Leaf?\n    func inspect(_ i: Int, _ buf: UnsafeMutableBufferPointer<Int>, _ src: [Int]) {\n        let leaf = _store[i]\n        leaf.ping()\n        if !_store[i].rebalance() {}\n        if let p = self.pending.take() {\n            p.ping()\n        }\n        buf[..<1].fill(from: src)\n        let r = unsafe Store<Int, Int>.alloc {}\n        r.node.verify()\n        let b = Store<Int, Int>().build()\n        _ = b.finish()\n        let lbl: LabelText = \"hello\"\n        _ = lbl\n    }\n}\n\nextension Doc {\n    struct _Leaf: Entry {\n        struct Summary: Metric {\n            mutating func add(_ other: Summary) {}\n        }\n        mutating func rebalance() -> Bool { true }\n        func ping() {}\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Primitives.swift::MapBox.merged",
        "Sources/Primitives.swift::MapBox.merge",
    );
    assert_edge(
        &dag,
        "Sources/Primitives.swift::MapBox.clear",
        "Sources/Primitives.swift::MapBox.init",
    );
    assert_edge(
        &dag,
        "Sources/Primitives.swift::Slot.<",
        "Sources/Primitives.swift::Rank.<",
    );
    assert_edge(
        &dag,
        "Sources/Store.swift::Doc.inspect",
        "Sources/Store.swift::Doc~_Leaf.ping",
    );
    assert_edge(
        &dag,
        "Sources/Store.swift::Doc.inspect",
        "Sources/Store.swift::Doc~_Leaf.rebalance",
    );
    assert_edge(
        &dag,
        "Sources/Store.swift::Doc.inspect",
        "Sources/Primitives.swift::Optional.take",
    );
    assert_edge(
        &dag,
        "Sources/Store.swift::Doc.inspect",
        "Sources/Primitives.swift::Slice.fill",
    );
    assert_edge(
        &dag,
        "Sources/Store.swift::Doc.inspect",
        "Sources/Store.swift::Store.verify",
    );
    assert_edge(
        &dag,
        "Sources/Store.swift::Doc.inspect",
        "Sources/Store.swift::Store~Builder.finish",
    );
    assert_edge(
        &dag,
        "Sources/Store.swift::Doc.inspect",
        "Sources/Primitives.swift::LabelText.init",
    );
}

/// P13: Extended `Error` protocol + `if case .enumCase(let x) = expr` + `switch` `.some(let x)`
/// unwrapping, nil-coalescing `(opt ?? self).method()` in the presence of `extension Optional`,
/// `UnsafeMutablePointer<T>.pointee` field resolution, `for try await x in try seq`, Swift 6
/// typed throws `throws(E)`, `compactMap(...).deduped()` `Sequence` chaining, and generic
/// trailing-closure parameter substitution (`Box<Value>.withLock`).
#[test]
fn swift_error_extensions_case_bindings_pointer_pointee_and_async_loops() {
    let dag = build_calls_dag(
        "swift_error_extensions_case_bindings_pointer_pointee_and_async_loops",
        &[
            (
                "Sources/Support.swift",
                "extension Error {\n    func describe() -> String { \"\" }\n}\n\nextension Optional {\n    mutating func clearValue() -> Self {\n        let prev = self\n        self = nil\n        return prev\n    }\n}\n\nextension UnsafeMutablePointer {\n    func touch() {}\n}\n\nextension Sequence {\n    func deduped() -> [Element] { Array(self) }\n}\n\npackage func _withTempBuf<T, E: Error>(count: Int, _ body: (UnsafeMutableBufferPointer<T>) throws(E) -> Void) throws(E) {}\n\nenum FailureBox {\n    case wrapped(Error)\n    case none\n}\n\nprotocol HandlerDelegate: AnyObject {\n    func notify()\n}\n\nstruct Leaf {\n    mutating func mutate() {}\n}\n\nstruct Record {\n    var tag: String?\n}\n",
            ),
            (
                "Sources/Worker.swift",
                "final class LockBox<Value> {\n    func withLock(_ body: (inout Value) -> Void) {}\n}\n\nstruct Runner: HandlerDelegate {\n    weak var delegate: (any HandlerDelegate)?\n    let box: LockBox<Leaf>\n\n    func notify() {}\n    func finish() {}\n\n    func run(\n        boxErr: FailureBox,\n        optErr: Error?,\n        ptr: UnsafeMutablePointer<Leaf>,\n        records: [Record],\n        stream: AsyncStream<String>\n    ) async throws {\n        if case .wrapped(let err) = boxErr {\n            _ = err.describe()\n        }\n        switch optErr {\n        case .some(let optErr):\n            _ = optErr.describe()\n        case .none:\n            break\n        }\n        (self.delegate ?? self).notify()\n        ptr.pointee.mutate()\n        _ = records.compactMap({ $0.tag }).deduped()\n        self.box.withLock { $0.mutate() }\n        for try await _ in try stream {}\n        finish()\n    }\n}\n\nextension UnsafeMutableBufferPointer {\n    func scratch() {\n        _withTempBuf(count: 1) { (_: UnsafeMutableBufferPointer<Int>) in }\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Worker.swift::Runner.run",
        "Sources/Support.swift::Error.describe",
    );
    assert_edge(
        &dag,
        "Sources/Worker.swift::Runner.run",
        "Sources/Support.swift::HandlerDelegate.notify",
    );
    assert_edge(
        &dag,
        "Sources/Worker.swift::Runner.run",
        "Sources/Support.swift::Leaf.mutate",
    );
    assert_edge(
        &dag,
        "Sources/Worker.swift::Runner.run",
        "Sources/Support.swift::Sequence.deduped",
    );
    assert_edge(
        &dag,
        "Sources/Worker.swift::Runner.run",
        "Sources/Worker.swift::Runner.finish",
    );
    assert_edge(
        &dag,
        "Sources/Worker.swift::UnsafeMutableBufferPointer.scratch",
        "Sources/Support.swift::_withTempBuf",
    );
}

/// P14: `ExpressibleByStringInterpolation` contextual string interpolation desugaring
/// (`init(stringInterpolation:)` and `StringInterpolation.appendInterpolation(...)`),
/// including through a cross-file dictionary `typealias` subscript assignment.
#[test]
fn swift_string_interpolation_desugaring_through_dictionary_typealias() {
    let dag = build_calls_dag(
        "swift_string_interpolation_desugaring_through_dictionary_typealias",
        &[
            (
                "Sources/Bag.swift",
                "public struct Bag {\n    public typealias Entries = [String: EntryValue]\n    public enum EntryValue {\n        case text(String)\n    }\n}\n\nextension Bag.EntryValue: ExpressibleByStringInterpolation {\n    public struct StringInterpolation: StringInterpolationProtocol {\n        var out = \"\"\n        public init(literalCapacity: Int, interpolationCount: Int) {}\n        public mutating func appendLiteral(_ literal: String) {\n            out.append(literal)\n        }\n        public mutating func appendInterpolation<T>(_ value: T) {\n            out.append(String(describing: value))\n        }\n        public mutating func appendInterpolation<T>(_ value: T, fallback: String) {\n            out.append(fallback)\n        }\n    }\n\n    public init(stringInterpolation: StringInterpolation) {\n        self = .text(stringInterpolation.out)\n    }\n}\n",
            ),
            (
                "Sources/Writer.swift",
                "struct Writer {\n    static func populate(base: Bag.Entries, err: (any Error)?) -> Bag.Entries {\n        var entries = base\n        if let err {\n            entries[\"err.msg\"] = \"\\(err)\"\n            entries[\"err.alt\"] = \"\\(err, fallback: \"none\")\"\n        }\n        return entries\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Writer.swift::Writer.populate",
        "Sources/Bag.swift::Bag~EntryValue.init",
    );
    assert_edge(
        &dag,
        "Sources/Writer.swift::Writer.populate",
        "Sources/Bag.swift::Bag~EntryValue~StringInterpolation.appendInterpolation#15",
    );
    assert_edge(
        &dag,
        "Sources/Writer.swift::Writer.populate",
        "Sources/Bag.swift::Bag~EntryValue~StringInterpolation.appendInterpolation#18",
    );
}

/// P15: Protocol requirements inheriting default-parameter counts from same-file protocol
/// extensions, `extension Proto where Self == Concrete` leading-dot `.init(...)`,
/// `Optional<T>` / `extension Optional where Wrapped == T` unwrapping, and user-defined
/// `.map` chains not collapsing to `Array`.
#[test]
fn swift_protocol_extension_defaults_where_self_eq_and_optional_unwrapping() {
    let dag = build_calls_dag(
        "swift_protocol_extension_defaults_where_self_eq_and_optional_unwrapping",
        &[
            (
                "Sources/Proto.swift",
                "public protocol Runner {\n    func check(file: StaticString, line: UInt)\n}\n\nextension Runner {\n    public func check(file: StaticString = #fileID, line: UInt = #line) {}\n}\n\npublic protocol OptionTag {}\npublic struct CustomOption: OptionTag {\n    public init(code: Int) {}\n}\n\nextension OptionTag where Self == CustomOption {\n    public static func custom(_ code: Int) -> Self {\n        .init(code: code)\n    }\n}\n\npublic struct Promise<V> {\n    public func map<U>(_ f: (V) -> U) -> Promise<U> { Promise<U>() }\n    public func complete() {}\n}\n\npublic struct Handle {\n    public func close() {}\n}\n\nextension Optional where Wrapped == Handle {\n    public mutating func closeIfOpen() {\n        self!.close()\n    }\n}\n",
            ),
            (
                "Sources/Caller.swift",
                "public struct Client {\n    var handle: Optional<Handle>\n    func go(runner: Runner, p: Promise<Int>) {\n        runner.check()\n        p.map { $0 + 1 }.complete()\n        if let h = self.handle {\n            h.close()\n        }\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Caller.swift::Client.go",
        "Sources/Proto.swift::Runner.check#2",
    );
    assert_edge(
        &dag,
        "Sources/Proto.swift::OptionTag.custom",
        "Sources/Proto.swift::CustomOption.init",
    );
    assert_edge(
        &dag,
        "Sources/Caller.swift::Client.go",
        "Sources/Proto.swift::Promise.complete",
    );
    assert_edge(
        &dag,
        "Sources/Caller.swift::Client.go",
        "Sources/Proto.swift::Handle.close",
    );
    assert_edge(
        &dag,
        "Sources/Proto.swift::Optional.closeIfOpen",
        "Sources/Proto.swift::Handle.close",
    );
}

/// P16: Sync vs async overload disambiguation (`<sync>` vs `<async>`), cross-file computed
/// property accessor reads, `for (i, item) in items.enumerated()`, and typed tuple destructuring.
#[test]
fn swift_sync_async_overloads_cross_file_accessors_and_enumerated() {
    let dag = build_calls_dag(
        "swift_sync_async_overloads_cross_file_accessors_and_enumerated",
        &[
            (
                "Sources/Core.swift",
                "public struct Token {\n    public var weight: Int { 1 }\n    public func deliver() {}\n    public func deliver() async {}\n    public func fetch() -> Int { 0 }\n}\n",
            ),
            (
                "Sources/Use.swift",
                "public struct Consumer {\n    func syncRun(tokens: [Token]) -> Int {\n        var sum = 0\n        for (_, tok) in tokens.enumerated() {\n            sum += tok.weight\n            tok.deliver()\n        }\n        let (first, second): (Token, Token) = (tokens[0], tokens[0])\n        return sum + first.fetch() + second.weight\n    }\n    func asyncRun(tok: Token) async {\n        await tok.deliver()\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Consumer.syncRun",
        "Sources/Core.swift::Token.weight",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Consumer.syncRun",
        "Sources/Core.swift::Token.deliver#3",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Consumer.syncRun",
        "Sources/Core.swift::Token.fetch",
    );
    assert_edge(
        &dag,
        "Sources/Use.swift::Consumer.asyncRun",
        "Sources/Core.swift::Token.deliver#4",
    );
}

/// P17: Function-typed parameter returns, returned closures typed by enclosing return type,
/// same-file generic extension inheritance + `with*` closure return inference, `min`/`max`
/// return typing, binary operator implicit-member propagation, and parser recovery for
/// `typealias ... where ...` and `#if` inside `switch`.
#[test]
fn swift_fn_returns_extension_generics_operators_and_recovery() {
    let dag = build_calls_dag(
        "swift_fn_returns_extension_generics_operators_and_recovery",
        &[(
            "Sources/Clock.swift",
            "public struct Stamp {\n    public static func now() -> Stamp { Stamp() }\n    public static func - (lhs: Stamp, rhs: Stamp) -> Int { 0 }\n    public func tick() {}\n}\n\npublic protocol Sink {\n    func notify()\n}\n\npublic struct Box<V> {\n    public func withLocked<R>(_ body: (inout V) -> R) -> R { fatalError() }\n}\n\npublic struct Channel<Item, D: Sink> {\n    public typealias RangeAlias<B> = Range<B> where B: Comparable\n    public func emit(at t: Stamp) {}\n}\n\nextension Channel {\n    struct Machine {\n        enum Action {\n            case call(D)\n        }\n        func step() -> Action { fatalError() }\n    }\n    struct State {\n        var machine: Machine\n    }\n    struct Holder {\n        let box: Box<State>\n        func run(a: Stamp, b: Stamp, make: (Int) -> Stamp) -> ((Stamp) -> Void) {\n            let latest = max(a, b)\n            let diff = .now() - latest\n            let s = make(diff)\n            s.tick()\n            let act = self.box.withLocked {\n                $0.machine.step()\n            }\n            switch act {\n            case .call(let sink):\n                #if os(Linux)\n                sink.notify()\n                #else\n                sink.notify()\n                #endif\n            }\n            return { st in\n                st.tick()\n            }\n        }\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "Sources/Clock.swift::Channel~Holder.run",
        "Sources/Clock.swift::Stamp.now",
    );
    assert_edge(
        &dag,
        "Sources/Clock.swift::Channel~Holder.run",
        "Sources/Clock.swift::Stamp.-",
    );
    assert_edge(
        &dag,
        "Sources/Clock.swift::Channel~Holder.run",
        "Sources/Clock.swift::Stamp.tick",
    );
    assert_edge(
        &dag,
        "Sources/Clock.swift::Channel~Holder.run",
        "Sources/Clock.swift::Sink.notify",
    );
}

/// P18: Single-line chained call arity preservation, defaulted middle parameters in `self.init`,
/// cross-file free functions with zero-param or annotated trailing closures, and Swift 6.2
/// `nonisolated(nonsending)` modifier recovery.
#[test]
fn swift_single_line_chains_defaulted_inits_and_free_closure_calls() {
    let dag = build_calls_dag(
        "swift_single_line_chains_defaulted_inits_and_free_closure_calls",
        &[
            (
                "Sources/Helpers.swift",
                "public func runGuarded(_ body: () -> Void) { body() }\n\nnonisolated(nonsending) public func withToken(_ body: (Int) -> Void) async { body(0) }\n\npublic struct Future {\n    public func then(_ body: () -> Void) -> Future { self }\n    public func finish() {}\n}\n\npublic protocol Invoker {\n    func start(promise: Int?)\n}\n\nextension Invoker {\n    public func start(file: String = \"\", line: Int = 0) -> Future { Future() }\n}\n\npublic protocol Endpoint: AnyObject, Invoker {}\n\nextension Endpoint {\n    public func start(promise: Int?) {}\n}\n",
            ),
            (
                "Sources/Driver.swift",
                "public protocol Runner {}\n\npublic final class Driver: Runner, Equatable {\n    public static func == (lhs: Driver, rhs: Driver) -> Bool { true }\n\n    public convenience init(a: Int, b: Int) {\n        self.init(a: a, b: b)\n    }\n\n    public init(a: Int, middle: String? = nil, b: Int) {\n        runGuarded {\n            self.work()\n        }\n    }\n\n    public func work() {}\n\n    public func drive(ep: Endpoint) async {\n        ep.start().then {}.finish()\n        await withToken { (n: Int) in\n            _ = n\n        }\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.init#6",
        "Sources/Driver.swift::Driver.init#10",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.init#10",
        "Sources/Helpers.swift::runGuarded",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.drive",
        "Sources/Helpers.swift::Future.then",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.drive",
        "Sources/Helpers.swift::Future.finish",
    );
    assert_edge(
        &dag,
        "Sources/Driver.swift::Driver.drive",
        "Sources/Helpers.swift::withToken",
    );
}

/// P19: Metatype `as: T.self` inference, generic collection `removeFirst()`, constrained generic
/// field instantiation, integer arithmetic typing, tuple `typealias` `.0` access, `catch let x as T`,
/// protocol property getters, comparison/append contextual members, switch patterns, and subscripts.
#[test]
fn swift_metatype_generics_tuples_subscripts_catch_casts_and_patterns() {
    let dag = build_calls_dag(
        "swift_metatype_generics_tuples_subscripts_catch_casts_and_patterns",
        &[
            (
                "Sources/Model.swift",
                "public struct CustomError: Error {\n    public var code: Int { 42 }\n}\n\npublic struct Metric {\n    public static func millis(_ n: Int) -> Metric { Metric() }\n    public static func <= (lhs: Metric, rhs: Metric) -> Bool { true }\n}\n\npublic struct Flag: Equatable {\n    public static var alpha: Flag { Flag() }\n}\n\npublic struct Item {\n    public init(tag: Int) {}\n    public func ping() {}\n}\n\npublic struct Ring<Element> {\n    public mutating func removeFirst() -> Element { fatalError() }\n    public subscript(index: Int) -> Element { fatalError() }\n}\n\npublic struct Holder<Value> {\n    public var value: Value { fatalError() }\n}\n\npublic protocol Handler {\n    func handle()\n}\n\npublic protocol Service {\n    var router: Item { get }\n}\n\nextension Service {\n    public func dispatch() {\n        router.ping()\n    }\n}\n\nextension Int {\n    public func aligned() -> Int { self }\n}\n",
            ),
            (
                "Sources/Engine.swift",
                "public typealias WorkerPair = (Item, Int)\n\npublic struct Engine<H: Handler> {\n    private let box: Holder<H>\n    private var ring: Ring<Item>\n\n    func unwrap<T>(_ raw: Any, as type: T.Type) -> T { fatalError() }\n\n    public mutating func run(raw: Any, pair: WorkerPair, delta: Metric, flag: Flag) {\n        let item = self.unwrap(raw, as: Item.self)\n        item.ping()\n        let first = self.ring.removeFirst()\n        first.ping()\n        self.ring[0].ping()\n        self.box.value.handle()\n        pair.0.ping()\n        let needed = 4 + 1\n        _ = needed.aligned()\n        var list: [Item] = []\n        list.append(.init(tag: 1))\n        if delta <= .millis(0) {}\n        switch flag {\n        case .alpha:\n            break\n        default:\n            break\n        }\n        do {\n            throw CustomError()\n        } catch let err as CustomError {\n            _ = err.code\n        } catch {}\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Sources/Model.swift::Service.dispatch",
        "Sources/Model.swift::Service.router",
    );
    assert_edge(
        &dag,
        "Sources/Engine.swift::Engine.run",
        "Sources/Model.swift::Item.ping",
    );
    assert_edge(
        &dag,
        "Sources/Engine.swift::Engine.run",
        "Sources/Model.swift::Ring.subscript",
    );
    assert_edge(
        &dag,
        "Sources/Engine.swift::Engine.run",
        "Sources/Model.swift::Handler.handle",
    );
    assert_edge(
        &dag,
        "Sources/Engine.swift::Engine.run",
        "Sources/Model.swift::Int.aligned",
    );
    assert_edge(
        &dag,
        "Sources/Engine.swift::Engine.run",
        "Sources/Model.swift::Item.init",
    );
    assert_edge(
        &dag,
        "Sources/Engine.swift::Engine.run",
        "Sources/Model.swift::Metric.millis",
    );
    assert_edge(
        &dag,
        "Sources/Engine.swift::Engine.run",
        "Sources/Model.swift::Flag.alpha",
    );
    assert_edge(
        &dag,
        "Sources/Engine.swift::Engine.run",
        "Sources/Model.swift::CustomError.code",
    );
}
