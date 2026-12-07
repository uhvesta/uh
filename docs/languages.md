# Languages

`uh` parses source files with tree-sitter grammars and lowers each file into a language-agnostic intermediate form (HIR): callables, call sites, types, fields and imports. A shared resolver links call sites to targets across the workspace. No compiler, language server or build step runs.

## Supported languages

`uh` supports 11 languages. TypeScript and JavaScript count as one; C and C++ count as two, though one adapter handles both.

| Language | Files matched | Adapter id |
| :--- | :--- | :--- |
| Rust | `.rs` | `rust` |
| Go | `.go` | `go` |
| Java | `.java` | `java` |
| Python | `.py` `.pyi` | `python` |
| TypeScript / JavaScript | `.ts` `.mts` `.cts`, `.tsx`, `.js` `.mjs` `.cjs`, `.jsx` | `ts`, `tsx`, `js`, `jsx` |
| C | `.c` `.h` | `cpp` |
| C++ | `.cc` `.cpp` `.cxx` `.hh` `.hpp` `.hxx` | `cpp` |
| Swift | `.swift` | `swift` |
| Zig | `.zig` | `zig` |
| Starlark | `.bzl` `.star`, and files named `BUILD`, `BUILD.bazel`, `WORKSPACE`, `WORKSPACE.bazel`, `WORKSPACE.bzlmod`, `MODULE.bazel`, `REPO.bazel`, `<stem>.MODULE.bazel`, `<stem>.BUILD`, `<stem>.BUILD.bazel`, `BUILD.<name>.bazel` | `starlark` |
| Protocol Buffers | `.proto` | `proto` |

Bare `BUILD.<suffix>` files (`BUILD.in`, `BUILD.out`, `BUILD.zlib`) are never indexed. Files matching no adapter are skipped. Use the adapter id in `--bridge-include` / `--bridge-exclude` rules (see [Bridge rules](#bridge-rules)).

### Which directories are walked

`uh` walks every directory under `PATH` except these:

- Version-control metadata and package-manager install trees, by name: `.git`, `.hg`, `.svn`, `.jj`, `.zig-cache`, `node_modules`.
- Build output and vendored dependencies, only when the directory shows it is one, never by name alone:
    - `target` holding `CACHEDIR.TAG` or `.rustc_info.json` (Cargo), or next to `Cargo.toml`, `pom.xml` or `build.sbt`;
    - `vendor` holding `modules.txt` (`go mod vendor`), or next to `go.mod`, `Cargo.toml`, `composer.json` or `Gemfile`;
    - `zig-out` and `zig-pkg` next to `build.zig` (or `build.zig.zon`);
    - `bazel-*` next to `MODULE.bazel`, `WORKSPACE` or `WORKSPACE.bazel`.

  So a source package named `target` or `vendor` (a Go `internal/target`, a Rust `src/target/` module) is indexed.
- Directory symlinks, which are never followed (to avoid cycles; file symlinks are followed, and in cached git runs `uh` checks their targets by stat identity or content hash rather than trusting git's link-text entry).

Go files are also skipped where the go tool ignores them: under a `testdata/` directory or a directory whose name starts with `_` or `.` (such as `_examples/`), and when the file name starts with `_` or `.`. Imports into an unindexed package of a workspace Go module (such as `testdata/`) are reported unresolved (`package of the workspace module not indexed: <dir>/`). Files of other languages in those directories are still indexed, and `uh parse` reads any file it is given.

`.gitignore` is not consulted: generated code that is part of the program, such as protobuf or other codegen output, is usually ignored by git but still called by the code you analyse. To leave a tree out, point `PATH` elsewhere.

!!! note "C files use the `cpp` id"
    `.c` and `.h` files use the C/C++ adapter, so their id is `cpp`. A bridge rule written as `c` matches nothing.

To see what `uh` extracts from a file, run `uh parse`:

```console
$ uh parse examples/demo/c/checksum.c
examples/demo/c/checksum.c: package <none>
  import L1: "checksum.h"
  import L1: "checksum.h#impl"
  fn L3-L19: acme_crc16
  fn L21-L42: acme_verify_frame
    call L37: acme_crc16()
  ...
```

`examples/demo/` is a small project with one folder per language. Flags for `uh parse` and `uh graph`: [CLI reference](reference/cli.md). Output formats: [Graphs](graph.md).

## Support matrix

| Language | Call graph | Type graph | Scoped AST diff | Test files | Inline tests | OS-tagged files | Proto-generated names |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Rust | yes | yes | yes | yes | yes | no | yes |
| Go | yes | yes | yes | yes | no | yes | yes |
| Java | yes | yes | yes | yes | no | no | yes |
| Python | yes | yes | yes | yes | no | no | no |
| TypeScript / JavaScript | yes | yes | yes | yes | no | no | no |
| C / C++ | yes | yes | yes | yes | no | yes | yes (C++) |
| Swift | yes | yes | yes | yes | yes | no | yes |
| Zig | yes | yes | yes | yes | yes | yes | no |
| Starlark | yes | yes | yes | yes | no | no | no |
| Protocol Buffers | yes | yes | no | yes | no | no | n/a |

- **Call graph**: `uh graph --layer calls` (the default).
- **Type graph**: `uh graph --layer types`. Edges come from struct fields, embeds/extends, implements and type aliases, built from declarations only. Proto messages are structs; services are interfaces. Starlark `provider(...)` and module-level `struct(...)` bindings are types.
- **Scoped AST diff**: the opt-in structural diff (`uh review --ast-diff`). All grammars except Protocol Buffers are wired in.
- **Test files**: path rules that mark test code (table below). `uh graph --exclude-tests` omits their declarations from the graph while still reading them so production calls into test code stay `unresolved`, never external boundaries.
- **Inline tests**: test code in a non-test file is marked per callable. Rust: `#[test]` and items inside `#[cfg(test)]`. Swift: `XCTestCase` subclasses and `@Test` declarations. Zig: `test "..." { }` blocks.
- **OS-tagged files**: Files that build on only some operating systems never link to files whose OS set excludes theirs. Go: `_GOOS` / `_GOOS_GOARCH` file name suffixes and `//go:build` (or `// +build`) lines. A Go file the go tool never builds into its package is kept apart, as `go/build` does: a `//go:build ignore` file (or any constraint no OS satisfies) is its own one-file program whose functions only it can call (files the go tool skips outright are not indexed; see [Which directories are walked](#which-directories-are-walked)). C/C++: platform names in the file name or directory (`foo_windows.cc`, `posix/`). Zig: a file-level `pub fn available() bool` gate on `builtin.os.tag`.
- **Proto-generated names**: calls on code generated from a `.proto` file link back to it (see [Protocol Buffers bridge](#protocol-buffers-and-grpc)).

### Test file rules

| Language | A file is test code when |
| :--- | :--- |
| Rust | it is under a `tests/`, `benches/` or `testdata/` directory, its name ends in `_test.rs` or `_tests.rs`, or it is named `tests.rs` or `test_utils.rs` |
| Go | its name ends in `_test.go` |
| Java | it is under `javatests/`, a test source set (`src/test/`, `src/it/`, `src/testFixtures/`, `src/test-*/`, `src/test_*/`, or `src/<name>Test/` such as `src/integrationTest/` and `src/androidTest/`) or a `test/` or `tests/` directory outside any `src/` tree, or its class name follows a Maven test pattern: it ends in `Test`, `Tests`, `TestCase`, `IT` or `ITCase`, or starts with the word `Test` (`TestParser`, not `Testimonial`); nothing under `src/main/` is test code |
| Python | it is under a `tests/` directory, or its name starts with `test_` or ends in `_test.py` |
| TypeScript / JavaScript | it is under `__tests__/`, `__mocks__/`, `test/`, `tests/` or `test-d/`, or its name contains `.test.` or `.spec.` |
| C / C++ | it is under `test/` or `tests/`, or its stem ends in `_test` or starts with `test_` |
| Swift | any parent directory name ends in `Tests`, or its name ends in `Tests.swift` or `Test.swift` |
| Zig | it is under a `tests/` directory, or its name ends in `_test.zig` |
| Starlark | it is under `tests/` or `testdata/`, or its name ends in `_test.bzl` or `_tests.bzl` |
| Protocol Buffers | its name ends in `_test.proto` |

## How calls are resolved

Resolution is static. Each call site passes through four stages in order:

1. **Imports**: a qualified call through an import (`fmt.Println`, `util.Helper`) binds to that import, unless a local binding shadows the name.
2. **Package-qualified calls**: a qualified call into a workspace package or module binds to the callable there.
3. **Receiver methods**: for `s.Run()` or `s.store.Save()`, the receiver's type comes from local type propagation (declarations, assignments, fields, return types, generic arguments) and the method is looked up on that type and its bases.
4. **Bare calls**: `helper()` binds to a local closure or function table, then the same file, then the same package or directory where the language allows it, then dot/glob imports and builtins.

A call that reaches nothing becomes an [external boundary](#external-boundaries) or an `unresolved_internal` entry with a reason such as `unknown receiver type`, `builtin method name on untyped receiver` or `method not found on receiver type` (see [unresolved reasons](graph.md#unresolved_internal)). `uh graph --strict` fails if any unresolved internal call remains.

### Import and module resolution

| Language | How an import maps to workspace files |
| :--- | :--- |
| Rust | `crate::`, `self::` and `super::` paths map to `<m>.rs` or `<m>/mod.rs`, then enclosing modules up to the crate root's `lib.rs` / `main.rs`. `mod x;` links `x.rs` or `x/mod.rs` (and `#[path = "..."]` targets, including `#[cfg(test)]` modules) when exactly one exists. Other crates resolve to workspace files when the crate is in the workspace (`Cargo.toml` package names, `[lib] path`, and dependency aliases). |
| Go | An import path names a package directory. Files in one directory share a package, so lowercase names are visible across them. `go.mod` module paths and `go.mod` / `go.work` `replace` directives are read. |
| Java | Imports name packages and types, matched by key. A file's module is its declared package. On-demand imports (`import com.foo.*;`) put type names in scope (verified against the generated JDK 21 table for JDK packages). |
| Python | Candidates in order: package `a/b/__init__.py`, module `a/b.py`, then the package directory. A `.pyi` stub binds only when no source file exists; a stub beside its `.py` adds no callables to the graph. Relative imports start from the importer's package. Absolute imports are tried under ancestor source roots, the importer's own directory (not for stdlib names) and the repo root. |
| TypeScript / JavaScript | Relative specifiers (`./util`, `../a/b.js`) map to files; a `.js` import also tries `.ts` / `.tsx`. Bare specifiers resolve in order through `package.json` `#` `imports`, the nearest `tsconfig*.json` / `jsconfig*.json` (`paths` with `extends` chains and `baseUrl`), and workspace packages (`package.json` `workspaces` / `exports` / `source` / `module` / `main` / `types` and `pnpm-workspace.yaml`). Missing build targets (`dist`, `build`, `lib`, `out`, `esm`, `cjs`, `es`, `types`, or `.js`/`.d.ts`) map to their `src`/`.ts`/`.tsx` twin. Unmapped bare package specifiers are external. JavaScript files see and satisfy TypeScript declarations, and `.d.ts`/`.d.mts`/`.d.cts` files beside source files act as shadowed declaration stubs. |
| C / C++ | `#include "x.h"` searches the includer's directory first. A bare call binds to a function visible through the file's (transitive) includes, nearest include first. |
| Swift | `import M` maps to `<ancestor>/Sources/M`, nearest first. A file's module is its SwiftPM target directory. |
| Zig | `@import("x.zig")` resolves relative to the importing file. Imported declarations are reached only through the import binding. |
| Starlark | `load("//pkg:f.bzl", ...)` (and `@//`, `@@//`, `@repo//` for workspace repos) maps relative to the nearest enclosing Bazel repository (`MODULE.bazel`, `WORKSPACE`, `WORKSPACE.bazel`, `WORKSPACE.bzlmod`, `REPO.bazel`); `:f.bzl` maps to the loading file's directory, then each ancestor. `*.BUILD` / `*.BUILD.bazel` / `BUILD.*.bazel` overlays for external repositories never bind `//` or package-relative labels to workspace files. Other repositories' labels (`@repo//...`) are external. |
| Protocol Buffers | `import "a/b.proto";` is matched to the file path by the shared resolver. |

### Per-language rules

The adapters tell the resolver how each language binds names.

| Language | Bare `m()` in a method means `this.m()` | Self-calls dispatch to subclass overrides | Bare call may bind to a sibling file in the same directory | Bare call may bind to the workspace's only function of that name | Interfaces matched by |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Rust | no | no | no | yes | declaration (`impl Trait for`) |
| Go | no | no | yes | no | method set, identical types |
| Java | yes | yes | no | no | declaration |
| Python | no | yes | no | no | method set |
| TypeScript / JavaScript | no | yes | no | no | method set |
| C / C++ | yes | no | yes | yes | method set |
| Swift | yes | yes | yes | yes | declaration |
| Zig | yes | no | no | no | method set |
| Starlark | no | no | no | no | method set |
| Protocol Buffers | no | no | no | no | method set |

Other language-specific behavior:

- **Overloads and redefinitions**: Python has no overloading; a later `def` of the same name replaces an earlier one in the same block or an enclosing block (`superseded_at`): the earlier stays a node, but calls bind it only from code before the redefinition. A `def` (or conditional import) in an `if`/`else`/`try` branch stays an `alternative-definition` candidate, and a decorated `def` stays reachable (the decorator may have registered it). Java overloads accumulate across a class hierarchy, follow JLS 15.12.2 overload phases (strict, boxing/unboxing, varargs) and override-equivalence rules across generic signatures, and obey JLS shadowing (local classes, parameters, and same-package types over `java.lang.*`); in C++ a member name hides all inherited overloads of that name.
- **Provided and generated members**: in Rust, Java and Swift, a method missing on a resolved workspace type (trait default methods, derives, blanket impls, `java.lang.Object`, protocol extensions) becomes an external `provided` boundary, not an unresolved call. A method of a known standard trait (Rust `default`, `clone`, `to_string`) is instead the trait's stdlib boundary (`ext::core::default.Default.default`), a method on a type alias of an external type is that type's (`ext::std::collections.HashMap.get`), and a Java enum's `valueOf`, `values`, `name` and `ordinal` are `java.lang.Enum`'s (`ext::java.lang.Enum.valueOf`, which returns the enum). Java also synthesizes Lombok-generated ids (`@Data`, `@Value`, `@Getter`, `@Setter`, `@Builder`, `@SuperBuilder`, `@AllArgsConstructor`, `@RequiredArgsConstructor`, `@NoArgsConstructor`, `@Log*`, and `@With` `withX` copy methods).
- **Whole-module imports and JDK table**: in Java and Swift, an unresolved capitalized name (`Text("hi")`, `JSONDecoder().decode()`) becomes an external boundary of the file's whole-module imports. Java uses a generated JDK 21 table (`crates/uhdiff-java/src/jdk_api.rs`, generated by `crates/uhdiff-java/tools/GenJdkApi.java` and `jdk_api_rs.py`): JDK types absent from it stay `Unknown`, and generic/lambda inference types functional interface SAM parameters and collection/stream/`Optional` element lambdas.
- **Glob imports**: in Python a later `from m import *` rebinds names an earlier one bound. It binds the names `m`'s `__all__` lists (a literal list or tuple, also grown with `+=`, `.extend` and `.append`; an underscore name included when listed), else, when there is no `__all__` or it is computed, every name not starting with `_`; a package `__init__.py` that itself star-imports passes them on. Elsewhere two globs bringing in one name are ambiguous.
- **Name-only fallbacks** (the same-directory and workspace-unique columns above) never cross languages, never reach a function the caller cannot see (a C `static` of another file, a Swift `private`, a Go unexported or Rust `pub(crate)` function of another module), and in Go only reach files of the caller's own `package` clause (a `foo_test` or `main` file shares the directory, not the package; non-test code never reaches a `_test.go` file). They run after an external glob import (`use rayon::*`) and a language builtin, which bind the name first. The one bridge is the C ABI: a bare Rust, Swift or Zig call may reach a C/C++ function, and a C/C++ call a Rust or Zig function, always `possible`; in Go, cgo calls `C.<fn>` link to C functions in the package directory (or `possible` across C sources).
- **Go**: type conversions (`pkg.T(x)`, `http.HandlerFunc(f)`, stdlib conversions) are not calls and type their values. Local function-variable reassignments are flow-sensitive in straight-line code (strong updates keep calls `certain`), while closures capture variables and see later assignments, loop bodies see loop-carried reassignments, and multi-path or unknown joins stay `possible` (`reassignable-binding`). The adapter's `ERROR_RESULTS` table types the trailing `error` return slot of listed standard-library functions. A package-level `var f = func() { ... }` becomes a function callable named `f`, and calls through package-level function variables (including same- and cross-package reassignments such as `pkg.F = impl`) are `possible` (`reassignable-binding`).
- **Python**: local typing handles element and union types (`Optional`, `Annotated`, `Union`, `X | None`), `typing` special forms (`TypedDict`, `TypeVar`, `NewType`, `Protocol`, `Self`, `cast`), `match` arms, and operator dunders (`+` -> `__add__`, `in` -> `__contains__`, `for` loops -> `__iter__` -> `__next__`, indexing -> `__getitem__`, f-strings -> `__format__`/`__str__`/`__repr__`). In pytest tests and fixtures, parameters without defaults resolve to matching `@pytest.fixture` / `conftest.py` fixtures.
- **Rust**: `x.m()` runs an inherent method before an in-scope trait method of the same name; a trait's methods are callable only where the trait is in scope, and a standard type's inherent method (`Vec::len`) wins over a workspace blanket trait. Generic-aware stdlib tables (`std_sigs`) type standard containers and closures, and symbolic deferred type expressions (`finish_type`) finish cross-file member and call return types against the workspace index without reparsing.
- **TypeScript / JavaScript**: module-level runtime globals (`window.Store = ...`, `globalThis.*`) and UMD wrappers (`(function (root, factory) { ... })`) bind both module exports and workspace globals; standard-library tables type built-in return values (`JSON.parse`, DOM/Node APIs) and callback parameters (`addEventListener`, Node `fs` callbacks).
- **Starlark**: `name = rule(implementation = _impl, ...)` (also `aspect`, `repository_rule`, `module_extension`, `macro`, `subrule`, `transition`) is a callable that calls its implementation function, and the transitions, aspects and subrules it lists (`cfg`, `aspects`, `subrules`). Loaded symbols resolve by original name in the loaded file, even when aliased. Nested `def`s are callables named `outer.inner`. Module-level code (BUILD targets, `MODULE.bazel` directives, `.bzl` top-level initializers) belongs to the file's `module-init` node: a BUILD target links to the loaded macro or rule it instantiates, a native rule (`cc_library`, `genrule`) is `ext::native.<rule>`, and `use_extension("//pkg:f.bzl", "ext")` links to the extension. A module-level `x = factory(_impl)` that passes a function of the file (`x_test = unittest.make(_impl)`), a lambda, a re-exported member (`join = paths.join`) and a `provider(init = _init)` are callables too. Calls through module-level dispatch tables (`_HANDLERS[k]()`) link `possible` to each entry. Calls on Bazel's context objects are `ext::bazel.ctx.<method>`, `ext::bazel.ctx.actions.<method>`, `ext::bazel.repository_ctx.<method>` and `ext::bazel.module_ctx.<method>`, typed from the rule kind an implementation is passed to or from the conventional parameter names (`ctx`, `rctx`, `repository_ctx`, `mctx`, `module_ctx`).

## Dispatch kinds

Each call-graph edge has a `dispatch` value. [Graphs](graph.md) describes the JSON field.

| `dispatch` | Meaning |
| :--- | :--- |
| `direct` | Static call to a concrete function or method. |
| `dynamic_dispatch` | Interface, trait or virtual call to implementing types, when the interface is outside the workspace or the receiver admits only some implementations. |
| `non_virtual` | A call bound past overrides (`super.m()`, `Base.m(self)`): only the named method runs. |
| `override` | Not a call: from an overridable method or bodyless declaration to an override or implementation that may run instead. |
| `generated` | Through generated code: a gRPC stub method to the proto rpc, or a proto rpc to the workspace method that implements it. |
| `function_ref` | An indirect function-value reference (see [Indirect function references](#indirect-function-references)). |
| `bridge` | Diff mode only. A synthesized edge across unchanged intermediate callables. |

## Possible edges

An edge is `certain` when the call provably reaches the target. It is `possible` when the resolver found the target but cannot prove the call reaches it. Possible edges are kept, not dropped. Each carries exactly one reason from a closed set. In JSON, a possible edge has `"confidence": "possible"` and a `reason`; certain edges omit both.

| `reason` | Meaning |
| :--- | :--- |
| `ambiguous-overload` | Several overloads fit the call and none is preferred. |
| `dispatch-no-evidence` | The target is an interface implementer, and nothing shows the receiver can hold that type. |
| `fallback-name-match` | The target was found by name outside the call's scope: the workspace's only function of that name, or one in the same directory. |
| `unresolved-include` | The target is declared in a header whose include did not resolve. Defined in the set, but the current resolver does not emit it. |
| `alternative-definition` | Several definitions share the target's owner, name and signature (alternative platform branches, `ImportError` fallbacks, Zig comptime alternatives). Which one runs is unknown. |
| `reassignable-binding` | The call goes through a function value that may be reassigned: a package-level one (every Go package-level function value), or one of several bindings reaching the call. |
| `decorator-wrapped` | The call goes through a function wrapped by a non-marker decorator (Python); the wrapper may or may not call the body. |
| `external-shadowing` | A bare call bound to an enclosing class's method, which a same-named method on a supertype outside the workspace would shadow. |
| `union-member` | The receiver is annotated as a union (`A \| B`) whose members reach different targets; which member the value holds is unknown. |
| `external-passthrough` | The receiver is an untyped value returned by external code, and a workspace type that flowed into that call (as an argument, type argument, class literal or receiver type argument) declares the called method. |

In the web UI possible edges are drawn dashed; see [Web UI](web-ui.md).

## External boundaries

A call leaving the workspace ends at an external boundary node (`ext::...`). Each boundary has a `kind`:

| `kind` | Meaning |
| :--- | :--- |
| `stdlib` | The language's standard library. |
| `dependency` | A third-party package not in the workspace, or a `provided` method (see above). |
| `interface` | An abstract workspace interface method with no workspace implementation. |
| `generated` | A generated member of a workspace proto type (a message accessor or builder method). |

A boundary ID names the module, the type and the method a call reaches (`ext::net/http.Client.Get`, `ext::std::fs.read_to_string`); see [External boundaries](graph.md#external_boundaries) for the full scheme.

`uh graph --boundaries all` (default) keeps every boundary, `third-party` keeps only `dependency` boundaries (dropping `stdlib`, `interface` and `generated` boundaries), and `none` drops them all.

An import is standard library when:

| Language | Standard-library rule |
| :--- | :--- |
| Rust | the path starts with `std`, `core`, `alloc` or `proc_macro` |
| Go | the first path segment has no `.` (`fmt`, `net/http`) |
| Java | the package is the JDK's: `java.`, `jdk.`, `sun.`, the `javax.` packages Java SE ships (`javax.swing`, `javax.xml`, `javax.crypto`, `javax.sql`, `javax.net`, `javax.annotation.processing`, `javax.lang.model`, `javax.tools`, ...), or `com.sun.net.httpserver`, `com.sun.management`, `com.sun.source`, `com.sun.jdi`, `org.w3c.dom`, `org.xml.sax`, ...; other `javax.` packages (`javax.servlet`, `javax.persistence`, `javax.inject`, `javax.ws.rs`, and `javax.xml.bind`, `javax.xml.ws`, `javax.xml.soap`, removed from the JDK in Java 11) are libraries |
| Python | the top-level module is in the built-in stdlib module list |
| TypeScript / JavaScript | the specifier starts with `node:` |
| C / C++ | the header is in the built-in standard header list |
| Swift | the root module is a Swift standard library, Apple SDK or platform module |
| Zig | the import is `std` or `builtin` (or starts with `std.` / `builtin.`) |
| Starlark | the label starts with `@bazel_tools//` |
| Protocol Buffers | the path starts with `google/protobuf/` |

Language builtins (`len`, `sizeof`, `println!`, common container methods) are not graph nodes.

## Cross-language links

### Protocol Buffers and gRPC

For each `.proto` file with a `package`, the proto adapter computes the names that protoc and the gRPC plugins generate in other languages. The resolver matches references in those languages against them.

| Target language | Generated names recognized |
| :--- | :--- |
| Java | `protoc java_out` and grpc-java classes, honoring `java_package`, `java_outer_classname` and `java_multiple_files` |
| Go | `go_package` types, `FooClient`, `FooServer`, `UnimplementedFooServer`, `UnsafeFooServer`, and the functions `NewFooClient`, `RegisterFooServer` |
| C++ | `pkg::Msg` (nested as `pkg::Outer_Inner` and `pkg::Outer::Inner`), `pkg::Svc`, `pkg::Svc::Stub`, `StubInterface`, `Service`, `CallbackService` |
| Rust | prost and tonic: `pkg::Msg`, `pkg::svc_client::SvcClient`, `pkg::svc_server::{Svc, SvcServer}` |
| Swift | swift-protobuf and grpc-swift 1.x: `Pkg_Sub_Msg`, honoring `swift_prefix` |

Each generated gRPC name is either a client stub (Go `FooClient`, Java `*Stub`, Rust `FooClient`, C++ `Stub`, Swift `*Client`) or a server base (Go `FooServer` / `UnimplementedFooServer` / `UnsafeFooServer`, Java `FooImplBase` / `AsyncService`, Rust `foo_server::Foo`, C++ `Service`, Swift `*Provider`). This produces `generated` edges in two directions:

- a call on a gRPC stub method goes to the proto `rpc` it invokes. The stub's type follows from its declaration or from the generated factory that made it: Go `pb.NewFooClient(conn)`, Java `FooGrpc.newBlockingStub(ch)`, Rust `FooClient::connect(addr).await?` and `FooClient::new(channel)`. Streaming rpcs type their per-rpc stream handles and observers (unary, server-streaming, client-streaming, bidirectional) across Go (`ServerStreamingClient`, `ClientStreamingClient`, `BidiStreamingClient` and server stream handles), Java (`StreamObserver`, async/blocking/future stubs), C++ (`ClientReader`, `ClientWriter`, `ClientReaderWriter`) and Rust (`tonic` streaming responses);
- a proto `rpc` goes to each workspace method that implements it, requiring positive evidence that the type serves the service: embedding or extending a generated *server* base (a type that only embeds or extends a client stub, such as a Go `struct{ pb.FooClient }` decorator, implements nothing), an interface-compliance conversion to the generated server interface (Go `var _ pb.FooServer = (*T)(nil)`), or passing a value of the type to a generated registration call (`pb.RegisterFooServer(s, impl)`, `s.RegisterService(&pb.Foo_ServiceDesc, impl)`, `add_FooServicer_to_server(impl, server)`). Only when a Go service has no evidenced implementation at all does a Go type with the full rpc method set (taking proto messages and no `grpc.CallOption`, and holding no client stub) become a `possible` implementation (`dispatch-no-evidence`).

Other member calls on generated types become `generated` external boundaries, not unresolved calls. Chains keep the generator's types: `u.GetAddr().GetCity()` is a member of the field's message, and builder steps (`Msg.newBuilder().setX(..).build()`) are members of the message. A Go `go_package` without a domain (`"foopb"`, as Bazel repos write it) matches an import path ending in the `.proto`'s directory and that name (`<module>/proto/foopb`). When two `.proto` files declare the same names (a vendored copy), the edges to and from both are `possible` (`alternative-definition`). Generated code checked into the workspace (`*.pb.go`, `FooGrpc.java`) is ordinary workspace code: calls resolve to it, not to generated boundaries.

Names that depend on the `.proto` file's path are not generated: Python `foo_pb2`, C++ `foo.pb.h` and the default Java outer class `FooProto`. Python and TypeScript have no generated-name support.

### Bridge rules

In diff mode, `uh graph --bridges` keeps only changed callables and adds `bridge` edges across unchanged ones between them. `--bridge-include` and `--bridge-exclude` filter those edges by language at each end. `--bridge-exclude` also drops matching direct cross-language edges.

| Rule | Matches |
| :--- | :--- |
| `<lang>` | any bridge with `<lang>` at either end |
| `<lang_a>:<lang_b>` | bridges between the two languages, either direction |
| `same` | bridges whose ends are in the same language |
| `cross` | bridges whose ends are in different languages |

Languages are adapter ids from the [table above](#supported-languages). Accepted aliases: `rs` for `rust`, `py` for `python`, `typescript` for `ts`, `javascript` for `js`, `c++` / `cc` / `cxx` for `cpp`, `bazel` / `bzl` for `starlark`, `protobuf` for `proto`. Rules are case-insensitive.

```console
$ uh graph . --base main --bridge-include cross --bridge-exclude starlark
```

Full flag details: [CLI reference](reference/cli.md#uh-graph).

!!! note "Starlark targets do not link to their sources"
    Starlark files resolve within Starlark: `load()` labels, rule implementation functions, providers and struct namespaces. A `BUILD` target does not link to the files in its `srcs`.

## Indirect function references

A `function_ref` edge links a callable to a workspace function or method it names as a value without calling it:

- callbacks and higher-order function arguments;
- route and handler registrations;
- vtables and dispatch tables.

`uh graph` emits one for every such reference the extractor records (in every language) and the resolver links to a workspace callable, at the reference's line. A name that turns out to be a variable, a field or an external value gets no edge.

`uh review` adds more from a lexical pass. A table binding that holds workspace functions (`WAKER_VTABLE`, `ROUTES`, `routeMap`, `TASKS`) becomes its own node. The function using the table links to it, and the table links to each function it holds. One table propagates at most 32 targets. This pass scans source lines against workspace callables, using per-language comment and string rules, when `uh review` builds the base and head graphs.

The core resolver separately handles calls through local closures and function tables (stage 4 above). Calls through function values that may change get the `reassignable-binding` reason.

## Known limits

- **No type inference beyond local propagation.** Receiver types come from declarations, assignments, fields, return types and generic arguments in the source. A receiver whose type cannot be read this way is reported as `unknown receiver type`.
- **The type graph is structural.** It records fields, embedding/extension, implementations and aliases.
- **Macros are not expanded.** Rust `macro_rules!` definitions are callables, and item-position macro invocations whose body parses as items (`cfg_feature! { ... }`) are unwrapped; other macro bodies are not analyzed. A macro call that matches no workspace `macro_rules!` and is not a known builtin is reported as `unresolved macro`.
- **C/C++ preprocessor branches are not evaluated.** Declarations from all `#if` / `#else` branches are read; same-signature alternatives produce `alternative-definition` edges.
- **C++ self-calls do not dispatch to overrides.** Member functions are treated as non-virtual for `this->m()` calls.
- **Swift `#if os(...)`** guards regions, not files, so Swift files carry no OS tags.
- **Proto generated names** are computed from file contents only, not file paths (see above), and only for Java, Go, C++, Rust and Swift.
- **Scoped AST diff** is not available for `.proto` files.
