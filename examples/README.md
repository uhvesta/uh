# uhdiff Polyglot Demo (`examples/demo/`)

A self-contained synthetic ledger & payment gateway (`acmecore`) spanning **all 11 languages** supported by `uhdiff`. Every demo PR below is a real, squash-merged pull request on `uhvesta/uh` (286–412 lines changed each) so you can compare GitHub's normal file-order diff against `uhdiff`'s call-graph, move-detection, schema, and scoped AST diff views.

## Languages Covered

| Language | Files |
| :--- | :--- |
| Rust | `rust/pipeline.rs`, `rust/pricing.rs`, `rust/pricing_test.rs` |
| Go | `go/service.go`, `go/ledger.go`, `go/service_test.go` |
| Java | `java/PaymentProcessor.java`, `java/Gateway.java`, `java/PaymentProcessorTest.java` |
| Python | `python/router.py`, `python/risk.py`, `python/test_router.py` |
| TypeScript | `ts/checkout.ts`, `ts/format.ts`, `ts/checkout.test.ts` |
| C | `c/checksum.h`, `c/checksum.c` |
| C++ | `cpp/parser.h`, `cpp/parser.cpp`, `cpp/parser_impl.cpp` |
| Swift | `swift/Session.swift`, `swift/SessionExtensions.swift` |
| Zig | `zig/ring_buffer.zig` |
| Protocol Buffers | `proto/ledger.proto` |
| Starlark | `starlark/BUILD.bazel` |

## Example PRs & Commits

### 1. Adversarial Refactor — [PR #1](https://github.com/uhvesta/uh/pull/1) · [`437cec2`](https://github.com/uhvesta/uh/commit/437cec24e6847506db7b9cd25e5b5b58b8b16d0b) (`+329 -61`, 12 files)
- **Cross-file pure moves**: `PacketParser::parse` (`cpp/parser.cpp` -> `cpp/parser_impl.cpp`) and `CheckoutSession.canRetry` (`swift/SessionExtensions.swift` -> `swift/Session.swift`), rendered with split `BASE`/`HEAD` provenance headers instead of fake green `+` walls.
- **Same-file reorder + edit**: `PaymentProcessor.charge` (`java/PaymentProcessor.java`) and `RingBuffer.pop`/`push` (`zig/ring_buffer.zig`).
- **Deep call-chain + bridge hops**: edits in `rust/pipeline.rs` + `rust/pricing.rs` (leaving `orchestrate_settlement` untouched) and `go/service.go` + `go/ledger.go` (leaving `AuditMiddleware` untouched).

```bash
uh review https://github.com/uhvesta/uh/pull/1 --open
# or directly by squash commit:
uh review https://github.com/uhvesta/uh/commit/437cec24e6847506db7b9cd25e5b5b58b8b16d0b --open
```

### 2. Schema + Scoped AST Diff — [PR #2](https://github.com/uhvesta/uh/pull/2) · [`1237ec6`](https://github.com/uhvesta/uh/commit/1237ec6345329d873032edffd68f9993750bf88a) (`+343 -69`, 9 files)
- **Protobuf & Python schemas**: adds `Transfer`, `BatchTransfer`, and `GetSettlementStatus` RPCs, removes `LegacyPing`, reorders messages in `proto/ledger.proto`, and expands `RiskPolicy` in `python/risk.py`.
- **Scoped AST diff showcase**: reformats `ts/checkout.ts` and `ts/format.ts` alongside two surgical logic tweaks (`Math.floor` -> `Math.round` and a `discount_exceeds_subtotal` guard).
- **C & Starlark**: frame header verification in `c/checksum.c` and target reorder/deps update in `starlark/BUILD.bazel`.

```bash
uh review https://github.com/uhvesta/uh/pull/2 --ast-diff --open
# or directly by squash commit:
uh review https://github.com/uhvesta/uh/commit/1237ec6345329d873032edffd68f9993750bf88a --ast-diff --open
```

### 3. Happy-Path Bugfix + Unit Tests — [PR #3](https://github.com/uhvesta/uh/pull/3) · [`b8a237c`](https://github.com/uhvesta/uh/commit/b8a237ca11b0a5f8e4207e147c781a235ecab1e5) (`+268 -18`, 6 files)
- Clean half-up currency rounding bugfix + `SurchargeBreakdown` + unit tests across Rust, Go, Java, and TypeScript.

```bash
uh review https://github.com/uhvesta/uh/pull/3 --open
# or directly by squash commit:
uh review https://github.com/uhvesta/uh/commit/b8a237ca11b0a5f8e4207e147c781a235ecab1e5 --open
```

### Queue All Three PRs Together

```bash
uh queue add https://github.com/uhvesta/uh/pull/1
uh queue add https://github.com/uhvesta/uh/pull/2
uh queue add https://github.com/uhvesta/uh/pull/3
uh queue --open
```
