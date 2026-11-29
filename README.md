# uh

[![CI](https://github.com/uhvesta/uh/actions/workflows/ci.yml/badge.svg)](https://github.com/uhvesta/uh/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Rust](https://img.shields.io/badge/Rust-2024%20Edition-orange?logo=rust)](https://www.rust-lang.org/)
[![Bazel](https://img.shields.io/badge/Bazel-Hermetic%20LLVM%20%2B%20Rust-43a047?logo=bazel)](#building-formatting--releasing-bazel)
[![Languages](https://img.shields.io/badge/Languages-11-2563eb)](#languages)
[![Zero LSP](https://img.shields.io/badge/Analysis-Zero%20LSP%20%2F%20No%20Build-16a34a)](#why)
[![Offline Binary](https://img.shields.io/badge/Runtime-Single%20Offline%20Binary-0f172a)](#building-formatting--releasing-bazel)

A code review tool that shows a diff in the order the code runs, instead of in file order. It builds call and type graphs from tree-sitter parses, so it needs no compiler, no language server and no build step. It ships as a single binary (`uh`) with the web UI embedded in it.

![Control Flow reader in dark split view](docs/ui_snapshots/03_diff_flow_reader_dark_split.png)

## Why

Reviewing a big PR as a list of files means rebuilding the call stack in your head. `uh` parses base and head, resolves calls and types in both, and lays the changed code out along the call graph from entrypoints down to leaves.

It takes a git range, the working tree, a patch file, a GitHub PR URL or a GitHub commit URL.

What it gives you:
- **Control Flow, Structure & Files lenses**: read changes top-down by call graph, by class/struct/schema dependency order, or by directory tree—plus an interactive pan-and-zoom **Graph** canvas with a side diff drawer.
- **Move detection**: same-file shifts and cross-file moves render with explicit `BASE` / `HEAD` file-and-line provenance instead of noisy walls of green `+` lines.
- **Scoped AST diffs (`--ast-diff`)**: opt-in structural token-level diffs inside a function scope (ignoring reformatting noise while keeping clickable symbol links).
- **Inline peeks & draft comments**: click any underlined call or type reference to peek its definition and diff inline (nestable), attach draft comments anywhere, and copy as Markdown or post straight to GitHub.
- **SCCs, bridges & dynamic dispatch**: mutually recursive functions collapse into one node; unchanged middle hops become collapsible bridge edges; trait/interface/virtual calls show as dashed `possible` edges.
- **No build required**: runs offline on an unbuilt checkout and marks third-party calls as boundary edges instead of indexing dependencies.

## Try it live (no install) or on real example PRs

Browse three squash-merged PRs spanning all 11 supported languages plus real-world OSS PRs directly in your browser at **[uh.uhvesta.com](https://uh.uhvesta.com/)** (generated with `uh review --dump-html`), or run them locally to compare with GitHub's file-order diff:

| Example PR | Live Demo | Size | What it shows | Local command |
| :--- | :--- | ---: | :--- | :--- |
| **[PR #1](https://github.com/uhvesta/uh/pull/1)** · [`437cec2`](https://github.com/uhvesta/uh/commit/437cec24e6847506db7b9cd25e5b5b58b8b16d0b) | **[Open live](https://uh.uhvesta.com/pr1.html)** | 390 lines | **Adversarial refactor** (C++, Go, Java, Rust, Swift, Zig): cross-file moves, reorders + edits, bridge hops | `uh review https://github.com/uhvesta/uh/pull/1 --open` |
| **[PR #2](https://github.com/uhvesta/uh/pull/2)** · [`1237ec6`](https://github.com/uhvesta/uh/commit/1237ec6345329d873032edffd68f9993750bf88a) | **[Open live](https://uh.uhvesta.com/pr2.html)** | 412 lines | **Schema + AST diff** (Proto, Python, TS, C, Starlark): `Transfer` RPC, `RiskPolicy`, TS reformat + logic tweaks | `uh review https://github.com/uhvesta/uh/pull/2 --ast-diff --open` |
| **[PR #3](https://github.com/uhvesta/uh/pull/3)** · [`b8a237c`](https://github.com/uhvesta/uh/commit/b8a237ca11b0a5f8e4207e147c781a235ecab1e5) | **[Open live](https://uh.uhvesta.com/pr3.html)** | 286 lines | **Happy-path bugfix + tests** (Rust, Go, Java, TS): currency rounding fix + unit tests | `uh review https://github.com/uhvesta/uh/pull/3 --open` |
| **[tokio-rs/tokio#8819](https://github.com/tokio-rs/tokio/pull/8819)** | **[Open live](https://uh.uhvesta.com/tokio-8819.html)** | 5 files | **Real-world Rust PR** (MIT): `Waker::clone()` vtable preservation in `block_on` and `JoinSet` | `uh review https://github.com/tokio-rs/tokio/pull/8819 --open` |
| **[caddyserver/caddy#8400](https://github.com/caddyserver/caddy/pull/8400)** | **[Open live](https://uh.uhvesta.com/caddy-8400.html)** | 4 files | **Real-world Go PR** (Apache-2.0): handler read deadline vs `read_body` fix | `uh review https://github.com/caddyserver/caddy/pull/8400 --open` |
| **[bazelbuild/bazel#32604](https://github.com/bazelbuild/bazel/pull/32604)** | **[Open live](https://uh.uhvesta.com/bazel-32604.html)** | 31 files | **Real-world Java PR** (Apache-2.0): `ensureInputsPresent` input chunking across a large monorepo | `uh review https://github.com/bazelbuild/bazel/pull/32604 --open` |

See [examples/README.md](examples/README.md) for the full breakdown and local range commands.

## Install

### Homebrew (macOS & Linux)

```bash
brew install uhvesta/tap/uh
```

### Prebuilt Binary or Source

Download a prebuilt single `uh` binary from [GitHub Releases](https://github.com/uhvesta/uh/releases) (`darwin_arm64`, `linux_amd64`, `linux_arm64`), or build from source with Bazel (`bazel build -c opt //:uh`) or Cargo (`cargo build --release`).

```bash
# Example: macOS Apple Silicon (replace platform with linux_amd64 or linux_arm64 on Linux)
curl -fsSL https://github.com/uhvesta/uh/releases/latest/download/uh-v0.1.0-darwin_arm64.tar.gz \
  | tar -xz -C ~/.local/bin
```

## Using it

### Review

```bash
# uncommitted changes (or HEAD~1..HEAD if clean)
uh review --open

# branch / commit range, with opt-in scoped AST diff
uh review . main...HEAD --ast-diff --open

# GitHub PR or commit URL (uses your logged-in `gh` + local clone cache)
uh review https://github.com/owner/repo/pull/123 --open
uh review https://github.com/owner/repo/commit/<sha> --open

# patch file, stdin, or static exports
git diff main | uh review --diff - --open
uh review --dump-html review.html
uh review --json > review.json
```

### Review Queue

Start a persistent local review home page once with nothing to pass in, then submit PRs, commits, or local branches to it anytime from the CLI, an agent, or the browser (`~/.local/share/uhdiff/queue.json`, decoupled from `uh review` and analysis caches):

```bash
# start the persistent 2-column Review Home Page once
uh queue --port 7878 --open

# submit items to it anytime without restarting
uh queue add https://github.com/owner/repo/pull/123
uh queue add https://github.com/owner/repo/commit/<sha>
uh queue add /path/to/repo --target main --title "My draft" --body "Review notes..."
```

### Explore

Read an unfamiliar codebase's call graph, type graph and file tree with no diff:

```bash
uh explore --open
uh explore /path/to/repo --rev v2.0.0 --open
uh explore https://github.com/owner/repo --open
```

### Building on the Graph (`uh graph`)

Use `uh graph` and `uh parse` to script or build tools on top of the static graphs:

```bash
# call + type graphs as compact JSON (cached)
uh graph --layer both --json --cache /path/to/repo > graph.json

# compact flat binary .uhdm (~5x smaller, zero-copy mmap-friendly)
uh graph --binary --cache /path/to/repo > graph.uhdm

# diff graph with selective bridges (e.g. drop BUILD.bazel -> source, keep rust <-> proto)
uh graph --base main --head HEAD --bridges --bridge-exclude starlark --json .
uh graph --base main --head HEAD --bridges --bridge-include rust:proto --json .

# filter boundaries and fail CI on unresolved internal calls
uh graph --layer calls --boundaries third-party --exclude-tests --strict .

# inspect single-file HIR extraction
uh parse path/to/file.rs
```

Top-level JSON fields: `nodes` (`id`, `kind`, `file`, `start_line`, `end_line`, `topo_layer`, `changed`, `members`), `edges` (`from`, `to`, `dispatch`, optional `confidence`), `external_boundaries`, `unresolved_internal`, and `stats`.

### Config & Agent Skills

```bash
uh config set theme dark            # stored in ~/.config/uhdiff/config.toml
uh config set default_gh_account me
uh install                          # installs explicit-only skills for Claude, Codex, Antigravity, OpenCode, Copilot
```

## Languages

| Language | Extensions |
| :--- | :--- |
| Rust | `.rs` |
| Go | `.go` |
| Java | `.java` |
| Python | `.py` |
| TypeScript / JavaScript | `.ts` `.tsx` `.mts` `.cts` `.js` `.jsx` `.mjs` `.cjs` |
| C / C++ | `.c` `.h` `.cc` `.cpp` `.cxx` `.hh` `.hpp` `.hxx` |
| Swift | `.swift` |
| Zig | `.zig` |
| Starlark | `.bzl` `.star` `BUILD` `BUILD.bazel` `WORKSPACE` `MODULE.bazel` |
| Protocol Buffers | `.proto` |

## Building, Formatting & Releasing (Bazel)

Bazel is the primary build, test, lint, format and release system, with hermetic Rust (pinned from `Cargo.toml`) and zero-sysroot LLVM toolchains:

```bash
# build & test (Clippy + rustfmt + buildifier run automatically; pass --config=nolint to skip)
bazel build -c opt //:uh
bazel test //...

# format or check formatting across all languages (Rust, Starlark, JS/CSS/JSON, Python, Shell, YAML)
bazel run //:format
bazel run //:format.check

# hermetic UI/UX snapshot tests & PNG regeneration (uses pinned Chromium headless shell)
bazel test //crates/uhdiff:ui_ux_snapshots_test
bazel run //crates/uhdiff:ui_ux_snapshots_update

# cross-compile all release tarballs (darwin_arm64, linux_amd64, linux_arm64) in one command
bazel build -c opt //release:dist
```

Cargo (`cargo build --release`, `cargo test --workspace`) is kept working alongside Bazel for IDE / rust-analyzer ergonomics.

## Workspace Crates

| Crate | Purpose |
| :--- | :--- |
| [`crates/uhdiff`](crates/uhdiff) | Top-level `uh` CLI binary (`review`, `queue`, `explore`, `graph`, `parse`, `config`, `install`). |
| [`crates/uhdiff-review`](crates/uhdiff-review) | Diff extraction, move detection, local HTTP server, review queue, GitHub integration, and embedded web UI. |
| [`crates/uhdiff-pipeline`](crates/uhdiff-pipeline) | Parallel discovery, parse/resolution caching (`.uhdm` packfiles & shards), incremental diff orchestration, and cross-language bridges. |
| [`crates/uhdiff-hir`](crates/uhdiff-hir) | Language-agnostic High-level IR (`FileHir`, symbols, calls, types, imports, string interner) and adapter trait. |
| [`crates/uhdiff-index`](crates/uhdiff-index) | Workspace-wide symbol table, type/trait hierarchy index, and module/package resolution. |
| [`crates/uhdiff-resolve`](crates/uhdiff-resolve) | Static call-graph and type-dependency resolution, SCC condensation, and topological layering. |
| [`crates/uhdiff-report`](crates/uhdiff-report) | Compact JSON and zero-copy binary (`.uhdm`) DAG serialization. |
| [`crates/uhdiff-ast-diff`](crates/uhdiff-ast-diff) | Opt-in scoped structural AST diff engine (Patience/LCS anchor splitting + Dijkstra tree edit search). |
| [`crates/seated-tree`](crates/seated-tree) | Batch-oriented Rust tree-sitter runtime using bump arenas and SIMD scanning ([README](crates/seated-tree/README.md)). |
| [`crates/uhdiff-mmap`](crates/uhdiff-mmap) | Minimal memory-mapped file reader for zero-copy `.uhdm` cache shards. |
| `crates/uhdiff-{rust,go,java,python,ts,cpp,swift,zig,starlark,proto}` | Per-language tree-sitter → HIR extractors for all 11 supported languages. |
| [`crates/uhdiff-test-harness`](crates/uhdiff-test-harness) | Shared multi-file synthetic fixture runner and DAG assertion helpers for unit/integration tests. |
| [`crates/uhdiff-snapshot-runner`](crates/uhdiff-snapshot-runner) | Internal Bazel snapshot validator, benchmark runner, and CPU stack profiler. |
