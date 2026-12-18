# uh

[![CI](https://github.com/uhvesta/uh/actions/workflows/ci.yml/badge.svg)](https://github.com/uhvesta/uh/actions/workflows/ci.yml)
[![Docs](https://github.com/uhvesta/uh/actions/workflows/docs.yml/badge.svg)](https://uh.uhvesta.com/docs/)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

`uh` is a code review tool that organizes a diff along static call-graph and type-dependency relationships instead of alphabetical file order. It parses base and head with tree-sitter, resolves static calls and types in both, and lays changed code out from callers to callees as a navigational aid (not a runtime execution trace—reachability, async scheduling, concurrency, and dynamic dispatch are only approximated statically, with uncertain targets marked as `possible` edges). It needs no compiler, language server or build step. It ships as one binary with the web UI embedded.

**Docs:** [uh.uhvesta.com/docs](https://uh.uhvesta.com/docs/) · **Live demos:** [uh.uhvesta.com](https://uh.uhvesta.com/)

![Control Flow reader in dark split view](docs/ui_snapshots/03_diff_flow_reader_dark_split.png)

## Example

```bash
cd your-repo
uh review --open                                         # uncommitted changes to tracked files, or HEAD~1..HEAD if none
uh review . main...HEAD --open                           # a branch
uh review https://github.com/owner/repo/pull/123 --open  # a GitHub PR (uses your `gh` login)
```

`uh review` starts a local server on `127.0.0.1` and opens the review in your browser. Use `--dump-html <file>` to write a self-contained HTML file, or `--json` to print the payload.

## Live demos

Each demo is a static file made with `uh review --dump-html`. Add `?view=classic` for file order.

| Demo | Source | What it shows |
| :--- | :--- | :--- |
| [pr1.html](https://uh.uhvesta.com/pr1.html) | [PR #1](https://github.com/uhvesta/uh/pull/1) | Cross-file moves, reorders plus edits, bridge hops (C++, Go, Java, Rust, Swift, Zig) |
| [pr2.html](https://uh.uhvesta.com/pr2.html) | [PR #2](https://github.com/uhvesta/uh/pull/2) | Schema changes and scoped AST diff (Proto, Python, TS, C, Starlark) |
| [pr3.html](https://uh.uhvesta.com/pr3.html) | [PR #3](https://github.com/uhvesta/uh/pull/3) | Bugfix plus unit tests (Rust, Go, Java, TS) |
| [tokio-8819.html](https://uh.uhvesta.com/tokio-8819.html) | [tokio-rs/tokio#8819](https://github.com/tokio-rs/tokio/pull/8819) | Real Rust PR |
| [caddy-8400.html](https://uh.uhvesta.com/caddy-8400.html) | [caddyserver/caddy#8400](https://github.com/caddyserver/caddy/pull/8400) | Real Go PR |
| [bazel-32604.html](https://uh.uhvesta.com/bazel-32604.html) | [bazelbuild/bazel#32604](https://github.com/bazelbuild/bazel/pull/32604) | Real Java PR, 31 files |

See [Examples](https://uh.uhvesta.com/docs/examples/) for what to look for and how to rebuild them locally.

## Install

```bash
brew install uhvesta/tap/uh
```

Prebuilt tarballs for `darwin_arm64`, `linux_amd64` and `linux_arm64` are on [GitHub Releases](https://github.com/uhvesta/uh/releases), with a `SHA256SUMS` file. `uh` needs `git` on `PATH`. GitHub PR and commit URLs also need a logged-in [`gh` CLI](https://cli.github.com/). See [Install](https://uh.uhvesta.com/docs/install/) for every method.

## Use as a library

`uhdiff-nav` puts uh's parsing and resolution behind a small go to definition API, for editors and review tools that want the useful part of a language server without one per language:

```rust
let index = uhdiff_nav::Index::build(repo_root)?;
for def in index.definition("src/sync.rs", 9, "retry") {
    println!("{} {} {}:{}", def.kind.as_str(), def.name, def.file, def.start_line);
}
```

`Index::definition` answers with the definitions uh resolved that name on that line to (the `copy` that `self.copy()` really runs), and falls back to every definition of the name, same file first. `Index::definitions` lists every function, method, declaration and type with its kind. Depend on it with `uhdiff-nav = { git = "https://github.com/uhvesta/uh", rev = "..." }`.

## Build from source

Bazel is the primary build. It uses hermetic Rust and LLVM toolchains, so you need only [Bazelisk](https://github.com/bazelbuild/bazelisk). `bazel test //...` also needs `python3` and `git` on the host.

### Bazel

```bash
bazel build -c opt //:uh        # binary at bazel-bin/crates/uhdiff/uh
bazel test //...                # tests, plus Clippy, rustfmt and buildifier
bazel run //:format             # format all languages (//:format.check to verify)
bazel build -c opt //release:dist   # release tarballs for all three platforms
```

Pass `--config=nolint` to skip Clippy and rustfmt during local iteration.

### Cargo

Cargo still works for IDE and rust-analyzer use.

```bash
cargo build --release           # binary at target/release/uh
cargo test --workspace
```

See [Development](https://uh.uhvesta.com/docs/development/) for UI snapshot tests, releases and the crate map.

## Commands

| Command | What it does | Docs |
| :--- | :--- | :--- |
| `uh review` | Review a working tree, git range, patch, GitHub PR or GitHub commit | [Review a change](https://uh.uhvesta.com/docs/review/) |
| `uh queue` | Run a persistent review home page; add PRs or local diffs to it | [Review queue](https://uh.uhvesta.com/docs/queue/) |
| `uh explore` | Browse a repo's files, call graph and type graph with no diff | [Explore](https://uh.uhvesta.com/docs/explore/) |
| `uh graph`, `uh parse` | Print the call, type or diff graph as text, JSON or `.uhdm` binary | [Script the graphs](https://uh.uhvesta.com/docs/graph/) |
| `uh config` | Read and set options in `~/.config/uhdiff/config.toml` | [Configuration](https://uh.uhvesta.com/docs/configuration/) |
| `uh install` | Install agent skills for Claude Code, Codex, Antigravity, OpenCode and Copilot | [Agent skills](https://uh.uhvesta.com/docs/agent-skills/) |

Every flag is in the [CLI reference](https://uh.uhvesta.com/docs/reference/cli/). For lenses, move provenance, inline peeks and comments, see [Read the web UI](https://uh.uhvesta.com/docs/web-ui/).

## Languages

Rust, Go, Java, Python, TypeScript and JavaScript, C and C++, Swift, Zig, Starlark (Bazel `BUILD`, `.bzl`) and Protocol Buffers. See [Languages](https://uh.uhvesta.com/docs/languages/) for file extensions and what gets resolved.

## License

[MIT](LICENSE)
