# CLI reference

Every `uh` command, argument and flag. Task guides cover when to use them; this page lists what each does.

```text
uh <COMMAND>
```

| Command | Purpose |
| --- | --- |
| [`uh info`](#uh-info) | Print build information |
| [`uh parse`](#uh-parse) | Parse a single source file and print its extracted HIR |
| [`uh graph`](#uh-graph) | Build a condensed, topologically layered static call/type/diff graph for a directory |
| [`uh review`](#uh-review) | Serve the diff review web UI for a git range, GitHub PR, or GitHub commit |
| [`uh queue`](#uh-queue) | Manage the persistent review queue and open the Review Home Page web UI |
| [`uh explore`](#uh-explore) | Explore a repository's files, call DAG and type DAG in the web UI with no diff |
| [`uh config`](#uh-config) | Read or update global configuration |
| [`uh install`](#uh-install) | Install agent skills/plugins for Claude Code, Codex, Antigravity, OpenCode and Copilot |
| `uh help [<COMMAND>...]` | Print help for `uh` or the given subcommand(s) |

## Global options

| Flag | Description |
| --- | --- |
| `-h`, `--help` | Print help. Accepted by every command and subcommand. On `parse`, `graph` and `install`, `-h` prints a summary; `--help` adds value descriptions. |
| `-V`, `--version` | Print the version (`uh 0.1.0`). Top level only. |

`uh view` is an alias for [`uh explore`](#uh-explore).

## uh info

Print build information: the tree-sitter ABI version.

```text
uh info
```

No arguments or options. Output:

```text
tree-sitter ABI 15
```

## uh parse

Parse a single source file and print its extracted HIR.

```text
uh parse [OPTIONS] <PATH>
```

| Argument | Description |
| --- | --- |
| `<PATH>` | Source file to parse (`.go`, `.rs`, `.py`, `.java`, `.ts`, `.tsx`, `.cpp`, `.bzl`, `.proto`, etc.). Required. |

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--format` | `text` \| `pretty-json` | `text` | Output format. `text`: human-readable summary. `pretty-json`: pretty-printed JSON. |
| `--pretty-json` | | off | Shorthand for `--format pretty-json`. |

- `--pretty-json` wins over `--format`.
- The adapter is chosen by file name or extension alone, so a file in a directory `uh graph` skips (a Go `testdata/` directory) still parses.
- A file whose name and extension no adapter handles fails with `unsupported file type: '<path>'`.

Guide: [graph.md](../graph.md).

## uh graph

Build a condensed, topologically layered static call/type/diff graph for a directory.

```text
uh graph [OPTIONS] <PATH>
```

| Argument | Description |
| --- | --- |
| `<PATH>` | Root directory of the repository to analyze. Required. |

### Output

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--format` | `text` \| `json` \| `pretty-json` \| `bin` | `text` (see precedence) | `text`: human-readable summary. `json`: compact JSON. `pretty-json`: pretty-printed JSON. `bin`: compact `.uhdm` flat binary DAG. |
| `--json` | | off | Output compact JSON. |
| `--pretty-json` | | off | Output pretty-printed JSON. |
| `--binary` | | off | Output the `.uhdm` binary DAG (shorthand for `--format bin`). |

Format precedence: `--format`, then `--binary`, then `--pretty-json`, then `--json`, else `text`.

### Graph shape

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--layer` | `calls` \| `types` \| `both` | `calls` | `calls`: call graph only. `types`: type/schema graph only. `both`: call graph plus companion type graph. |
| `--boundaries` | `all` \| `third-party` \| `none` | `all` | External boundary visibility. `all`: every boundary (`stdlib`, `dependency`, `interface`, `generated`). `third-party`: `dependency` boundaries only (drops `stdlib`, `interface` and `generated`). `none`: omit all. |
| `--exclude-tests` | | off | Exclude test files and inline test callables from the graph. Tests are included by default; test files are still read so production calls into test code stay unresolved rather than becoming external boundaries. |

### Diff mode and bridges

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--base` | `<rev>` | none | Base git revision for diff mode. |
| `--head` | `<rev>` | `HEAD` when `--base` is set | Head git revision for diff mode. |
| `--diff` | `<path>` \| `-` | none | Unified diff patch file, or `-` to read from stdin. |
| `--bridges` | | off | Slice the DAG to changed nodes and synthesize `Bridge` edges across unchanged intermediates. |
| `--bridge-include` | `<rule>[,<rule>...]` | none | Keep only `Bridge` edges matching at least one rule. Comma-separated or repeatable. Implies `--bridges`. |
| `--bridge-exclude` | `<rule>[,<rule>...]` | none | Drop `Bridge` edges, and direct cross-language edges, matching any rule. Comma-separated or repeatable. Does not imply `--bridges`. |

- `--diff` takes precedence over `--base`/`--head`. `--head` without `--base` has no effect.
- An edge is kept when it matches an include rule (if any are given) and matches no exclude rule.

Bridge rules (case-insensitive, surrounding whitespace trimmed):

| Rule | Matches an edge when |
| --- | --- |
| `<lang>` | either endpoint is in `<lang>` |
| `<lang_a>:<lang_b>` | the endpoints are `<lang_a>` and `<lang_b>`, in either direction |
| `same` | both endpoints are in the same language |
| `cross` | the endpoints are in different languages |

Language aliases accepted in rules:

| Alias | Language id |
| --- | --- |
| `rs` | `rust` |
| `py` | `python` |
| `typescript` | `ts` |
| `javascript` | `js` |
| `c++`, `cc`, `cxx` | `cpp` |
| `bazel`, `bzl` | `starlark` |
| `protobuf` | `proto` |

### Checks, caching and progress

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--strict` | | off | Exit non-zero if any internal call remains unresolved or any source file was skipped. |
| `--cache` | | from config (`parse_cache_enabled`, default `true`) | Enable the on-disk incremental parse cache. |
| `--no-cache` | | off | Disable the on-disk incremental cache for this run. |
| `--cache-dir` | `<dir>` | config `parse_cache_dir`, else `$XDG_CACHE_HOME/uhdiff/parse`, else `~/.cache/uhdiff/parse` | Cache directory. Implicitly enables caching. |
| `--cache-verify-hash` | | off | Always verify file content hashes on cache lookup instead of trusting `(mtime, size)` or git's index. |
| `--progress` | `auto` \| `always` \| `plain` \| `off` | `off` if config `progress = false`, else `auto` | Progress output on stderr. `auto`: animate on interactive stderr terminals, silent when piped. `always`: always animate. `plain`: plain phase lines. `off`: none. |

- `--no-cache` conflicts with `--cache` and `--cache-dir` (usage error).
- Caching is on when `--no-cache` is absent and any of `--cache`, `--cache-dir` or config `parse_cache_enabled = true` holds.
- `--strict` still writes the full output, then fails with `strict mode failed: <n> unresolved internal call(s)` and/or `<m> skipped source file(s)`. Calls in `opaque_external_chains` do not fail `--strict`.

Guide: [graph.md](../graph.md). Config keys: [configuration.md](../configuration.md).

## uh review

Serve the review web UI for local changes, two revisions, or a GitHub pull request or commit.

```text
uh review [OPTIONS] [WHAT]...
```

`[WHAT]...` is zero to three words:

| Words | Reviews |
| --- | --- |
| none | Local changes: uncommitted changes if any, else the current branch against the default branch, else unpushed commits, else the last commit. |
| `<base> <head>` or `<base>...<head>` | merge-base of `<base>` and `<head>` to `<head>`, like a pull request. |
| `<base>..<head>` | `<base>` to `<head>` directly. |
| `<rev>` (a branch, tag or other ref) | merge-base of `<rev>` and `HEAD` to `HEAD`. |
| `<sha>` (7 to 40 hex characters, not a ref name) | That commit against its first parent. |
| `<PR URL>`, `owner/repo#123`, `host/owner/repo#123` | The pull request. |
| `123` or `'#123'` | Pull request 123 of the current repository, found with `gh`. |
| `<commit URL>` | The commit on GitHub against its first parent. |
| `<file>` | A patch file, like `--diff <file>`. |
| `<dir>` followed by any of the above | The same, in the repository at `<dir>`. |

An empty head in a range (`main..`, `main...`) means `HEAD`. A word that could be two things (a directory and a branch, a number and a tag) is an error that shows how to write each. Rules and examples: [review.md](../review.md#how-the-diff-is-chosen).

### Input selection

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--base` | `<rev>` | the default branch when `--head` is set | Base git revision: compare head with its merge base with `<rev>`. |
| `--head` | `<rev>` | `HEAD` | Head git revision. |
| `--pr` | `[=<number\|url>]` | the current branch's pull request | Review a pull request found with `gh`. Write the value with `=`. |
| `--commit` | `[=<rev>]` | `HEAD` | Review one commit against its first parent. Write the value with `=`. |
| `--uncommitted` | | off | Staged and unstaged changes against `HEAD`. |
| `--staged` | | off | The index against `HEAD`. |
| `--unstaged` | | off | The working tree against the index. |
| `--include-uncommitted` | | off | Add uncommitted changes to a merge-base comparison whose head is `HEAD`. |
| `--dirs` | `<old> <new>` | none | Compare two directories, or two files, that need not be in git. |
| `--diff` | `<path>` \| `-` | none | Unified diff patch file, or `-` to read from stdin. |

Flags that name different comparisons cannot be combined; the error names the two that clash.

### Output

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--port` | `<port>` | `0` | HTTP port to bind on `127.0.0.1`. `0` picks an ephemeral port. |
| `--open` | | off | Open the review URL in the system browser. |
| `--dump-html` | `<path>` | none | Write the self-contained HTML review file to `<path>` and exit without serving. Creates parent directories. |
| `--json` | | off | Print the review payload JSON to stdout and exit without serving. |

- `--json` wins over `--dump-html`; either one skips the server.
- When serving, stdout shows `uhdiff UI listening at http://<addr> (Ctrl-C to stop)`.

### GitHub and settings

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--gh-account` | `<login>` | config `default_gh_account`, else the active `gh` account | `gh` CLI account for GitHub PR or commit reviews. |
| `--set-default-gh-account` | `<login>` | none | Save `<login>` as `default_gh_account` in the config file. An empty value clears it. With nothing to review named (no word, `--diff` or `--base`), saves and exits. |
| `--settings-path` | `<path>` | resolved config path | Config file to read UI settings and the default account from. |

### UI defaults

| Flag | Default | Description |
| --- | --- | --- |
| `--simple` | on | Open on the simple screen (file and symbol picker, diff, file graphs on demand), whatever `default_view` in the config file says. |
| `--advanced` | off | Open on the advanced screen: flow reader, lenses and graph canvas. |
| `--classic` | off | Open in classic flat file-order PR diff mode with inline definition peeks. |
| `--ast-diff` | off | Turn on scoped structural AST diff highlighting by default. |
| `--inlay-diffs` | off | Turn on inline LSP-style type/call diff inlays by default. |

`--simple`, `--advanced` and `--classic` exclude each other.

!!! note "Settings path"
    The `--help` text for `--settings-path` and `--set-default-gh-account` names `~/.config/uhdiff/settings.json`. Both resolve to the same file as [`uh config path`](#uh-config-path): `--settings-path`, else `$UHDIFF_CONFIG`, else `$XDG_CONFIG_HOME/uhdiff/config.toml`, else `~/.config/uhdiff/config.toml`. A missing `config.toml` falls back to a sibling `config.json`, then `settings.json`, for reading. No separate `settings.json` exists by default. Passing `--set-default-gh-account ""` clears the saved account. See [configuration.md](../configuration.md).

Guide: [review.md](../review.md). Reading the UI: [web-ui.md](../web-ui.md).

## uh queue

Manage the persistent two-list review queue (Pull Requests, Local Diffs) and open the Review Home Page web UI.

```text
uh queue [OPTIONS] [COMMAND]
```

With no subcommand, runs [`uh queue open`](#uh-queue-open).

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--port` | `<port>` | `0` | HTTP port to bind on `127.0.0.1` for the Home UI. `0` picks an ephemeral port. |
| `--open` | | off | Open the Review Home Page URL in the system browser. |
| `--queue-file` | `<path>` | see below | Path to `queue.json`. |
| `--settings-path` | `<path>` | resolved config path | Config file (`config.toml` / `settings.json`). |
| `--gh-account` | `<login>` | config `default_gh_account`, else the active `gh` account | `gh` CLI account for GitHub PR fetches. |
| `--ast-diff` | | off | Turn on scoped structural AST diff highlighting by default. |

- Top-level flags are fallbacks. A subcommand's own flag wins when given (`--port` counts as given when non-zero; `--open` and `--ast-diff` are ORed).
- Queue file: `--queue-file`, else `$UHDIFF_QUEUE_FILE`, else `$XDG_DATA_HOME/uhdiff/queue.json`, else `~/.local/share/uhdiff/queue.json`.

Guide: [queue.md](../queue.md).

### uh queue open

Start the Review Home Page web UI: Pull Requests and Local Diffs lists.

```text
uh queue open [OPTIONS]
```

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--port` | `<port>` | `0` | HTTP port to bind on `127.0.0.1`. `0` picks an ephemeral port. |
| `--open` | | off | Open the URL in the system browser. |
| `--queue-file` | `<path>` | see [`uh queue`](#uh-queue) | Path to `queue.json`. |
| `--settings-path` | `<path>` | resolved config path | Config file. |
| `--gh-account` | `<login>` | config `default_gh_account`, else the active `gh` account | `gh` CLI account. |
| `--ast-diff` | | off | Turn on scoped structural AST diff highlighting by default. |

When serving, stdout shows `uhdiff queue UI listening at http://<addr> (Ctrl-C to stop)`.

### uh queue add

Add a GitHub PR URL, GitHub commit URL, or local git repository diff to the queue.

```text
uh queue add [OPTIONS] <SOURCE>
```

| Argument | Description |
| --- | --- |
| `<SOURCE>` | PR URL (`https://github.com/owner/repo/pull/123`), GitHub commit URL (`https://github.com/owner/repo/commit/<sha>`), or local git repository path. Required. |

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--target` | `<ref>` | first of `origin/main`, `main`, `origin/master`, `master` that exists and is not the current branch, else `HEAD` | Target/base ref for local diffs (e.g. `origin/main`, `main`, `HEAD`). |
| `--head` | `<ref>` | none (uncommitted working tree) | Head ref for local diffs. |
| `--title` | `<text>` | generated | Display title. |
| `--body` | `<markdown>` | empty | Markdown description, rendered in the Overview tab. |
| `--ephemeral` | | off | Mark a local entry as ephemeral (one-click discard after review). |
| `--queue-file` | `<path>` | see [`uh queue`](#uh-queue) | Path to `queue.json`. |
| `--settings-path` | `<path>` | resolved config path | Config file. |
| `--gh-account` | `<login>` | config `default_gh_account`, else the active `gh` account | `gh` CLI account. |

- `--target` and `--head` apply only to local repository sources.
- Prints `Added <id> to <queue file>`.
- A local path that does not exist fails with `repository path does not exist: <path>`.

### uh queue list

Print both lists (`Pull Requests` and `Local Diffs`) in the terminal.

```text
uh queue list [OPTIONS]
```

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--json` | | off | Print the raw queue JSON instead of formatted text. |
| `--queue-file` | `<path>` | see [`uh queue`](#uh-queue) | Path to `queue.json`. |

### uh queue remove

Remove an entry from the queue by ID.

```text
uh queue remove [OPTIONS] <ID>
```

| Argument | Description |
| --- | --- |
| `<ID>` | Queue entry ID printed by `uh queue list`. Required. |

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--queue-file` | `<path>` | see [`uh queue`](#uh-queue) | Path to `queue.json`. |

Prints `Removed <id> from <queue file>`, or `Entry not found: <id>`. An unknown ID still exits 0.

## uh explore

Explore a repository's files, call DAG and type DAG in the web UI with no diff. Alias: `uh view`.

```text
uh explore [OPTIONS] [TARGET]
```

| Argument | Default | Description |
| --- | --- | --- |
| `[TARGET]` | `.` | Local repository path, or remote git/GitHub repository URL. |

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--rev` | `<ref>` | none (working tree for local paths) | Git ref, branch, tag or SHA to explore. Works with remote URLs and local git repos. |
| `--gh-account` | `<login>` | config `default_gh_account`, else the active `gh` account | `gh` CLI account when cloning a GitHub repository URL. |
| `--port` | `<port>` | `0` | HTTP port to bind on `127.0.0.1`. `0` picks an ephemeral port. |
| `--open` | | off | Open the explore URL in the system browser. |
| `--dump-html` | `<path>` | none | Write the self-contained HTML explorer file to `<path>` and exit without serving. |
| `--json` | | off | Print the explore payload JSON to stdout and exit without serving. |
| `--settings-path` | `<path>` | resolved config path | Config file (see the note under [`uh review`](#uh-review)). |

- `--json` wins over `--dump-html`; either one skips the server.
- For a local path, `--rev` extracts that revision with `git archive` into a temporary directory.

Guide: [explore.md](../explore.md).

## uh config

Read or update the global configuration file.

```text
uh config [OPTIONS] <COMMAND>
```

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--config` | `<path>` | `$UHDIFF_CONFIG`, else `$XDG_CONFIG_HOME/uhdiff/config.toml`, else `~/.config/uhdiff/config.toml` | Config file. Accepted before or after the subcommand. A `.json` path is read and written as JSON; anything else as TOML. |

Keys:

| Key | Values | Default (`list` shows) |
| --- | --- | --- |
| `default_gh_account` | non-empty `gh` login | `(unset)` |
| `theme` | `light` \| `dark` \| `auto` | `(unset)` |
| `repo_cache_dir` | non-empty path | `(default)` |
| `parse_cache_enabled` | `true` \| `false` | `true` |
| `parse_cache_dir` | non-empty path | `(default)` |
| `progress` | `true` \| `false` \| `auto` | `auto` |

Guide: [configuration.md](../configuration.md).

### uh config path

Print the resolved config file path.

```text
uh config path [--config <CONFIG>]
```

### uh config list

List every key and its effective value, one `key=value` per line.

```text
uh config list [--config <CONFIG>]
```

### uh config get

Print the value of one key. Prints nothing for an unset key.

```text
uh config get [--config <CONFIG>] <KEY>
```

| Argument | Description |
| --- | --- |
| `<KEY>` | Configuration key name. Required. |

### uh config set

Set a key and save.

```text
uh config set [--config <CONFIG>] <KEY> <VALUE>
```

| Argument | Description |
| --- | --- |
| `<KEY>` | Configuration key name. Required. |
| `<VALUE>` | New value. Required. Validated per key (see the keys table). |

`progress auto` stores nothing (same as `unset`). Empty strings are rejected for `default_gh_account`, `repo_cache_dir` and `parse_cache_dir`; use `unset`.

### uh config unset

Reset a key to its default and save.

```text
uh config unset [--config <CONFIG>] <KEY>
```

| Argument | Description |
| --- | --- |
| `<KEY>` | Configuration key name. Required. |

## uh install

Install or uninstall `uhdiff` agent skills/plugins for Claude Code, Codex, Antigravity, OpenCode and Copilot.

```text
uh install [OPTIONS]
```

| Flag | Value | Default | Description |
| --- | --- | --- | --- |
| `--target` | `<harness>[,<harness>...]` | install: every detected harness; uninstall: all harnesses | Harnesses to operate on. Comma-separated or repeatable. |
| `--uninstall` | | off | Remove installed `uhdiff` skills and plugin files instead of installing. |
| `--dry-run` | | off | Show planned changes without writing or deleting files. Output lines are prefixed `[dry-run]`. |
| `--home` | `<dir>` | `$HOME` | Override `$HOME`. When given, `PATH` is not probed during detection. |

`--target` values:

| Value | Alias | Harness | Install root |
| --- | --- | --- | --- |
| `claude` | `claude-code` | Claude Code | `~/.claude/skills/` |
| `codex` | | Codex | `~/.codex/skills/` |
| `antigravity` | `agy` | Antigravity | `~/.gemini/config/plugins/uhdiff/` |
| `opencode` | | OpenCode | `~/.config/opencode/skills/` |
| `copilot` | | GitHub Copilot | `~/.copilot/skills/` |
| `all` | | all five | |

A harness is detected when its CLI is on `PATH` or its home directory exists (`~/.claude` or `~/.claude.json`; `~/.codex`; `~/.gemini/config`, `~/.gemini/antigravity-cli` or `~/.gemini/antigravity`; `~/.config/opencode`; `~/.copilot`). If none is detected, `uh install` prints `uhdiff install: no supported agent harnesses detected (claude, codex, antigravity, opencode, copilot).` and exits 0.

Guide: [agent-skills.md](../agent-skills.md).

## Exit status and errors

| Status | When |
| --- | --- |
| `0` | Success, `--help`, `--version`. Also when stdout is a closed pipe (e.g. `uh graph . --json \| head`). |
| `1` | Any runtime error. The message is printed to stderr as `uhdiff: <message>` after stdout is flushed. |
| `2` | Usage error (unknown command or flag, missing argument, invalid value, conflicting flags), reported by the argument parser as `error: ...` with a usage line. |

Notable error messages (after the `uhdiff: ` prefix):

| Message | Cause |
| --- | --- |
| `strict mode failed: ...` | `uh graph --strict` with unresolved internal calls (`<n> unresolved internal call(s)`) or skipped source files (`<m> skipped source file(s)`). |
| `not a directory: '<path>'` | `uh graph` `PATH` is not a directory. |
| `unsupported file type: '<path>'` | `uh parse` on a file no language adapter handles. |
| `bridge rule cannot be empty` | Empty rule in `--bridge-include` / `--bridge-exclude`. |
| `invalid bridge pair rule '<rule>': too many ':'` | Rule such as `a:b:c`. |
| `invalid bridge pair rule '<rule>': both languages must be non-empty` | Rule such as `rust:` or `:proto`. |
| `git diff failed: <git stderr>` | Bad revision or range, or `TARGET` is not a git repository. |
| `git archive '<rev>' failed: <git stderr>` | `uh explore --rev` on a local repo with a bad revision. |
| `git clone failed: <git stderr>` | Cloning a remote repository failed. |
| `repository path does not exist: <path>` | `uh queue add` with a missing local path. |
| `unknown config key '<key>'` | `uh config get`, `set` or `unset` with an unknown key. |
| `invalid value '<value>' for 'theme': expected 'light', 'dark', or 'auto'` | Bad `theme` value. |
| `invalid value '<value>' for 'parse_cache_enabled': expected 'true' or 'false'` | Bad `parse_cache_enabled` value. |
| `invalid value '<value>' for 'progress': expected 'true', 'false', or 'auto'` | Bad `progress` value. |
| `invalid value for '<key>': must be non-empty (use 'unset' to clear)` | Empty `default_gh_account`. The path keys say `must be a non-empty path`. |
| `invalid config at '<path>': <parse error>` | The config file is not valid TOML (or JSON for `.json`). |
| `HOME is not set` | No config override, `$UHDIFF_CONFIG`, `$XDG_CONFIG_HOME` or `$HOME`. `uh install` says `HOME is not set; pass --home <path> explicitly`. |
