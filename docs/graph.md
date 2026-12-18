# Scripting with `uh graph` and `uh parse`

`uh graph` builds the static call graph (and optionally the type graph) for a directory. It writes text, JSON or a compact binary archive to stdout. `uh parse` prints what the extractor finds in one file. Both use the same tree-sitter extractors as `uh review`. No compiler, language server or build step runs.

Use these commands to feed graphs into your tools, check resolution coverage in CI, or debug what `uh` sees in a file. Full flag list: [CLI reference: `uh graph`](reference/cli.md#uh-graph).

```sh
uh graph .                      # text summary of the call graph
uh graph . --json > graph.json  # compact JSON
uh parse src/main.rs            # what was extracted from one file
```

## What the graph contains

The call graph is condensed and layered:

- Each workspace callable is a **node**. Mutually recursive callables merge into one `recursive_group` node (a strongly connected component), which keeps the graph acyclic.
- Bodyless method declarations (interface, abstract, protocol or trait requirements) are `declaration` nodes. Calls bound to them reach the declaration. `override` edges lead from the declaration to implementations.
- Calls into the standard library or third-party code end at **external boundary** leaves, such as `ext::core::primitive.usize.checked_add`.
- Calls the resolver cannot place go in `unresolved_internal`. Calls on values returned by external code whose type is unknown go in `opaque_external_chains` instead (not counted as unresolved).
- Every node has a bottom-up `topo_layer`: `0` for leaves, and `1 + max(callee layer)` for callers. See [Layers and the one cycle-closing edge](#layers-and-the-one-cycle-closing-edge) for the single exception.
- Code that runs when a module, package or class is initialized (Go package-level `var` initializers, Python module and class bodies, Starlark top-level calls, Java field initializers) belongs to a synthetic **initializer** node, marked `is_initializer: true`. Module-level initializers are named `module-init` (for example `m.py::module-init`); Java class-level initializers are `static_init` and `instance_init`. Always check `is_initializer` rather than matching on the name (a user-defined method named `static_init` does not carry `is_initializer: true`). The calls inside a function literal stored by such code (Go `var rootCmd = &cobra.Command{Run: func(..) { serve() }}`, `var onExit = func() { .. }`) belong to the initializer too, as a closure's calls belong to its enclosing function: the literal runs later, through a value no edge follows (a call of the stored value is `unresolved`). Go `init()` functions are ordinary nodes, one per declaration (`init#<line>` when a file has several), while a package-level `var f = func() { .. }` becomes a function callable named `f`.

Node IDs are `<file>::<qualified name>`, with the file path relative to `PATH`. A redefinition or overload declared again in the same file gets a `#<line>` suffix (`m.py::f#12`). Recursive groups use `scc::<representative member>`, and type-graph groups `type_scc::<representative member>`.

### Recursive groups

A `recursive_group` node stands for two or more callables that reach each other over any call-graph edge (including `possible` edges and `function_ref` edges; only cycle-closing `non_virtual` calls are excluded). One member is its **representative**: the group's `id`, `file`, `start_line` and `end_line` are all that member's, never a mix. The representative is the group's `declaration` member with the smallest qualified name when the group contains a declaration, otherwise its member with the smallest qualified name. A group holds a declaration when a decorator or middleware implements an interface and delegates to it (`LedgerBackend.Balance` is overridden by `AuditMiddleware.Balance`, which calls `a.next.Balance`): that is a real cycle, so the declaration stays in the group, and callers of the interface then point at `scc::<file>::LedgerBackend.Balance`, which names what they call.

Every member is listed in `member_spans` with its own `file`, lines and `kind` (`callable` or `declaration`), so a consumer can locate every member and see that a declaration is inside. A `recursive_group` has `is_test: true` only when every member is test code; a cycle that mixes production code and a test fake keeps `is_test: false`. In diff mode a group is `changed` when a changed line falls in any member's range.

### Layers and the one cycle-closing edge

Every edge goes from a higher `topo_layer` to a lower one, with one exception: a `non_virtual` call from an override to the method it overrides (`super.save()` in `Child.save`, C++ `Base::m()`). With the `override` edge from `Base.save` to `Child.save`, that call closes a cycle between two nodes that are not mutually recursive (`Base.save`'s body never calls `Child.save`), so they are not merged and the `non_virtual` edge is left out of layering: `Base.save` sits above `Child.save`, and the edge `Child.save -> Base.save` points up.

What a consumer may rely on: an edge with `from` layer `<=` `to` layer is always such a cycle-closing `non_virtual` call (or, with `--bridges`, a `bridge` synthesized across one); dropping those edges leaves an acyclic graph in which every node's layer is `1 + max(callee layer)` (`0` with no callees; `1` for a node whose only callees are external boundaries).

## Output formats

| Format | Select with | Output |
|---|---|---|
| `text` | default, or `--format text` | Human-readable summary |
| `json` | `--format json` or `--json` | Compact JSON on one line, followed by a newline |
| `pretty-json` | `--format pretty-json` or `--pretty-json` | Indented JSON |
| `bin` | `--format bin` or `--binary` | `.uhdm` binary archive (see [Binary format](#binary-format-uhdm)) |

If you pass several, `--format` wins, then `--binary`, `--pretty-json`, `--json`. With none, output is text.

The text format prints a header line, one line per node (`[L<topo_layer>] <id> [test] (<file>:L<start>-L<end>)`), one line per edge (`<from> -> <to>`), then one `UNRESOLVED` line per unresolved call, one `SKIPPED` line per skipped file (`SKIPPED <file> (<reason>)`), and `OPAQUE-EXTERNAL` / `UNTYPED-STDLIB` summary lines when non-zero:

```console
$ uh graph crates/uhdiff-mmap
DAG: 3 files, 55 callables, 55 nodes, 267 edges, 94 external, 16 unresolved, 0 opaque external, 0 untyped stdlib
  [L3] src/lib.rs::FlatArchive.as_bytes (src/lib.rs:L908-L911)
  [L4] src/lib.rs::FlatArchive.byte_len (src/lib.rs:L902-L905)
  ...
  [L6] src/lib.rs::pod_slices_and_string_pool_round_trip_via_mmap [test] (src/lib.rs:L973-L1047)
  ...
  src/lib.rs::FlatArchive.as_bytes -> src/lib.rs::MappedFile.as_bytes
  src/lib.rs::FlatArchive.fmt -> ext::core::fmt.Formatter.debug_struct
  ...
  UNRESOLVED src/lib.rs:L69 items.as_ptr().cast() (method on untyped external value)
  ...
  UNRESOLVED src/lib.rs:L142 mmap() (unresolved bare call)
  UNRESOLVED src/lib.rs:L151 mapped.is_null() (unknown receiver type)
```

The text format omits edge dispatch kinds, confidence, and the full `opaque_external_chains` list. It prints only the top-level graph, not the type graph that `--layer both` attaches. Use JSON for scripts.

## Layers

`--layer` selects the graph to build.

| Value | Output |
|---|---|
| `calls` (default) | Call graph |
| `types` | Type/schema graph only, same top-level shape as the call graph |
| `both` | Call graph, with the type graph attached as `companion_types_dag` |

In the type graph, nodes are types. Edges use the dispatch kinds `struct_field`, `embeds`, `implements` and `type_alias`. Type nodes have `kind: "callable"` and a `type_kind` saying what they declare: `struct`, `class`, `interface`, `enum` or `alias`. `stats.callables` counts types. Mutually referencing types merge into a `recursive_group` with id `type_scc::<member with the smallest qualified name>` and name `recursive_types(<n>)`; it carries `member_spans` like a call-graph group. A type that references itself (`type List struct { Next *List }`), and references between members of one group, are listed in `intra_scc_edges`.

```sh
uh graph . --layer both --json | jq '.companion_types_dag.stats'
```

## External boundaries

`--boundaries` sets which external leaves, and the edges into them, are kept.

| Value | Keeps |
|---|---|
| `all` (default) | Every external boundary |
| `third-party` | Only `dependency` boundaries. Standard library calls are dropped. |
| `none` | No external boundaries or edges to them |

On this repo's `crates/` directory, edges drop from 54691 (`all`) to 22295 (`third-party`) to 21951 (`none`). Node count is the same in all three.

## Tests

Test files and inline test callables (such as Rust `#[test]` functions and `#[cfg(test)]` modules) are included by default and marked `is_test: true`. `--exclude-tests` removes them from the graph:

```sh
uh graph . --exclude-tests --json
```

Under `--exclude-tests`, test files are still read so the index knows they belong to the workspace, while their declarations are omitted from the graph and `stats.files_indexed` counts only non-test files. A production call into test code stays `unresolved_internal`, never an external boundary.

## Diff mode

Diff mode marks the nodes a change touches. A node gets `changed: true` when a changed line falls in its range (for a recursive group, in any member's range):

- **Non-initializer declarations**: a declaration's span starts at its first attribute, annotation, decorator or keyword. The contiguous comment block directly above that start line (`//`, `///`, `/* .. */`, `/** .. */`, and `#` in languages other than C/C++), with no blank line in between, is treated as part of the declaration for diff marking, so editing a leading doc comment marks the declaration under it. (If a touched file cannot be read, only the declaration's span is used.)
- **Initializers**: an initializer node's span runs from its first to its last initialization statement and so can enclose unrelated functions and gaps between them. A changed line marks it only when no non-initializer callable of the same file (including its leading comment block) contains that line, and — when the initializer's call-site spans are known — the line lies in a stretch between neighboring non-initializer callables (or the span's ends) that contains at least one of the initializer's call sites or function references. A comment or blank line in a stretch with no initializer call sites marks nothing. (Known residual: because `uh` tracks initializer call sites rather than every non-call statement, a comment or blank line in the same stretch as an initializer call site still marks the initializer, and a pure non-call statement in a stretch with no call sites does not.)

Changed lines are the new-side lines of added lines (deleted lines followed by added lines are replaced by them), plus, for each pure deletion, the new-side line just before it: the callable still containing that line held the deleted lines (a deletion inside a body, or of a body's last lines). A callable that only starts on the line after a deletion is not marked by it, and the result is the same at any context size. Pick one input:

=== "Git range"

    ```sh
    uh graph . --base main --head HEAD --json
    uh graph . --base HEAD~1 --json        # --head defaults to HEAD
    ```

    `uh` runs `git diff -U0 <base> <head>` in `PATH` and reads every source file from the `<head>` revision. Uncommitted changes are ignored. The diff is taken with fixed options (no color, external diff drivers or textconv, `a/`/`b/` prefixes, rename detection on, paths relative to `PATH`), so your git config cannot change the result, and `PATH` may be a subdirectory of the repository.

=== "Patch file or stdin"

    ```sh
    uh graph . --diff changes.patch --json
    git diff main | uh graph . --diff - --json
    ```

    `uh` reads sources from the working tree and takes changed lines from the unified diff, at any context size. Hunks are read by the line counts in their `@@` headers, so content lines starting with `--` or `++` are never taken for file headers. A hand-edited hunk with counts that are too small still has its extra `+`/`-`/context lines read, up to the next header or a `-- ` mail signature. `+++` paths must be relative to `PATH`: a leading `b/` is stripped, git's C-quoted paths (`"b/caf\303\251.py"`) are unquoted, a `<TAB>timestamp` suffix (GNU `diff -u`, Mercurial, Subversion) is cut, and ANSI color codes are ignored. With both `--diff` and `--base`, `--diff` wins.

Without `--bridges`, diff mode returns the full graph with `changed` set. Filter it yourself:

```sh
uh graph . --base main --json | jq '[.nodes[] | select(.changed) | .id]'
```

### Bridges

`--bridges` cuts the graph to changed nodes only:

- Edges between two changed nodes are kept.
- When a changed node reaches another only through unchanged nodes, a synthesized `bridge` edge links them. No bridge is added if a direct edge exists. When a bridge starts or ends at a `recursive_group`, it carries `from_member` / `to_member` naming the member whose call started the shortest path or the member reached at its end.
- External boundaries are removed. `topo_layer` is recomputed for the smaller graph with the same rule as the full graph: an edge counts for layering only when it points down in the full graph, so the [cycle-closing `non_virtual` call](#layers-and-the-one-cycle-closing-edge), and a bridge synthesized across one, never inflates layers.

`bridge` edges have an empty `call_lines` array:

```console
$ uh graph . --base HEAD~5 --bridges --pretty-json | jq '[.edges[] | select(.dispatch == "bridge")][0]'
{
  "from": "crates/uhdiff-review/src/graph_extract.rs::build_diff_layers",
  "to": "crates/uhdiff-pipeline/src/scc.rs::build_expanded_graph",
  "dispatch": "bridge",
  "call_lines": []
}
```

`--bridges` changes nothing unless you also give a diff (`--base`, `--diff`).

### Bridge rules

`--bridge-include` and `--bridge-exclude` filter edges by the languages at their ends. Each takes a comma-separated list and can repeat.

| Rule | Matches an edge when |
|---|---|
| `<lang>` | either end is in `<lang>` |
| `<lang_a>:<lang_b>` | one end is `<lang_a>` and the other `<lang_b>`, either direction |
| `same` | both ends in the same language |
| `cross` | ends in different languages |

- **Include:** keeps only `bridge` edges matching at least one rule. `--bridge-include` turns on `--bridges` by itself.
- **Exclude:** drops `bridge` edges matching any rule, and direct edges between changed nodes in two languages when they match. `--bridge-exclude` does not turn on `--bridges`, so pass both.

Language names are the adapter IDs `rust`, `go`, `python`, `java`, `ts`, `tsx`, `js`, `jsx`, `cpp` (C and C++), `starlark`, `proto`, `swift` and `zig`. Rules are case-insensitive. Accepted aliases: `rs`, `py`, `typescript`, `javascript`, `c++`, `cc`, `cxx`, `bazel`, `bzl`, `protobuf`. `ts` does not match `tsx`. `js` does not match `jsx`.

```sh
# Only cross-language bridges
uh graph . --base main --bridge-include cross --json

# Only bridges between Rust and proto
uh graph . --base main --bridge-include rust:proto --json

# All bridges except those touching Starlark
uh graph . --base main --bridges --bridge-exclude starlark --json

# Repeated and comma-separated forms are equivalent
uh graph . --base main --bridge-include go,proto
uh graph . --base main --bridge-include go --bridge-include proto
```

A malformed rule stops the run with exit code 1:

```console
$ uh graph . --bridge-include a:b:c
uhdiff: invalid bridge pair rule 'a:b:c': too many ':'
$ uh graph . --bridge-include :go
uhdiff: invalid bridge pair rule ':go': both languages must be non-empty
$ uh graph . --bridge-include ''
uhdiff: bridge rule cannot be empty
```

## Cache

`uh graph` keeps an on-disk cache of parsed files and graph data, so repeat runs on an unchanged or lightly changed tree are faster. The cache is on by default. The `parse_cache_enabled` config key (default `true`) controls it.

| Flag | Effect |
|---|---|
| `--no-cache` | Turns the cache off for this run. Cannot combine with `--cache` or `--cache-dir`. |
| `--cache` | Turns the cache on for this run, even if `parse_cache_enabled = false`. |
| `--cache-dir <DIR>` | Sets `<DIR>` as the cache root and turns the cache on. |
| `--cache-verify-hash` | Hashes every file's content (BLAKE3) on each run instead of trusting stat identity or git's index. Use it when files can change without changing any stat field or you want full content hashing. |

Without `--cache-dir`, the cache root is the `parse_cache_dir` config key or the default in [Configuration](configuration.md). Each repository gets its own subdirectory.

The cached graph is always the graph a `--no-cache` run would build:

- **Stat tier and 2-second racy window**: each file records `(size, mtime, ctime, inode)` on Unix (`(size, mtime)` on non-Unix). A file whose stat identity is unchanged and whose newest timestamp (`max(mtime, ctime)`) is older than 2 seconds before the run's observation time is trusted without hashing; `ctime` and `inode` catch edits that preserve size and `mtime` (`touch -r`, `cp -p`). Anything within that 2-second racy window, or with a changed stat field, is hashed (BLAKE3).
- **Git fast path**: in a git repository whose `HEAD` matches the cache, `git status -uno -z` and `git ls-files -z` vouch only for tracked regular files that git reports clean and that were not dirty on the previous cached run. Everything else — modified files, files dirty on the previous run, untracked or ignored files, submodules, symlinks (git tracks the link text while `uh` reads the target), and racy-window files — is checked by stat identity or content hash. Outside git, or after `HEAD` moves, every file goes through the stat walk. Workspace manifests (`go.mod`, `go.work`, `Cargo.toml`, root `MODULE.bazel`, `package.json`, `pnpm-workspace.yaml`, `tsconfig*.json`, `jsconfig*.json`) are always verified by content hash, and any change to a previously skipped file triggers a rebuild.
- **Sealed artefacts**: every cache file (`manifest.uhdc`, parse packfiles, symbol/resolution shards, `scc_core.uhdg`, `types_dag.uhdg`, `dag_calls_<mode>.uhdm`) ends with a 32-byte seal carrying its artefact kind, content-derived state key, checksum and magic bytes. Damaged, truncated or mismatched files are refused on open and rebuilt. Set `UHDIFF_CACHE_DEBUG=1` to print a one-line stderr diagnostic whenever a sealed cache file is refused and why.

The cache applies when sources come from the working tree: plain runs and `--diff` runs. `--base`/`--head` runs read from git and skip it. Corrupt or outdated cache files are ignored and rebuilt. `uh graph` reads global config from the usual file (see [Configuration](configuration.md)). It has no `--config` flag.

## Strict mode for CI

`--strict` fails the command when any internal call stays unresolved or any source file was skipped (`too large`, `binary content`, `unreadable`, `parse failed`). Full output still goes to stdout first. Whenever source files are skipped (with or without `--strict`), `uh graph` prints a warning to stderr naming up to five skipped files (`uh: warning: <n> source file(s) skipped, the graph does not cover them: ...`). With `--strict`, the command then exits with code 1 and prints to stderr:

```console
$ uh graph crates/uhdiff-mmap --strict --progress off > /dev/null
uhdiff: strict mode failed: 16 unresolved internal call(s)
```

When files were skipped too, the message appends `, <m> skipped source file(s)` (or reports only that clause when `unresolved` is 0). Calls in `opaque_external_chains` are not counted as unresolved and do not fail `--strict`.

A GitHub Actions step that saves the graph as an artifact and fails on unresolved calls:

```yaml
- name: Check call resolution
  run: |
    uh graph . --json --strict --progress off --no-cache > graph.json
- name: Upload graph
  if: always()
  uses: actions/upload-artifact@v4
  with:
    name: call-graph
    path: graph.json
```

To allow a set number of unresolved calls, read `stats.unresolved` from the JSON:

```sh
uh graph . --json --progress off | jq -e '.stats.unresolved <= 25'
```

## Progress output

`uh graph` reports progress on stderr, keeping stdout clean for piping.

| `--progress` | Behavior |
|---|---|
| `auto` | Animated line when stderr is a terminal; nothing otherwise |
| `always` | Animated line even when stderr is not a terminal |
| `plain` | One plain line per phase change, no ANSI escapes (for example `Extracting symbols [0.0s]`) |
| `off` | Nothing |

Without the flag, `uh graph` uses the `progress` config key. `false` means `off`. Anything else means `auto`. See [Configuration](configuration.md).

## JSON schema

Top-level keys, in order:

| Key | Type | Notes |
|---|---|---|
| `nodes` | array of [node](#nodes) | Workspace nodes |
| `edges` | array of [edge](#edges) | Edges between nodes, and from nodes to boundaries |
| `external_boundaries` | array of [boundary](#external_boundaries) | External leaves |
| `intra_scc_edges` | array of [edge](#edges) | Member-level edges inside a `recursive_group`, including direct self-recursion. `from`/`to` are member qualified names. Omitted when empty. |
| `unresolved_internal` | array of [unresolved call](#unresolved_internal) | Calls that could not be resolved |
| `opaque_external_chains` | array of [opaque external chain](#opaque_external_chains) | Call chains on values external code produced whose type is unknown |
| `skipped_files` | array of [skipped file](#skipped_files) | Source files matched to a language that were not indexed. Omitted when empty. |
| `stats` | [stats](#stats) | Counters |
| `companion_types_dag` | object | Type graph, same shape. Present only with `--layer both`. |

A trimmed run on a small crate:

```console
$ uh graph crates/uhdiff-mmap --pretty-json --no-cache --progress off
{
  "nodes": [
    ...
    {
      "id": "src/lib.rs::FlatArchive.as_bytes",
      "kind": "callable",
      "name": "as_bytes",
      "qualified_name": "src/lib.rs::FlatArchive.as_bytes",
      "file": "src/lib.rs",
      "start_line": 908,
      "end_line": 911,
      "topo_layer": 3,
      "is_test": false,
      "changed": false,
      "members": [
        "src/lib.rs::FlatArchive.as_bytes"
      ]
    },
    ...
  ],
  "edges": [
    {
      "from": "src/lib.rs::FlatArchive.as_bytes",
      "to": "src/lib.rs::MappedFile.as_bytes",
      "dispatch": "direct",
      "call_lines": [
        910
      ]
    },
    ...
  ],
  "external_boundaries": [
    {
      "id": "ext::core::primitive.usize.checked_add",
      "kind": "stdlib",
      "origin": "core::primitive",
      "target": "core::primitive.usize.checked_add",
      "topo_layer": 0
    },
    ...
  ],
  "unresolved_internal": [
    {
      "file": "src/lib.rs",
      "line": 142,
      "expression": "mmap()",
      "reason": "unresolved bare call"
    },
    ...
  ],
  "opaque_external_chains": [],
  "stats": {
    "files_indexed": 3,
    "callables": 55,
    "edges": 267,
    "unresolved": 16,
    "opaque_external": 0,
    "untyped_stdlib": 0
  }
}
```

### `nodes`

| Field | Type | Meaning |
|---|---|---|
| `id` | string | Unique ID: `<file>::<qualified name>`, or `scc::<representative member>` for a recursive group |
| `kind` | string | `callable`, `recursive_group` or `declaration` |
| `name` | string | Short display name (`recursive(<n>)` for a recursive group) |
| `qualified_name` | string | Qualified display name |
| `file` | string | Declaring file, relative to `PATH` (a recursive group's representative member's) |
| `start_line` | integer | 1-based first line (of the representative member, for a group) |
| `end_line` | integer | 1-based last line (of the representative member, for a group) |
| `topo_layer` | integer | Bottom-up layer: `0` for leaves, `1 + max(callee layer)` for callers |
| `is_test` | boolean | From a test file or an inline test block |
| `changed` | boolean | Touched by the diff in diff mode; always `false` otherwise |
| `members` | array of strings | Member qualified names: one for `callable` and `declaration`, two or more for `recursive_group` |
| `is_initializer` | boolean | `true` for a synthetic initializer node (module, package or class initialization code). Omitted when `false`. |
| `member_spans` | array of objects | `recursive_group` only, in `members` order: each member's `id`, `kind` (`callable` or `declaration`), `file`, `start_line`, `end_line`, `is_initializer` (omitted when `false`) and, in the type graph, `type_kind`. Omitted for other nodes. |
| `type_kind` | string | Type graph only: `struct`, `class`, `interface`, `enum` or `alias`. Omitted on the call graph and on type `recursive_group` nodes (their members carry it). |

A recursive group, from this repository:

```json
{
  "id": "scc::seated-tree/src/parser.rs::FastParser.add_extra_link",
  "kind": "recursive_group",
  "name": "recursive(2)",
  "qualified_name": "scc::seated-tree/src/parser.rs::FastParser.add_extra_link",
  "file": "seated-tree/src/parser.rs",
  "start_line": 2587,
  "end_line": 2703,
  "topo_layer": 2,
  "is_test": false,
  "changed": false,
  "members": [
    "seated-tree/src/parser.rs::FastParser.add_extra_link",
    "seated-tree/src/parser.rs::FastParser.merge_node_links"
  ],
  "member_spans": [
    {
      "id": "seated-tree/src/parser.rs::FastParser.add_extra_link",
      "kind": "callable",
      "file": "seated-tree/src/parser.rs",
      "start_line": 2587,
      "end_line": 2703
    },
    {
      "id": "seated-tree/src/parser.rs::FastParser.merge_node_links",
      "kind": "callable",
      "file": "seated-tree/src/parser.rs",
      "start_line": 2705,
      "end_line": 2716
    }
  ]
}
```

### `edges`

| Field | Type | Meaning |
|---|---|---|
| `from` | string | Caller node ID |
| `to` | string | Callee node ID or external boundary ID |
| `dispatch` | string | Edge kind (see the table below) |
| `call_lines` | array of integers | Sorted, deduplicated 1-based lines in the `from` node's file: call sites, or, for `function_ref`, the lines naming the function. For `override` edges, the first line of the overridden declaration. Empty for `bridge` edges. |
| `confidence` | string | `possible`. Omitted when the edge is certain. |
| `reason` | string | Why a `possible` edge is not certain. Omitted when the edge is certain. |
| `from_member` | string | The calling member when `from` is a recursive group. Omitted otherwise. |
| `to_member` | string | The called member when `to` is a recursive group. Omitted otherwise. |

`dispatch` values:

| Value | Layer | Meaning |
|---|---|---|
| `direct` | calls | Static call to a concrete function or method |
| `dynamic_dispatch` | calls | Interface, trait or virtual dispatch to implementers when the bound declaration is not a workspace node (for example, a third-party interface), or when the receiver admits only some implementations (an override below the receiver's static type, next to the `non_virtual` edge to the method it inherits) |
| `non_virtual` | calls | Call bound past overrides: only the named method runs through this edge, and its `override` edges are not followed from it. Either the call names the method statically (`super.m()`, `Base.m(self)`), or the receiver's type inherits the method without overriding it (`mid.save()` on a `Mid extends Base`): the edge to `Base.save` stands for the inherited body, and each override below `Mid`, if any, has its own `dynamic_dispatch` edge, so a sibling class's override is never reached |
| `override` | calls | Not a call. Links an overridable method or declaration to an override or implementation that may run in its place. |
| `generated` | calls | Call through generated code: a gRPC stub method to its proto rpc, or a proto rpc to the implementing server method |
| `function_ref` | calls | Not a call. A workspace function or method named as a value in any language: a callback argument, a handler registration (`RunE: runRoot`), a function stored in a variable or table. `call_lines` are the lines that name it. A later call through the value gets its own edge (`direct`, or `possible` with `reassignable-binding`). `uh review` adds more of these from a lexical scan, including table nodes. |
| `bridge` | calls, types | Synthesized by `--bridges` across unchanged intermediates |
| `struct_field` | types | A struct or class field refers to another type |
| `embeds` | types | A struct or class embeds or extends another type |
| `implements` | types | A struct or class implements an interface or trait |
| `type_alias` | types | A type alias points to its target |

`reason` values (a closed set; see [Languages](languages.md) for when each applies): `ambiguous-overload`, `dispatch-no-evidence`, `fallback-name-match`, `unresolved-include`, `alternative-definition`, `reassignable-binding`, `decorator-wrapped`, `external-shadowing`, `union-member`, `external-passthrough`.

A possible edge:

```json
{
  "from": "seated-tree/src/lib.rs::simd_contains_u16_matches_slice_contains",
  "to": "seated-tree/src/simd.rs::simd_contains_u16",
  "dispatch": "direct",
  "call_lines": [769],
  "confidence": "possible",
  "reason": "fallback-name-match"
}
```

To list only proven edges, select edges with no `confidence` key:

```sh
uh graph . --json | jq '[.edges[] | select(.confidence == null)] | length'
```

### `external_boundaries`

| Field | Type | Meaning |
|---|---|---|
| `id` | string | Boundary ID, the `to` of edges that point at it (for example `ext::clap.Parser.command`) |
| `kind` | string | `stdlib`, `dependency`, `interface` or `generated` |
| `origin` | string | Package or library (for example `clap`). When several calls reach the same boundary with different `origin` spellings, `origin` is the shortest among them (ties broken lexicographically, and `kind` follows that call). |
| `target` | string | Target symbol expression (for example `clap.Parser.command`) |
| `topo_layer` | integer | Always `0` |

A boundary ID names what the call reaches: `ext::<module>.<Type>.<method>` for a method
(`ext::net/http.Client.Get`, `ext::std::collections.HashMap.insert`,
`ext::java.util.List.get`) and `ext::<module>.<function>` for a module's own function
(`ext::net/http.Get`, `ext::os.path.join`). A type the language provides without an import
is named by the module that declares it (`ext::alloc::vec.Vec.push`,
`ext::core::option.Option.map`), and a derived or blanket trait method by its trait
(`ext::core::default.Default.default`). A call on what an external call returns is named by
the returned type when the language's table states it, even in another module
(`ext::net/http.Header.Get` for `w.Header().Get(..)`, `ext::re.Pattern.match` for
`re.compile(p).match(s)`). When that type is not known, the call is placed in
`opaque_external_chains` (or `unresolved_internal` if the receiver's origin is not known),
never named by the path that reaches it.

`kind` values:

| Value | Meaning |
|---|---|
| `stdlib` | Language standard library |
| `dependency` | Third-party code outside the workspace |
| `interface` | Abstract workspace interface method with no workspace implementation (`ext::iface::<file>::<Iface>.<method>`) |
| `generated` | Generated member of a workspace declaration, such as a proto message accessor (`ext::generated::<proto type>.<member>`) |

### `unresolved_internal`

| Field | Type | Meaning |
|---|---|---|
| `file` | string | File containing the call, relative to `PATH` |
| `line` | integer | 1-based line |
| `expression` | string | Call expression text |
| `reason` | string | Why the call stayed unresolved: one of the fixed strings below |

Every call site the extractor records ends as an edge, an external boundary, an `opaque_external_chains` entry, or an `unresolved_internal` entry, except those the resolver positively identifies as running no workspace code: a language builtin function or operator, a builtin method on a builtin-typed receiver (or a builtin-named method no workspace callable of the language declares), a plain field read, a reference to something that is not a function, a call of a local closure (its calls belong to the enclosing callable), and the construction of a workspace type that declares no constructor. `reason` is one of these strings.

Member calls whose receiver has no inferred type:

| Reason | Meaning |
|---|---|
| `unknown receiver type` | The receiver's type is unknown, so the method the call runs cannot be chosen. |
| `method on untyped external value` | The receiver is an external value whose origin cannot be pinned to a chain head in `opaque_external_chains`, so no `ext::` id is invented from the access path. Where the adapter knows the result's type, the method is named by that type instead (`re.compile(p).match(s)` -> `ext::re.Pattern.match`, Go `os.Stdout.Stat()` -> `io/fs.FileInfo`). |
| `receiver type lost in standard-library call <step>` | A standard-library passthrough call (`Optional<T>.get()`, `Stream<T>.map(..)`) lost the type of a workspace value that flowed into it, and none of the flowed-in workspace types declare the called method. (When one does, an `external-passthrough` edge is emitted instead.) |
| `builtin method name on untyped receiver` | The receiver's type is unknown and the method name is also a builtin or standard-library method of the caller's language (`push`, `len`, `is_empty`, `get`), while some workspace callable of that language declares a method of that name. The target is most likely the standard library, but `uh` cannot prove it. Filter or count these apart from `unknown receiver type`, for example `jq '[.unresolved_internal[] \| select(.reason != "builtin method name on untyped receiver")]'`. |
| `method not found on receiver type` | The receiver's type is known (including a known standard-library or builtin type), and neither it nor its bases declare the method. |
| `no workspace type implements the interface literal` | The receiver is typed by an inline interface (Go `interface{ M() }`) that no workspace type satisfies, so it holds a type from outside. |

A builtin-named method call on an untyped receiver whose name no workspace callable of that language declares is treated as the builtin's and is not reported.

Calls through values, whose target is only known at run time:

| Reason | Meaning |
|---|---|
| `call through a function-typed value` | A variable, parameter or receiver of function type is called (`f(x)` with `f func(int)`). |
| `call through a function-typed field` | A struct field of function type is called (`s.handler()`, Go `cancel()` of type `context.CancelFunc`). |
| `call through a local value` | A local binding shadows the callee's name (a constructor or function held in a local). |
| `call through a function literal stored in a package-level variable` | The called value is a function literal stored by package- or module-level code; its calls belong to the initializer that stored it. |

Names and imports:

| Reason | Meaning |
|---|---|
| `unresolved bare call` | No function of that name is visible from the call. |
| `unresolved package call` | A qualified call into a workspace package or module that declares no such function. |
| `unresolved function-local import call` | A call through an import made inside a function (Python `import x` in a `def`) that reaches nothing. |
| `relative import not found in the workspace` | The callee comes from a relative import (`.mod`, `./mod`) that names no workspace file. |
| `import mapped by <mapping> names no workspace file` | A bare specifier mapped by a workspace manifest (`tsconfig.json` `paths` / `baseUrl`, `package.json` `workspaces` / `exports` / `imports`, `pnpm-workspace.yaml`, or `go.mod` / `go.work` `replace`) points to no file in the workspace. |
| `package of the workspace module not indexed: <dir>/` | The callee lives in a package of a workspace module that was not indexed (for example a Go package under `testdata/`). |
| `label of the workspace's own repository not found` | Starlark: a `load()` label of the workspace's own repository (`//pkg:defs.bzl`) names no indexed file or symbol. |
| `target file skipped (<reason>): <path>` | The target belongs to a source file matched by a language adapter that was skipped (`too large`, `binary content`, `unreadable`, `parse failed`), never emitted as an external boundary. |
| `property of the global object the workspace declares` | JS/TS: a call through a property of the runtime's global object (`window.Model.build()`) that the workspace itself declares somewhere. |
| `name imported only in another function` | The name comes from a glob import in another function's scope, not the caller's. |
| `name imported on demand from several external types` | A bare call in a class that no workspace type declares, with two or more statically imported external classes that may (Java `import static a.B.*;`). |
| `name imported on demand from several external types, or inherited from an external base` | As above, when a supertype outside the workspace may also declare the name. |
| `unresolved static field type` | Java: a call on a static field whose type cannot be read. |
| `unresolved macro` | A Rust macro call that matches no workspace `macro_rules!` and no known builtin. |

Other:

| Reason | Meaning |
|---|---|
| `no overload accepts the argument count` | Overloads of the name exist, but none takes the call's argument count (or its argument labels). |
| `no candidate is visible from the caller or built for its platform` | Targets exist, but each is private to another file or module, or built only for operating systems the caller's file excludes. |
| `only a synthetic initializer has this name` | The only match is an initializer node (`module-init`, `static_init`, `instance_init`), which is never a call target by name. |
| `call outside any callable` | The call is in no callable at all (no initializer node covers it). |
| `no resolution rule applies` | None of the resolution stages handles the call's shape. |

### `opaque_external_chains`

Calls on values produced by external code whose type no language table supplies (`assertThat(x).isEqualTo(y).isNotNull()`, `logger := klog.FromContext(ctx); logger.Info(..)`) are recorded here rather than in `unresolved_internal`, and do not fail `--strict`. The external call or field that produced the value keeps its own `ext::` boundary edge (`head`). Steps along one chain on the same `(file, line, head, kind)` condense into one entry.

| Field | Type | Meaning |
|---|---|---|
| `file` | string | File containing the chain, relative to `PATH` |
| `line` | integer | 1-based line of the chain's calls |
| `expression` | string | Longest call expression in the chain |
| `head` | string | Boundary ID of the last known step before the value became untyped (e.g. `ext::com.google.common.truth.Truth.assertThat`), or ``global `<obj>.<prop>` `` for an untyped runtime global |
| `kind` | string | `dependency` (third-party code) or `stdlib` (a gap in the adapter's standard-library return-type table) |
| `calls` | integer | Number of call sites on the opaque value that this entry stands for |

When a workspace type flowed into the external call (as an argument, type argument, class literal, or receiver type argument) and declares the called method, the call also emits a `possible` edge with reason `external-passthrough` (`verify(repo).findByName()` -> `PetRepo.findByName`).

### `skipped_files`

Source files matched to a language adapter that could not be indexed, sorted by `file`. Omitted from JSON when empty and not stored in `.uhdm` binary archives (`uh graph` still prints a stderr warning whenever files are skipped).

| Field | Type | Meaning |
|---|---|---|
| `file` | string | File path relative to `PATH` |
| `reason` | string | `too large`, `binary content`, `unreadable`, or `parse failed` |

Files larger than 8 MiB are skipped as `too large`. Files with a NUL byte or ANSI CSI escape (`\x1b[`) in their first 8 KiB are skipped as `binary content`. Non-UTF-8 source files without binary markers are decoded lossily (invalid sequences replaced with `U+FFFD`) and indexed normally.

### `stats`

| Field | Type | Meaning |
|---|---|---|
| `files_indexed` | integer | Files indexed (excluding test files under `--exclude-tests`) |
| `callables` | integer | Callables indexed (types, in the type graph) |
| `edges` | integer | Edges in `edges` |
| `unresolved` | integer | Unresolved internal calls |
| `opaque_external` | integer | Call sites in `opaque_external_chains` with `kind: "dependency"` (sum of `calls`). Not counted in `unresolved`. |
| `untyped_stdlib` | integer | Call sites in `opaque_external_chains` with `kind: "stdlib"` (sum of `calls`). Not counted in `unresolved`. |
| `skipped_files` | integer | Count of `skipped_files`. Omitted when `0`. |

## Binary format (`.uhdm`)

`--binary` (or `--format bin`) writes the same graph as a flat binary archive. Strings are stored once in a shared pool. Rows refer to them by `u32` index, so the file is much smaller than JSON on large graphs. Decoding returns the same graph.

The archive layout:

| Part | Contents |
|---|---|
| Header (32 bytes) | Magic `UHDM`, format version (`u32`, currently `1`), section count (`u32`), flags (`u32`, `0`), total file length (`u64`), FNV-1a 64-bit checksum over the header prefix and section directory (`u64`) |
| Section directory | One 32-byte entry per section: tag (`u32`), padding (`u32`), offset (`u64`), byte length (`u64`), element count (`u64`) |
| Sections | Payloads, each aligned to 8 bytes |
| Trailer | The 8 bytes `UHDMEND!`, which detect truncation |

Section tags: `1` nodes, `2` member string IDs, `3` edges, `4` call-site lines, `5` external boundaries, `6` intra-SCC edges, `7` unresolved calls, `8` stats, `9` string-pool offsets, `10` string-pool bytes, `12` nested `.uhdm` archive for `companion_types_dag`, `13` recursive-group member spans, `14` opaque external chains. Integers use the host's native byte order, which is little-endian on every release platform. (`skipped_files` is not carried in `.uhdm`.)

```console
$ uh graph crates/uhdiff-mmap --binary --progress off > graph.uhdm
$ xxd graph.uhdm | head -2
00000000: 5548 444d 0100 0000 0a00 0000 0000 0000  UHDM............
00000010: c05a 0000 0000 0000 1122 b1a7 d3e7 17f2  .Z......."......
```

From Rust, the `uhdiff-report` crate decodes archives with `Dag::read_binary(&bytes)` or `Dag::open_binary(path)`. Row layouts are in `crates/uhdiff-mmap/src/rows.rs`.

## `uh parse`

`uh parse <PATH>` runs one file through its language extractor and prints the result. It does no cross-file resolution. The file name or extension alone picks the language (see [Languages](languages.md)), so `uh parse` reads a file in any directory, including files `uh graph` skips (a Go file under `testdata/` or a `_`- or `.`-prefixed directory, or named `_x.go`). Unsupported files exit with code 1:

```console
$ uh parse README.md
uhdiff: unsupported file type: 'README.md'
```

The text format lists the package, imports, types, and each callable with its calls:

```console
$ uh parse crates/uhdiff-mmap/src/lib.rs
crates/uhdiff-mmap/src/lib.rs: package <none>
  import L9: "core"
  import L10: "core::mem"
  ...
  type L46: interface Pod
  type L122: struct unix_mmap.RawMmap
  type L181: enum MappedBacking
  ...
  fn L62-L70: pod_as_bytes
    call L63: core.usize.saturating_mul()
    call L63: core.slice.len()
    call L63: size_of.size_of[T]()
    call L69: core__slice.from_raw_parts()
    ...
  fn L73-L91: pod_from_bytes
    ...
```

Lines have these shapes: `import L<n>: [alias] "<path>"`, `type L<n>: <kind> <name>` (with ` = <target>` for aliases), `fn L<start>-L<end>: [(<owner>).]<name>`, and `call L<n>: [<qualifier>.]<callee>[<type args>]()`.

`--format pretty-json` (or `--pretty-json`) prints the full extracted file as JSON. It has the top-level keys `package`, `imports`, `types`, `callables`, `bindings`, `calls`, `generated`, `implementations`, `trait_impls`, `stdlib_blanket_traits` and `mod_decls`. Each span has `start_line`, `end_line`, `start_byte` and `end_byte`. This is the extractor's internal representation, with more detail than the text view:

```sh
uh parse src/lib.rs --pretty-json | jq '.callables[] | {name, owner_type, params}'
```

`uh parse` supports only `text` and `pretty-json`.
