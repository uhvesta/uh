# Review a change

`uh review` shows a pull request, or a local set of changes as if it were one: a file and symbol picker on the left, the diff on the right, and each file's call graph on demand. Input is a local repository (working tree, two revisions, or patch file) or a GitHub pull request or commit.

```text
uh review [WHAT]... [OPTIONS]
```

| Command | What it reviews |
|---|---|
| `uh review` | Your local changes: uncommitted changes if there are any, otherwise the current branch against the default branch. |
| `uh review <base> <head>` | What `<head>` adds since it left `<base>`, like a pull request from `<head>` into `<base>`. |
| `uh review <base>...<head>` | The same, written as a range. |
| `uh review <base>..<head>` | The two tips compared directly. |
| `uh review <PR URL>` | A GitHub pull request. |
| `uh review 123` or `uh review '#123'` | Pull request 123 of the repository you are in. |
| `uh review owner/repo#123` | Pull request 123 of `owner/repo` on github.com. |

Put a directory first to review another repository: `uh review ~/src/myrepo main feature`.

This page covers input and output. Flags: [CLI reference](reference/cli.md#uh-review). UI: [Web UI](web-ui.md).

## Review local changes

```sh
uh review                          # uncommitted changes, else this branch against the default branch
uh review main feature             # what feature adds since it left main
uh review main...feature           # the same
uh review main..feature            # main and feature compared directly
uh review HEAD~3..HEAD             # the last three commits
uh review main                     # what HEAD adds since it left main (main...HEAD)
uh review ~/src/myrepo             # local changes of another repository
```

When `uh review` picks the comparison itself, it says so on stderr, for example `uh review: showing feature ahead of main, 2 commits (the last commit alone: 'uh review --commit')`.

### How the diff is chosen

With no revision and no flag, `uh review` uses the first rule that applies:

| Order | State of the repository | Diff shown |
|---|---|---|
| 1 | Tracked files have uncommitted changes | `git diff HEAD`: staged and unstaged changes. Untracked files are not included; the page says how many there are. |
| 2 | The current branch has commits the default branch lacks | `git merge-base <default> HEAD` to `HEAD`. The default branch is the remote's `HEAD` branch (`origin`, then `upstream`, then any other remote), else `init.defaultBranch`, `main`, `master`, `trunk` or `develop`. |
| 3 | The branch has commits its upstream lacks | The upstream to `HEAD`: your unpushed commits. |
| 4 | Otherwise | The last commit against its first parent. |

Words and flags choose the comparison explicitly:

| Input | Diff shown |
|---|---|
| `<base> <head>`, `<base>...<head>`, `--base <rev> [--head <rev>]` | `git merge-base <base> <head>` to `<head>`. |
| `<base>..<head>` | `<base>` to `<head>` directly, no merge base. |
| `<rev>` that names a branch, tag or other ref | `git merge-base <rev> HEAD` to `HEAD`, the same as `<rev>...HEAD`. |
| `<sha>`: 7 to 40 hex characters that are not also a ref name | That one commit against its first parent. Write `<sha>...` for everything since it. |
| `--commit[=<rev>]` | One commit (default `HEAD`) against its first parent, or against the empty tree for a root commit. |
| `--uncommitted` | Staged and unstaged changes against `HEAD`. |
| `--staged` | The index against `HEAD`. |
| `--unstaged` | The working tree against the index. |
| `--include-uncommitted` | Added to a merge-base comparison whose head is `HEAD`: the diff runs to the working tree instead. |
| `--diff <path\|->`, or the path of a file as the only word | The patch file, or stdin for `-`. |
| `--dirs <old> <new>` | Two directories, or two files, that need not be in git. |

An empty head side means `HEAD`: `main...` is `main...HEAD` and `main..` is `main..HEAD`.

A word that could be read two ways is an error that shows how to write each reading. For example, a directory named `main` next to a branch named `main` gives:

```text
uhdiff: 'main' is ambiguous here:
  for the path, write: uh review ./main
  for the revision, write: uh review main...
```

A bare number is a pull request unless a branch, tag or directory has exactly that name; `'#123'` always means the pull request.

!!! note "`..` versus `...`"
    `main..topic` diffs the two tips directly. If `main` has moved on since `topic` branched, its new commits appear as reversed changes. `main topic`, `main...topic` and `--base` diff from the merge base, showing only what `topic` added. This matches a pull request.

!!! note "Changed defaults"
    Plain `uh review` on a clean branch used to show the last commit; it now shows the whole branch against the default branch (`uh review --commit` is the last commit). A bare SHA used to mean everything since that commit; it now means that commit alone (`uh review <sha>...` is everything since). A range no longer needs a directory in front: `uh review HEAD~1..HEAD` works.

For every local revision comparison, `uh review` also runs `git merge-tree --write-tree` to find files that conflict when head merges into base. It leaves the working tree and index alone. It is skipped silently on git older than 2.38.

### Review a patch file

`--diff` reads a unified diff in `git diff` format. Each file needs a `diff --git` header, as `git diff` or `gh pr diff` produces.

```sh
uh review --diff change.patch
git diff main | uh review --diff -
uh review ~/src/myrepo --diff /tmp/change.patch
```

The patch is not applied. The repository (the directory given first, default `.`) supplies the graphs: its working tree is the head side and its `HEAD` is the base side. The patch must describe changes already in that tree.

## Review a GitHub pull request

```sh
uh review https://github.com/OWNER/REPO/pull/123
uh review OWNER/REPO#123           # the same pull request on github.com
uh review 123                      # pull request 123 of the repository you are in
uh review '#123'                   # the same; quote the # for the shell
uh review --pr                     # the pull request of the current branch
uh review ~/src/myrepo '#123'      # pull request 123 of another checkout
```

`123`, `'#123'` and `--pr` ask `gh pr view` in the repository for the pull request's URL, so they need a checkout whose remote is on GitHub. `HOST/OWNER/REPO#123` names another host.

The URL form is `http(s)://<host>/<owner>/<repo>/pull/<number>`. Extra path segments, query strings and fragments are ignored, so a URL copied from the Files tab (`.../pull/123/files?w=1`) works. Any host is accepted. GitHub Enterprise works if `gh` is logged in to that host.

`uh review` reads the pull request with the `gh` CLI:

1. `gh pr view` for the title, body, state, labels, author, base and head branches and SHAs, mergeability, and the list of changed files.
2. `gh pr diff` for the patch.
3. Contents of the first 80 changed files at the base and head commits, read from the [clone cache](#clone-cache). The cache fetches `refs/pull/<number>/head`, so fork PRs work. Commits missing from the cache are fetched with `gh api`.

The PR is marked as conflicting when GitHub reports it as `CONFLICTING`.

## Review a GitHub commit

```sh
uh review https://github.com/OWNER/REPO/commit/0123abc
```

The URL form is `https://<host>/<owner>/<repo>/commit/<sha>`, where `<sha>` is 7 to 40 hex characters. Only `https://` is accepted. The commit is diffed against its first parent. A root commit is diffed against the empty tree, labeled `empty` in the UI.

The commit is fetched into the [clone cache](#clone-cache). If a short SHA cannot be fetched directly, `gh api repos/<owner>/<repo>/commits/<sha>` resolves it to the full SHA. That call also returns the author's GitHub login.

## GitHub authentication

GitHub URLs need the [`gh` CLI](https://cli.github.com/) installed and logged in to the URL's host:

```sh
gh auth login                                  # github.com
gh auth login --hostname github.example.com    # GitHub Enterprise
```

`uh review` never changes the `gh` configuration. It reads `gh auth status --json hosts` for the host's logged-in accounts, picks one, and passes its token to each `gh` and `git` call.

### Choosing the account

The account is chosen in this order:

1. `--gh-account <login>`.
2. The saved default account, if it is one of the logged-in accounts for the host (or if `gh` lists no accounts).
3. The account `gh` marks as active for the host.
4. The first logged-in account for the host.

```sh
uh review https://github.com/OWNER/REPO/pull/123 --gh-account work-login
```

To save a default account:

```sh
uh review --set-default-gh-account work-login
```

This writes `default_gh_account` to the config file (`config.toml`), prints `Saved default GitHub account '<login>' to <path>`, and exits. If the command also says what to review (a word, `--diff` or `--base`), it saves the default, then runs the review. Pass an empty string to clear it:

```sh
uh review --set-default-gh-account ""
```

The config file is the one `uh config path` prints, or the `--settings-path` value. `uh config set default_gh_account <login>` sets the same key. See [Configuration](configuration.md).

### Token from the environment

For the chosen account, the token comes from `gh auth token --hostname <host> --user <login>`. If that returns nothing (for example, `gh` authenticated only by an environment token in CI), the first variable set is read:

| Host | Variables checked, in order |
|---|---|
| `github.com` | `GH_TOKEN`, `GITHUB_TOKEN` |
| Any other host | `GH_ENTERPRISE_TOKEN`, `GH_TOKEN`, `GITHUB_TOKEN` |

If neither source has a token, the review fails with `gh auth token for '<login>' on '<host>' failed: ...`.

### Clone cache

GitHub pull requests and commits use a persistent bare clone, so later reviews fetch only missing commits. The first clone is partial (`--filter=blob:none`) when the remote supports it, else full. Clones live at `<cache root>/<host>/<owner>/<repo>.git`. Concurrent `uh` processes share a clone through a lock file next to it.

The cache root is the first of:

1. The `repo_cache_dir` config key (`uh config set repo_cache_dir <path>`).
2. `$UHDIFF_REPO_CACHE_DIR`.
3. `$XDG_CACHE_HOME/uhdiff/repos`.
4. `~/.cache/uhdiff/repos`.

A commit review needs the cache and fails if the clone fails. A pull request review falls back to `gh api` for file contents when the cache is unavailable.

## Outputs

By default `uh review` serves the UI. `--json` and `--dump-html` write output and exit without a server. If both are given, `--json` wins.

| Command | Result |
|---|---|
| `uh review` | Serves the UI on `127.0.0.1` until Ctrl-C. |
| `uh review --open` | Same, and opens the URL in the default browser. |
| `uh review --port 8080` | Serves on `127.0.0.1:8080`. |
| `uh review --dump-html review.html` | Writes one self-contained HTML file and exits. |
| `uh review --json` | Prints the review payload as JSON to stdout and exits. |

### Local server

The server binds only to `127.0.0.1`. `--port 0`, the default, picks a free port. Once ready, `uh review` prints the URL:

```text
uhdiff UI listening at http://127.0.0.1:53817 (Ctrl-C to stop)
```

`--open` runs `open <url>` on macOS, `xdg-open <url>` elsewhere. A browser failure is ignored; the server keeps running.

While running, the server answers on-demand UI requests (definition peeks, symbol links, scoped AST diffs), saves UI settings to the config file, and posts review comments to GitHub when asked from the UI. **Open…** on the page loads another pull request or comparison into the same server; see [Review something else](web-ui.md#review-something-else).

### Self-contained HTML

```sh
uh review . main...HEAD --dump-html out/review.html
```

`--dump-html` creates missing parent directories, writes the file, prints `Wrote <path>`, and exits. Links, definition peeks and scoped AST diffs are computed ahead and embedded, so the file works offline. Use it to attach a review to a ticket, archive it, or host it as a static page. The [live demos](examples.md) are made this way.

### JSON payload

```sh
uh review . HEAD~1..HEAD --json > review.json
```

`--json` prints the payload the UI loads, pretty-printed, for every input form above. Editor integrations read it, so it is an interface: fields are added, never renamed or removed, while `schema_version` stays `1`. Optional fields are omitted when they are empty, `false` or unset unless the table says otherwise; readers must ignore fields they do not know.

| Top-level key | Type | Meaning |
|---|---|---|
| `schema_version` | number | `1`. |
| `mode` | string | `"diff"` for `uh review`. |
| `source` | object | What is compared. See [`source`](#source). |
| `files` | array | The changed files with their hunks, in patch order. See [`files`](#files). |
| `functions_dag` | object | Call graph of the changed code and its surroundings. See [Graphs](#graphs). |
| `types_dag` | object | Type graph, same shape. |
| `gh_auth` | object | `gh` accounts the UI offers (`accounts`, `active_account`, `default_account`, `used_account`), the saved `theme` and the `settings_path`. |
| `ui_settings` | object | Saved [UI settings](configuration.md#ui_settings) plus this run's flags. Omitted when nothing is set. |
| `source_cache`, `base_source_cache` | object | File path to array of lines, for head and base, for the files the UI may show beyond the hunks. Omitted when empty. |

#### `source`

```json
{
  "kind": "git",
  "title": "feature compared with main",
  "repo": "myrepo",
  "base_ref": "main",
  "head_ref": "feature",
  "merge_base_sha": "b1c7dbc7361e0cfa4b0b39a3688a092ff2741615",
  "base_sha": "d7e84fc72724910e93ba276ba201bfc3fe4347ba",
  "head_sha": "fc832e8fd33befab877ed039a82c4e29135704ee",
  "author": "Ada",
  "has_conflict": false,
  "repo_path": "/home/me/src/myrepo",
  "compare": {
    "kind": "merge-base",
    "summary": "Changes on feature since it left main",
    "command": "uh review /home/me/src/myrepo main...feature",
    "spec": "main...feature",
    "branch": "feature"
  },
  "commits": [
    {
      "sha": "fc832e8fd33befab877ed039a82c4e29135704ee",
      "short_sha": "fc832e8",
      "author": "Ada",
      "date": "2026-12-05T17:16:04-08:00",
      "subject": "docs: edit notes"
    }
  ]
}
```

| Field | Type | Meaning |
|---|---|---|
| `kind` | string | `git` for local input, `github_pr` for a pull request, `github_commit` for a commit URL. |
| `title` | string | The pull request title; for local input, the subject of a single commit, `Uncommitted changes`, or `<head> compared with <base>`. |
| `repo` | string | Repository folder name, or `owner/repo` for GitHub input. |
| `base_ref`, `head_ref` | string | The two sides as the user named them. For a working-tree diff `head_ref` is `working-tree` (with `base_ref` `HEAD`), or `<head> + uncommitted` with `--include-uncommitted`; for `--diff`, `base_ref` is `patch`. |
| `merge_base_sha`, `base_sha`, `head_sha` | string | Full SHAs, when known. The diff starts at `merge_base_sha` for merge-base comparisons. |
| `pr_number`, `pr_url`, `pr_state` | number, string, string | Pull requests only. `pr_state` is `OPEN`, `CLOSED` or `MERGED`. |
| `author` | string | Pull request or commit author. |
| `description_md` | string | Pull request body, or the body of a single commit, as Markdown. |
| `labels` | array of strings | Pull request labels. |
| `conflicts` | array of strings | Files that conflict when head merges into base. |
| `has_conflict` | boolean | Always present. |
| `repo_path` | string | Absolute path of the local repository. Absent for GitHub input. |
| `queue_id` | string | Set when the review was opened from [`uh queue`](queue.md). |
| `compare` | object | How the two sides are compared; see below. |
| `commits` | array | Commits in the comparison, newest first, at most 250: `sha`, `short_sha`, `author`, `date` (ISO 8601), `subject`, and `body` when it has one. Absent for pull requests and working-tree diffs. |

`compare`:

| Field | Type | Meaning |
|---|---|---|
| `kind` | string | `merge-base`, `direct`, `commit`, `uncommitted`, `staged`, `unstaged`, `dirs`, `pr` or `remote-commit`. |
| `summary` | string | One plain sentence, for example `Changes on feature since it left main`. |
| `include_uncommitted` | boolean | `true` when uncommitted changes are added on top of a branch comparison. |
| `command` | string | A `uh review ...` command line that opens the same comparison again. |
| `spec` | string | The same, as the arguments after the repository directory. `POST /api/compare` accepts it. |
| `branch` | string | The branch checked out when the comparison was made. |
| `untracked` | number | Untracked files left out of a working-tree diff. |

#### `files`

| Field | Type | Meaning |
|---|---|---|
| `path` | string | Path at head (at base for a removed file), relative to the repository root. |
| `old_path` | string | Path at base, for a renamed file. |
| `change` | string | `added`, `modified`, `removed` or `renamed`. |
| `language` | string | Language id such as `rust` or `go`; `other` when unknown. |
| `is_test`, `is_generated` | boolean | Always present. |
| `added`, `removed` | number | Line counts. |
| `binary` | boolean | `true` for a binary file, which has no hunks. |
| `old_mode`, `new_mode` | string | Git file modes such as `100644` and `100755`, when the mode changed. |
| `hunks` | array | `header` (the `@@` line), `old_start`, `old_count`, `new_start`, `new_count` and `lines`. |

Each line of a hunk has `kind` (`context`, `add` or `del`), `text` without the leading marker, `old_line` (absent on `add`) and `new_line` (absent on `del`), both 1-based.

#### Graphs

`functions_dag` and `types_dag` each hold `nodes`, `edges`, `external_boundaries` and `intra_scc_edges`. They describe the same graphs as [`uh graph`](graph.md), with diff status added.

| Node field | Type | Meaning |
|---|---|---|
| `id` | string | Stable id: `<file>::<qualified name>`, or `scc::<id of one member>` for a recursive group. |
| `kind` | string | `callable`, `declaration`, `recursive_group`, or `type` in the type graph. |
| `name`, `qualified_name` | string | Short and qualified names. |
| `file` | string | Declaring file. `old_file` is set when the symbol moved from another file. |
| `language` | string | Language id. |
| `start_line`, `end_line` | number | 1-based lines at head (at base for a removed symbol). |
| `old_start_line`, `old_end_line` | number | Lines at base, when the symbol exists there. |
| `changed` | boolean | A changed line falls in the symbol. |
| `status` | string | `unchanged`, `modified`, `added`, `removed` or `moved`. |
| `is_initializer` | boolean | `true` for the synthetic node that stands for top-level code (named `module-init`) or class initializer code. It is not a declared function; its lines run from the first to the last such statement and enclose the file's other symbols. |
| `is_test`, `is_generated`, `moved` | boolean | Always present. |
| `topo_layer` | number | Bottom-up layer: `0` calls nothing in the graph. |
| `members` | array | `recursive_group` only: each member's `id`, `name`, `qualified_name`, `file`, `start_line`, `end_line` (its own, from the graph's `member_spans`) and `changed` (the group's). |
| `signature`, `type_kind`, `externals`, `unresolved_calls`, `internal_calls`, `internal_fields`, `inlay_diffs` | | Detail the web UI shows inside a symbol. |

| Edge field | Type | Meaning |
|---|---|---|
| `from`, `to` | string | Node ids: caller to callee, or type to the type it refers to. |
| `status` | string | `preserved`, `added` or `removed`. |
| `dispatch` | string | How the call is made, as in [`uh graph`](graph.md): `direct`, `function_ref`, `override`, `struct_field` and so on. |
| `confidence` | string | `certain` or `possible`; `reason` says why when `possible`. |
| `call_lines`, `old_call_lines` | array of numbers | Lines of the call sites at head and base. |
| `from_member`, `to_member` | string | The member, when an end is a recursive group. |

To list the changed symbols of a file the way the web UI does, take the nodes with that `file` whose `status` is not `unchanged`; for a `recursive_group`, take its `members` and keep those whose own line range contains a changed line of the file's hunks; for an `is_initializer` node, keep it only if a changed line lies outside every other symbol of the file.

For machine-readable graphs without the review UI payload, see [`uh graph`](graph.md).

## Startup UI modes

These flags set how the UI opens for this run. They apply to the served UI and `--dump-html` files, not to saved settings.

| Flag | Effect |
|---|---|
| (none) | Opens on the simple screen: file and symbol picker, diff, file graphs on demand. |
| `--advanced` | Opens on the advanced screen: the Overview for a pull request or commit, else the Reader, with lenses, the graph canvas and the rest. |
| `--classic` | Opens in classic mode: a flat, file-order diff with inline definition peeks. |
| `--simple` | Opens on the simple screen even when `default_view` in the config file says otherwise. |
| `--ast-diff` | Turns on scoped structural AST diff highlighting in the advanced screen. Off by default. |
| `--inlay-diffs` | Turns on inline type and call diff inlays in the advanced screen. On by default, so this matters only when they were turned off and saved in settings. |

`--simple`, `--advanced` and `--classic` exclude each other. To change the screen for every run, set `default_view` under [`[ui_settings]`](configuration.md#ui_settings) to `"advanced"` or `"classic"`.

```sh
uh review https://github.com/OWNER/REPO/pull/123 --advanced --ast-diff --open
uh review main...HEAD --classic --dump-html classic.html
```

The page switches between the screens too: **Advanced** on the simple screen, **Simple** in the advanced top bar. See [Web UI](web-ui.md) for what each shows.

## Progress

When stderr is a terminal, `uh review` shows a progress bar while it fetches, diffs and extracts. To turn it off, set `progress = false` in the config file (`uh config set progress false`). See [Configuration](configuration.md).
