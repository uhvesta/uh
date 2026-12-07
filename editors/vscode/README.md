# uh for VS Code

Review a pull request or a local set of changes with VS Code's own diff
editors, and see the static call graph `uh` builds next to the code.

## Review a pull request or local changes

1. Run **uh: Review…** (`Cmd+Alt+R`, `Ctrl+Alt+R` elsewhere) and pick
   **Uncommitted changes**, **Current branch vs main**, **Compare two
   refs…** or **Pull request…** (a URL, `#123`, `123` or `owner/repo#123`;
   open pull requests are listed when `gh` is installed).
2. The **Changes** view (activity bar → uh) lists the changed **files**, as
   a folder tree or a flat list, or the changed **symbols** grouped by file.
   Click a file to open it in the diff editor, a symbol to open the same
   diff at that function or type. Tick a file when you have viewed it.
3. For how a file's functions call each other, press the graph button on
   its row or in the diff's title bar (**uh: Show File Graph**,
   `Cmd+Alt+Shift+G`): the file's callables open beside the diff, changed
   ones highlighted. Click one to see it in the diff.

![The Changes view, a diff and the file graph](images/review.png)

**Open All Changes** (`Cmd+Enter` in the view) shows the whole change as one
scroll. The status bar item shows what is under review; click it to switch.

What is VS Code's own, and what is drawn by this extension:

| Part | Built with |
|---|---|
| Review… and the ref and pull request pickers | Quick Pick and input box |
| Changes view: files, folders, symbols, A/M/D/R badges, `+n −m`, viewed checkboxes, type-to-find | `TreeView`, `resourceUri` file icons, `FileDecorationProvider`, tree item checkboxes, welcome views |
| One file's changes | the diff editor (`vscode.diff`) |
| All changes | the multi-diff editor (`vscode.changes`) |
| Base and head text | a `TextDocumentContentProvider` (`uh-review:` documents, read with `git show`) |
| `changed · 3 callers · 5 callees · graph` above changed functions | CodeLens |
| Show / Peek Call Hierarchy on a function | `CallHierarchyProvider`, answered from the `uh` graph |
| Draft comments in the diff's gutter | the Comments API |
| Progress, status bar item, title-bar and row buttons, key bindings | contributions in `package.json` |
| **The file graph** and the Call Graph panel | the one webview (`media/`) |

How it works, briefly:

- The review is `uh review <target> --json`: one run gives the changed
  files, their hunks and the call graph of the change. Fields this version
  does not know are ignored.
- The left side of a diff is `git show <merge base>:<path>`. The right side
  is the file itself when the head is what you have checked out and the
  file has no local edits (so you can edit while reviewing); otherwise it is
  `git show <head>:<path>`. Local comparisons always start at the merge
  base (`base...head`).
- **Pull requests.** `uh review <url>` reads the pull request with `gh`.
  When the open folder is a clone of the same repository and does not have
  the pull request's commits, the extension runs
  `git fetch --no-tags origin +refs/pull/N/head:refs/uh/pr/N/head +refs/heads/<base>:refs/uh/pr/N/base`.
  That adds two refs under `refs/uh/` and touches no branch, tag, index or
  working tree; delete them with `git update-ref -d`. For a pull request of
  another repository nothing is fetched into the open folder: the text
  comes from `uh`'s clone cache when it has the commits, and otherwise is
  rebuilt from the review payload. The Changes view says which
  (`read from uh's clone cache`, `text from the review payload`).
- **Nothing is sent to GitHub.** `gh` is used to list open pull requests
  (`gh pr list`) and by `uh review` to read one. Draft comments stay in this
  workspace's state; **uh: Copy Draft Comments as Markdown** is the only way
  out.
- Viewed files are remembered per comparison in workspace state, and a file
  that changes after you ticked it needs another look. The review a
  workspace had open comes back when its Changes view is shown again.
- Lenses inside diff editors need VS Code's `diffEditor.codeLens` setting
  (off by default); in an ordinary editor they always show.
- The Call Hierarchy provider is registered for the languages `uh` parses.
  If a language extension has its own call hierarchy and you prefer it, set
  `uh.callHierarchy` to `false` and reload the window.

## The call graph

- **Call Graph panel** (editor tab): the focused symbol's callers on the left,
  callees on the right, one column per hop. Pan, zoom, search, change the hop
  depth, hover for details, click a node to open it, click an edge to jump to
  the call site.
- **Call Hierarchy view** (activity bar → uh): Callers / Callees tree of the
  focused symbol, expandable hop by hop, using native tree items.
- **Unresolved Calls view**: every `unresolved_internal` call, grouped by
  file, with the focused symbol's own unresolved calls first. Any other
  list of call sites the CLI adds (for example calls on opaque third-party
  values) appears as its own group after them.
- **Gaps** (panel toolbar, or **uh: Show Unresolved Calls and Boundaries**):
  unresolved calls grouped by reason, and external boundaries grouped by
  kind and origin. Picking a boundary focuses the graph on its busiest
  caller.
- **CodeLens** above each callable in the graph: `N callers · M callees`.
  Members of a recursive group each get the group's lens. Click it to
  focus the graph there.
- **Status bar**: node, edge and unresolved counts; a spinner while
  `uh graph` runs; an error badge if it fails.

## Try it

There is no build step and no npm dependency. From the repository root:

```sh
code --extensionDevelopmentPath="$PWD/editors/vscode" examples/demo
```

Then open a source file, put the cursor in a function and run
**uh: Show Call Graph for Symbol at Cursor** (`Cmd+Alt+G` on macOS,
`Ctrl+Alt+G` elsewhere). If `uh` is not on `PATH`, set `uh.path` first.

## Install from source

- **Without installing**: `--extensionDevelopmentPath` as above loads the
  extension for that window only.
- **Symlink** it into your extensions folder, then reload VS Code:

  ```sh
  ln -s "$PWD/editors/vscode" ~/.vscode/extensions/uh.uh-call-graph-0.1.0
  ```

  Remove the link to uninstall. (Insiders uses `~/.vscode-insiders/extensions`.)
- **A `.vsix`** for `code --install-extension` needs `vsce`
  (`npx @vscode/vsce package` in this directory); `.vscodeignore` already
  leaves `test/` and `render/` out of the package.

## Commands

| Command | What it does |
|---|---|
| uh: Review… (`Cmd+Alt+R`) | Pick what to review; also lists recent reviews, Refresh and Close |
| uh: Review Uncommitted Changes | `HEAD` against the working tree |
| uh: Review Current Branch vs Default Branch | What the branch adds since it left `origin/HEAD`, `main` or `master` |
| uh: Review: Compare Two Refs… | Two pickers over branches, tags and recent commits |
| uh: Review Pull Request… | URL, `#123`, `123`, `owner/repo#123`, or a commit URL |
| uh: Open All Changes (`Cmd+Enter` in the Changes view) | The multi-diff editor over every changed file |
| uh: Show File Graph (`Cmd+Alt+Shift+G`) | The callables of the file being read, beside the editor |
| uh: Show Changed Files / Show Changed Symbols, View as Tree / View as List | The Changes view's title-bar toggles |
| uh: Refresh Review, uh: Close Review | Run `uh review` again; leave the review |
| uh: Copy Draft Comments as Markdown | The review's draft comments, grouped by file |
| uh: Show Call Graph | Builds the graph if needed and opens the panel |
| uh: Show Call Graph for Symbol at Cursor | Focuses the graph on the innermost callable that contains the cursor |
| uh: Focus Call Graph on Symbol… | Quick Pick over every callable |
| uh: Show Unresolved Calls and Boundaries | Opens the panel's Gaps view |
| uh: Refresh Call Graph | Runs `uh graph` again |
| uh: Toggle Follow Cursor | Re-focuses the graph as the cursor moves between callables |
| uh: Show Output | The `uh` output channel (command lines, stderr, timings) |

In the panel: `/` searches, arrow keys move between callers (`←`),
callees (`→`) and siblings (`↑`/`↓`), `Enter` opens the selection, `F` or
`Space` re-focuses on it, `Esc` clears, `+`/`-`/`0` zoom and fit.
Double-click also re-focuses.

## Settings

| Setting | Default | Meaning |
|---|---|---|
| `uh.path` | `uh` | The `uh` binary. Bare names use `PATH`; `${workspaceFolder}` is expanded. Ignored from workspace settings in untrusted workspaces. |
| `uh.graphRoot` | `""` | Directory passed to `uh graph`, relative to the workspace folder. Empty means the folder itself. |
| `uh.excludeTests` | `false` | Adds `--exclude-tests`. |
| `uh.boundaries` | `all` | `--boundaries all`, `third-party` or `none`. |
| `uh.extraArgs` | `[]` | Appended to the command line, for example `["--no-cache"]`. |
| `uh.refreshOnSave` | `true` | Rebuild after saving a file under the graph root; re-run a review of uncommitted changes. |
| `uh.refreshDelay` | `1500` | Debounce for refresh on save, in ms. |
| `uh.followCursor` | `false` | Follow the cursor (also a toggle in the panel title bar). In a review, the file graph follows the file being read. |
| `uh.codeLens` | `true` | Caller and callee counts above callables, and above changed functions of a review. |
| `uh.callHierarchy` | `true` | Answer VS Code's Call Hierarchy from the `uh` graph. Needs a window reload. |
| `uh.graph.callerDepth` | `1` | Initial caller hops. |
| `uh.graph.calleeDepth` | `2` | Initial callee hops. |
| `uh.graph.maxNodes` | `160` | Most nodes drawn in focus mode. |
| `uh.graph.fanout` | `10` | Neighbours per node on the first hop (half on later hops) before the rest collapse into a `+N more` stub. |

The extension runs `uh graph <root> --json --progress off` plus the flags
above, with the root as working directory.

At most one `uh graph` runs per window. A refresh (or a save, or a settings
change) while one runs either joins it, when the settings are the same, or
kills it and runs once more with the latest settings when it ends. Every
caller gets the final outcome; cancelling from the progress notification
kills the process. A restored Call Graph panel reopens on the last focused
symbol, remembered per workspace.

## How the graph is drawn

- **Focus, not everything.** The panel draws the focused symbol's N-hop
  neighbourhood. Columns are hops from the focus, so the view stays about
  four or five columns wide whatever the graph's depth. **Topo layers**
  switches columns to `topo_layer`, as the browser UI does.
- Only **path edges** (one hop outward from the focus) are drawn by default.
  Shortcut and sibling calls between shown nodes are counted in the header
  and drawn with **All edges**.
- External boundaries appear only next to the focus. Busy nodes show their
  first neighbours and a `+N more` stub you can click to expand.
- **All** draws every callable (no boundaries) when there are at most 400.
  Each connected component gets its own layered layout and the components
  are packed side by side, largest first; very tall columns wrap into
  sub-columns. Larger graphs show the busiest callables to start from
  instead, so a 6,000-node graph never tries to draw itself.
- Nodes: callables have a blue bar, declarations a purple bar and dashed
  border, recursive groups (`scc::…`) an orange bar and a `↻n` badge, tests a
  green bar and a `test` badge. Externals are dashed pills.
- Edges: `direct` solid, `override` dotted purple, `non_virtual` yellow,
  `dynamic_dispatch` dashed, `generated` dash-dot green, possible edges
  dashed orange. Edges touching the selection are highlighted.
- **File** (reviews): every callable declared in one file and the calls
  among them, changed ones first with an `added`, `changed` or `removed`
  badge. Callers and callees in other files are `+N callers` / `+N callees`
  stubs on the changed callables. Unchanged callables with no calls in the
  file collapse into one `+N unchanged` chip, and more than six sibling
  leaves into `+N more`; click a chip to expand it. Unconnected parts are
  packed in rows as wide as the panel, and the drawing is fitted to the
  panel's width.
- All colours come from VS Code theme variables (`--vscode-*`), so the view
  follows light, dark and high-contrast themes; label widths are measured
  again when the theme changes.
- The webview tells the extension what it drew (`rendered` message: node,
  edge and stub counts, timings, whether its stylesheet loaded). The panel
  title shows the focused symbol and the status bar tooltip the drawn
  counts. Script errors, unhandled rejections and CSP violations inside the
  webview are reported to the **uh** output channel.

## Graph JSON compatibility

The model reads `nodes`, `edges`, `external_boundaries`, `intra_scc_edges`
(shown as a recursive group's inner calls), `unresolved_internal` (or
`unresolved`) and `stats`. Nodes flagged `is_initializer` (never recognised
by name) get an `init` badge and are named in plain words: `top-level code`
with the file's name, or a class's `static initializer` /
`instance initializer`. `member_spans` place each member of a recursive
group, so the cursor and CodeLens find the group from any member. Edges keep
any `dispatch` value (unknown ones draw as direct calls) and the possible
reason from `reason` or `possible_reason`. Unknown top-level fields are
ignored, except arrays of `{file, line, ...}` call sites, which become extra
groups in Gaps and the Unresolved Calls view and are not counted as
unresolved (`opaque_external_chains` is shown as "Calls on opaque external
values"). Malformed entries are skipped, not fatal.

The review reads `uh review --json` as documented in `docs/review.md`
("JSON payload"): `source`, `files` with their hunks, `functions_dag` and
`types_dag`. Changed symbols are listed as that page says: nodes whose
`status` is not `unchanged`, the members of a recursive group whose own
lines changed, and initializer code only when a changed line lies outside
every other symbol of its file.

## Layout of this directory

| Path | Contents |
|---|---|
| `extension.js` | Host side: runs `uh`, panel, tree views, CodeLens, status bar, commands |
| `media/graphModel.js` | Pure graph model: JSON → index, neighbourhoods, cursor lookup, search |
| `media/layout.js` | Pure layered layout (barycentre ordering, dummy nodes for long edges, component packing) |
| `media/main.js`, `media/main.css` | The webview. Talks to the host only by messages |
| `src/tree.js`, `src/lens.js` | Pure tree and CodeLens contents |
| `src/callHierarchy.js` | `CallHierarchyProvider` over the graph model |
| `src/review/payload.js` | Pure reading of `uh review --json`: files, changed symbols, graph, text of each side |
| `src/review/changesTree.js` | Pure contents of the Changes view |
| `src/review/contentProvider.js` | `uh-review:` documents (`git show`, payload fallback) |
| `src/review/exec.js` | Running `uh`, `git` and `gh pr list` |
| `src/review/comments.js` | Draft comments |
| `src/review/commands.js` | Commands, pickers, the tree view, status bar, lenses: the only review module that talks to VS Code |
| `src/webviewHtml.js` | Webview HTML shell with a nonce-based CSP |
| `test/` | Stub-host and headless-webview tests (see below) |
| `test/host/` | Real extension host test: `index.js` (with `review.js`, and `pr.js` for a real pull request) runs inside the host; `headless.js` (VS Code server + headless Chrome) or `launch.js` (desktop VS Code) starts it; `setup.js` is shared |
| `render/` | Harness that renders the webview in a mock workbench to PNG |

The webview code needs nothing from VS Code but `acquireVsCodeApi()` and
`message` events, so it also runs in a plain page.

## Tests

Use any Node. On a machine with only VS Code, its binary works as Node:

```sh
node=( env ELECTRON_RUN_AS_NODE=1 "/Applications/Visual Studio Code.app/Contents/MacOS/Code" )
"${node[@]}" editors/vscode/test/run.js           # model, layout, trees, host with a stub vscode module
"${node[@]}" editors/vscode/test/browser-test.js  # real webview in headless Chrome
```

`test/run.js` includes `test/review-tests.js`: the review payload
(`test/review-fixture.json`), both sides of added, removed, renamed, binary,
CRLF and spaced-path files through real `git` in a scratch repository
(`test/review-repo.js` builds it), the Changes tree, and the commands driven
with a fake `uh`, a fake `gh` and, for the pull request fetch, a bare
`origin`. After `examples/demo` or the payload changes, rewrite the fixture
with `"${node[@]}" editors/vscode/test/review-repo.js <scratch dir> --fixture <uh>`.

`test/run.js` also accepts `UH_BIN=<uh>` (runs the real binary through the
host code) and `UH_GRAPH_JSON=<file>` (times model, neighbourhoods, the
busiest hub at 3/3 hops and the packed whole-graph layout on a large graph).

### Real extension host

`test/host/index.js` runs inside a real VS Code extension host (plain
`assert`, no mocha) on a scratch git repository made from `examples/demo`
(`test/review-repo.js`): the review flow (`test/host/review.js`: uncommitted
changes and two refs through the pickers, the diff editor's left and right
documents for each kind of file, a symbol click landing on its line, the
multi-diff editor, the file graph's node count and width, viewed files,
lenses, the built-in Call Hierarchy commands, draft comments, and a pull
request with a fake read-only `gh`), then activation, every
contributed command, the Call Hierarchy and Unresolved trees, CodeLens in Go,
Rust, Java and Python files, the webview's reported node and edge counts
against the CLI's JSON, node and edge clicks opening the right line,
recursive groups, the Gaps view, a theme switch, closing and reopening the
panel, and the error paths (wrong `uh.path`, a folder with nothing to parse,
a non-zero exit, invalid JSON, a 12 MB graph). It fails on any webview
script error or CSP violation.

**Headless (no window), `test/host/headless.js`.** The VS Code server runs
the Node extension host and headless Chrome runs the workbench; the script
drives Chrome over the DevTools protocol:

```sh
UH_BIN=$(which uh) "${node[@]}" editors/vscode/test/host/headless.js /tmp/uh-headless
```

On first use it runs `code serve-web` (from the installed VS Code) once to
download the server matching your VS Code version into `<work>/cli` (about
200 MB; `VSCODE_SERVER=<dir>` points at one you already have). Then it:

- starts `bin/code-server` on `127.0.0.1` (random port, no connection
  token, `--enable-smoke-test-driver`, which a built server needs before
  it accepts `extensionDevelopmentPath` and `extensionTestsPath` in the
  URL), with a fresh `--server-data-dir` under the temp dir;
- opens `/?folder=<work>/ws&payload=[[extensionDevelopmentPath,…],[extensionTestsPath,…]]`
  in headless Chrome;
- saves `<work>/shots/real-*.png` with `Page.captureScreenshot` when the
  runner asks (demo overview, crates focus, recursive group and Gaps, dark
  and light);
- reloads the page without the runner and checks the Call Graph panel comes
  back on the same symbol, and the review with its viewed files;
- checks the remote extension host log for `Illegal argument: TextEditor`
  and the workbench console for errors about the extension;
- stops the server and Chrome and removes their temp dirs.

It needs Google Chrome (`CHROME=<binary>` to use another). Results go to
`<work>/results.json`, logs to `<work>/logs`. A run takes about a minute.
`UH_HOST_ONLY=review` runs the review steps alone and
`UH_HOST_VIEWPORT=1512x982` sets the window size; `images/review.png` is
`<work>/shots/review-3-file-graph-dark.png` from such a run. The server
gets scratch `uh` config and cache directories and no git configuration.
`UH_HUGE_JSON=<file>` reuses a large graph instead of running
`uh graph crates`.

**A real pull request (opt-in, needs the network and a logged-in `gh`).**

```sh
UH_HOST_PR=https://github.com/go-chi/chi/pull/1277 \
UH_HOST_FOREIGN_PR=https://github.com/pallets/click/pull/3901 \
UH_BIN=$(which uh) "${node[@]}" editors/vscode/test/host/headless.js /tmp/uh-pr
```

`test/host/pr.js` clones the pull request's repository into `<work>/ws`,
opens it, and reviews the pull request by URL, from the list `gh` gives,
by `#N` and by `N`, typing into the quick inputs and clicking tree rows
with real keyboard and mouse events. It checks the files and their `+/−`
counts against `gh pr view --json files`, both sides of each diff against
`git show` at the merge base and the head, that the clone gained
`refs/uh/pr/N/*` and nothing else, the symbols, the file graph and the
status bar text; then the second pull request, of a repository that is not
open, against GitHub's own blobs. It only reads from GitHub, and fails if a
file in `gh`'s configuration directory changes.

**Desktop VS Code, `test/host/launch.js`.**

```sh
UH_BIN=$(which uh) "${node[@]}" editors/vscode/test/host/launch.js /tmp/uh-host
```

`launch.js` writes settings into a fresh `--user-data-dir` and
`--extensions-dir` (your own profile and extensions are not touched) and
starts VS Code with `open -n -g -j -W` (macOS) using
`--extensionDevelopmentPath` and `--extensionTestsPath`. This run is not
invisible: VS Code shows its window even when launched hidden.
`launch.js` reports every window of the test instance that reaches the
screen; `UH_HOST_STRICT=1` kills the instance at the first one and fails.
Prefer `headless.js`.

## Render

`render/render.sh` builds the mock workbench pages (activity bar, the trees
from `src/tree.js`, an editor with CodeLens from `src/lens.js`, the status
bar) around the real webview fed with real `uh graph` output, and screenshots
them with headless Chrome:

```sh
UH_BIN=$(which uh) editors/vscode/render/render.sh /tmp/uh-render
```

Scenarios are in `render/scenarios.json` (overview, focus on the large
`crates` graph, a recursive group, the Gaps view, a Java focus; dark and
light). Only the workbench chrome is mocked. A second headless pass prints
what the webview reported for each page (counts, model, draw and layout
times, errors). `UH_REUSE_JSON=1` keeps graph JSON already in the out dir.

## Limitations

- CI runs only the stub-host and headless-webview tests; the real-host
  test needs the VS Code server download and Chrome.
- One graph per window: multi-root workspaces use the folder of the active
  editor (or the first folder) when the graph is built.
- Refresh runs the whole `uh graph` again. `uh`'s parse cache keeps repeat
  runs fast, but there is no incremental update.
- No type graph (`--layer types`). In a review, changed types are listed
  under Symbols but the file graph draws functions only.
- Nothing is posted to GitHub: no comments, approvals or review requests.
- Both sides of a diff are complete only when git has the commits (the open
  repository, after the fetch above, or `uh`'s clone cache). Rebuilt from
  the payload, text has `\n` line endings and files beyond the payload's
  full-text limit show their changed hunks only.
- Ticking a symbol is not possible: viewed state is per file.
- Unsaved edits are not seen until the file is saved.
- The webview has no codicon font, so its toolbar uses text buttons.
