// The review flow, built from VS Code's own parts: Quick Picks to choose
// what to review, a TreeView of changed files or symbols, the native diff
// and multi-diff editors for reading, a status bar item, file decorations
// and draft comments. The only custom drawing is the file graph, which is
// the existing Call Graph webview scoped to one file (see extension.js).
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const exec = require("./exec");
const P = require("./payload");
const T = require("./changesTree");
const { createContentProvider, SCHEME } = require("./contentProvider");
const { createComments } = require("./comments");
const { reviewLensesForFile } = require("../lens");

const VIEW_ID = "uh.changes";
const KEY = {
  view: "uh.review.view",
  layout: "uh.review.layout",
  viewed: "uh.review.viewed",
  recent: "uh.review.recent",
  current: "uh.review.current",
};

const toPosix = (p) => p.split(path.sep).join("/");

/** The `uh` command line for a request. */
function reviewArgs(request) {
  if (request.kind === "pr" || request.kind === "commit") {
    return ["review", request.url, "--json"];
  }
  if (request.kind === "range") {
    return [
      "review",
      request.root,
      `${request.base}...${request.head}`,
      "--json",
    ];
  }
  return ["review", request.root, "--json"];
}

/** How a request reads in the Recent list and the progress notification. */
function requestLabel(request) {
  if (request.kind === "pr") {
    const pr = request.pr || {};
    return pr.number ? `${pr.owner}/${pr.repo}#${pr.number}` : request.url;
  }
  if (request.kind === "commit") return request.url;
  if (request.kind === "range") return `${request.base} ↔ ${request.head}`;
  return "Uncommitted changes";
}

/** The bare clone `uh` keeps for a GitHub repository, if it has one. */
function cacheClone(host, owner, repo) {
  const root =
    process.env.UHDIFF_REPO_CACHE_DIR ||
    path.join(
      process.env.XDG_CACHE_HOME || path.join(os.homedir(), ".cache"),
      "uhdiff/repos",
    );
  const dir = path.join(root, host, owner, `${repo}.git`);
  return fs.existsSync(dir) ? dir : null;
}

/**
 * @param {object} vscode the API (injected, so tests can pass a stand-in)
 * @param {object} context ExtensionContext
 * @param {{output: object, config: () => object,
 *   resolveBinary: (root: string) => string,
 *   workspaceFolder: () => string|null,
 *   showFileGraph: (scope: object|null) => void,
 *   graphScope: () => object|null,
 *   editorColumn: () => number}} deps
 */
function registerReview(vscode, context, deps) {
  const { output, config } = deps;
  const store = context.workspaceState;
  const sub = (d) => context.subscriptions.push(d);
  const setContext = (k, v) =>
    vscode.commands.executeCommand("setContext", k, v);
  const content = createContentProvider(vscode);
  const Checked = vscode.TreeItemCheckboxState.Checked;
  const Unchecked = vscode.TreeItemCheckboxState.Unchecked;

  const state = {
    review: null,
    status: "idle", // idle | loading | error
    error: null,
    view: store.get(KEY.view, "files") === "symbols" ? "symbols" : "files",
    layout: store.get(KEY.layout, "tree") === "list" ? "list" : "tree",
    loads: 0,
    stop: null, // cancels the running `uh review`
  };
  const changeEmitter = new vscode.EventEmitter();
  sub(changeEmitter);

  // ------------------------------------------------------------ viewed

  const viewedAll = () => Object.assign({}, store.get(KEY.viewed, {}));
  const viewedHere = () =>
    state.review ? viewedAll()[state.review.key] || {} : {};
  const isViewed = (p) => {
    const f = state.review && state.review.byPath.get(p);
    return Boolean(f) && viewedHere()[f.path] === P.fileSignature(f);
  };
  async function setViewed(paths, on) {
    const review = state.review;
    if (!review) return;
    const data = viewedAll();
    const mine = Object.assign({}, data[review.key]);
    for (const p of paths) {
      const f = review.byPath.get(p);
      if (!f) continue;
      if (on) mine[f.path] = P.fileSignature(f);
      else delete mine[f.path];
    }
    data[review.key] = mine;
    await store.update(KEY.viewed, data);
    refresh();
  }
  const viewedCount = () =>
    state.review
      ? state.review.files.filter((f) => isViewed(f.path)).length
      : 0;

  // ------------------------------------------------------------ editors

  /** Which file and side of the review a document is, if any. */
  function locate(uri) {
    const review = state.review;
    if (!review || !uri) return null;
    if (uri.scheme === SCHEME) {
      const { path: rel, q } = content.parse(uri);
      const file = review.byPath.get(rel);
      if (!file || q.tree) return null;
      return { file, side: q.side === "base" ? "base" : "head" };
    }
    if (uri.scheme !== "file" || !review.repoPath) return null;
    const rel = path.relative(review.repoPath, uri.fsPath);
    if (!rel || rel.startsWith("..") || path.isAbsolute(rel)) return null;
    const file = review.byPath.get(toPosix(rel));
    return file && file.path === toPosix(rel) ? { file, side: "head" } : null;
  }

  /** Arguments of `vscode.diff` for a file, revealing a head-side line. */
  function diffArgs(file, line, options) {
    const review = state.review;
    const opts = Object.assign({ preview: true }, options || {});
    if (line) {
      const l = Math.max(0, line - 1);
      opts.selection = new vscode.Range(l, 0, l, 0);
    }
    return [
      content.sideUri(review, file, "base"),
      content.sideUri(review, file, "head"),
      `${path.posix.basename(file.path)} (${review.sides})`,
      opts,
    ];
  }

  function openDiff(file, line, options) {
    return vscode.commands.executeCommand(
      "vscode.diff",
      ...diffArgs(file, line, options),
    );
  }

  /** A file of the workspace (or of the head revision) outside the diff. */
  function plainUri(rel) {
    const review = state.review;
    const file = review.byPath.get(rel);
    if (file)
      return content.sideUri(
        review,
        file,
        file.change === "removed" ? "base" : "head",
      );
    return vscode.Uri.file(path.join(review.repoPath, rel));
  }

  /** A click in the file graph: show that callable in the diff. */
  function revealNode(m) {
    const review = state.review;
    if (!review || !m || !m.file) return undefined;
    const sym = review.symbols.find(
      (s) => s.nodeId === m.id && s.file === m.file,
    );
    const file = review.byPath.get(m.file);
    const line = sym ? P.symbolLine(review, sym) : m.line;
    const options = {
      viewColumn: deps.editorColumn(),
      preserveFocus: Boolean(m.preserveFocus),
    };
    if (file) return openDiff(file, line, options);
    const l = Math.max(0, (line || 1) - 1);
    return vscode.window.showTextDocument(
      plainUri(m.file),
      Object.assign(options, { selection: new vscode.Range(l, 0, l, 0) }),
    );
  }

  // ------------------------------------------------------------ tree

  const COLLAPSE = {
    none: vscode.TreeItemCollapsibleState.None,
    collapsed: vscode.TreeItemCollapsibleState.Collapsed,
    expanded: vscode.TreeItemCollapsibleState.Expanded,
  };
  const treeEmitter = new vscode.EventEmitter();
  sub(treeEmitter);

  function toTreeItem(el) {
    const review = state.review;
    const d = T.item(review, el, { viewed: isViewed, layout: state.layout });
    const item = new vscode.TreeItem(d.label, COLLAPSE[d.collapsible]);
    item.id = `${state.view}:${state.layout}:${el.key}`;
    item.description = d.description;
    item.tooltip = d.tooltip;
    item.contextValue = d.contextValue;
    if (d.file) {
      // The theme picks the icon from the name; the decoration provider
      // below adds the A/M/D/R badge and colour.
      item.resourceUri = content.treeUri(review, { path: d.file });
      item.iconPath = vscode.ThemeIcon.File;
    } else if (d.folder) {
      item.resourceUri = vscode.Uri.from({
        scheme: SCHEME,
        path: `/${d.folder}`,
        query: '{"tree":0}',
      });
      item.iconPath = vscode.ThemeIcon.Folder;
    } else if (d.icon) {
      item.iconPath = new vscode.ThemeIcon(
        d.icon,
        d.color ? new vscode.ThemeColor(d.color) : undefined,
      );
      // A symbol row is decorated like a file row: letter and colour.
      if (d.status)
        item.resourceUri = content.treeUri(
          review,
          { path: d.open.path },
          d.status,
        );
    }
    if (d.checked !== undefined) {
      item.checkboxState = {
        state: d.checked ? Checked : Unchecked,
        tooltip: d.checked ? "Viewed" : "Mark as viewed",
      };
    }
    if (d.open) {
      const file = review.byPath.get(d.open.path);
      const sym = d.open.symbol;
      const line = sym ? P.symbolLine(review, sym) : 0;
      if (file) {
        // vscode.diff as the item's command: single click previews, double
        // click pins, as in the built-in Source Control view.
        item.command = {
          command: "vscode.diff",
          title: "Open Changes",
          arguments: diffArgs(file, line),
        };
      } else {
        const l = Math.max(0, (line || 1) - 1);
        item.command = {
          command: "vscode.open",
          title: "Open",
          arguments: [
            plainUri(d.open.path),
            { selection: new vscode.Range(l, 0, l, 0) },
          ],
        };
      }
    }
    return item;
  }

  // Child -> parent of the rows handed out, for TreeView.reveal().
  const parentOf = new Map();
  const provider = {
    onDidChangeTreeData: treeEmitter.event,
    getChildren(el) {
      if (!el) parentOf.clear();
      const list = el
        ? T.children(state.review, el)
        : T.roots(state.review, state.view, state.layout);
      for (const c of list) parentOf.set(c, el);
      return list;
    },
    getParent: (el) => parentOf.get(el),
    getTreeItem: toTreeItem,
  };
  const view = vscode.window.createTreeView(VIEW_ID, {
    treeDataProvider: provider,
    showCollapseAll: true,
    manageCheckboxStateManually: true,
  });
  sub(view);
  sub(
    view.onDidChangeCheckboxState((e) => {
      const on = [];
      const off = [];
      for (const [el, st] of e.items)
        (st === Checked ? on : off).push(...T.filesOf(el));
      return setViewed(off, false).then(() => setViewed(on, true));
    }),
  );

  // A/M/D/R on the tree's rows and on the tabs of `uh-review:` documents.
  const decoEmitter = new vscode.EventEmitter();
  sub(decoEmitter);
  sub(
    vscode.window.registerFileDecorationProvider({
      onDidChangeFileDecorations: decoEmitter.event,
      provideFileDecoration(uri) {
        if (uri.scheme !== SCHEME || !state.review) return undefined;
        const { path: rel, q } = content.parse(uri);
        const file = state.review.byPath.get(rel);
        const change = q.sym || (file && file.change);
        if (!T.COLOR[change]) return undefined;
        return new vscode.FileDecoration(
          T.BADGE[change],
          T.STATUS_WORD[change],
          new vscode.ThemeColor(T.COLOR[change]),
        );
      },
    }),
  );
  sub(
    vscode.workspace.registerTextDocumentContentProvider(
      SCHEME,
      content.provider,
    ),
  );

  // ------------------------------------------------------------ status

  const status = vscode.window.createStatusBarItem(
    "uh.review",
    vscode.StatusBarAlignment.Left,
    11,
  );
  status.name = "uh Review";
  status.command = "uh.review";
  sub(status);

  const comments = createComments(vscode, context, {
    current: () => state.review,
    locate,
    sideUri: content.sideUri,
  });
  sub(comments);

  const lensEmitter = new vscode.EventEmitter();
  sub(lensEmitter);
  function lensesFor(doc) {
    const hit = locate(doc.uri);
    if (!hit || hit.side !== "head" || !config().get("codeLens", true))
      return [];
    return reviewLensesForFile(state.review, hit.file.path).filter(
      (l) => l.line - 1 < doc.lineCount,
    );
  }
  sub(
    vscode.languages.registerCodeLensProvider(
      [{ scheme: "file" }, { scheme: SCHEME }],
      {
        onDidChangeCodeLenses: lensEmitter.event,
        provideCodeLenses(doc) {
          const hit = locate(doc.uri);
          return lensesFor(doc).map(
            (l) =>
              new vscode.CodeLens(
                new vscode.Range(l.line - 1, 0, l.line - 1, 0),
                {
                  title: l.text,
                  tooltip: "Show this file's call graph",
                  command: "uh.showFileGraph",
                  arguments: [{ path: hit.file.path, select: l.nodeId }],
                },
              ),
          );
        },
      },
    ),
  );

  function activeFile() {
    const editor = vscode.window.activeTextEditor;
    const hit = editor ? locate(editor.document.uri) : null;
    return hit ? hit.file.path : null;
  }

  /** Everything that shows the review: called after any change to it. */
  function refresh() {
    const review = state.review;
    treeEmitter.fire();
    decoEmitter.fire(undefined);
    lensEmitter.fire();
    setContext("uh.reviewActive", Boolean(review));
    setContext("uh.reviewState", state.status);
    setContext("uh.changesView", state.view);
    setContext("uh.changesLayout", state.layout);
    setContext("uh.fileInReview", Boolean(activeFile()));
    if (state.status === "loading") {
      status.text = "$(sync~spin) uh: reviewing…";
      status.tooltip = "uh review is running";
      status.show();
    } else if (!review) {
      status.hide();
    }
    if (!review) {
      view.description = undefined;
      view.message = undefined;
      view.badge = undefined;
      changeEmitter.fire();
      return;
    }
    const t = P.totals(review);
    const seen = viewedCount();
    const what =
      state.view === "symbols"
        ? `Symbols · ${review.symbols.length}`
        : `Files · ${seen}/${t.files} viewed`;
    view.description = what;
    const notes = [
      `${review.title} · ${t.files} file${t.files === 1 ? "" : "s"} · +${t.added} −${t.removed}`,
    ];
    if (!t.files) notes[0] = `${review.title}: no changes`;
    if (review.note) notes.push(review.note);
    if (review.workingTree && review.untracked) {
      notes.push(
        `${review.untracked} untracked file${review.untracked === 1 ? " is" : "s are"} not included`,
      );
    }
    view.message = notes.join(" · ");
    view.badge =
      t.files - seen > 0
        ? {
            value: t.files - seen,
            tooltip: `${t.files - seen} changed files not viewed yet`,
          }
        : undefined;
    if (state.status !== "loading") {
      status.text = `$(git-compare) ${review.title} · ${seen}/${t.files}`;
      status.tooltip = [
        `uh review: ${review.summary || review.title}`,
        `${t.files} files, ${seen} viewed`,
        review.command ? `$ ${review.command}` : "",
        "Click to review something else",
      ]
        .filter(Boolean)
        .join("\n");
      status.show();
    }
    changeEmitter.fire();
  }

  // ------------------------------------------------------------ loading

  async function where() {
    const folder = deps.workspaceFolder();
    const root = folder ? await exec.repoRoot(folder) : null;
    return { folder, root };
  }

  // Where the two sides of each file can be read from, and whether the
  // head side is what is checked out.
  async function prepare(review) {
    const root = review.repoPath;
    review.gitDir = "";
    review.headCheckedOut = false;
    review.dirty = new Set();
    if (review.kind === "pr" || review.kind === "commit") {
      const src = review.source;
      const m = /^https?:\/\/([^/]+)\/([^/]+)\/([^/]+)\//.exec(
        String(src.pr_url || review.request.url || ""),
      );
      if (!m || !review.headRev) return;
      const [, host, owner, repo] = m;
      const dirs = [];
      const folder = deps.workspaceFolder();
      const local = folder ? await exec.repoRoot(folder) : null;
      const origin = local ? await exec.originRemote(local) : null;
      const same =
        origin &&
        origin.host.toLowerCase() === host.toLowerCase() &&
        `${origin.owner}/${origin.repo}`.toLowerCase() ===
          `${owner}/${repo}`.toLowerCase();
      if (same) {
        if (review.pr && !(await exec.revParse(local, review.headRev))) {
          // Into a ref namespace of our own: no branch, the index and the
          // working tree are not touched.
          const n = review.pr.number;
          const specs = [`+refs/pull/${n}/head:refs/uh/pr/${n}/head`];
          if (src.base_ref)
            specs.push(`+refs/heads/${src.base_ref}:refs/uh/pr/${n}/base`);
          output.appendLine(`$ git fetch --no-tags origin ${specs.join(" ")}`);
          const r = await exec.git(
            local,
            ["fetch", "--no-tags", "origin"].concat(specs),
            {
              timeout: 120000,
            },
          );
          if (r.code !== 0)
            output.appendLine(r.stderr.trim() || "git fetch failed");
        }
        dirs.push(local);
      }
      const clone = cacheClone(host, owner, repo);
      if (clone) dirs.push(clone);
      for (const dir of dirs) {
        if (!(await exec.revParse(dir, review.headRev))) continue;
        // A pull request is read from where it left its base branch; the
        // payload only names that branch's tip.
        const base = review.pr
          ? await exec.gitText(dir, [
              "merge-base",
              review.baseTip || review.baseRev,
              review.headRev,
            ])
          : await exec.revParse(dir, review.baseRev);
        if (!base) continue;
        review.baseRev = base;
        review.gitDir = dir;
        if (dir !== local) review.note = "read from uh's clone cache";
        if (dir === local) {
          review.repoPath = local;
          review.headCheckedOut =
            (await exec.revParse(local, "HEAD")) === review.headRev;
          if (review.headCheckedOut)
            review.dirty = (await exec.workingTreeStatus(local)).dirty;
        }
        return;
      }
      // No clone with these commits: the payload's own text has to do.
      const partial = review.files.filter(
        (f) => !f.binary && !f.newLines && f.change !== "removed",
      ).length;
      review.note = partial
        ? `text from the review payload; ${partial} file${partial === 1 ? " shows" : "s show"} changed parts only: open a clone of ${owner}/${repo} to read ${partial === 1 ? "it" : "them"} whole`
        : "text from the review payload";
      return;
    }
    if (!root) return;
    review.gitDir = root;
    const st = await exec.workingTreeStatus(root);
    review.dirty = st.dirty;
    if (review.workingTree) {
      if (!review.untracked) review.untracked = st.untracked;
      return;
    }
    const head = await exec.revParse(root, review.headRev);
    review.headCheckedOut =
      Boolean(head) && head === (await exec.revParse(root, "HEAD"));
  }

  function fail(msg, interactive, missing) {
    state.status = "error";
    state.error = msg;
    output.appendLine(msg);
    refresh();
    if (!interactive) return false;
    const actions = missing
      ? ["Open Settings", "Show Output"]
      : ["Show Output"];
    vscode.window.showErrorMessage(msg, ...actions).then((pick) => {
      if (pick === "Open Settings") {
        vscode.commands.executeCommand(
          "workbench.action.openSettings",
          "uh.path",
        );
      } else if (pick === "Show Output") output.show(true);
    });
    return false;
  }

  /**
   * Runs `uh review ... --json` for a request and shows the result. One at
   * a time: a newer request stops the running one. Resolves true when the
   * review is showing.
   */
  async function load(request, opts) {
    const interactive = !opts || opts.interactive !== false;
    const id = ++state.loads;
    if (state.stop) state.stop();
    const cwd = request.root || deps.workspaceFolder() || os.homedir();
    const bin = deps.resolveBinary(cwd);
    const args = reviewArgs(request);
    state.status = "loading";
    state.error = null;
    refresh();
    output.appendLine(`$ ${bin} ${args.join(" ")}`);
    const started = Date.now();
    const res = await vscode.window.withProgress(
      {
        location: interactive
          ? vscode.ProgressLocation.Notification
          : vscode.ProgressLocation.Window,
        title: `uh: reviewing ${requestLabel(request)}`,
        cancellable: true,
      },
      (_progress, token) => {
        const stops = [];
        state.stop = () => stops.forEach((fn) => fn());
        const both = {
          onCancellationRequested(fn) {
            stops.push(fn);
            return token ? token.onCancellationRequested(fn) : undefined;
          },
        };
        return exec.run(bin, args, { cwd, token: both });
      },
    );
    if (id !== state.loads) return false; // a newer request took over
    state.stop = null;
    if (res.err) {
      const missing = res.err.code === "ENOENT";
      return fail(
        missing
          ? `uh binary not found: '${bin}'. Install uh or set "uh.path".`
          : `Could not run uh: ${res.err.message}`,
        interactive,
        missing,
      );
    }
    if (res.signal) {
      output.appendLine(`uh review stopped (${res.signal})`);
      state.status = "idle";
      refresh();
      return false;
    }
    if (res.code !== 0) {
      if (res.stderr.trim()) output.append(res.stderr);
      const last = res.stderr.trim().split("\n").pop() || "";
      return fail(
        `uh review exited with code ${res.code}${last ? `: ${last}` : ""}`,
        interactive,
      );
    }
    let raw;
    try {
      raw = JSON.parse(res.stdout.toString("utf8"));
    } catch (err) {
      return fail(
        `uh review printed invalid JSON: ${err.message}`,
        interactive,
      );
    }
    // Fields may come and go, but a review names its files or its source.
    if (
      !raw ||
      typeof raw !== "object" ||
      (!Array.isArray(raw.files) && !raw.source)
    ) {
      return fail(
        "uh review printed JSON that is not a review. Is this uh up to date?",
        interactive,
      );
    }
    const review = P.parseReview(raw, request);
    await prepare(review);
    if (id !== state.loads) return false;
    content.register(review);
    state.review = review;
    state.status = "idle";
    const t = P.totals(review);
    output.appendLine(
      `review: ${review.title}: ${t.files} files, ${review.symbols.length} changed symbols ` +
        `(${Date.now() - started} ms)`,
    );
    await remember(request, review);
    refresh();
    comments.restore();
    retarget(true);
    // Test hook (test/host/headless.js): what a reloaded window restored.
    if (process.env.UH_HOST_RENDER_LOG) {
      fs.appendFileSync(
        process.env.UH_HOST_RENDER_LOG,
        `${JSON.stringify({ type: "review", key: review.key, files: t.files, viewed: viewedCount() })}\n`,
      );
    }
    if (interactive) vscode.commands.executeCommand(`${VIEW_ID}.focus`);
    return true;
  }

  async function remember(request, review) {
    await store.update(KEY.current, request);
    const label = review.pr
      ? `${requestLabel(request)} ${review.source.title || ""}`.trim()
      : requestLabel(request);
    const recent = store
      .get(KEY.recent, [])
      .filter((r) => r && r.key !== review.key)
      .slice(0, 5);
    recent.unshift({ key: review.key, label, request });
    await store.update(KEY.recent, recent);
  }

  async function close() {
    state.loads++;
    if (state.stop) state.stop();
    state.review = null;
    state.status = "idle";
    state.error = null;
    await store.update(KEY.current, undefined);
    refresh();
    comments.restore();
    if (deps.graphScope()) deps.showFileGraph(null);
  }

  // ------------------------------------------------------------ pickers

  const noRepo = () =>
    vscode.window.showWarningMessage(
      "uh review needs a git repository: open a folder that is inside one.",
    );

  async function reviewUncommitted() {
    const { root } = await where();
    if (!root) return noRepo();
    return load({ kind: "uncommitted", root });
  }

  async function reviewBranch() {
    const { root } = await where();
    if (!root) return noRepo();
    const base = await exec.defaultBranch(root);
    if (!base) {
      vscode.window.showWarningMessage(
        "Could not tell which branch is the default one (no origin/HEAD, main or master). Use “Compare Two Refs…”.",
      );
      return false;
    }
    return load({
      kind: "range",
      root,
      base,
      head: (await exec.currentBranch(root)) || "HEAD",
    });
  }

  async function pickRef(root, title, refs) {
    const sep = (label) => ({
      label,
      kind: vscode.QuickPickItemKind.Separator,
    });
    const groups = [
      ["branch", "Branches", "git-branch"],
      ["remote", "Remote branches", "cloud"],
      ["tag", "Tags", "tag"],
      ["commit", "Recent commits", "git-commit"],
    ];
    const items = [];
    for (const [group, label, icon] of groups) {
      const list = refs.filter((r) => r.group === group);
      if (!list.length) continue;
      items.push(sep(label));
      for (const r of list) {
        items.push({
          label: `$(${icon}) ${r.name}`,
          description: group === "commit" ? r.subject : `${r.sha} · ${r.when}`,
          detail: group === "commit" ? r.when : undefined,
          rev: r.name,
        });
      }
    }
    items.push(sep(""), { label: "$(edit) Enter a revision…", typed: true });
    const pick = await vscode.window.showQuickPick(items, {
      title,
      placeHolder: "Branch, tag or commit",
      matchOnDescription: true,
    });
    if (!pick) return null;
    if (!pick.typed) return pick.rev;
    const rev = await vscode.window.showInputBox({
      title,
      prompt: "A git revision: branch, tag, SHA, HEAD~3 …",
      validateInput: async (v) =>
        !v.trim() || (await exec.revParse(root, v.trim()))
          ? null
          : "git does not know this revision",
    });
    return rev ? rev.trim() : null;
  }

  async function reviewRefs() {
    const { root } = await where();
    if (!root) return noRepo();
    const refs = await exec.listRefs(root);
    const base = await pickRef(
      root,
      "Compare two refs (1/2): base, what you compare with",
      refs,
    );
    if (!base) return false;
    const head = await pickRef(
      root,
      `Compare two refs (2/2): head, the changes since it left ${base}`,
      refs,
    );
    if (!head) return false;
    return load({ kind: "range", root, base, head });
  }

  async function reviewPullRequest() {
    const { folder, root } = await where();
    const origin = root ? await exec.originRemote(root) : null;
    const toRequest = (text) => {
      const ref = exec.parsePrRef(text, origin);
      if (ref.error) return ref;
      return ref.kind === "commit"
        ? { kind: "commit", url: ref.url, root: root || folder || undefined }
        : {
            kind: "pr",
            url: ref.url,
            pr: ref,
            root: root || folder || undefined,
          };
    };
    // Open pull requests of this repository, when `gh` can list them.
    const prs = origin ? await exec.listPullRequests(root) : [];
    let request;
    if (prs.length) {
      const typed = {
        label: "$(edit) Enter a number or URL…",
        typed: true,
        alwaysShow: true,
      };
      const pick = await vscode.window.showQuickPick(
        [typed].concat(
          prs.map((p) => ({
            label: `$(git-pull-request) #${p.number} ${p.title || ""}`,
            description: [
              p.headRefName,
              p.author && p.author.login,
              p.isDraft ? "draft" : "",
            ]
              .filter(Boolean)
              .join(" · "),
            text: p.url || String(p.number),
          })),
        ),
        {
          title: "Review a pull request",
          placeHolder: "Open pull requests of this repository",
          matchOnDescription: true,
        },
      );
      if (!pick) return false;
      if (!pick.typed) request = toRequest(pick.text);
    }
    if (!request) {
      const text = await vscode.window.showInputBox({
        title: "Review a pull request",
        prompt:
          "Pull request URL, #123, 123 or owner/repo#123 (a commit URL works too)",
        placeHolder: "https://github.com/owner/repo/pull/123",
        validateInput: (v) => (v.trim() ? toRequest(v).error || null : null),
      });
      if (!text || !text.trim()) return false;
      request = toRequest(text);
    }
    if (request.error) {
      vscode.window.showWarningMessage(request.error);
      return false;
    }
    return load(request);
  }

  async function pickReview() {
    const { root } = await where();
    const sep = (label) => ({
      label,
      kind: vscode.QuickPickItemKind.Separator,
    });
    const items = [];
    if (root) {
      const st = await exec.workingTreeStatus(root);
      const branch = await exec.currentBranch(root);
      const base = await exec.defaultBranch(root);
      items.push({
        label: "$(diff) Uncommitted changes",
        description: st.dirty.size
          ? `${st.dirty.size} changed file${st.dirty.size === 1 ? "" : "s"}`
          : "none right now",
        run: reviewUncommitted,
      });
      if (base) {
        items.push({
          label: `$(git-branch) Current branch vs ${base}`,
          description: `what ${branch || "HEAD"} adds since it left ${base}`,
          run: reviewBranch,
        });
      }
      items.push({
        label: "$(git-compare) Compare two refs…",
        description: "branches, tags or commits",
        run: reviewRefs,
      });
    }
    items.push({
      label: "$(git-pull-request) Pull request…",
      description: "URL, #123 or owner/repo#123",
      run: reviewPullRequest,
    });
    const recent = store.get(KEY.recent, []).filter((r) => r && r.request);
    if (recent.length) {
      items.push(sep("Recent"));
      for (const r of recent) {
        items.push({
          label: `$(history) ${r.label}`,
          run: () => load(r.request),
        });
      }
    }
    if (state.review) {
      items.push(
        sep("This review"),
        {
          label: "$(refresh) Refresh",
          description: state.review.title,
          run: () => load(state.review.request),
        },
        { label: "$(close) Close Review", run: close },
      );
    }
    const pick = await vscode.window.showQuickPick(items, {
      title: "uh: Review",
      placeHolder: "What do you want to review?",
      matchOnDescription: true,
    });
    return pick ? pick.run() : false;
  }

  // ------------------------------------------------------------ commands

  function setView(v) {
    state.view = v;
    store.update(KEY.view, v);
    refresh();
  }
  function setLayout(l) {
    state.layout = l;
    store.update(KEY.layout, l);
    refresh();
  }

  /** The whole review as one stacked scroll in the native multi-diff editor. */
  function openAll() {
    const review = state.review;
    if (!review) return undefined;
    // A side that does not exist is left out: the editor's file list reads
    // added and deleted from that.
    const rows = review.files.map((f) => {
      const [left, right] = diffArgs(f);
      if (f.change === "added") return [right, undefined, right];
      if (f.change === "removed") return [left, left, undefined];
      return [right, left, right];
    });
    return vscode.commands.executeCommand(
      "vscode.changes",
      `uh: ${review.title}`,
      rows,
    );
  }

  function pathOfArg(arg) {
    if (arg && typeof arg.path === "string" && !arg.scheme) return arg.path; // tree element or lens
    if (arg && arg.scheme) {
      const hit = locate(arg);
      return hit ? hit.file.path : null;
    }
    return activeFile();
  }

  /** The Call Graph panel beside the editor, scoped to one file. */
  function showFileGraph(arg) {
    const review = state.review;
    const rel = pathOfArg(arg);
    if (!review || !rel) return deps.showFileGraph({ fromEditor: true, arg });
    return deps.showFileGraph({
      raw: review.graph,
      root: review.repoPath,
      file: rel,
      select: (arg && arg.select) || null,
      open: revealNode,
    });
  }

  // With "follow" on, the file graph tracks the file being read.
  function retarget(force) {
    const scope = deps.graphScope();
    if (!scope || !scope.open || !state.review) return;
    if (!force && !config().get("followCursor", false)) return;
    const rel = activeFile() || (force ? scope.file : null);
    if (!rel || (!force && rel === scope.file)) return;
    deps.showFileGraph({
      raw: state.review.graph,
      root: state.review.repoPath,
      file: state.review.byPath.has(rel) ? rel : scope.file,
      select: null,
      open: revealNode,
      quiet: true,
    });
  }
  sub(
    vscode.window.onDidChangeActiveTextEditor(() => {
      setContext("uh.fileInReview", Boolean(activeFile()));
      retarget(false);
    }),
  );

  // Uncommitted changes: saving a file changes what is under review.
  let saveTimer;
  sub(
    vscode.workspace.onDidSaveTextDocument((doc) => {
      const review = state.review;
      if (
        !review ||
        !review.workingTree ||
        !config().get("refreshOnSave", true)
      )
        return;
      const rel = path.relative(review.repoPath, doc.uri.fsPath);
      if (doc.uri.scheme !== "file" || rel.startsWith("..")) return;
      clearTimeout(saveTimer);
      saveTimer = setTimeout(
        () => load(review.request, { interactive: false }),
        config().get("refreshDelay", 1500),
      );
    }),
  );
  sub({ dispose: () => clearTimeout(saveTimer) });

  const openFile = (el) => {
    const rel = pathOfArg(el);
    if (!state.review || !rel) return undefined;
    return vscode.commands.executeCommand("vscode.open", plainUri(rel));
  };

  const commands = {
    "uh.review": pickReview,
    "uh.reviewUncommitted": reviewUncommitted,
    "uh.reviewBranch": reviewBranch,
    "uh.reviewRefs": reviewRefs,
    "uh.reviewPullRequest": reviewPullRequest,
    "uh.reviewRefresh": () =>
      state.review ? load(state.review.request) : pickReview(),
    "uh.reviewClose": close,
    "uh.changes.showFiles": () => setView("files"),
    "uh.changes.showSymbols": () => setView("symbols"),
    "uh.changes.viewAsTree": () => setLayout("tree"),
    "uh.changes.viewAsList": () => setLayout("list"),
    "uh.changes.openAll": openAll,
    "uh.changes.openFile": openFile,
    "uh.showFileGraph": showFileGraph,
    "uh.comments.add": (reply) => comments.add(reply),
    "uh.comments.delete": (thread) => comments.remove(thread),
    "uh.comments.copy": () => comments.copy(),
  };
  for (const [id, fn] of Object.entries(commands)) {
    sub(vscode.commands.registerCommand(id, fn));
  }

  // Back to the review this workspace had open, once its view is looked at.
  let restored = false;
  const restore = () => {
    const saved = store.get(KEY.current);
    if (restored || state.review || !saved || !view.visible) return;
    restored = true;
    load(saved, { interactive: false });
  };
  sub(view.onDidChangeVisibility(restore));
  refresh();
  restore();

  return {
    commands: Object.keys(commands),
    state,
    view,
    status,
    provider,
    content,
    comments,
    load,
    close,
    locate,
    lensesFor,
    diffArgs,
    isViewed,
    setViewed,
    onDidChange: changeEmitter.event,
  };
}

module.exports = { registerReview, reviewArgs, requestLabel, VIEW_ID, KEY };
