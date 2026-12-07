// uh for VS Code: host side. Runs `uh graph <root> --json`, feeds the Call
// Graph webview, the Call Hierarchy / Unresolved Calls tree views, the
// CodeLens provider and the status bar item. Pure logic lives in
// media/graphModel.js, src/tree.js and src/lens.js. The review flow (Changes
// view, native diff editors, draft comments) is src/review/.
const cp = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const vscode = require("vscode");
const G = require("./media/graphModel");
const tree = require("./src/tree");
const { lensesForFile } = require("./src/lens");
const { webviewHtml, makeNonce } = require("./src/webviewHtml");
const { createCallHierarchy, LANGUAGES } = require("./src/callHierarchy");
const { registerReview } = require("./src/review/commands");

const VIEW_TYPE = "uh.callGraph";

function config() {
  return vscode.workspace.getConfiguration("uh");
}

function toPosix(p) {
  return p.split(path.sep).join("/");
}

// ---------------------------------------------------------------- graph

class GraphService {
  constructor(output) {
    this.output = output;
    this.model = null;
    this.raw = null;
    this.root = null;
    this.state = "idle";
    this.error = null;
    this.cycle = null; // the load in progress, see load()
    this.run = 0; // children started, for tests and logs
    this.disposed = false;
    this.focusId = null;
    this.restoreFocus = null;
    this.emitter = new vscode.EventEmitter();
    this.onDidChange = this.emitter.event;
    this.focusEmitter = new vscode.EventEmitter();
    this.onDidChangeFocus = this.focusEmitter.event;
  }

  resolveRoot() {
    const folders = vscode.workspace.workspaceFolders || [];
    if (!folders.length) return null;
    const editor = vscode.window.activeTextEditor;
    const folder =
      (editor && vscode.workspace.getWorkspaceFolder(editor.document.uri)) ||
      folders[0];
    const sub = config().get("graphRoot", "");
    if (!sub) return folder.uri.fsPath;
    return path.isAbsolute(sub) ? sub : path.join(folder.uri.fsPath, sub);
  }

  resolveBinary(root) {
    let bin = config().get("path", "uh") || "uh";
    const folders = vscode.workspace.workspaceFolders || [];
    if (folders.length) {
      bin = bin.replace(/\$\{workspaceFolder\}/g, folders[0].uri.fsPath);
    }
    if (bin.includes("/") && !path.isAbsolute(bin)) {
      bin = path.join(root, bin);
    }
    return bin;
  }

  args(root) {
    const c = config();
    const args = ["graph", root, "--json", "--progress", "off"];
    if (c.get("excludeTests", false)) args.push("--exclude-tests");
    const boundaries = c.get("boundaries", "all");
    if (boundaries && boundaries !== "all") {
      args.push("--boundaries", boundaries);
    }
    for (const a of c.get("extraArgs", [])) args.push(String(a));
    return args;
  }

  setState(state, error) {
    this.state = state;
    this.error = error || null;
    vscode.commands.executeCommand("setContext", "uh.state", state);
    this.emitter.fire();
  }

  setFocus(id, source) {
    if (!id || !this.model || !this.model.nodes.has(id)) return;
    if (this.focusId === id) return;
    this.focusId = id;
    vscode.commands.executeCommand("setContext", "uh.hasFocus", true);
    this.focusEmitter.fire({ id, source });
  }

  relPath(uri) {
    if (!this.root || uri.scheme !== "file") return null;
    const rel = path.relative(this.root, uri.fsPath);
    if (!rel || rel.startsWith("..") || path.isAbsolute(rel)) return null;
    return toPosix(rel);
  }

  nodeAtEditor(editor) {
    if (!editor || !this.model) return null;
    const rel = this.relPath(editor.document.uri);
    if (!rel) return null;
    return G.nodeAt(this.model, rel, editor.selection.active.line + 1);
  }

  /** What a load would run now: changes when root, binary or flags do. */
  request() {
    const root = this.resolveRoot();
    if (!root) return { root: null, key: "" };
    const bin = this.resolveBinary(root);
    const args = this.args(root);
    return { root, bin, args, key: JSON.stringify([root, bin, args]) };
  }

  /**
   * Run `uh graph`. One load at a time: a request that arrives while one is
   * running joins it when it would run the same command, and otherwise
   * stops the running child and makes the load run once more with the
   * latest settings when it ends. Every caller gets the final outcome:
   * true when a graph (possibly empty) is loaded, false with `this.error`
   * set on failure, false when the user cancelled or the service was
   * disposed.
   */
  load(opts) {
    const interactive = Boolean(opts && opts.interactive);
    const cur = this.cycle;
    if (cur) {
      cur.interactive = cur.interactive || interactive;
      if (this.request().key !== cur.key) {
        cur.stale = true;
        if (cur.proc) cur.proc.kill();
      }
      return cur.promise;
    }
    const cycle = { interactive, stale: false, proc: null, key: "" };
    this.cycle = cycle;
    cycle.promise = (async () => {
      let ok = false;
      try {
        do {
          cycle.stale = false;
          ok = await this.runOnce(cycle);
        } while (cycle.stale && !cycle.cancelled && !this.disposed);
      } catch (err) {
        if (!this.disposed) this.setState("error", `uh: ${err.message}`);
        ok = false;
      } finally {
        this.cycle = null;
      }
      return ok;
    })();
    return cycle.promise;
  }

  runOnce(cycle) {
    const req = this.request();
    cycle.key = req.key;
    if (!req.root) {
      this.setState("error", "Open a folder to build its call graph.");
      if (cycle.interactive) vscode.window.showWarningMessage(this.error);
      return Promise.resolve(false);
    }
    const { root, bin, args } = req;
    this.run++;
    this.setState("loading");
    this.output.appendLine(`$ ${bin} ${args.join(" ")}`);
    const started = Date.now();
    const task = (progress, token) =>
      new Promise((resolve) => {
        progress.report({ message: path.basename(root) });
        let proc;
        try {
          proc = cp.spawn(bin, args, { cwd: root });
        } catch (err) {
          resolve({ err });
          return;
        }
        cycle.proc = proc;
        const out = [];
        const errChunks = [];
        proc.stdout.on("data", (b) => out.push(b));
        proc.stderr.on("data", (b) => errChunks.push(b));
        proc.on("error", (err) => resolve({ err }));
        proc.on("close", (code, signal) =>
          resolve({
            code,
            signal,
            stdout: Buffer.concat(out).toString("utf8"),
            stderr: Buffer.concat(errChunks).toString("utf8"),
          }),
        );
        if (token) {
          token.onCancellationRequested(() => {
            cycle.cancelled = true;
            proc.kill();
          });
        }
        // A request that changed the settings before the child existed.
        if (cycle.stale || this.disposed) proc.kill();
      });
    const location = cycle.interactive
      ? vscode.ProgressLocation.Notification
      : vscode.ProgressLocation.Window;
    return Promise.resolve(
      vscode.window.withProgress(
        { location, title: "uh: building call graph", cancellable: true },
        task,
      ),
    ).then((res) => {
      cycle.proc = null;
      if (this.disposed) return false;
      // Superseded: the loop in load() runs again with the new settings.
      if (cycle.stale && !cycle.cancelled) return false;
      return this.finish(res, {
        root,
        bin,
        interactive: cycle.interactive,
        started,
      });
    });
  }

  finish(res, ctx) {
    const { root, bin, interactive, started } = ctx;
    if (res.err) {
      const missing = res.err.code === "ENOENT";
      const msg = missing
        ? `uh binary not found: '${bin}'. Install uh or set "uh.path".`
        : `Could not run uh: ${res.err.message}`;
      this.output.appendLine(msg);
      this.setState("error", msg);
      this.reportError(msg, missing, interactive);
      return false;
    }
    if (res.signal) {
      // Cancelled from the progress notification.
      this.output.appendLine(`uh graph stopped (${res.signal})`);
      this.setState(this.model ? "ready" : "idle");
      return false;
    }
    if (res.stderr.trim()) this.output.append(res.stderr);
    if (res.code !== 0) {
      const last = res.stderr.trim().split("\n").pop() || "";
      const msg = `uh graph exited with code ${res.code}${last ? `: ${last}` : ""}`;
      this.setState("error", msg);
      this.reportError(msg, false, interactive);
      return false;
    }
    let raw;
    try {
      raw = JSON.parse(res.stdout);
    } catch (err) {
      const msg = `uh graph printed invalid JSON: ${err.message}`;
      this.setState("error", msg);
      this.reportError(msg, false, interactive);
      return false;
    }
    this.raw = raw;
    this.root = root;
    this.model = G.buildModel(raw);
    const s = this.model.stats;
    this.output.appendLine(
      `graph: ${s.nodes} nodes, ${s.edges} edges, ${s.unresolved} unresolved ` +
        `(${Date.now() - started} ms)`,
    );
    if (this.focusId && !this.model.nodes.has(this.focusId)) {
      this.focusId = null;
      vscode.commands.executeCommand("setContext", "uh.hasFocus", false);
    }
    // A restored panel asked for this focus before the graph existed.
    const want = this.restoreFocus;
    this.restoreFocus = null;
    if (!this.focusId && want && this.model.nodes.has(want)) {
      this.focusId = want;
      vscode.commands.executeCommand("setContext", "uh.hasFocus", true);
    }
    if (!s.nodes) {
      const msg = `uh found no callables under ${root}.`;
      this.setState("empty", msg);
      if (interactive) vscode.window.showInformationMessage(msg);
      return true;
    }
    this.setState("ready");
    return true;
  }

  reportError(msg, missing, interactive) {
    if (!interactive) return;
    const actions = missing
      ? ["Open Settings", "Show Output"]
      : ["Show Output"];
    vscode.window.showErrorMessage(msg, ...actions).then((pick) => {
      if (pick === "Open Settings") {
        vscode.commands.executeCommand(
          "workbench.action.openSettings",
          "uh.path",
        );
      } else if (pick === "Show Output") {
        this.output.show(true);
      }
    });
  }

  ensure(interactive) {
    if (this.model && this.state !== "loading") return Promise.resolve(true);
    return this.load({ interactive });
  }

  dispose() {
    this.disposed = true;
    if (this.cycle && this.cycle.proc) this.cycle.proc.kill();
    this.emitter.dispose();
    this.focusEmitter.dispose();
  }
}

// ---------------------------------------------------------------- webview

class CallGraphPanel {
  static show(ctx, service, diag) {
    if (CallGraphPanel.current) {
      CallGraphPanel.current.panel.reveal(undefined, true);
      return CallGraphPanel.current;
    }
    const panel = vscode.window.createWebviewPanel(
      VIEW_TYPE,
      "Call Graph",
      { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
      CallGraphPanel.options(ctx),
    );
    CallGraphPanel.current = new CallGraphPanel(panel, ctx, service, diag);
    return CallGraphPanel.current;
  }

  static options(ctx) {
    return {
      enableScripts: true,
      retainContextWhenHidden: true,
      localResourceRoots: [vscode.Uri.joinPath(ctx.extensionUri, "media")],
    };
  }

  constructor(panel, ctx, service, diag) {
    this.panel = panel;
    this.service = service;
    this.diag = diag;
    this.ready = false;
    this.queue = [];
    this.disposables = [];
    // File graph: `{raw, root, file, select, open}` shows one file's
    // callables from `raw` (a review's graph, or the workspace graph)
    // instead of the workspace graph around the focused symbol.
    this.scope = null;
    const webview = panel.webview;
    webview.options = CallGraphPanel.options(ctx);
    panel.iconPath = vscode.Uri.joinPath(ctx.extensionUri, "media", "uh.svg");
    const media = (f) =>
      webview
        .asWebviewUri(vscode.Uri.joinPath(ctx.extensionUri, "media", f))
        .toString();
    webview.html = webviewHtml({
      cspSource: webview.cspSource,
      nonce: makeNonce(),
      styleUri: media("main.css"),
      scriptUris: [
        media("graphModel.js"),
        media("layout.js"),
        media("main.js"),
      ],
    });
    this.disposables.push(
      webview.onDidReceiveMessage((m) => this.onMessage(m)),
      panel.onDidDispose(() => this.dispose()),
      service.onDidChange(() => this.sync()),
      service.onDidChangeFocus((e) => {
        if (e.source !== "webview") this.post({ type: "focus", id: e.id });
      }),
      // Fonts and measured label widths follow the theme.
      vscode.window.onDidChangeActiveColorTheme(() =>
        this.post({ type: "theme" }),
      ),
    );
  }

  post(msg) {
    if (!this.ready) this.queue.push(msg);
    else this.panel.webview.postMessage(msg);
  }

  setScope(scope) {
    this.scope = scope || null;
    this.sync();
  }

  graphOptions() {
    const c = config();
    return {
      up: c.get("graph.callerDepth", 1),
      down: c.get("graph.calleeDepth", 2),
      maxNodes: c.get("graph.maxNodes", 160),
      fanout: c.get("graph.fanout", 10),
    };
  }

  sync() {
    const s = this.service;
    const sc = this.scope;
    if (sc) {
      const at = `${sc.file}\n${sc.select || ""}`;
      if (sc.raw !== this.sentRaw) {
        this.sentRaw = sc.raw;
        this.post({
          type: "graph",
          graph: sc.raw,
          root: sc.root,
          focusId: null,
          scope: { file: sc.file, select: sc.select },
          options: this.graphOptions(),
        });
      } else if (at !== this.sentScope) {
        this.post({ type: "scope", file: sc.file, select: sc.select });
      }
      this.sentScope = at;
      return;
    }
    this.sentScope = null;
    if (s.state === "loading") {
      this.post({ type: "loading" });
    } else if (s.state === "error" && !s.model) {
      this.post({ type: "error", text: s.error });
    } else if (s.state === "empty") {
      this.post({ type: "error", text: s.error });
    } else if (s.model && s.raw !== this.sentRaw) {
      this.sentRaw = s.raw;
      this.post({
        type: "graph",
        graph: s.raw,
        root: s.root,
        focusId: s.focusId,
        options: this.graphOptions(),
      });
    }
  }

  onMessage(m) {
    if (!m || typeof m.type !== "string") return;
    switch (m.type) {
      case "ready":
        this.ready = true;
        this.sentRaw = null;
        this.sentScope = null;
        for (const q of this.queue.splice(0)) {
          this.panel.webview.postMessage(q);
        }
        this.sync();
        break;
      case "open":
        // In a review's file graph a node opens in the diff, not the file.
        if (this.scope && this.scope.open) this.scope.open(m);
        else openLocation(this.service, m.file, m.line, m.preserveFocus);
        break;
      case "focusChanged":
        if (!this.scope) this.service.setFocus(m.id, "webview");
        break;
      case "rendered":
        this.panel.title =
          m.mode === "file" && m.file
            ? `File Graph: ${G.baseName(m.file)}`
            : m.view === "graph" && m.focusLabel
              ? `Call Graph: ${shortLabel(m.focusLabel)}`
              : m.view === "gaps"
                ? "Call Graph: Gaps"
                : "Call Graph";
        this.diag.rendered(m);
        break;
      case "webviewError":
        this.diag.error(m);
        break;
      default:
        break;
    }
  }

  dispose() {
    CallGraphPanel.current = undefined;
    for (const d of this.disposables) d.dispose();
    this.panel.dispose();
  }
}

function shortLabel(label) {
  return label.length > 40 ? `…${label.slice(-39)}` : label;
}

// The editor column to open source in: one that is not the graph panel's.
function editorColumn() {
  const panel = CallGraphPanel.current && CallGraphPanel.current.panel;
  const editors = vscode.window.visibleTextEditors.filter(
    (e) => !panel || e.viewColumn !== panel.viewColumn,
  );
  if (editors.length && editors[0].viewColumn) return editors[0].viewColumn;
  if (panel && panel.viewColumn === vscode.ViewColumn.One) {
    return vscode.ViewColumn.Beside;
  }
  return vscode.ViewColumn.One;
}

function openLocation(service, file, line, preserveFocus) {
  if (!service.root || !file) return Promise.resolve();
  const uri = vscode.Uri.file(path.join(service.root, file));
  const column = editorColumn();
  const pos = new vscode.Position(Math.max(0, (line || 1) - 1), 0);
  return vscode.window
    .showTextDocument(uri, {
      viewColumn: column,
      preserveFocus: Boolean(preserveFocus),
      selection: new vscode.Range(pos, pos),
    })
    .then(
      // `selection` already reveals it. A later revealRange() on this editor
      // can race a tab switch and log "Illegal argument: TextEditor".
      () => undefined,
      (err) => vscode.window.showErrorMessage(`Cannot open ${file}: ${err}`),
    );
}

// ---------------------------------------------------------------- trees

const COLLAPSE = {
  none: vscode.TreeItemCollapsibleState.None,
  collapsed: vscode.TreeItemCollapsibleState.Collapsed,
  expanded: vscode.TreeItemCollapsibleState.Expanded,
};

function toTreeItem(d, key) {
  const item = new vscode.TreeItem(d.label, COLLAPSE[d.collapsible]);
  item.id = key;
  item.description = d.description;
  item.tooltip = d.tooltip;
  item.iconPath = new vscode.ThemeIcon(d.icon);
  item.contextValue = d.contextValue;
  if (d.open) {
    item.command = {
      command: "uh.openLocation",
      title: "Open",
      arguments: [d.open],
    };
  }
  return item;
}

class TreeProvider {
  constructor(service, fns) {
    this.service = service;
    this.fns = fns;
    this.emitter = new vscode.EventEmitter();
    this.onDidChangeTreeData = this.emitter.event;
  }
  refresh() {
    this.emitter.fire();
  }
  dispose() {
    this.emitter.dispose();
  }
  getChildren(el) {
    const m = this.service.model;
    if (!m) return [];
    return el
      ? this.fns.children(m, el)
      : this.fns.roots(m, this.service.focusId);
  }
  getTreeItem(el) {
    return toTreeItem(this.fns.item(this.service.model, el), el.key);
  }
}

// ---------------------------------------------------------------- lenses

class LensProvider {
  constructor(service) {
    this.service = service;
    this.reviewLenses = () => [];
    this.emitter = new vscode.EventEmitter();
    this.onDidChangeCodeLenses = this.emitter.event;
  }
  dispose() {
    this.emitter.dispose();
  }
  provideCodeLenses(doc) {
    const s = this.service;
    if (!s.model || !config().get("codeLens", true)) return [];
    const rel = s.relPath(doc.uri);
    if (!rel) return [];
    // A changed function under review already has the review's lens.
    const taken = new Set(this.reviewLenses(doc).map((l) => l.line));
    return lensesForFile(s.model, rel)
      .filter((l) => l.line - 1 < doc.lineCount && !taken.has(l.line))
      .map((l) => {
        const range = new vscode.Range(l.line - 1, 0, l.line - 1, 0);
        return new vscode.CodeLens(range, {
          title: l.text,
          tooltip: "Show in the uh call graph",
          command: "uh.focusNode",
          arguments: [l.nodeId],
        });
      });
  }
}

// ---------------------------------------------------------------- activate

function nodeIdOf(arg) {
  if (!arg) return null;
  if (typeof arg === "string") return arg;
  return arg.nodeId || null;
}

function activate(context) {
  const output = vscode.window.createOutputChannel("uh");
  const service = new GraphService(output);
  // The last focused symbol, per workspace, for restoring the panel.
  const FOCUS_KEY = "uh.lastFocus";
  const store = context.workspaceState;
  const remembered = () => (store ? store.get(FOCUS_KEY) : undefined);
  context.subscriptions.push(
    service.onDidChangeFocus((e) => {
      if (store) store.update(FOCUS_KEY, e.id);
    }),
  );

  const sub = (d) => context.subscriptions.push(d);
  sub(output);
  sub(service);

  // What the webview last drew, and anything it reported as broken.
  const renderEmitter = new vscode.EventEmitter();
  sub(renderEmitter);
  const diag = {
    last: null,
    errors: [],
    onDidRender: renderEmitter.event,
    rendered(m) {
      diag.last = m;
      // Test hook for test/host/headless.js: proves a panel restored after
      // a reload draws again. Unset in normal use.
      if (process.env.UH_HOST_RENDER_LOG) {
        fs.appendFileSync(
          process.env.UH_HOST_RENDER_LOG,
          `${JSON.stringify(m)}\n`,
        );
      }
      renderEmitter.fire(m);
      updateStatus();
    },
    error(m) {
      const text = `webview ${String(m.kind || "error")}: ${String(m.text)}`;
      if (diag.errors.length < 100) diag.errors.push(text);
      output.appendLine(text);
    },
  };

  // Trees
  const hierarchy = new TreeProvider(service, {
    roots: tree.hierarchyRoots,
    children: tree.hierarchyChildren,
    item: tree.hierarchyItem,
  });
  const unresolved = new TreeProvider(service, {
    roots: tree.unresolvedRoots,
    children: tree.unresolvedChildren,
    item: tree.unresolvedItem,
  });
  sub(hierarchy);
  sub(unresolved);
  const hierarchyView = vscode.window.createTreeView("uh.hierarchy", {
    treeDataProvider: hierarchy,
    showCollapseAll: true,
  });
  const unresolvedView = vscode.window.createTreeView("uh.unresolved", {
    treeDataProvider: unresolved,
    showCollapseAll: true,
  });
  sub(hierarchyView);
  sub(unresolvedView);
  const visibleLoad = (e) => {
    if (e.visible && service.state === "idle") service.load({});
  };
  sub(hierarchyView.onDidChangeVisibility(visibleLoad));
  sub(unresolvedView.onDidChangeVisibility(visibleLoad));

  // Status bar
  const status = vscode.window.createStatusBarItem(
    "uh.status",
    vscode.StatusBarAlignment.Left,
    10,
  );
  status.name = "uh Call Graph";
  sub(status);
  const updateStatus = () => {
    const s = service;
    status.backgroundColor = undefined;
    if (s.state === "loading") {
      status.text = "$(sync~spin) uh: building graph…";
      status.tooltip = "uh graph is running";
      status.command = "uh.showOutput";
    } else if (s.state === "error") {
      status.text = "$(error) uh";
      status.tooltip = s.error;
      status.command = "uh.showOutput";
      status.backgroundColor = new vscode.ThemeColor(
        "statusBarItem.errorBackground",
      );
    } else if (s.model) {
      const st = s.model.stats;
      const f = (v) => v.toLocaleString("en-US");
      status.text =
        `$(type-hierarchy) uh ${f(st.nodes)} nodes · ${f(st.edges)} edges · ` +
        `${f(st.unresolved)} unresolved`;
      const r = diag.last;
      const drawn =
        r && r.view === "graph"
          ? `\nPanel: ${f(r.nodes)} nodes, ${f(r.edges)} edges drawn`
          : "";
      status.tooltip = `${s.root}${drawn}\nClick to show the call graph`;
      status.command = "uh.showCallGraph";
    } else {
      status.hide();
      return;
    }
    status.show();
  };

  // CodeLens
  const lenses = new LensProvider(service);
  sub(lenses);
  sub(vscode.languages.registerCodeLensProvider({ scheme: "file" }, lenses));

  const updateViews = () => {
    hierarchy.refresh();
    unresolved.refresh();
    lenses.emitter.fire();
    const m = service.model;
    const focus = m && service.focusId ? m.nodes.get(service.focusId) : null;
    hierarchyView.description = focus ? focus.label : undefined;
    hierarchyView.message =
      m && !focus
        ? "Run “uh: Show Call Graph for Symbol at Cursor” or pick a symbol."
        : undefined;
    unresolvedView.badge = m
      ? { value: m.stats.unresolved, tooltip: "Unresolved internal calls" }
      : undefined;
    updateStatus();
  };
  sub(service.onDidChange(updateViews));
  sub(service.onDidChangeFocus(updateViews));

  // Cursor tracking
  let cursorTimer;
  const onCursor = () => {
    clearTimeout(cursorTimer);
    cursorTimer = setTimeout(() => {
      const node = service.nodeAtEditor(vscode.window.activeTextEditor);
      if (CallGraphPanel.current) {
        CallGraphPanel.current.post({
          type: "cursor",
          id: node ? node.id : null,
        });
      }
      if (node && config().get("followCursor", false)) {
        service.setFocus(node.id, "cursor");
      }
    }, 250);
  };
  sub(vscode.window.onDidChangeTextEditorSelection(onCursor));
  sub(vscode.window.onDidChangeActiveTextEditor(onCursor));

  // Refresh on save
  let saveTimer;
  sub(
    vscode.workspace.onDidSaveTextDocument((doc) => {
      if (!service.model || !config().get("refreshOnSave", true)) return;
      if (!service.relPath(doc.uri)) return;
      clearTimeout(saveTimer);
      saveTimer = setTimeout(
        () => service.load({}),
        config().get("refreshDelay", 1500),
      );
    }),
  );
  sub(
    vscode.workspace.onDidChangeConfiguration((e) => {
      if (
        e.affectsConfiguration("uh.path") ||
        e.affectsConfiguration("uh.graphRoot") ||
        e.affectsConfiguration("uh.excludeTests") ||
        e.affectsConfiguration("uh.boundaries") ||
        e.affectsConfiguration("uh.extraArgs")
      ) {
        // Also mid-load: the running load is stale and reruns once.
        if (service.model || service.state === "error" || service.cycle) {
          service.load({});
        }
      }
      if (e.affectsConfiguration("uh.codeLens")) lenses.emitter.fire();
    }),
  );
  sub({
    dispose: () => {
      clearTimeout(cursorTimer);
      clearTimeout(saveTimer);
    },
  });

  // Review: Changes view, native diff editors, draft comments.
  const showFileGraph = async (scope) => {
    if (scope === null) {
      if (CallGraphPanel.current) CallGraphPanel.current.setScope(null);
      return;
    }
    let sc = scope;
    if (sc.fromEditor) {
      // No review: the file's callables from the workspace graph.
      const editor = vscode.window.activeTextEditor;
      const uri =
        sc.arg && sc.arg.scheme ? sc.arg : editor && editor.document.uri;
      if (!(await service.ensure(true))) return;
      const rel = uri && service.relPath(uri);
      if (!rel) {
        vscode.window.showInformationMessage(
          `Open a source file under ${service.root} to see its file graph.`,
        );
        return;
      }
      sc = { raw: service.raw, root: service.root, file: rel, select: null };
    }
    const p = sc.quiet
      ? CallGraphPanel.current
      : CallGraphPanel.show(context, service, diag);
    if (p) p.setScope(sc);
  };
  const review = registerReview(vscode, context, {
    output,
    config,
    resolveBinary: (root) => service.resolveBinary(root),
    workspaceFolder: () => {
      const folders = vscode.workspace.workspaceFolders || [];
      if (!folders.length) return null;
      const editor = vscode.window.activeTextEditor;
      const folder =
        (editor && vscode.workspace.getWorkspaceFolder(editor.document.uri)) ||
        folders[0];
      return folder.uri.fsPath;
    },
    showFileGraph,
    graphScope: () => CallGraphPanel.current && CallGraphPanel.current.scope,
    editorColumn,
  });
  lenses.reviewLenses = review.lensesFor;
  sub(review.onDidChange(() => lenses.emitter.fire()));

  // The built-in Call Hierarchy, answered from the uh graph.
  if (config().get("callHierarchy", true)) {
    sub(
      vscode.languages.registerCallHierarchyProvider(
        LANGUAGES.map((language) => ({ language, scheme: "file" })),
        createCallHierarchy(vscode, service),
      ),
    );
  }

  // Commands
  const showPanel = () => {
    const p = CallGraphPanel.show(context, service, diag);
    // Any call-graph command leaves a review's file graph.
    if (p.scope) p.setScope(null);
    else p.sync();
    return p;
  };
  const focusAndShow = (id) => {
    if (CallGraphPanel.current) CallGraphPanel.current.scope = null;
    service.setFocus(id, "command");
    showPanel();
  };
  const setFollow = async (on) => {
    await config().update(
      "followCursor",
      Boolean(on),
      vscode.ConfigurationTarget.Global,
    );
    onCursor();
  };
  const commands = {
    "uh.showCallGraph": async () => {
      showPanel();
      await service.ensure(true);
    },
    "uh.showCallGraphForSymbol": async () => {
      const editor = vscode.window.activeTextEditor;
      if (!editor) {
        vscode.window.showInformationMessage("Open a source file first.");
        return;
      }
      if (!(await service.ensure(true))) return;
      const node = service.nodeAtEditor(editor);
      if (!node) {
        const rel = service.relPath(editor.document.uri);
        vscode.window.showInformationMessage(
          rel
            ? `No callable in the uh graph contains line ${editor.selection.active.line + 1} of ${rel}.`
            : `This file is outside the graph root (${service.root}).`,
        );
        return;
      }
      focusAndShow(node.id);
    },
    "uh.focusSymbol": async () => {
      if (!(await service.ensure(true))) return;
      const items = [];
      for (const n of service.model.nodes.values()) {
        if (n.external) continue;
        items.push({
          label: n.label,
          description: G.location(n),
          detail: n.file,
          id: n.id,
        });
      }
      items.sort((a, b) => a.label.localeCompare(b.label));
      const pick = await vscode.window.showQuickPick(items, {
        placeHolder: "Focus the call graph on…",
        matchOnDescription: true,
        matchOnDetail: true,
      });
      if (pick) focusAndShow(pick.id);
    },
    "uh.showGaps": async () => {
      const p = showPanel();
      if (!(await service.ensure(true))) return;
      p.post({ type: "view", mode: "gaps" });
    },
    "uh.refresh": () => service.load({ interactive: true }),
    "uh.toggleFollowCursor": () => setFollow(!config().get("followCursor")),
    "uh.followCursorOn": () => setFollow(true),
    "uh.followCursorOff": () => setFollow(false),
    "uh.focusNode": async (arg) => {
      const id = nodeIdOf(arg);
      if (!id || !(await service.ensure(true))) return;
      focusAndShow(id);
    },
    "uh.revealNode": (arg) => {
      const id = nodeIdOf(arg);
      const n = id && service.model && service.model.nodes.get(id);
      if (n && !n.external) {
        return openLocation(service, n.file, n.startLine, false);
      }
      return undefined;
    },
    "uh.openLocation": (loc) => {
      if (loc) return openLocation(service, loc.file, loc.line, false);
      return undefined;
    },
    "uh.showOutput": () => output.show(true),
  };
  for (const [id, fn] of Object.entries(commands)) {
    sub(vscode.commands.registerCommand(id, fn));
  }

  // Restore the panel after a window reload.
  sub(
    vscode.window.registerWebviewPanelSerializer(VIEW_TYPE, {
      deserializeWebviewPanel: async (panel, state) => {
        CallGraphPanel.current = new CallGraphPanel(
          panel,
          context,
          service,
          diag,
        );
        // The webview's own saved state is not always there (VS Code for
        // the Web can reload before saving it), so fall back to the focus
        // remembered for this workspace. Set before the graph is sent, so
        // the panel opens on it rather than on the whole graph.
        const id = (state && state.focusId) || remembered();
        if (id && !service.focusId) {
          if (service.model) service.setFocus(id, "restore");
          else service.restoreFocus = id;
        }
        await service.ensure(false);
        if (CallGraphPanel.current) CallGraphPanel.current.sync();
      },
    }),
  );

  vscode.commands.executeCommand("setContext", "uh.state", "idle");
  // Read by the integration test (test/host); harmless for anyone else.
  return {
    service,
    review,
    commands: Object.keys(commands).concat(review.commands),
    trees: { hierarchy, unresolved },
    lenses,
    webview: diag,
    panel: () => CallGraphPanel.current,
  };
}

function deactivate() {}

module.exports = { activate, deactivate };
