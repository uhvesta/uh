// Integration test run by a real VS Code extension host (see launch.js).
// Plain Node `assert`, no mocha. VS Code calls run(); when its promise
// settles the window closes.
const assert = require("node:assert/strict");
const cp = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const vscode = require("vscode");
const G = require("../../media/graphModel");
const { lensesForFile } = require("../../src/lens");
const { reviewSteps } = require("./review");

const EXT_ID = "uh.uh-call-graph";
// Written by launch.js next to the workspace folder.
const conf = JSON.parse(
  fs.readFileSync(
    path.join(
      vscode.workspace.workspaceFolders[0].uri.fsPath,
      "..",
      "host-config.json",
    ),
    "utf8",
  ),
);
const env = { UH_BIN: conf.uhBin, UH_HOST_RESULTS: conf.results };
const binDir = conf.binDir;
const pkg = require("../../package.json");

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

async function waitFor(pred, what, ms = 20000) {
  const t = Date.now();
  for (;;) {
    const v = await pred();
    if (v) return v;
    if (Date.now() - t > ms) throw new Error(`timed out waiting for ${what}`);
    await sleep(50);
  }
}

const cfg = () => vscode.workspace.getConfiguration("uh");
const setCfg = (key, value) =>
  cfg().update(key, value, vscode.ConfigurationTarget.Global);

function wsRoot() {
  return vscode.workspace.workspaceFolders[0].uri.fsPath;
}

function cliGraph(dir) {
  const out = cp.execFileSync(
    env.UH_BIN,
    ["graph", dir, "--json", "--progress", "off"],
    { maxBuffer: 1 << 30 },
  );
  return JSON.parse(out.toString("utf8"));
}

// The extension's API once activated (shared with shot()).
let api;

// Screenshots, when the driver supports them (headless.js does, through
// Chrome's DevTools protocol): ask with <shots>/<name>.req, wait for .png.
async function shot(name) {
  if (!conf.shotsDir) return null;
  // Show the graph alone: earlier steps leave source editors open beside
  // or on top of it.
  const p = api && api.panel();
  if (p) {
    p.panel.reveal(p.panel.viewColumn, false);
    await vscode.commands.executeCommand("workbench.action.closeOtherEditors");
    await vscode.commands.executeCommand(
      "workbench.action.closeEditorsInOtherGroups",
    );
    await vscode.commands.executeCommand("workbench.action.closePanel");
  }
  await sleep(1200); // let the webview paint and notifications settle
  const png = path.join(conf.shotsDir, `${name}.png`);
  const err = path.join(conf.shotsDir, `${name}.err`);
  fs.rmSync(png, { force: true });
  fs.writeFileSync(path.join(conf.shotsDir, `${name}.req`), "");
  await waitFor(
    () => fs.existsSync(png) || fs.existsSync(err),
    `screenshot ${name}`,
    20000,
  );
  if (fs.existsSync(err)) throw new Error(fs.readFileSync(err, "utf8"));
  return png;
}

// The workbench as it is, without rearranging editors first.
async function snap(name) {
  if (!conf.shotsDir) return null;
  await sleep(900);
  const png = path.join(conf.shotsDir, `${name}.png`);
  const err = path.join(conf.shotsDir, `${name}.err`);
  fs.rmSync(png, { force: true });
  fs.writeFileSync(path.join(conf.shotsDir, `${name}.req`), "");
  await waitFor(
    () => fs.existsSync(png) || fs.existsSync(err),
    `screenshot ${name}`,
    20000,
  );
  if (fs.existsSync(err)) throw new Error(fs.readFileSync(err, "utf8"));
  return png;
}

exports.run = async function run() {
  const tests = [];
  const record = (name, ok, info, error) =>
    tests.push({ name, ok, info: info || "", error: error || "" });
  const step = async (name, fn) => {
    const t = Date.now();
    // Timestamped, so exthost.log warnings can be matched to a step.
    console.log(`[${new Date().toISOString()}] start: ${name}`);
    try {
      const info = await fn();
      record(
        name,
        true,
        [info, `${Date.now() - t} ms`].filter(Boolean).join(", "),
      );
    } catch (err) {
      record(
        name,
        false,
        `${Date.now() - t} ms`,
        String((err && err.stack) || err),
      );
    }
  };

  const root = wsRoot();
  const demo = cliGraph(root);
  const demoModel = G.buildModel(demo);
  const internal = new Set(demo.nodes.map((n) => n.id));

  // Waits for the next "rendered" message from the webview that matches.
  const rendered = (pred, what, ms) =>
    new Promise((resolve, reject) => {
      const sub = api.webview.onDidRender((m) => {
        if (!pred || pred(m)) {
          clearTimeout(timer);
          sub.dispose();
          resolve(m);
        }
      });
      const timer = setTimeout(() => {
        sub.dispose();
        reject(
          new Error(
            `no rendered message for ${what}; last: ${JSON.stringify(api.webview.last)}`,
          ),
        );
      }, ms || 20000);
    });
  const loaded = () =>
    waitFor(
      () => api.service.state !== "loading" && api.service.state !== "idle",
      "graph load",
      60000,
    );
  const findNode = (pred) => {
    const n = demo.nodes.find(pred);
    assert.ok(n, "demo node not found");
    return n;
  };

  // Whatever profile the host started with, these are the test's settings.
  await setCfg("path", env.UH_BIN);
  await setCfg("graphRoot", "");
  await vscode.workspace
    .getConfiguration("workbench")
    .update(
      "colorTheme",
      "Default Dark Modern",
      vscode.ConfigurationTarget.Global,
    );

  await step("extension activates in a real host", async () => {
    const ext = vscode.extensions.getExtension(EXT_ID);
    assert.ok(ext, `${EXT_ID} is not installed`);
    api = await ext.activate();
    assert.ok(ext.isActive);
    assert.ok(api && api.service && api.webview, "activate() returned the API");
    return `VS Code ${vscode.version}`;
  });
  if (!api) return finish(tests);

  // The review flow, on the workspace's own git history (see review.js).
  let reviewLeft = null;
  const review = async () => {
    try {
      reviewLeft = await reviewSteps({
        step,
        api,
        conf,
        root,
        waitFor,
        snap,
        rendered,
        setCfg,
      });
    } catch (err) {
      record(
        "review steps ran to the end",
        false,
        "",
        String((err && err.stack) || err),
      );
    }
  };
  if (conf.only === "review") {
    await review();
    return finish(tests, reviewLeft);
  }
  // A real pull request of the repository cloned as the workspace (pr.js).
  if (conf.only === "pr") {
    try {
      reviewLeft = await require("./pr").prSteps({
        step,
        api,
        conf,
        root,
        waitFor,
        snap,
        rendered,
      });
    } catch (err) {
      record(
        "pull request steps ran to the end",
        false,
        "",
        String((err && err.stack) || err),
      );
    }
    return finish(tests, reviewLeft);
  }

  await step("every contributed command is registered", async () => {
    const all = new Set(await vscode.commands.getCommands(true));
    const declared = pkg.contributes.commands.map((c) => c.command);
    const missing = declared.filter((c) => !all.has(c));
    assert.deepEqual(missing, []);
    assert.deepEqual(api.commands.slice().sort(), declared.slice().sort());
    return `${declared.length} commands`;
  });

  await step(
    "uh.showCallGraph: CLI graph drawn whole in the webview",
    async () => {
      const next = rendered(
        (m) => m.view === "graph",
        "whole demo graph",
        60000,
      );
      await vscode.commands.executeCommand("uh.showCallGraph");
      await loaded();
      assert.equal(api.service.state, "ready", api.service.error);
      const r = await next;
      assert.equal(r.cssLoaded, true, "main.css did not load (CSP?)");
      assert.equal(r.totalNodes, demo.nodes.length);
      const known = new Set(
        demo.nodes
          .map((n) => n.id)
          .concat(demo.external_boundaries.map((n) => n.id)),
      );
      const edges = demo.edges.filter(
        (e) => known.has(e.from) && known.has(e.to),
      );
      assert.equal(r.totalEdges, edges.length);
      // The demo is small enough for the whole-graph view: every callable and
      // every call between callables (boundaries are left to the focus view).
      assert.equal(r.mode, "all");
      assert.equal(r.nodes, demo.nodes.length);
      const inner = edges.filter(
        (e) => internal.has(e.from) && internal.has(e.to),
      );
      assert.equal(r.edges, inner.length);
      assert.deepEqual(api.webview.errors, []);
      await vscode.commands.executeCommand("workbench.view.extension.uh");
      await shot("real-demo-overview-dark");
      assert.equal(api.webview.last.cssLoaded, true);
      return (
        `${r.nodes} nodes, ${r.edges} edges in ${r.parts} parts drawn in ` +
        `${r.ms} ms (layout ${r.layoutMs} ms)`
      );
    },
  );

  const charge = findNode(
    (n) => n.name === "charge" && n.file === "java/PaymentProcessor.java",
  );

  await step(
    "uh.focusNode: focus view matches the model's neighbourhood",
    async () => {
      const next = rendered((m) => m.focusId === charge.id, "charge focus");
      await vscode.commands.executeCommand("uh.focusNode", charge.id);
      const r = await next;
      const sub = G.neighbourhood(demoModel, charge.id, {
        up: cfg().get("graph.callerDepth"),
        down: cfg().get("graph.calleeDepth"),
        maxNodes: cfg().get("graph.maxNodes"),
        fanout: cfg().get("graph.fanout"),
      });
      assert.equal(r.nodes, sub.ids.length);
      assert.equal(r.edges, sub.edges.length);
      assert.equal(r.more, sub.more.length);
      assert.equal(api.panel().panel.title, `Call Graph: ${r.focusLabel}`);
      return `${r.nodes} nodes, ${r.edges} edges`;
    },
  );

  await step(
    "Call Hierarchy tree lists the focus's callers and callees",
    async () => {
      const t = api.trees.hierarchy;
      const roots = t.getChildren();
      assert.equal(roots.length, 1);
      const focusItem = t.getTreeItem(roots[0]);
      assert.ok(focusItem instanceof vscode.TreeItem);
      assert.match(String(focusItem.label), /PaymentProcessor\.charge/);
      const [callers, callees] = t.getChildren(roots[0]);
      const uniq = (list) => new Set(list).size;
      const want = {
        callers: uniq(
          demo.edges.filter((e) => e.to === charge.id).map((e) => e.from),
        ),
        callees: uniq(
          demo.edges.filter((e) => e.from === charge.id).map((e) => e.to),
        ),
      };
      assert.equal(t.getChildren(callers).length, want.callers);
      assert.equal(t.getChildren(callees).length, want.callees);
      for (const el of t.getChildren(callees)) {
        const item = t.getTreeItem(el);
        assert.ok(item.label && item.iconPath instanceof vscode.ThemeIcon);
      }
      const u = api.trees.unresolved.getChildren();
      const files = new Set(demo.unresolved_internal.map((x) => x.file));
      assert.ok(u.length >= files.size);
      return `${want.callers} callers, ${want.callees} callees; ${u.length} unresolved roots`;
    },
  );

  await step("CodeLens on Go, Rust, Java and Python functions", async () => {
    const out = [];
    for (const lang of ["go", "rust", "java", "python"]) {
      const n = findNode(
        (x) =>
          x.file.startsWith(`${lang}/`) &&
          x.kind === "callable" &&
          !x.is_initializer &&
          demo.edges.some((e) => e.from === x.id || e.to === x.id),
      );
      const uri = vscode.Uri.file(path.join(root, n.file));
      await vscode.window.showTextDocument(uri, { preview: false });
      const lenses = await vscode.commands.executeCommand(
        "vscode.executeCodeLensProvider",
        uri,
        100,
      );
      const ours = (lenses || []).filter(
        (l) => l.command && l.command.command === "uh.focusNode",
      );
      const want = lensesForFile(demoModel, n.file);
      assert.equal(ours.length, want.length, `${n.file} lens count`);
      const at = ours.find((l) => l.range.start.line === n.start_line - 1);
      assert.ok(at, `no lens on ${n.file}:${n.start_line}`);
      assert.match(at.command.title, /\d+ callers? · \d+ callees?/);
      out.push(`${lang} ${ours.length}`);
    }
    return out.join(", ");
  });

  await step(
    "uh.showCallGraphForSymbol focuses the callable at the cursor",
    async () => {
      const n = findNode(
        (x) =>
          x.file.startsWith("go/") &&
          x.kind === "callable" &&
          x.end_line - x.start_line >= 3,
      );
      const uri = vscode.Uri.file(path.join(root, n.file));
      const editor = await vscode.window.showTextDocument(uri, {
        viewColumn: vscode.ViewColumn.One,
      });
      const pos = new vscode.Position(n.start_line, 2);
      editor.selection = new vscode.Selection(pos, pos);
      const want = G.nodeAt(demoModel, n.file, n.start_line + 1);
      const next = rendered((m) => m.focusId === want.id, "cursor focus");
      await vscode.commands.executeCommand("uh.showCallGraphForSymbol");
      await next;
      assert.equal(api.service.focusId, want.id);
      return want.id;
    },
  );

  const openedAt = async (file, line) => {
    const want = path.join(root, file);
    await waitFor(() => {
      const e = vscode.window.activeTextEditor;
      return (
        e &&
        e.document.uri.fsPath === want &&
        e.selection.active.line === line - 1
      );
    }, `${file}:${line} in the editor`);
  };

  await step("webview node click opens the file at the line", async () => {
    // What media/main.js posts when a node is clicked.
    const n = findNode(
      (x) => x.file === "python/router.py" && !x.is_initializer,
    );
    api.panel().onMessage({
      type: "open",
      file: n.file,
      line: n.start_line,
      preserveFocus: false,
    });
    await openedAt(n.file, n.start_line);
    // Edge click: the call site in the caller.
    const e = demo.edges.find(
      (x) =>
        internal.has(x.from) &&
        x.from.startsWith("rust/") &&
        x.call_lines.length,
    );
    const caller = demo.nodes.find((x) => x.id === e.from);
    api
      .panel()
      .onMessage({ type: "open", file: caller.file, line: e.call_lines[0] });
    await openedAt(caller.file, e.call_lines[0]);
    return `${n.file}:${n.start_line}, ${caller.file}:${e.call_lines[0]}`;
  });

  await step("uh.revealNode and uh.openLocation open the editor", async () => {
    const n = findNode(
      (x) => x.file.startsWith("rust/") && x.kind === "callable",
    );
    await vscode.commands.executeCommand("uh.revealNode", n.id);
    await openedAt(n.file, n.start_line);
    await vscode.commands.executeCommand("uh.openLocation", {
      file: charge.file,
      line: charge.start_line + 1,
    });
    await openedAt(charge.file, charge.start_line + 1);
  });

  const group = findNode((x) => x.kind === "recursive_group" && x.member_spans);

  await step(
    "recursive group: focus, member-span cursor and lenses",
    async () => {
      const span = group.member_spans[group.member_spans.length - 1];
      assert.equal(
        G.nodeAt(demoModel, span.file, span.start_line).id,
        group.id,
      );
      const next = rendered((m) => m.focusId === group.id, "group focus");
      await vscode.commands.executeCommand("uh.focusNode", group.id);
      await next;
      const uri = vscode.Uri.file(path.join(root, span.file));
      await vscode.window.showTextDocument(uri, {
        viewColumn: vscode.ViewColumn.One,
      });
      const lenses = await vscode.commands.executeCommand(
        "vscode.executeCodeLensProvider",
        uri,
      );
      const at = (lenses || []).find(
        (l) =>
          l.range.start.line === span.start_line - 1 &&
          l.command &&
          l.command.arguments[0] === group.id,
      );
      assert.ok(at, "member span has a lens for its group");
      assert.match(at.command.title, /recursive group/);
      await shot("real-recursive-group-dark");
      return group.id;
    },
  );

  await step("uh.showGaps lists unresolved calls and boundaries", async () => {
    const next = rendered((m) => m.view === "gaps", "gaps view");
    await vscode.commands.executeCommand("uh.showGaps");
    const r = await next;
    const reasons = new Set(demo.unresolved_internal.map((u) => u.reason)).size;
    assert.ok(r.rows >= reasons, `${r.rows} rows`);
    await shot("real-gaps-dark");
    return `${r.rows} groups`;
  });

  await step(
    "other commands run: refresh, follow cursor, quick pick, output",
    async () => {
      const next = rendered(null, "refresh");
      await vscode.commands.executeCommand("uh.refresh");
      assert.equal(api.service.state, "ready");
      await vscode.commands.executeCommand("uh.toggleFollowCursor");
      assert.equal(cfg().get("followCursor"), true);
      await vscode.commands.executeCommand("uh.followCursorOff");
      assert.equal(cfg().get("followCursor"), false);
      await vscode.commands.executeCommand("uh.followCursorOn");
      assert.equal(cfg().get("followCursor"), true);
      await vscode.commands.executeCommand("uh.followCursorOff");
      await vscode.commands.executeCommand("uh.showOutput");
      // The quick pick waits for a choice: take the first item.
      const pick = vscode.commands.executeCommand("uh.focusSymbol");
      await sleep(700);
      await vscode.commands.executeCommand(
        "workbench.action.acceptSelectedQuickOpenItem",
      );
      await pick;
      assert.ok(api.service.focusId, "quick pick focused a symbol");
      await vscode.commands.executeCommand("workbench.action.closePanel");
      await next.catch(() => null);
    },
  );

  // ------------------------------------------------------------ errors

  // Changing uh.path or uh.graphRoot reloads by itself (when a graph or an
  // error is showing); otherwise load explicitly.
  // Changing uh.path or uh.graphRoot starts a reload by itself; load()
  // joins it (or reruns it with the latest settings) and resolves with the
  // final outcome.
  const loadWith = async (settings) => {
    for (const [k, v] of Object.entries(settings)) await setCfg(k, v);
    return api.service.load({ interactive: true });
  };
  const errorShown = (re) =>
    rendered((m) => m.view === "error" && re.test(m.text), `error ${re}`);

  await step("wrong uh.path: clear error, not a crash", async () => {
    api.panel().panel.reveal(undefined, true);
    const shown = errorShown(/not found/);
    const ok = await loadWith({ path: "/nonexistent/uh-binary" });
    assert.equal(ok, false);
    assert.equal(api.service.state, "error");
    assert.match(
      api.service.error,
      /uh binary not found: '\/nonexistent\/uh-binary'/,
    );
    // The panel still has the last good graph; with none it shows the error.
    await Promise.race([shown, sleep(1500)]);
    return api.service.error;
  });

  await step("directory with no supported files: empty state", async () => {
    const shown = errorShown(/no callables/);
    const ok = await loadWith({ path: env.UH_BIN, graphRoot: "zz-empty" });
    assert.ok(
      api.service.state === "empty" || api.service.state === "error",
      api.service.state,
    );
    if (api.service.state === "empty") {
      assert.equal(ok, true);
      await shown;
    }
    return `${api.service.state}: ${api.service.error}`;
  });

  await step("CLI exits non-zero: stderr surfaced", async () => {
    const ok = await loadWith({
      path: path.join(binDir, "uh-fail"),
      graphRoot: "",
    });
    assert.equal(ok, false);
    assert.match(
      api.service.error,
      /exited with code 3: error: simulated failure/,
    );
    return api.service.error;
  });

  await step("CLI prints invalid JSON: reported", async () => {
    const ok = await loadWith({ path: path.join(binDir, "uh-garbage") });
    assert.equal(ok, false);
    assert.match(api.service.error, /invalid JSON/);
  });

  let hubId = null;
  await step(
    "huge graph (crates): opens as a picker, focus stays bounded",
    async () => {
      const t = Date.now();
      const picker = rendered((m) => m.view === "picker", "huge picker", 60000);
      const ok = await loadWith({ path: path.join(binDir, "uh-huge") });
      const loadMs = Date.now() - t;
      assert.equal(ok, true, `${api.service.state}: ${api.service.error}`);
      const r = await picker;
      const pickMs = Date.now() - t;
      // Never the whole graph: a list of starting points instead.
      assert.ok(r.rows > 0, "picker lists hubs");
      assert.ok(r.totalNodes > 5000, `${r.totalNodes} nodes`);
      const hubs = G.hubs(api.service.model, 40);
      const n = hubs
        .map((h) => api.service.model.nodes.get(h.id))
        .find((x) => x && /extract|resolve/.test(x.file) && !x.isTest);
      hubId = (n || api.service.model.nodes.get(hubs[0].id)).id;
      const t2 = Date.now();
      const focus = rendered((m) => m.focusId === hubId, "huge focus", 30000);
      await vscode.commands.executeCommand("uh.focusNode", hubId);
      const f = await focus;
      const focusMs = Date.now() - t2;
      assert.ok(
        f.nodes > 5 && f.nodes <= cfg().get("graph.maxNodes"),
        `${f.nodes}`,
      );
      await shot("real-crates-focus-dark");
      return (
        `${r.totalNodes} nodes/${r.totalEdges} edges: load+parse ${loadMs} ms, ` +
        `picker after ${pickMs} ms; focus ${f.nodes} nodes in ${focusMs} ms ` +
        `(webview render ${f.ms} ms, layout ${f.layoutMs} ms)`
      );
    },
  );

  await review();
  await vscode.commands.executeCommand("uh.showCallGraph");

  // ------------------------------------------------------------ themes

  await step("light theme: webview re-renders with light colours", async () => {
    const next = rendered((m) => /vscode-light/.test(m.theme), "light theme");
    await vscode.workspace
      .getConfiguration("workbench")
      .update(
        "colorTheme",
        "Default Light Modern",
        vscode.ConfigurationTarget.Global,
      );
    const r = await next;
    await waitFor(
      () => vscode.window.activeColorTheme.kind === vscode.ColorThemeKind.Light,
      "the workbench to turn light",
      10000,
    );
    await sleep(1500); // the web workbench repaints a beat later
    await shot("real-crates-focus-light");
    return r.theme;
  });

  await step("panel closes cleanly and reopens on the demo", async () => {
    await loadWith({ path: env.UH_BIN, graphRoot: "" });
    const p = api.panel();
    p.panel.dispose();
    assert.equal(api.panel(), undefined);
    const next = rendered((m) => m.view === "graph", "reopened panel");
    await vscode.commands.executeCommand("uh.showCallGraph");
    const r = await next;
    assert.equal(r.totalNodes, demo.nodes.length);
    if (conf.shotsDir) {
      const all = rendered(
        (m) => m.view === "graph" && m.mode === "all",
        "all",
      );
      api.panel().post({ type: "view", mode: "all" });
      await all;
      await shot("real-demo-overview-light");
      const g = rendered((m) => m.focusId === group.id, "group focus");
      await vscode.commands.executeCommand("uh.focusNode", group.id);
      await g;
      await shot("real-recursive-group-light");
      const gaps = rendered((m) => m.view === "gaps", "gaps");
      await vscode.commands.executeCommand("uh.showGaps");
      await gaps;
      await shot("real-gaps-light");
    }
    // Leave the panel focused on a known symbol for the reload check.
    const last = rendered((m) => m.focusId === charge.id, "final focus");
    await vscode.commands.executeCommand("uh.focusNode", charge.id);
    await last;
  });

  await step("no webview script errors or CSP violations", async () => {
    assert.deepEqual(api.webview.errors, []);
  });

  // The Changes view showing, so a reload restores the review.
  await vscode.commands.executeCommand("uh.changes.focus");
  return finish(tests, reviewLeft);
};

function finish(tests, review) {
  const out = env.UH_HOST_RESULTS;
  if (out) {
    fs.writeFileSync(
      out,
      JSON.stringify({ vscodeVersion: vscode.version, tests, review }, null, 2),
    );
  }
  for (const t of tests) {
    console.log(`${t.ok ? "ok  " : "FAIL"} ${t.name} ${t.info}`);
    if (!t.ok) console.log(t.error);
  }
  const failed = tests.filter((t) => !t.ok).length;
  if (failed) throw new Error(`${failed} host test(s) failed`);
}
