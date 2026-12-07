// Dependency-free tests. Run with any Node, e.g.
//   ELECTRON_RUN_AS_NODE=1 "/Applications/Visual Studio Code.app/Contents/MacOS/Code" test/run.js
// Optional: UH_BIN=<uh binary> also runs the real `uh graph` through the
// extension host code; UH_GRAPH_JSON=<file> times the model on a big graph.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const Module = require("node:module");

const ext = path.resolve(__dirname, "..");
const G = require("../media/graphModel");
const L = require("../media/layout");
const tree = require("../src/tree");
const { lensesForFile } = require("../src/lens");
const { webviewHtml } = require("../src/webviewHtml");
const { createStub } = require("./vscode-stub");

const fixture = JSON.parse(
  fs.readFileSync(path.join(__dirname, "fixture.json"), "utf8"),
);
const pkg = JSON.parse(fs.readFileSync(path.join(ext, "package.json"), "utf8"));

const tests = [];
const test = (name, fn) => tests.push({ name, fn });

// ------------------------------------------------------------------ syntax

function jsFiles(dir) {
  const out = [];
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    if (e.name === "node_modules" || e.name === "out") continue;
    const p = path.join(dir, e.name);
    if (e.isDirectory()) out.push(...jsFiles(p));
    else if (e.name.endsWith(".js")) out.push(p);
  }
  return out;
}

test("every JS file parses", () => {
  const files = jsFiles(ext);
  assert.ok(files.length >= 10, `found ${files.length} files`);
  for (const f of files) {
    const src = fs.readFileSync(f, "utf8");
    new vm.Script(`(function(){${src}\n})`, { filename: f });
  }
});

// ------------------------------------------------------------------ model

test("buildModel indexes nodes, externals and edges", () => {
  const m = G.buildModel(fixture);
  assert.equal(m.stats.nodes, 7);
  assert.equal(m.stats.externals, 2);
  // The edge to an undeclared boundary is dropped.
  assert.equal(m.edges.length, 9);
  const run = m.nodes.get("app/svc.go::svc.Service.Run");
  assert.equal(run.owner, "svc.Service");
  assert.equal(run.name, "Run");
  assert.equal(run.layer, 2);
  const scc = m.nodes.get("scc::app/rec.go::ping");
  assert.equal(scc.name, "ping ⇄ pong");
  const ext = m.nodes.get("ext::database/sql.DB.Query");
  assert.equal(ext.external, true);
  assert.equal(ext.name, "Query");
  assert.equal(G.callers(m, run.id).length, 2);
  assert.equal(G.callees(m, run.id).length, 4);
  const possible = G.callees(m, run.id).find((e) => e.possible);
  assert.equal(possible.reason, "fallback-name-match");
});

test("buildModel reads initializers, member spans and newer edge kinds", () => {
  const scc = G.buildModel(fixture).nodes.get("scc::app/rec.go::ping");
  assert.deepEqual(
    scc.memberSpans.map((s) => [s.id, s.file, s.startLine]),
    [
      ["app/rec.go::ping", "app/rec.go", 1],
      ["app/rec.go::pong", "app/rec.go", 22],
    ],
  );
  // Shapes `uh graph` emits today, plus a dispatch kind and a node flag this
  // version does not know: both must load without errors.
  const m = G.buildModel({
    nodes: [
      {
        id: "m.py::module_init",
        kind: "callable",
        name: "module_init",
        file: "m.py",
        start_line: 3,
        end_line: 9,
        topo_layer: 1,
        is_initializer: true,
        is_future_flag: true,
        members: ["m.py::module_init"],
      },
      {
        id: "m.py::handler",
        kind: "callable",
        name: "handler",
        file: "m.py",
        start_line: 5,
        end_line: 6,
        members: ["m.py::handler"],
      },
    ],
    edges: [
      {
        from: "m.py::module_init",
        to: "m.py::handler",
        dispatch: "function_ref",
        call_lines: [8],
      },
      {
        from: "m.py::module_init",
        to: "m.py::handler",
        dispatch: "some_future_kind",
        call_lines: [9],
      },
    ],
  });
  const init = m.nodes.get("m.py::module_init");
  assert.equal(init.isInitializer, true);
  assert.deepEqual(init.memberSpans, []);
  assert.equal(m.nodes.get("m.py::handler").isInitializer, false);
  assert.deepEqual(
    m.edges.map((e) => e.dispatch),
    ["function_ref", "some_future_kind"],
  );
  // The handler body is innermost, even inside the initializer's span.
  assert.equal(G.nodeAt(m, "m.py", 5).id, "m.py::handler");
  assert.equal(G.nodeAt(m, "m.py", 8).id, "m.py::module_init");
  const roots = tree.hierarchyRoots(m, "m.py::module_init");
  assert.ok(roots.length > 0);
});

test("buildModel tolerates malformed input and keeps unknown buckets", () => {
  const m = G.buildModel({
    nodes: [
      null,
      { id: 7 },
      {
        id: "a.go::A",
        name: "A",
        file: "a.go",
        start_line: 1,
        end_line: 9,
        members: "not an array",
        member_spans: [null, "x"],
      },
      { id: "a.go::B", name: "B", file: "a.go", start_line: 3, end_line: 4 },
    ],
    external_boundaries: [{ id: "ext::net/http.Header.Get", kind: "stdlib" }],
    edges: [
      { from: "a.go::A", to: "a.go::B", call_lines: "x" },
      { from: "a.go::A", to: "a.go::B", dispatch: "teleport", call_lines: [5] },
      {
        from: "a.go::A",
        to: "ext::net/http.Header.Get",
        confidence: "possible",
        possible_reason: "union-member",
      },
      { from: "a.go::A", to: "nowhere" },
      null,
    ],
    unresolved_internal: [
      { file: "a.go", line: 2, reason: "brand new reason" },
    ],
    unresolved_opaque_calls: [
      { file: "a.go", line: 5, expression: "x.Do()", reason: "opaque value" },
    ],
    a_new_scalar: 3,
    stats: "garbage",
  });
  assert.equal(m.stats.nodes, 2);
  assert.equal(m.edges.length, 3);
  // Duplicate from/to pairs get distinct keys.
  assert.equal(new Set(m.edges.map((e) => e.key)).size, 3);
  assert.deepEqual(m.edges[0].callLines, []);
  assert.equal(m.edges[1].dispatch, "teleport");
  assert.equal(m.edges[2].reason, "union-member");
  const ext = m.nodes.get("ext::net/http.Header.Get");
  assert.equal(ext.label, "net/http.Header.Get");
  assert.equal(ext.name, "Get");
  assert.equal(m.unresolved[0].expression, "(call)");
  assert.equal(m.buckets.length, 1);
  assert.equal(m.buckets[0].label, "Unresolved opaque calls");
  assert.equal(m.stats.otherUnresolved, 1);
  // The unresolved call at line 2 belongs to A (B spans 3-4).
  assert.equal(G.unresolvedIn(m, m.nodes.get("a.go::A")).length, 1);
  assert.equal(G.unresolvedIn(m, m.nodes.get("a.go::B")).length, 0);
  const roots = tree.unresolvedRoots(m, null);
  assert.deepEqual(
    roots.map((r) => r.type),
    ["ufile", "ubucket"],
  );
  const kid = tree.unresolvedChildren(m, roots[1])[0];
  assert.match(tree.unresolvedItem(m, kid).description, /a\.go:5/);
});

test("recursive groups: member spans, labels and lenses", () => {
  const m = G.buildModel({
    nodes: [
      {
        id: "scc::l.go::Backend.Balance",
        kind: "recursive_group",
        file: "l.go",
        start_line: 11,
        end_line: 11,
        members: ["l.go::Audit.Balance", "l.go::Backend.Balance"],
        member_spans: [
          {
            id: "l.go::Audit.Balance",
            file: "l.go",
            start_line: 113,
            end_line: 115,
          },
          {
            id: "l.go::Backend.Balance",
            kind: "declaration",
            file: "l.go",
            start_line: 11,
            end_line: 11,
          },
        ],
      },
      {
        id: "l.go::main",
        name: "main",
        file: "l.go",
        start_line: 1,
        end_line: 200,
      },
      {
        id: "p.py::module_init",
        name: "module_init",
        file: "p.py",
        start_line: 1,
        end_line: 9,
        is_initializer: true,
      },
    ],
    edges: [
      { from: "l.go::main", to: "scc::l.go::Backend.Balance", call_lines: [5] },
    ],
    intra_scc_edges: [
      {
        from: "l.go::Audit.Balance",
        to: "l.go::Backend.Balance",
        dispatch: "direct",
        call_lines: [114],
      },
    ],
  });
  const g = m.nodes.get("scc::l.go::Backend.Balance");
  assert.equal(g.name, "Audit.Balance ⇄ Backend.Balance");
  assert.equal(g.memberCalls.length, 1);
  // The cursor inside a member's body finds the group, not the outer main.
  assert.equal(G.nodeAt(m, "l.go", 114).id, g.id);
  assert.equal(G.nodeAt(m, "l.go", 50).id, "l.go::main");
  const lenses = lensesForFile(m, "l.go").filter((l) => l.nodeId === g.id);
  assert.deepEqual(
    lenses.map((l) => l.line).sort((a, b) => a - b),
    [11, 113],
  );
  assert.match(lenses[0].text, /recursive group of 2 · 1 caller · 0 callees/);
  // Initializer code is named in plain words, never by its synthetic name.
  assert.equal(m.nodes.get("p.py::module_init").label, "top-level code (p.py)");
  assert.equal(m.nodes.get("p.py::module_init").name, "top-level code");
  const jm = G.buildModel({
    nodes: [
      {
        id: "P.java::com/acme/Pay.static_init",
        name: "static_init",
        qualified_name: "com/acme/Pay.static_init",
        file: "P.java",
        start_line: 3,
        end_line: 4,
        is_initializer: true,
      },
      {
        id: "m.go::pkg.module-init",
        name: "module-init",
        qualified_name: "pkg.module-init",
        file: "m.go",
        start_line: 3,
        end_line: 4,
        is_initializer: true,
      },
      {
        id: "u.py::module_init",
        name: "module_init",
        file: "u.py",
        start_line: 1,
        end_line: 2,
      },
    ],
  });
  assert.equal(
    jm.nodes.get("P.java::com/acme/Pay.static_init").label,
    "Pay static initializer",
  );
  assert.equal(
    jm.nodes.get("m.go::pkg.module-init").label,
    "top-level code (m.go)",
  );
  // A function that happens to be called module_init stays a function.
  assert.equal(jm.nodes.get("u.py::module_init").label, "module_init");
  assert.equal(jm.nodes.get("u.py::module_init").isInitializer, false);
  // Calls on opaque third-party values: their own group, not "unresolved".
  const om = G.buildModel({
    nodes: [],
    unresolved_internal: [
      {
        file: "a.ts",
        line: 1,
        expression: "f()",
        reason: "unresolved bare call",
      },
    ],
    opaque_external_chains: [
      {
        file: "a.ts",
        line: 57,
        expression: "String(\n  x,\n).padStart()",
        head: "ext::String",
        kind: "stdlib",
        calls: 1,
      },
    ],
    stats: { unresolved: 1, opaque_external: 0, untyped_stdlib: 1 },
  });
  assert.equal(om.stats.unresolved, 1);
  assert.deepEqual(
    om.buckets.map((b) => [b.label, b.items.length]),
    [["Calls on opaque external values", 1]],
  );
  assert.deepEqual(
    [om.buckets[0].items[0].expression, om.buckets[0].items[0].reason],
    ["String( x, ).padStart()", "stdlib value from String"],
  );
});

test("layoutPacked lays out components apart without overlaps", () => {
  const nodes = [];
  const edges = [];
  for (let c = 0; c < 12; c++) {
    for (let i = 0; i < 4; i++) {
      nodes.push({ id: `c${c}n${i}`, layer: 3 - i, w: 120, h: 40 });
      if (i)
        edges.push({
          key: `c${c}e${i}`,
          from: `c${c}n${i - 1}`,
          to: `c${c}n${i}`,
        });
    }
  }
  const lay = L.layoutPacked({ nodes, edges }, { colGap: 48 }, 1.5);
  checkLayout(lay);
  assert.equal(lay.parts, 12);
  assert.equal(lay.nodes.size, nodes.length);
  assert.ok(lay.width / lay.height < 4, `${lay.width}x${lay.height}`);
  for (const e of lay.edges) {
    assert.ok(lay.nodes.get(e.from).x < lay.nodes.get(e.to).x, e.key);
  }
});

test("layoutPacked fills rows of a given width, best-ranked parts first", () => {
  // Nine unconnected boxes; the last one ranks first (a changed function).
  const nodes = [];
  for (let i = 0; i < 9; i++) {
    nodes.push({
      id: `n${i}`,
      layer: 0,
      w: 150,
      h: 40,
      rank: i === 8 ? -1 : i,
    });
  }
  const opts = { colGap: 36, padding: 18, byRank: true, targetWidth: 577 };
  const lay = L.layoutPacked({ nodes, edges: [] }, opts);
  checkLayout(lay);
  assert.ok(lay.width <= 577, `${lay.width}px wide`);
  const rows = new Set(Array.from(lay.nodes.values(), (b) => b.y));
  assert.equal(rows.size, 3, "three boxes to a row, not one tall column");
  const first = lay.nodes.get("n8");
  for (const [id, b] of lay.nodes) {
    assert.ok(
      b.y > first.y || (b.y === first.y && b.x >= first.x),
      `${id} before n8`,
    );
  }
  // Without a width the drawing keeps the given aspect ratio, as before.
  const free = L.layoutPacked(
    { nodes, edges: [] },
    { colGap: 36, byRank: true },
    1.5,
  );
  assert.ok(free.width < 900);
});

test("nodeAt picks the innermost callable", () => {
  const m = G.buildModel(fixture);
  assert.equal(G.nodeAt(m, "app/svc.go", 15).id, "app/svc.go::svc.helper");
  assert.equal(G.nodeAt(m, "app/svc.go", 25).id, "app/svc.go::svc.Service.Run");
  assert.equal(G.nodeAt(m, "app/svc.go", 40).id, "app/svc.go::svc.Store.Load");
  assert.equal(G.nodeAt(m, "app/svc.go", 35), null);
  assert.equal(G.nodeAt(m, "nope.go", 1), null);
  assert.equal(G.nodeAt(m, "app/rec.go", 5).id, "scc::app/rec.go::ping");
});

test("neighbourhood respects depth and keeps path edges", () => {
  const m = G.buildModel(fixture);
  const id = "app/svc.go::svc.Service.Run";
  const s1 = G.neighbourhood(m, id, { up: 1, down: 1 });
  assert.equal(s1.hop.get(id), 0);
  assert.equal(s1.hop.get("app/main.go::main"), -1);
  assert.equal(s1.hop.get("app/svc.go::svc.Store.Load"), 1);
  assert.equal(s1.hop.has("app/sql.go::svc.SqlStore.Load"), false);
  // main -> helper skips a hop, so it is a hidden side edge.
  assert.equal(s1.hiddenEdges, 1);
  assert.ok(s1.edges.every((e) => s1.hop.get(e.to) - s1.hop.get(e.from) === 1));
  const s2 = G.neighbourhood(m, id, { up: 1, down: 2 });
  assert.equal(s2.hop.get("app/sql.go::svc.SqlStore.Load"), 2);
  // Externals stay one hop out by default.
  assert.equal(s2.hop.has("ext::database/sql.DB.Query"), false);
  assert.equal(s2.hop.get("ext::fmt.Println"), 1);
  const s3 = G.neighbourhood(m, id, { up: 1, down: 3, externalDepth: 3 });
  assert.equal(s3.hop.get("ext::database/sql.DB.Query"), 3);
  const all = G.neighbourhood(m, id, { up: 1, down: 1, allEdges: true });
  assert.equal(all.hiddenEdges, 0);
  assert.equal(all.edges.length, s1.edges.length + 1);
});

test("neighbourhood filters tests and externals", () => {
  const m = G.buildModel(fixture);
  const id = "app/svc.go::svc.Service.Run";
  const s = G.neighbourhood(m, id, {
    up: 1,
    down: 1,
    showTests: false,
    showExternal: false,
  });
  assert.equal(s.hop.has("app/svc_test.go::svc.TestRun"), false);
  assert.equal(s.hop.has("ext::fmt.Println"), false);
});

test("neighbourhood collapses wide fan-out into more stubs", () => {
  const raw = { nodes: [], edges: [], external_boundaries: [] };
  const node = (id, layer) => ({
    id,
    kind: "callable",
    name: id,
    qualified_name: id,
    file: "f.rs",
    start_line: 1,
    end_line: 2,
    topo_layer: layer,
  });
  raw.nodes.push(node("hub", 1));
  for (let i = 0; i < 30; i++) {
    raw.nodes.push(node(`leaf${i}`, 0));
    raw.edges.push({ from: "hub", to: `leaf${i}`, dispatch: "direct" });
  }
  const m = G.buildModel(raw);
  const s = G.neighbourhood(m, "hub", { fanout: 8 });
  assert.equal(s.ids.length, 9);
  assert.equal(s.more.length, 1);
  assert.equal(s.more[0].count, 22);
  const s2 = G.neighbourhood(m, "hub", {
    fanout: 8,
    expanded: new Set([s.more[0].key]),
  });
  assert.equal(s2.ids.length, 31);
  assert.equal(s2.more.length, 0);
  const s3 = G.neighbourhood(m, "hub", { fanout: 100, maxNodes: 12 });
  assert.equal(s3.ids.length, 12);
  assert.equal(s3.truncated, true);
});

test("wholeGraph refuses big graphs and offers hubs", () => {
  const m = G.buildModel(fixture);
  const ok = G.wholeGraph(m, { maxNodes: 50 });
  assert.equal(ok.tooLarge, false);
  assert.equal(ok.ids.length, 7);
  const big = G.wholeGraph(m, { maxNodes: 3 });
  assert.equal(big.tooLarge, true);
  assert.equal(big.hubs[0].id, "app/svc.go::svc.Service.Run");
});

test("search ranks name matches before file matches", () => {
  const m = G.buildModel(fixture);
  const r = G.search(m, "load", 10).map((n) => n.id);
  assert.deepEqual(r.slice(0, 2).sort(), [
    "app/sql.go::svc.SqlStore.Load",
    "app/svc.go::svc.Store.Load",
  ]);
  assert.equal(
    G.search(m, "svc_test", 5)[0].id,
    "app/svc_test.go::svc.TestRun",
  );
  assert.deepEqual(G.search(m, "  ", 5), []);
});

// ------------------------------------------------------------------ layout

function overlaps(a, b) {
  return (
    a.x < b.x + b.w && b.x < a.x + a.w && a.y < b.y + b.h && b.y < a.y + a.h
  );
}

function checkLayout(lay) {
  const boxes = Array.from(lay.nodes.values());
  for (let i = 0; i < boxes.length; i++) {
    for (let j = i + 1; j < boxes.length; j++) {
      assert.ok(!overlaps(boxes[i], boxes[j]), "node boxes overlap");
    }
  }
  for (const e of lay.edges) {
    for (const p of e.points) {
      assert.ok(Number.isFinite(p.x) && Number.isFinite(p.y));
    }
  }
}

test("layout puts callers left of callees without overlaps", () => {
  const m = G.buildModel(fixture);
  const s = G.neighbourhood(m, "app/svc.go::svc.Service.Run", {
    up: 2,
    down: 2,
  });
  const lay = L.layout({
    nodes: s.ids.map((id) => ({
      id,
      layer: m.nodes.get(id).layer,
      w: 160,
      h: 44,
    })),
    edges: s.edges,
  });
  checkLayout(lay);
  for (const e of s.edges) {
    assert.ok(lay.nodes.get(e.from).x < lay.nodes.get(e.to).x, e.key);
  }
  const le = lay.edges.find((e) => e.key === s.edges[0].key);
  const from = lay.nodes.get(le.from);
  assert.equal(le.points[0].x, from.x + from.w);
  assert.match(L.edgePath(le.points), /^M[\d.]+,[\d.]+ /);
});

test("layout routes long edges through dummy points", () => {
  const nodes = [
    { id: "a", layer: 3, w: 100, h: 40 },
    { id: "b", layer: 2, w: 100, h: 40 },
    { id: "c", layer: 1, w: 100, h: 40 },
    { id: "d", layer: 0, w: 100, h: 40 },
  ];
  const edges = [
    { key: "ab", from: "a", to: "b" },
    { key: "bc", from: "b", to: "c" },
    { key: "cd", from: "c", to: "d" },
    { key: "ad", from: "a", to: "d" },
  ];
  const lay = L.layout({ nodes, edges });
  checkLayout(lay);
  assert.equal(lay.columns, 4);
  const ad = lay.edges.find((e) => e.key === "ad");
  assert.equal(ad.points.length, 2 + 2 * 2);
});

test("layout stays fast and overlap-free on a dense random graph", () => {
  let seed = 42;
  const rnd = () => {
    seed = (seed * 16807) % 2147483647;
    return seed / 2147483647;
  };
  const nodes = [];
  for (let i = 0; i < 160; i++) {
    nodes.push({
      id: `n${i}`,
      layer: Math.floor(rnd() * 6),
      w: 100 + rnd() * 120,
      h: rnd() < 0.3 ? 26 : 56,
    });
  }
  const edges = [];
  for (let i = 0; i < 400; i++) {
    const a = nodes[Math.floor(rnd() * nodes.length)];
    const b = nodes[Math.floor(rnd() * nodes.length)];
    if (a.layer > b.layer) {
      edges.push({ key: `e${i}`, from: a.id, to: b.id });
    }
  }
  const t = Date.now();
  const lay = L.layout({ nodes, edges });
  const ms = Date.now() - t;
  checkLayout(lay);
  assert.ok(ms < 1500, `layout took ${ms} ms`);
});

// ------------------------------------------------------------------ tree

test("hierarchy tree lists callers and callees of the focus", () => {
  const m = G.buildModel(fixture);
  const id = "app/svc.go::svc.Service.Run";
  const roots = tree.hierarchyRoots(m, id);
  assert.equal(roots.length, 1);
  assert.equal(tree.hierarchyItem(m, roots[0]).collapsible, "expanded");
  const [callers, callees] = tree.hierarchyChildren(m, roots[0]);
  assert.equal(tree.hierarchyItem(m, callers).description, "2");
  const calleeItems = tree
    .hierarchyChildren(m, callees)
    .map((el) => tree.hierarchyItem(m, el));
  assert.deepEqual(
    calleeItems.map((i) => i.label),
    ["ping ⇄ pong", "svc.helper", "svc.Store.Load", "fmt.Println"],
  );
  const helper = calleeItems.find((i) => i.label === "svc.helper");
  assert.match(helper.description, /possible/);
  const load = calleeItems.find((i) => i.label === "svc.Store.Load");
  assert.equal(load.icon, "symbol-interface");
  assert.equal(load.collapsible, "collapsed");
  const ext = calleeItems.find((i) => i.label === "fmt.Println");
  assert.equal(ext.collapsible, "none");
  assert.equal(ext.open, null);
  const callerEls = tree.hierarchyChildren(m, callers);
  const keys = new Set(callerEls.map((e) => e.key));
  assert.equal(keys.size, callerEls.length);
  // Caller rows open at the call site, not the caller's first line.
  const mainItem = tree.hierarchyItem(m, callerEls[0]);
  assert.deepEqual(mainItem.open, { file: "app/main.go", line: 5 });
  assert.deepEqual(tree.hierarchyRoots(m, "missing"), []);
});

test("unresolved tree groups by file and highlights the focus", () => {
  const m = G.buildModel(fixture);
  const roots = tree.unresolvedRoots(m, "app/svc.go::svc.Service.Run");
  assert.deepEqual(
    roots.map((r) => r.type),
    ["ufocus", "ufile", "ufile"],
  );
  const kids = tree.unresolvedChildren(m, roots[0]);
  const item = tree.unresolvedItem(m, kids[0]);
  assert.equal(item.label, "s.cache.Get()");
  assert.deepEqual(item.open, { file: "app/svc.go", line: 21 });
});

test("lenses count unique callers and callees", () => {
  const m = G.buildModel(fixture);
  const lenses = lensesForFile(m, "app/svc.go");
  const run = lenses.find((l) => l.nodeId === "app/svc.go::svc.Service.Run");
  assert.equal(run.line, 10);
  assert.equal(run.text, "2 callers · 4 callees · 1 unresolved");
  assert.deepEqual(lensesForFile(m, "nope.go"), []);
});

// ------------------------------------------------------------------ html

test("webview HTML has a strict CSP and only nonce'd scripts", () => {
  const html = webviewHtml({
    cspSource: "vscode-resource:",
    nonce: "abc123",
    styleUri: "s.css",
    scriptUris: ["a.js", "b.js"],
  });
  assert.match(html, /default-src 'none'/);
  assert.match(html, /script-src 'nonce-abc123'/);
  assert.doesNotMatch(html, /unsafe-inline|unsafe-eval/);
  assert.doesNotMatch(html, /(src|href)="https?:/);
  const scripts = html.match(/<script[^>]*>/g);
  assert.equal(scripts.length, 2);
  for (const s of scripts) assert.match(s, /nonce="abc123" src="/);
  for (const id of ["search", "canvas", "details", "zoom-fit"]) {
    assert.match(html, new RegExp(`id="${id}"`));
  }
});

// ------------------------------------------------------------------ host

function loadExtension(settings) {
  const stub = createStub(settings);
  const origLoad = Module._load;
  Module._load = function (request, ...rest) {
    if (request === "vscode") return stub.vscode;
    return origLoad.call(this, request, ...rest);
  };
  const file = require.resolve("../extension.js");
  delete require.cache[file];
  try {
    const extension = require(file);
    return { extension, ...stub };
  } finally {
    Module._load = origLoad;
  }
}

function memento(init) {
  const m = new Map(Object.entries(init || {}));
  return {
    get: (k, d) => (m.has(k) ? m.get(k) : d),
    update: (k, v) => {
      m.set(k, v);
      return Promise.resolve();
    },
    keys: () => Array.from(m.keys()),
  };
}

function fakeContext() {
  return {
    subscriptions: [],
    extensionUri: { fsPath: ext, scheme: "file" },
    workspaceState: memento(),
  };
}

test("activate registers exactly the contributed commands", () => {
  const { extension, rec } = loadExtension();
  const ctx = fakeContext();
  extension.activate(ctx);
  const declared = pkg.contributes.commands.map((c) => c.command).sort();
  assert.deepEqual(Array.from(rec.commands.keys()).sort(), declared);
  const views = pkg.contributes.views.uh.map((v) => v.id).sort();
  assert.deepEqual(Array.from(rec.treeViews.keys()).sort(), views);
  assert.ok(rec.serializers.has("uh.callGraph"));
  assert.ok(pkg.activationEvents.includes("onWebviewPanel:uh.callGraph"));
  // Graph lenses and review lenses; one content, decoration, comment and
  // call hierarchy registration each.
  assert.equal(rec.codeLensProviders.length, 2);
  assert.deepEqual(Array.from(rec.contentProviders.keys()), ["uh-review"]);
  assert.equal(rec.decorationProviders.length, 1);
  assert.equal(rec.commentControllers.length, 1);
  assert.equal(rec.callHierarchyProviders.length, 1);
  assert.deepEqual(
    rec.callHierarchyProviders[0].selector.map((s) => s.language).sort(),
    pkg.activationEvents
      .filter((e) => e.startsWith("onLanguage:"))
      .map((e) => e.slice(11))
      .sort(),
  );
  for (const d of ctx.subscriptions) d.dispose();
});

test("package.json menus and keybindings name declared commands", () => {
  const declared = new Set(pkg.contributes.commands.map((c) => c.command));
  for (const [menu, items] of Object.entries(pkg.contributes.menus)) {
    for (const item of items) {
      assert.ok(declared.has(item.command), `${menu}: ${item.command}`);
    }
  }
  for (const kb of pkg.contributes.keybindings) {
    assert.ok(declared.has(kb.command), kb.command);
  }
  const container = pkg.contributes.viewsContainers.activitybar[0];
  assert.ok(fs.existsSync(path.join(ext, container.icon)));
  for (const key of Object.keys(pkg.contributes.configuration.properties)) {
    assert.match(key, /^uh\./);
  }
});

function service(settings) {
  const loaded = loadExtension(settings);
  const ctx = fakeContext();
  const api = loaded.extension.activate(ctx);
  return { ...loaded, ctx, svc: api.service };
}

test("missing binary reports a clear error state", async () => {
  const { svc, rec, vscode } = service({
    path: "/nonexistent/definitely-not-uh",
  });
  vscode.workspace.workspaceFolders = [{ uri: { fsPath: ext } }];
  const ok = await svc.load({ interactive: true });
  assert.equal(ok, false);
  assert.equal(svc.state, "error");
  assert.match(svc.error, /not found/);
  assert.equal(rec.context.get("uh.state"), "error");
  assert.ok(rec.messages.some(([k, m]) => k === "error" && /uh\.path/.test(m)));
  const status = rec.statusItems[0];
  assert.match(status.text, /error/);
});

test("non-zero exit and empty graphs are reported", async () => {
  const sh = "/bin/sh";
  const fail = service({ path: sh, extraArgs: [] });
  fail.vscode.workspace.workspaceFolders = [{ uri: { fsPath: ext } }];
  // `sh graph <root> --json ...` fails: there is no script named graph.
  assert.equal(await fail.svc.load({}), false);
  assert.equal(fail.svc.state, "error");
  assert.match(fail.svc.error, /exited with code/);

  const s = service({});
  s.svc.root = ext;
  s.svc.finish(
    { code: 0, stdout: '{"nodes":[],"edges":[]}', stderr: "" },
    { root: ext, bin: "uh", interactive: false, started: Date.now() },
  );
  assert.equal(s.svc.state, "empty");
  s.svc.finish(
    { code: 0, stdout: "not json", stderr: "" },
    { root: ext, bin: "uh", interactive: false, started: Date.now() },
  );
  assert.equal(s.svc.state, "error");
  assert.match(s.svc.error, /invalid JSON/);
});

test("graph load drives the panel, tree, lenses and commands", async () => {
  const s = service({});
  s.svc.finish(
    { code: 0, stdout: JSON.stringify(fixture), stderr: "" },
    { root: "/repo", bin: "uh", interactive: false, started: Date.now() },
  );
  assert.equal(s.svc.state, "ready");
  assert.match(s.rec.statusItems[0].text, /7 nodes · 9 edges · 2 unresolved/);
  const editor = {
    document: { uri: s.vscode.Uri.file("/repo/app/svc.go"), lineCount: 50 },
    selection: { active: { line: 14 } },
  };
  s.vscode.window.activeTextEditor = editor;
  await s.rec.commands.get("uh.showCallGraphForSymbol")();
  assert.equal(s.svc.focusId, "app/svc.go::svc.helper");
  const panel = s.rec.panels[0];
  assert.equal(panel.viewType, "uh.callGraph");
  assert.match(panel.webview.html, /Content-Security-Policy/);
  panel.receive({ type: "ready" });
  const graphMsg = panel.posted.find((m) => m.type === "graph");
  assert.equal(graphMsg.focusId, "app/svc.go::svc.helper");
  assert.equal(graphMsg.options.up, 1);
  panel.receive({ type: "focusChanged", id: "app/svc.go::svc.Service.Run" });
  assert.equal(s.svc.focusId, "app/svc.go::svc.Service.Run");
  const view = s.rec.treeViews.get("uh.hierarchy");
  assert.equal(view.description, "svc.Service.Run");
  const roots = view.provider.getChildren();
  const item = view.provider.getTreeItem(roots[0]);
  assert.equal(item.iconPath.id, "symbol-method");
  panel.receive({ type: "open", file: "app/sql.go", line: 7 });
  await new Promise((r) => setImmediate(r));
  const opened = s.rec.opened.pop();
  assert.equal(opened.uri.fsPath, path.join("/repo", "app/sql.go"));
  assert.equal(opened.opts.selection.start.line, 6);
  const lenses = s.rec.codeLensProviders[0].provideCodeLenses(editor.document);
  assert.ok(lenses.length >= 3);
  assert.equal(lenses[0].command.command, "uh.focusNode");
  await s.rec.commands.get("uh.focusNode")("app/main.go::main");
  assert.equal(s.svc.focusId, "app/main.go::main");
  assert.ok(panel.posted.some((m) => m.type === "focus"));
  for (const d of s.ctx.subscriptions) d.dispose();
});

// ------------------------------------------------------------------ loads

// A fake `uh` that takes 300 ms, logs start/end to a file next to itself and
// prints a one-node graph named after its last argument (uh.extraArgs), or
// fails when that argument is "fail".
function fakeUh() {
  const dir = fs.mkdtempSync(
    path.join(require("node:os").tmpdir(), "uh-fake-"),
  );
  const bin = path.join(dir, "uh");
  const log = path.join(dir, "log");
  fs.writeFileSync(
    bin,
    `#!/bin/sh
for a; do last="$a"; done
echo "start $last $$" >> '${log}'
sleep 0.3
if [ "$last" = fail ]; then echo "error: asked to fail" >&2; exit 3; fi
printf '{"nodes":[{"id":"a.go::%s","name":"%s","file":"a.go","start_line":1,"end_line":2}],"edges":[]}' "$last" "$last"
echo "end $last" >> '${log}'
`,
  );
  fs.chmodSync(bin, 0o755);
  const lines = () =>
    fs.existsSync(log) ? fs.readFileSync(log, "utf8").trim().split("\n") : [];
  const cleanup = () => fs.rmSync(dir, { recursive: true, force: true });
  return { bin, lines, cleanup };
}

function loadService(fake, extra) {
  const s = service(
    Object.assign({ path: fake.bin, extraArgs: ["v1"] }, extra),
  );
  s.vscode.workspace.workspaceFolders = [{ uri: { fsPath: ext } }];
  return s;
}

// Waits until the fake uh has started `n` times (first exec of a new script
// can be slow while macOS scans it).
async function started(fake, n) {
  for (let i = 0; i < 300; i++) {
    if (fake.lines().filter((l) => l.startsWith("start")).length >= n) return;
    await new Promise((r) => setTimeout(r, 10));
  }
  throw new Error(`fake uh did not start ${n} time(s)`);
}

const onlyNode = (svc) => Array.from(svc.model.nodes.keys()).join(",");
// What the status bar shows ("" when hidden).
const statusText = (s) =>
  s.rec.statusItems[0].visible ? s.rec.statusItems[0].text : "";

test("two refreshes in quick succession share one uh run", async () => {
  const fake = fakeUh();
  try {
    const s = loadService(fake);
    const a = s.svc.load({ interactive: true });
    const b = s.svc.load({});
    assert.equal(a, b);
    assert.deepEqual(await Promise.all([a, b]), [true, true]);
    assert.equal(s.svc.state, "ready");
    assert.equal(fake.lines().filter((l) => l.startsWith("start")).length, 1);
    assert.doesNotMatch(statusText(s), /building/);
    // A later refresh is a new run.
    assert.equal(await s.svc.load({}), true);
    assert.equal(fake.lines().filter((l) => l.startsWith("start")).length, 2);
    for (const d of s.ctx.subscriptions) d.dispose();
  } finally {
    fake.cleanup();
  }
});

test("a settings change mid-load reruns once with the latest settings", async () => {
  const fake = fakeUh();
  try {
    const s = loadService(fake);
    const first = s.svc.load({ interactive: true });
    await started(fake, 1);
    // Two changes while v1 runs: the settings listener reloads each time.
    await s.vscode.workspace.getConfiguration("uh").update("extraArgs", ["v2"]);
    await s.vscode.workspace.getConfiguration("uh").update("extraArgs", ["v3"]);
    const late = s.svc.load({});
    assert.equal(await first, true);
    assert.equal(await late, true);
    assert.equal(onlyNode(s.svc), "a.go::v3");
    const log = fake.lines();
    // v1 was killed (no "end v1"), v3 ran once, v2 never started.
    assert.deepEqual(
      log.map((l) => l.split(" ").slice(0, 2).join(" ")),
      ["start v1", "start v3", "end v3"],
    );
    assert.equal(s.svc.state, "ready");
    assert.doesNotMatch(statusText(s), /building/);
    for (const d of s.ctx.subscriptions) d.dispose();
  } finally {
    fake.cleanup();
  }
});

test("a load that fails while another is queued reports the final outcome", async () => {
  const fake = fakeUh();
  try {
    // The rerun fails: every caller sees the failure.
    const s = loadService(fake);
    const first = s.svc.load({});
    await started(fake, 1);
    await s.vscode.workspace
      .getConfiguration("uh")
      .update("extraArgs", ["fail"]);
    const second = s.svc.load({ interactive: true });
    assert.deepEqual(await Promise.all([first, second]), [false, false]);
    assert.equal(s.svc.state, "error");
    assert.match(s.svc.error, /exited with code 3: error: asked to fail/);
    assert.ok(s.rec.messages.some(([k]) => k === "error"));
    assert.match(statusText(s), /error/);

    // The running load would fail but a newer request is queued: the
    // failure is dropped and the newer settings win.
    const t = loadService(fake, { extraArgs: ["fail"] });
    const before = fake.lines().filter((l) => l.startsWith("start")).length;
    const bad = t.svc.load({});
    await started(fake, before + 1);
    await t.vscode.workspace.getConfiguration("uh").update("extraArgs", ["ok"]);
    assert.equal(await bad, true);
    assert.equal(onlyNode(t.svc), "a.go::ok");
    assert.equal(t.svc.error, null);
    for (const x of [s, t]) for (const d of x.ctx.subscriptions) d.dispose();
  } finally {
    fake.cleanup();
  }
});

test("a restored panel comes back on the last focus", async () => {
  const fake = fakeUh();
  try {
    // First session: focus a symbol; the extension remembers it.
    const a = loadService(fake);
    assert.equal(await a.svc.load({}), true);
    a.svc.setFocus("a.go::v1", "command");
    const saved = a.ctx.workspaceState;
    for (const d of a.ctx.subscriptions) d.dispose();

    // Next session restores the panel with no webview state (VS Code for
    // the Web can lose it): the remembered focus is used.
    const b = loadExtension({ path: fake.bin, extraArgs: ["v1"] });
    b.vscode.workspace.workspaceFolders = [{ uri: { fsPath: ext } }];
    const ctx = Object.assign(fakeContext(), { workspaceState: saved });
    b.extension.activate(ctx);
    const panel = b.vscode.window.createWebviewPanel("uh.callGraph");
    await b.rec.serializers
      .get("uh.callGraph")
      .deserializeWebviewPanel(panel, undefined);
    panel.receive({ type: "ready" });
    // The first graph sent already carries the focus (no whole-graph flash).
    const graph = panel.posted.find((m) => m.type === "graph");
    assert.ok(graph, "graph posted");
    assert.equal(graph.focusId, "a.go::v1");

    // Saved webview state wins; a remembered id no longer in the graph is
    // ignored.
    saved.update("uh.lastFocus", "a.go::other");
    const c = loadExtension({ path: fake.bin, extraArgs: ["v1"] });
    c.vscode.workspace.workspaceFolders = [{ uri: { fsPath: ext } }];
    c.extension.activate(
      Object.assign(fakeContext(), { workspaceState: saved }),
    );
    const p2 = c.vscode.window.createWebviewPanel("uh.callGraph");
    await c.rec.serializers
      .get("uh.callGraph")
      .deserializeWebviewPanel(p2, { focusId: "a.go::v1" });
    p2.receive({ type: "ready" });
    assert.equal(
      p2.posted.filter((m) => m.type === "graph").pop().focusId,
      "a.go::v1",
    );
    for (const d of ctx.subscriptions) d.dispose();
  } finally {
    fake.cleanup();
  }
});

test("cancel and dispose during a load kill the child and settle", async () => {
  const fake = fakeUh();
  try {
    const s = loadService(fake);
    const p = s.svc.load({ interactive: true });
    await started(fake, 1);
    s.rec.progress.pop().cancel();
    assert.equal(await p, false);
    assert.equal(s.svc.state, "idle");
    assert.doesNotMatch(statusText(s), /building/);

    const d = loadService(fake);
    const q = d.svc.load({});
    await started(fake, 2);
    for (const x of d.ctx.subscriptions) x.dispose();
    assert.equal(await q, false);
    await new Promise((r) => setTimeout(r, 400));
    // Neither killed run got to the end.
    assert.equal(fake.lines().filter((l) => l.startsWith("end")).length, 0);
    assert.equal(fake.lines().filter((l) => l.startsWith("start")).length, 2);
    for (const x of s.ctx.subscriptions) x.dispose();
  } finally {
    fake.cleanup();
  }
});

if (process.env.UH_BIN) {
  test("real uh binary through the host runner", async () => {
    const s = service({ path: process.env.UH_BIN });
    const demo = path.resolve(ext, "../../examples/demo");
    s.vscode.workspace.workspaceFolders = [{ uri: { fsPath: demo } }];
    const t = Date.now();
    assert.equal(await s.svc.load({}), true);
    assert.equal(s.svc.state, "ready");
    assert.ok(s.svc.model.stats.nodes > 50);
    console.log(
      `    uh graph examples/demo: ${s.svc.model.stats.nodes} nodes in ${Date.now() - t} ms`,
    );
  });
}

if (process.env.UH_GRAPH_JSON) {
  test("large graph: parse, model, neighbourhoods and layout", () => {
    let t = Date.now();
    const raw = JSON.parse(fs.readFileSync(process.env.UH_GRAPH_JSON, "utf8"));
    const parse = Date.now() - t;
    t = Date.now();
    const m = G.buildModel(raw);
    const build = Date.now() - t;
    const ids = Array.from(m.nodes.values())
      .filter((n) => !n.external)
      .map((n) => n.id);
    let worst = 0;
    let worstNodes = 0;
    let total = 0;
    const sample = ids.filter((_, i) => i % Math.ceil(ids.length / 300) === 0);
    for (const id of sample.concat(G.hubs(m, 10).map((h) => h.id))) {
      const t0 = Date.now();
      const s = G.neighbourhood(m, id, {});
      const nodes = s.ids
        .map((i) => ({ id: i, layer: -s.hop.get(i), w: 180, h: 56 }))
        .concat(
          s.more.map((mo) => ({
            id: mo.id,
            layer: -s.hop.get(mo.parent) - mo.dir,
            w: 120,
            h: 26,
          })),
        );
      const lay = L.layout({ nodes, edges: s.edges });
      const ms = Date.now() - t0;
      total += ms;
      if (ms > worst) worst = ms;
      worstNodes = Math.max(worstNodes, s.ids.length);
      checkLayout(lay);
    }
    // Worst case the UI allows short of expanding by hand: the busiest hub,
    // three hops each way, wide fan-out, every side edge drawn.
    t = Date.now();
    const hub = G.hubs(m, 1)[0].id;
    const big = G.neighbourhood(m, hub, {
      up: 3,
      down: 3,
      fanout: 30,
      allEdges: true,
    });
    L.layout({
      nodes: big.ids.map((i) => ({
        id: i,
        layer: -big.hop.get(i),
        w: 200,
        h: 56,
      })),
      edges: big.edges,
    });
    const busy = Date.now() - t;
    const whole = G.wholeGraph(m, {});
    let wholeText = "too large, picker instead";
    if (!whole.tooLarge) {
      t = Date.now();
      const lay = L.layoutPacked(
        {
          nodes: whole.ids.map((i) => ({
            id: i,
            layer: m.nodes.get(i).layer,
            w: 200,
            h: 56,
          })),
          edges: whole.edges,
        },
        { colGap: 48 },
        1.5,
      );
      checkLayout(lay);
      wholeText = `${whole.ids.length} nodes in ${lay.parts || 1} parts laid out in ${Date.now() - t} ms`;
    }
    console.log(
      `    ${m.stats.nodes} nodes / ${m.stats.edges} edges: parse ${parse} ms, ` +
        `model ${build} ms; ${sample.length + 10} focus views: avg ` +
        `${(total / (sample.length + 10)).toFixed(1)} ms, worst ${worst} ms, ` +
        `max ${worstNodes} nodes; busiest hub 3/3 hops: ${big.ids.length} ` +
        `nodes, ${big.edges.length} edges in ${busy} ms; whole graph: ${wholeText}`,
    );
    assert.equal(whole.tooLarge, m.stats.nodes > 400);
    assert.ok(worstNodes <= 160);
    assert.ok(big.ids.length <= 160);
  });
}

// ------------------------------------------------------------------ review

require("./review-tests").register(test, { loadExtension, fakeContext, pkg });

(async () => {
  let failed = 0;
  for (const t of tests) {
    try {
      await t.fn();
      console.log(`ok   ${t.name}`);
    } catch (err) {
      failed++;
      console.log(`FAIL ${t.name}\n${err.stack}`);
    }
  }
  console.log(`\n${tests.length - failed}/${tests.length} passed`);
  process.exit(failed ? 1 : 0);
})();
