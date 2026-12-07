// Call Graph webview. Talks to the host only through acquireVsCodeApi()
// messages, so it also runs in a plain page with a stub (see render/).
(() => {
  const G = window.UhGraphModel;
  const L = window.UhLayout;
  const vscode = acquireVsCodeApi();
  const SVG_NS = "http://www.w3.org/2000/svg";

  // Script errors, rejected promises and CSP violations go to the host's
  // "uh" output channel: the webview's own console is not visible to users.
  const reportError = (kind, text) => {
    try {
      vscode.postMessage({ type: "webviewError", kind, text: String(text) });
    } catch (_err) {
      // The host is gone; nothing to report to.
    }
  };
  window.addEventListener("error", (ev) => {
    const where = ev.filename ? ` (${ev.filename}:${ev.lineno})` : "";
    reportError("error", `${ev.message}${where}`);
  });
  window.addEventListener("unhandledrejection", (ev) => {
    const r = ev.reason;
    reportError("rejection", (r && r.stack) || r);
  });
  document.addEventListener("securitypolicyviolation", (ev) => {
    reportError(
      "csp",
      `${ev.violatedDirective} blocked ${ev.blockedURI || "inline"}`,
    );
  });

  const NODE_H = 42;
  const NODE_H_OWNER = 56;
  const EXT_H = 26;
  const MORE_H = 26;
  const MIN_W = 110;
  const MAX_W = 230;
  const MAX_W_GROUP = 380;
  const MAX_W_FILE = 190;
  const MAX_W_FILE_GROUP = 260;
  const MAX_EXT_W = 200;
  const PAD_X = 12;

  const saved = vscode.getState() || {};
  const state = {
    model: null,
    root: "",
    mode: saved.mode || "focus",
    // File scope: the callables of one file (see G.fileScope). Set by the
    // host; the model then usually comes from a review payload.
    file: null,
    focusId: saved.focusId || null,
    selectedId: null,
    selectedEdge: null,
    hoverId: null,
    cursorId: null,
    up: saved.up === undefined ? 1 : saved.up,
    down: saved.down === undefined ? 2 : saved.down,
    showExternal: saved.showExternal !== false,
    showTests: saved.showTests !== false,
    allEdges: Boolean(saved.allEdges),
    columns: saved.columns || "hops",
    // Details strip: user-set height in px (null: CSS default) and collapsed.
    detailsH: typeof saved.detailsH === "number" ? saved.detailsH : null,
    detailsCollapsed: Boolean(saved.detailsCollapsed),
    membersOpen: new Set(), // groups whose full member list is shown
    memberFilter: "",
    fitted: false, // the view is the fit, so it refits when the stage resizes
    expanded: new Set(),
    history: [],
    maxNodes: 160,
    fanout: 10,
    allMaxNodes: 400,
    view: { x: 0, y: 0, k: 1 },
    sub: null,
    lay: null,
    els: new Map(),
    edgeEls: [],
    results: [],
    resultIndex: 0,
    depthTouched: saved.up !== undefined,
  };

  const $ = (id) => document.getElementById(id);
  const app = $("app");
  const svg = $("canvas");
  const viewport = $("viewport");
  const edgesG = $("edges");
  const nodesG = $("nodes");
  const stage = $("stage");
  const hover = $("hover");
  const details = $("details");
  const message = $("message");
  const searchInput = $("search");
  const resultsList = $("results");

  // ---------------------------------------------------------------- text

  const measureCtx = document.createElement("canvas").getContext("2d");
  let monoFont = "12px monospace";
  let monoSmall = "11px monospace";
  let uiFont = "11px sans-serif";
  function readFonts() {
    const cs = getComputedStyle(document.body);
    const mono =
      cs.getPropertyValue("--vscode-editor-font-family").trim() ||
      "Menlo, Consolas, monospace";
    const ui =
      cs.getPropertyValue("--vscode-font-family").trim() ||
      "system-ui, sans-serif";
    monoFont = `12px ${mono}`;
    monoSmall = `11px ${mono}`;
    uiFont = `11px ${ui}`;
  }
  function measure(text, font, bold) {
    measureCtx.font = bold ? `600 ${font}` : font;
    return measureCtx.measureText(text).width;
  }
  function ellipsize(text, font, max, bold) {
    if (measure(text, font, bold) <= max) return text;
    let lo = 0;
    let hi = text.length;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (measure(`${text.slice(0, mid)}…`, font, bold) <= max) {
        lo = mid;
      } else hi = mid - 1;
    }
    return `${text.slice(0, lo)}…`;
  }
  // Owners shorten from the left: the end (`Processor`) says more.
  function ellipsizeLeft(text, font, max) {
    if (measure(text, font) <= max) return text;
    let o = text;
    while (o.length > 1 && measure(`…${o}`, font) > max) o = o.slice(1);
    return `…${o}`;
  }

  // ---------------------------------------------------------------- utils

  function el(tag, attrs, parent) {
    const e = document.createElementNS(SVG_NS, tag);
    for (const k in attrs) e.setAttribute(k, attrs[k]);
    if (parent) parent.appendChild(e);
    return e;
  }
  function h(tag, cls, text) {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (text !== undefined) e.textContent = text;
    return e;
  }
  function persist() {
    vscode.setState({
      // The file scope comes from the host each time; do not restore into it.
      mode: state.mode === "file" ? "focus" : state.mode,
      focusId: state.focusId,
      up: state.up,
      down: state.down,
      showExternal: state.showExternal,
      showTests: state.showTests,
      allEdges: state.allEdges,
      columns: state.columns,
      detailsH: state.detailsH,
      detailsCollapsed: state.detailsCollapsed,
    });
  }
  const STATUS_WORD = {
    added: "added",
    modified: "changed",
    removed: "removed",
    moved: "moved",
  };
  function badgeFor(n) {
    if (STATUS_WORD[n.status]) return STATUS_WORD[n.status];
    if (n.kind === "declaration") return "decl";
    if (n.kind === "recursive_group") return `↻${n.members.length}`;
    if (n.isInitializer) return "init";
    if (n.isTest) return "test";
    return "";
  }
  function kindText(n) {
    if (n.external) return `external · ${n.extKind}`;
    if (n.kind === "recursive_group") {
      return `recursive group · ${n.members.length} members`;
    }
    if (n.kind === "declaration") return "declaration (no body)";
    if (n.isInitializer) return "initializer (module or class init code)";
    return n.isTest ? "test callable" : "callable";
  }
  function dispatchText(e) {
    const parts = [e.dispatch.replace(/_/g, " ")];
    if (e.possible) parts.push(`possible (${e.reason || "uncertain"})`);
    return parts.join(" · ");
  }
  function plural(n, word) {
    return `${n.toLocaleString("en-US")} ${word}${n === 1 ? "" : "s"}`;
  }
  // `pkg.Type.method` -> `Type.method`: enough to tell members apart.
  function ownerless(q) {
    const parts = q.split(".");
    return parts.length > 2 ? parts.slice(-2).join(".") : q;
  }
  function uniqueCount(list, pick) {
    return new Set(list.map(pick)).size;
  }

  // ---------------------------------------------------------------- model

  function setGraph(msg) {
    readFonts();
    const t = performance.now();
    state.model = G.buildModel(msg.graph);
    state.modelMs = Math.round(performance.now() - t);
    state.root = msg.root || "";
    if (msg.options) {
      for (const k of ["maxNodes", "fanout", "allMaxNodes"]) {
        if (msg.options[k]) state[k] = msg.options[k];
      }
      // Default depths from settings apply until the user changes them.
      if (!state.depthTouched) {
        if (msg.options.up !== undefined) state.up = msg.options.up;
        if (msg.options.down !== undefined) state.down = msg.options.down;
      }
    }
    state.expanded.clear();
    const m = state.model;
    state.file = (msg.scope && msg.scope.file) || null;
    if (state.file) state.mode = "file";
    else if (state.mode === "file") state.mode = "focus";
    if (msg.focusId && m.nodes.has(msg.focusId) && !state.file) {
      state.focusId = msg.focusId;
      state.mode = "focus";
    } else if (!state.focusId || !m.nodes.has(state.focusId)) {
      state.focusId = null;
    }
    if (state.selectedId && !m.nodes.has(state.selectedId)) {
      state.selectedId = null;
    }
    if (!state.focusId && state.mode !== "gaps" && state.mode !== "file") {
      const all = G.wholeGraph(m, wholeOpts());
      state.mode = all.tooLarge ? "focus" : "all";
    }
    if (state.file) {
      const sel = msg.scope.select;
      state.selectedId = sel && m.nodes.has(sel) ? sel : null;
    } else if (!state.selectedId) state.selectedId = state.focusId;
    renderLegend();
    app.dataset.state = m.nodes.size ? "ready" : "empty";
    render(true);
  }

  // The whole-graph view leaves boundaries out: hundreds of library leaves
  // in one column would bury the workspace's own structure.
  function wholeOpts() {
    return {
      maxNodes: state.allMaxNodes,
      showExternal: false,
      showTests: state.showTests,
    };
  }

  function setFocus(id, opts) {
    const m = state.model;
    if (!m || !m.nodes.has(id)) return;
    const n = m.nodes.get(id);
    if (n.external) {
      select(id);
      return;
    }
    if (state.focusId && state.focusId !== id) {
      state.history = state.history.filter((h) => h !== state.focusId);
      state.history.push(state.focusId);
      if (state.history.length > 6) state.history.shift();
    }
    state.focusId = id;
    state.selectedId = id;
    state.selectedEdge = null;
    state.mode = "focus";
    state.expanded.clear();
    persist();
    render(true);
    if (!opts || opts.notify !== false) {
      vscode.postMessage({ type: "focusChanged", id });
    }
  }

  function select(id, opts) {
    state.selectedId = id;
    state.selectedEdge = null;
    applyClasses();
    renderDetails();
    const n = state.model.nodes.get(id);
    if (n && !n.external && opts && opts.reveal) {
      vscode.postMessage({
        type: "open",
        id: n.id,
        file: n.file,
        line: n.startLine,
        preserveFocus: true,
      });
    }
    if (opts && opts.focusEl) {
      const g = state.els.get(id);
      if (g) g.focus({ preventScroll: true });
      ensureVisible(id);
    }
  }

  // ---------------------------------------------------------------- render

  function computeSub() {
    const m = state.model;
    if (state.mode === "file") {
      return G.fileScope(m, state.file, {
        showExternal: state.showExternal,
        showTests: state.showTests,
        expanded: state.expanded,
      });
    }
    if (state.mode === "all") {
      const all = G.wholeGraph(m, wholeOpts());
      if (!all.tooLarge) return all;
      return { tooLarge: true, count: all.count, hubs: all.hubs };
    }
    if (!state.focusId) {
      return { pick: true, hubs: G.hubs(m, 24) };
    }
    return G.neighbourhood(m, state.focusId, {
      up: state.up,
      down: state.down,
      fanout: state.fanout,
      maxNodes: state.maxNodes,
      showExternal: state.showExternal,
      showTests: state.showTests,
      allEdges: state.allEdges,
      expanded: state.expanded,
    });
  }

  function nodeBox(n) {
    if (n.external) {
      const fit = ellipsize(n.label, monoFont, MAX_EXT_W - 2 * PAD_X);
      const w = Math.max(96, measure(fit, monoFont) + 2 * PAD_X);
      return { w: Math.min(MAX_EXT_W, Math.ceil(w)), h: EXT_H };
    }
    const nameW = measure(n.name, monoFont, true);
    const ownerW = n.owner ? measure(n.owner, monoSmall) : 0;
    const badge = badgeFor(n);
    const badgeW = badge ? measure(badge, uiFont) + 14 : 0;
    const locW = measure(G.location(n), uiFont) + badgeW;
    const w = Math.max(MIN_W, nameW, ownerW, locW) + 2 * PAD_X + 4;
    // A group's name lists its members: give it room for two of them. A
    // file graph sits beside a diff: narrower boxes keep it readable there.
    const cap =
      n.kind === "recursive_group"
        ? state.mode === "file"
          ? MAX_W_FILE_GROUP
          : MAX_W_GROUP
        : state.mode === "file"
          ? MAX_W_FILE
          : MAX_W;
    return {
      w: Math.min(cap, Math.ceil(w)),
      h: n.owner ? NODE_H_OWNER : NODE_H,
    };
  }

  // Tells the host what was drawn: the panel title, the status tooltip and
  // the integration test read it.
  function cssLoaded() {
    return (
      getComputedStyle(document.documentElement)
        .getPropertyValue("--uh-css")
        .trim() === "1"
    );
  }
  function postRendered(view, extra) {
    app.dataset.view = view;
    const m = state.model;
    const f = m && state.focusId ? m.nodes.get(state.focusId) : null;
    vscode.postMessage(
      Object.assign(
        {
          type: "rendered",
          view,
          mode: state.mode,
          file: state.mode === "file" ? state.file : null,
          focusId: state.mode === "focus" && f ? f.id : null,
          focusLabel: state.mode === "focus" && f ? f.label : null,
          totalNodes: m ? m.stats.nodes : 0,
          totalExternals: m ? m.stats.externals : 0,
          totalEdges: m ? m.stats.edges : 0,
          nodes: 0,
          edges: 0,
          more: 0,
          modelMs: state.modelMs || 0,
          cssLoaded: cssLoaded(),
          theme: document.body.className,
        },
        extra || {},
      ),
    );
  }

  function render(refit) {
    const m = state.model;
    hideHover();
    if (!m) return;
    const t0 = performance.now();
    updateToolbar();
    nodesG.textContent = "";
    edgesG.textContent = "";
    state.els.clear();
    state.edgeEls = [];
    if (state.mode === "gaps") {
      state.sub = null;
      state.lay = null;
      const rows = showGaps();
      renderCrumbs();
      renderDetails();
      postRendered("gaps", { rows, ms: Math.round(performance.now() - t0) });
      return;
    }
    const sub = computeSub();
    state.sub = sub;
    if (state.mode === "file" && !sub.ids.length) {
      state.lay = null;
      svg.style.display = "none";
      message.hidden = false;
      message.textContent = "";
      message.appendChild(h("h2", "", `No functions in ${state.file}`));
      message.appendChild(
        h("p", "muted", "uh found no callables declared in this file."),
      );
      renderCrumbs();
      renderDetails();
      postRendered("graph", { ms: Math.round(performance.now() - t0) });
      return;
    }
    if (sub.tooLarge || sub.pick) {
      state.lay = null;
      showPicker(sub);
      renderCrumbs();
      renderDetails();
      postRendered("picker", {
        tooLarge: Boolean(sub.tooLarge),
        rows: sub.hubs.length,
        ms: Math.round(performance.now() - t0),
      });
      return;
    }
    message.hidden = true;
    svg.style.display = "";

    const lnodes = [];
    const rank = new Map();
    const order = sub.ids.slice().sort((a, b) => {
      const na = m.nodes.get(a);
      const nb = m.nodes.get(b);
      return (
        // A file graph leads with what changed.
        (state.mode === "file"
          ? Number(G.isChanged(nb)) - Number(G.isChanged(na))
          : 0) ||
        Number(na.external) - Number(nb.external) ||
        na.file.localeCompare(nb.file) ||
        na.startLine - nb.startLine ||
        na.label.localeCompare(nb.label)
      );
    });
    order.forEach((id, i) => {
      rank.set(id, i);
    });
    const byHop = state.mode === "focus" && state.columns === "hops";
    const colKey = (id) =>
      sub.layerOf
        ? sub.layerOf.get(id)
        : byHop
          ? -sub.hop.get(id)
          : m.nodes.get(id).layer;
    for (const id of sub.ids) {
      const n = m.nodes.get(id);
      const box = nodeBox(n);
      lnodes.push({
        id,
        layer: colKey(id),
        w: box.w,
        h: box.h,
        rank: rank.get(id),
      });
    }
    const ledges = sub.edges.map((e) => ({
      key: e.key,
      from: e.from,
      to: e.to,
    }));
    for (const mo of sub.more) {
      lnodes.push({
        id: mo.id,
        layer: mo.layer === undefined ? colKey(mo.parent) - mo.dir : mo.layer,
        w: Math.ceil(measure(moreText(mo), uiFont) + 2 * PAD_X),
        h: MORE_H,
        rank: 1e6,
      });
      for (const parent of mo.parents || [mo.parent]) {
        ledges.push(
          mo.dir < 0
            ? { key: `${mo.id}>${parent}`, from: mo.id, to: parent }
            : { key: `${mo.id}<${parent}`, from: parent, to: mo.id },
        );
      }
    }
    splitTallColumns(lnodes);
    const t1 = performance.now();
    const packed = state.mode === "all" || state.mode === "file";
    const gaps =
      state.mode === "file"
        ? {
            colGap: 36,
            padding: 18,
            byRank: true,
            // Unconnected parts side by side, as many as the panel holds.
            targetWidth: Math.max(
              320,
              stage.getBoundingClientRect().width - 2 * FIT_PAD,
            ),
          }
        : { colGap: 48 };
    const lay = packed
      ? L.layoutPacked({ nodes: lnodes, edges: ledges }, gaps, aspect())
      : L.layout({ nodes: lnodes, edges: ledges }, gaps);
    const layoutMs = performance.now() - t1;
    state.lay = lay;

    const edgeByKey = new Map(sub.edges.map((e) => [e.key, e]));
    for (const le of lay.edges) {
      const e = edgeByKey.get(le.key);
      const d = le.same ? L.sameColumnPath(le.points) : L.edgePath(le.points);
      const cls = e
        ? `edge d-${e.dispatch}${e.possible ? " possible" : ""}`
        : "edge more-edge";
      const g = el("g", { class: "edge-g" }, edgesG);
      const marker = e ? markerFor(e) : "m-more";
      const path = el("path", { d, class: cls }, g);
      path.setAttribute("marker-end", `url(#${marker})`);
      if (e) {
        const hit = el("path", { d, class: "edge-hit" }, g);
        hit.addEventListener("mouseenter", (ev) => showEdgeHover(e, ev));
        hit.addEventListener("mousemove", moveHover);
        hit.addEventListener("mouseleave", hideHover);
        hit.addEventListener("click", (ev) => {
          ev.stopPropagation();
          clickEdge(e);
        });
      }
      state.edgeEls.push({ e, from: le.from, to: le.to, path, g, marker });
    }

    for (const ln of lnodes) {
      const box = lay.nodes.get(ln.id);
      if (!box) continue;
      const mo = sub.more.find((x) => x.id === ln.id);
      if (mo) drawMore(mo, box);
      else drawNode(m.nodes.get(ln.id), box);
    }
    // Column captions only make sense for one set of columns.
    if (!lay.parts && state.mode !== "file") {
      drawLayerLabels(lnodes, lay, byHop);
    }
    applyClasses();
    renderCrumbs();
    renderDetails();
    if (refit) fit();
    else applyView();
    postRendered("graph", {
      nodes: sub.ids.length,
      edges: sub.edges.length,
      more: sub.more.length,
      ms: Math.round(performance.now() - t0),
      layoutMs: Math.round(layoutMs),
      parts: lay.parts || 1,
      inFile: sub.total,
      changed: sub.changed,
      // What the fitted drawing needs, for "does it fit the panel" checks.
      drawnWidth: Math.round(lay.width * state.view.k),
      stageWidth: Math.round(stage.getBoundingClientRect().width),
      zoom: Math.round(state.view.k * 100) / 100,
    });
  }

  function moreText(mo) {
    return (
      mo.label || `+${mo.count} more ${mo.dir < 0 ? "callers" : "callees"}`
    );
  }

  // A column taller than the view is wide (all leaves of a big graph sit in
  // topo layer 0) wraps into side-by-side sub-columns, so the drawing keeps
  // roughly the panel's aspect ratio instead of becoming a thin strip.
  function aspect() {
    const r = stage.getBoundingClientRect();
    return Math.max(0.5, (r.width || 800) / (r.height || 600));
  }

  function splitTallColumns(lnodes) {
    const perCol = Math.max(
      12,
      Math.ceil(Math.sqrt((lnodes.length * (MAX_W + 48)) / (56 * aspect()))),
    );
    const byLayer = new Map();
    for (const ln of lnodes) {
      ln.base = ln.layer;
      ln.chunk = 0;
      if (!byLayer.has(ln.layer)) byLayer.set(ln.layer, []);
      byLayer.get(ln.layer).push(ln);
    }
    for (const [layer, list] of byLayer) {
      if (list.length <= perCol) continue;
      const chunks = Math.ceil(list.length / perCol);
      const size = Math.ceil(list.length / chunks);
      list.sort((a, b) => a.rank - b.rank);
      list.forEach((ln, i) => {
        ln.chunk = Math.floor(i / size);
        // Still between this layer and the next one to the right.
        ln.layer = layer - ln.chunk / chunks;
      });
    }
  }

  function columnTitle(key, byHop) {
    if (!byHop) return `L${key}`;
    const hop = -key;
    if (hop === 0) return "focus";
    const side = hop < 0 ? "callers" : "callees";
    return Math.abs(hop) === 1 ? side : `${side} · ${Math.abs(hop)}`;
  }

  function drawLayerLabels(lnodes, lay, byHop) {
    // One caption above the top node of each column.
    const seen = new Map();
    for (const ln of lnodes) {
      const box = lay.nodes.get(ln.id);
      if (!box) continue;
      if (ln.chunk) continue; // wrapped part of a column: no caption
      const cur = seen.get(box.col);
      if (!cur || box.y < cur.y) {
        seen.set(box.col, { x: box.x, y: box.y, layer: ln.base });
      }
    }
    for (const { x, y, layer } of seen.values()) {
      const t = el("text", { x, y: y - 8, class: "layer-label" }, nodesG);
      t.textContent = columnTitle(layer, byHop);
    }
  }

  function drawNode(n, box) {
    const classes = ["node", `k-${n.kind}`];
    if (n.isTest) classes.push("test");
    if (STATUS_WORD[n.status]) classes.push(`st-${n.status}`);
    const sub = state.sub;
    if (sub && sub.inFile && !sub.inFile.has(n.id)) classes.push("outside");
    const g = el(
      "g",
      {
        class: classes.join(" "),
        transform: `translate(${box.x},${box.y})`,
        tabindex: "0",
        role: "button",
        "aria-label": `${n.label}, ${kindText(n)}${
          n.external ? "" : `, ${G.location(n)}`
        }`,
      },
      nodesG,
    );
    g.dataset.id = n.id;
    el("rect", { class: "box", width: box.w, height: box.h, rx: 4 }, g);
    if (n.external) {
      const t = el("text", { x: PAD_X, y: box.h / 2 + 4, class: "ext" }, g);
      t.textContent = ellipsize(n.label, monoFont, box.w - 2 * PAD_X);
    } else {
      el(
        "rect",
        { class: "accent", width: 3, height: box.h - 8, x: 3, y: 4, rx: 1.5 },
        g,
      );
      const badge = badgeFor(n);
      const badgeW = badge ? measure(badge, uiFont) + 10 : 0;
      const inner = box.w - 2 * PAD_X;
      let y = 18;
      if (n.owner) {
        const o = el("text", { x: PAD_X, y: 16, class: "owner" }, g);
        o.textContent = ellipsizeLeft(n.owner, monoSmall, inner);
        y = 31;
      }
      const nm = el("text", { x: PAD_X, y, class: "name fn" }, g);
      nm.textContent = ellipsize(n.name, monoFont, inner, true);
      const locY = y + 15;
      const loc = el("text", { x: PAD_X, y: locY, class: "loc" }, g);
      loc.textContent = ellipsize(
        G.location(n),
        uiFont,
        box.w - 2 * PAD_X - badgeW - 4,
      );
      if (badge) {
        const bx = box.w - PAD_X - badgeW + 4;
        el(
          "rect",
          {
            class: "badge",
            x: bx,
            y: locY - 10.5,
            width: badgeW,
            height: 14,
            rx: 7,
          },
          g,
        );
        const bt = el(
          "text",
          { x: bx + badgeW / 2, y: locY, class: "badge-t" },
          g,
        );
        bt.textContent = badge;
      }
    }
    g.addEventListener("click", (ev) => {
      ev.stopPropagation();
      select(n.id, { reveal: true });
    });
    g.addEventListener("dblclick", (ev) => {
      ev.stopPropagation();
      setFocus(n.id);
    });
    g.addEventListener("mouseenter", (ev) => {
      state.hoverId = n.id;
      applyClasses();
      showNodeHover(n, ev);
    });
    g.addEventListener("mousemove", moveHover);
    g.addEventListener("mouseleave", () => {
      state.hoverId = null;
      applyClasses();
      hideHover();
    });
    g.addEventListener("focus", () => {
      if (state.selectedId !== n.id) select(n.id);
    });
    state.els.set(n.id, g);
  }

  function drawMore(mo, box) {
    const g = el(
      "g",
      {
        class: "node more",
        transform: `translate(${box.x},${box.y})`,
        tabindex: "0",
        role: "button",
        "aria-label": `Show ${moreText(mo).replace(/^\+/, "")}`,
      },
      nodesG,
    );
    g.dataset.id = mo.id;
    el("rect", { class: "box", width: box.w, height: box.h, rx: box.h / 2 }, g);
    const t = el(
      "text",
      { x: box.w / 2, y: box.h / 2 + 4, class: "more-t" },
      g,
    );
    t.textContent = moreText(mo);
    const expand = () => {
      state.expanded.add(mo.key);
      render(false);
    };
    g.addEventListener("click", (ev) => {
      ev.stopPropagation();
      expand();
    });
    g.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter" || ev.key === " ") {
        ev.preventDefault();
        expand();
      }
    });
    state.els.set(mo.id, g);
  }

  function applyClasses() {
    const hoverId = state.hoverId;
    const sel = state.selectedId;
    const adj = new Set();
    if (hoverId) {
      adj.add(hoverId);
      for (const x of state.edgeEls) {
        if (x.from === hoverId) adj.add(x.to);
        if (x.to === hoverId) adj.add(x.from);
      }
    }
    for (const [id, g] of state.els) {
      g.classList.toggle("focus", id === state.focusId);
      g.classList.toggle("selected", id === sel);
      g.classList.toggle("cursor", id === state.cursorId);
      g.classList.toggle("dim", Boolean(hoverId) && !adj.has(id));
    }
    for (const x of state.edgeEls) {
      const touchesHover = hoverId && (x.from === hoverId || x.to === hoverId);
      const touchesSel = sel && (x.from === sel || x.to === sel);
      const isSelEdge = state.selectedEdge && x.e === state.selectedEdge;
      x.g.classList.toggle("hl", Boolean(touchesHover || isSelEdge));
      x.g.classList.toggle("sel", Boolean(touchesSel) && !hoverId);
      x.g.classList.toggle("dim", Boolean(hoverId) && !touchesHover);
      const lit = touchesHover || isSelEdge || (touchesSel && !hoverId);
      x.path.setAttribute("marker-end", `url(#${lit ? "m-hl" : x.marker})`);
      if (lit) x.g.parentNode.appendChild(x.g);
    }
  }

  const MARKERS = [
    "m-direct",
    "m-possible",
    "m-override",
    "m-non_virtual",
    "m-dynamic_dispatch",
    "m-generated",
    "m-function_ref",
    "m-bridge",
    "m-hl",
    "m-more",
  ];
  function makeMarkers() {
    const defs = $("defs");
    for (const id of MARKERS) {
      const mk = el(
        "marker",
        {
          id,
          viewBox: "0 0 10 10",
          refX: "9",
          refY: "5",
          markerWidth: "7",
          markerHeight: "7",
          markerUnits: "userSpaceOnUse",
          orient: "auto",
          class: id,
        },
        defs,
      );
      el("path", { d: "M0,1 L10,5 L0,9 z" }, mk);
    }
  }
  function markerFor(e) {
    if (e.possible) return "m-possible";
    const id = `m-${e.dispatch}`;
    return MARKERS.includes(id) ? id : "m-direct";
  }

  function clickEdge(e) {
    state.selectedEdge = e;
    const caller = state.model.nodes.get(e.from);
    applyClasses();
    renderDetails();
    if (caller && e.callLines.length) {
      vscode.postMessage({
        type: "open",
        file: caller.file,
        line: e.callLines[0],
        preserveFocus: true,
      });
    }
  }

  // ---------------------------------------------------------------- picker

  function showPicker(sub) {
    svg.style.display = "none";
    message.hidden = false;
    message.textContent = "";
    const m = state.model;
    const title = h(
      "h2",
      "",
      sub.tooLarge
        ? `${sub.count.toLocaleString()} nodes is too many to draw at once`
        : "Pick a symbol to start from",
    );
    message.appendChild(title);
    message.appendChild(
      h(
        "p",
        "muted",
        "Put the cursor in a function and run “uh: Show Call Graph " +
          "for Symbol at Cursor”, search above, or start from one of " +
          "the busiest callables:",
      ),
    );
    const list = h("ul", "hubs");
    for (const hub of sub.hubs) {
      const n = m.nodes.get(hub.id);
      const li = h("li");
      const b = h("button", "hub");
      b.appendChild(h("span", "hub-name", n.label));
      b.appendChild(h("span", "hub-loc", n.file));
      b.appendChild(h("span", "hub-deg", `${hub.i} in · ${hub.o} out`));
      b.addEventListener("click", () => setFocus(n.id));
      li.appendChild(b);
      list.appendChild(li);
    }
    message.appendChild(list);
  }

  // ---------------------------------------------------------------- gaps

  // Unresolved calls by reason, other CLI buckets, and external boundaries
  // by origin. Rows fill in when opened, so thousands of call sites cost
  // nothing until someone looks.
  const GAP_LIST_MAX = 400;

  function gapGroup(parent, title, count, fill, open) {
    const d = h("details", "gap");
    const sum = h("summary", "gap-sum");
    sum.appendChild(h("span", "gap-title", title));
    sum.appendChild(h("span", "gap-count", count.toLocaleString("en-US")));
    d.appendChild(sum);
    const body = h("div", "gap-body");
    d.appendChild(body);
    let filled = false;
    const ensure = () => {
      if (filled) return;
      filled = true;
      fill(body);
    };
    d.addEventListener("toggle", () => {
      if (d.open) ensure();
    });
    if (open) {
      d.open = true;
      ensure();
    }
    parent.appendChild(d);
    return d;
  }

  function callSiteRows(body, items) {
    const m = state.model;
    const list = h("ul", "gap-list");
    for (const u of items.slice(0, GAP_LIST_MAX)) {
      const li = h("li", "gap-row");
      const a = link(u.expression, u.file, u.line);
      a.className = "loc-link gap-expr";
      li.appendChild(a);
      const owner = G.nodeAt(m, u.file, u.line);
      li.appendChild(
        h(
          "span",
          "gap-where",
          `${u.file}:${u.line}${owner ? ` · in ${owner.label}` : ""}`,
        ),
      );
      list.appendChild(li);
    }
    body.appendChild(list);
    if (items.length > GAP_LIST_MAX) {
      body.appendChild(
        h(
          "p",
          "muted",
          `${(items.length - GAP_LIST_MAX).toLocaleString("en-US")} more; ` +
            "the Unresolved Calls view lists them all.",
        ),
      );
    }
  }

  function byKey(items, key) {
    const groups = new Map();
    for (const it of items) {
      const k = key(it);
      if (!groups.has(k)) groups.set(k, []);
      groups.get(k).push(it);
    }
    return Array.from(groups.entries()).sort(
      (a, b) => b[1].length - a[1].length || a[0].localeCompare(b[0]),
    );
  }

  function showGaps() {
    const m = state.model;
    svg.style.display = "none";
    message.hidden = false;
    message.textContent = "";
    const wrap = h("div", "gaps");
    message.appendChild(wrap);
    let rows = 0;

    const callBucket = (title, items, note) => {
      wrap.appendChild(
        h("h2", "", `${title} · ${items.length.toLocaleString("en-US")}`),
      );
      if (note) wrap.appendChild(h("p", "muted", note));
      if (!items.length) {
        wrap.appendChild(h("p", "muted", "None."));
        return;
      }
      const groups = byKey(items, (u) => u.reason);
      groups.forEach(([reason, list], i) => {
        rows++;
        gapGroup(
          wrap,
          reason,
          list.length,
          (body) =>
            callSiteRows(
              body,
              list
                .slice()
                .sort(
                  (a, b) => a.file.localeCompare(b.file) || a.line - b.line,
                ),
            ),
          i === 0 && list.length <= 60,
        );
      });
    };
    callBucket(
      "Unresolved calls",
      m.unresolved,
      "Call sites inside the workspace that uh could not tie to a callable, " +
        "grouped by reason.",
    );
    for (const b of m.buckets) callBucket(b.label, b.items, "");

    const exts = [];
    for (const n of m.nodes.values()) if (n.external) exts.push(n);
    wrap.appendChild(
      h(
        "h2",
        "gaps-h",
        `External boundaries · ${exts.length.toLocaleString("en-US")}`,
      ),
    );
    wrap.appendChild(
      h(
        "p",
        "muted",
        "Standard library and third-party symbols the workspace calls, by " +
          "origin. Pick one to focus on its busiest caller.",
      ),
    );
    for (const [kind, list] of byKey(exts, (n) => n.extKind)) {
      wrap.appendChild(h("h3", "gap-kind", `${kind} · ${list.length}`));
      for (const [origin, syms] of byKey(
        list,
        (n) => n.origin || n.owner || n.label,
      )) {
        rows++;
        gapGroup(wrap, origin, syms.length, (body) => {
          const ul = h("ul", "gap-list");
          const ranked = syms
            .map((n) => ({ n, callers: G.callers(m, n.id) }))
            .sort(
              (a, b) =>
                b.callers.length - a.callers.length ||
                a.n.label.localeCompare(b.n.label),
            );
          for (const { n, callers } of ranked.slice(0, GAP_LIST_MAX)) {
            const li = h("li", "gap-row");
            const b = h("button", "gap-ext", n.label);
            b.title = `Focus on a caller of ${n.label}`;
            b.addEventListener("click", () => {
              const top = callers
                .map((e) => m.nodes.get(e.from))
                .filter((c) => c && !c.external)
                .sort(
                  (x, y) =>
                    G.callers(m, y.id).length - G.callers(m, x.id).length,
                )[0];
              if (!top) return;
              state.showExternal = true;
              setFocus(top.id);
              select(n.id, { focusEl: true });
            });
            li.appendChild(b);
            const nCallers = uniqueCount(callers, (e) => e.from);
            li.appendChild(
              h(
                "span",
                "gap-where",
                `${nCallers} caller${nCallers === 1 ? "" : "s"}`,
              ),
            );
            ul.appendChild(li);
          }
          body.appendChild(ul);
        });
      }
    }
    return rows;
  }

  // ---------------------------------------------------------------- chrome

  function updateToolbar() {
    app.dataset.mode = state.mode;
    $("mode-file").hidden = !state.file;
    $("mode-file").setAttribute("aria-checked", String(state.mode === "file"));
    $("mode-file").title = state.file ? `The callables of ${state.file}` : "";
    $("mode-focus").setAttribute(
      "aria-checked",
      String(state.mode === "focus"),
    );
    $("mode-all").setAttribute("aria-checked", String(state.mode === "all"));
    $("mode-gaps").setAttribute("aria-checked", String(state.mode === "gaps"));
    $("up-val").textContent = String(state.up);
    $("down-val").textContent = String(state.down);
    $("toggle-ext").setAttribute("aria-pressed", String(state.showExternal));
    $("toggle-tests").setAttribute("aria-pressed", String(state.showTests));
    $("toggle-edges").setAttribute("aria-pressed", String(state.allEdges));
    $("toggle-layers").setAttribute(
      "aria-pressed",
      String(state.columns === "layers"),
    );
    $("toggle-edges").disabled = state.mode !== "focus";
    $("toggle-layers").disabled = state.mode !== "focus";
    $("toggle-ext").disabled = state.mode !== "focus" && state.mode !== "file";
    $("toggle-tests").disabled = state.mode === "gaps";
    for (const id of ["up-dec", "up-inc", "down-dec", "down-inc"]) {
      $(id).disabled = state.mode !== "focus";
    }
  }

  function renderCrumbs() {
    const c = $("crumbs");
    c.textContent = "";
    const m = state.model;
    const sub = state.sub;
    if (!m || (!sub && state.mode !== "gaps")) return;
    if (state.mode === "focus" && state.focusId) {
      for (const id of state.history.slice(-3)) {
        const n = m.nodes.get(id);
        if (!n) continue;
        const b = h("button", "crumb", n.name);
        b.title = `Back to ${n.label}`;
        b.addEventListener("click", () => setFocus(id));
        c.appendChild(b);
        c.appendChild(h("span", "crumb-sep", "›"));
      }
      const f = m.nodes.get(state.focusId);
      const cur = h("span", "crumb current", f.label);
      cur.title = f.label;
      c.appendChild(cur);
    } else if (state.mode === "file") {
      const cur = h("span", "crumb current", state.file);
      cur.title = state.file;
      c.appendChild(cur);
    } else if (state.mode === "all") {
      c.appendChild(h("span", "crumb current", "Whole graph"));
    } else if (state.mode === "gaps") {
      c.appendChild(
        h("span", "crumb current", "Unresolved calls and boundaries"),
      );
    }
    const stats = h("span", "crumb-stats");
    if (state.mode === "gaps") {
      const st = m.stats;
      const f = (v) => v.toLocaleString("en-US");
      stats.textContent =
        `${f(st.unresolved)} unresolved · ` +
        (st.otherUnresolved ? `${f(st.otherUnresolved)} other · ` : "") +
        `${f(st.externals)} boundaries`;
    } else if (sub && sub.ids) {
      const shown = sub.ids.length;
      const hidden = sub.more.reduce((s, x) => s + x.count, 0);
      let text = `${shown} shown · ${sub.edges.length} edges`;
      if (sub.inFile) {
        text = `${plural(sub.total, "callable")}`;
        if (sub.changed) text += ` · ${sub.changed} changed`;
        text += ` · ${sub.edges.length} calls`;
      }
      if (hidden) text += ` · ${hidden} collapsed`;
      if (sub.hiddenEdges) text += ` · ${sub.hiddenEdges} side edges hidden`;
      if (sub.truncated) text += " · capped";
      stats.textContent = text;
    }
    c.appendChild(stats);
  }

  function link(text, file, line) {
    const a = h("a", "loc-link", text);
    a.href = "#";
    a.title = `Open ${file}:${line}`;
    a.addEventListener("click", (ev) => {
      ev.preventDefault();
      vscode.postMessage({ type: "open", file, line, preserveFocus: false });
    });
    return a;
  }

  function actionButton(text, title, fn) {
    const b = h("button", "action", text);
    b.title = title;
    b.addEventListener("click", fn);
    return b;
  }

  // The strip under the canvas: hidden with nothing selected, otherwise
  // capped (CSS) or at the height the user dragged it to, or collapsed to
  // its bar.
  function showDetails(on) {
    const bar = $("details-bar");
    bar.hidden = !on;
    details.hidden = !on;
    const collapsed = on && state.detailsCollapsed;
    details.classList.toggle("collapsed", collapsed);
    bar.classList.toggle("collapsed", collapsed);
    const t = $("details-toggle");
    t.setAttribute("aria-expanded", String(!collapsed));
    t.title = collapsed ? "Show details" : "Hide details";
    if (state.detailsH) {
      details.style.height = `${state.detailsH}px`;
      details.style.maxHeight = "none";
    } else {
      details.style.height = "";
      details.style.maxHeight = "";
    }
  }

  const MEMBERS_SHOWN = 12;
  // Recursive group members as links: the first dozen, then "+N more"; a
  // filter box when there are more.
  function memberRow(n) {
    if (state.memberFilterFor !== n.id) {
      state.memberFilterFor = n.id;
      state.memberFilter = "";
    }
    const row = h("div", "d-row");
    row.appendChild(h("span", "d-label", "Members"));
    const items = n.memberSpans.length
      ? n.memberSpans.map((sp) => ({
          text: `${G.splitQualified(sp.id)}${sp.kind === "declaration" ? " (decl)" : ""} ${G.baseName(sp.file)}:${sp.startLine}`,
          file: sp.file,
          line: sp.startLine,
        }))
      : n.members.map((mem) => ({ text: G.splitQualified(mem) }));
    const list = h("span", "d-members");
    const draw = () => {
      list.textContent = "";
      const q = state.memberFilter.toLowerCase();
      const hits = q
        ? items.filter((it) => it.text.toLowerCase().includes(q))
        : items;
      const all = q || state.membersOpen.has(n.id);
      for (const it of all ? hits : hits.slice(0, MEMBERS_SHOWN)) {
        if (it.file) {
          const a = link(it.text, it.file, it.line);
          a.className = "chip loc-link member-span";
          a.title = `${it.text} (open)`;
          list.appendChild(a);
        } else {
          list.appendChild(h("code", "chip", it.text));
        }
      }
      if (!all && hits.length > MEMBERS_SHOWN) {
        const more = h(
          "button",
          "more-btn",
          `+${hits.length - MEMBERS_SHOWN} more`,
        );
        more.addEventListener("click", () => {
          state.membersOpen.add(n.id);
          draw();
        });
        list.appendChild(more);
      } else if (q && !hits.length) {
        list.appendChild(h("span", "d-muted", "no match"));
      }
    };
    if (items.length > MEMBERS_SHOWN) {
      const f = h("input", "member-filter");
      f.type = "search";
      f.placeholder = `Filter ${items.length} members`;
      f.setAttribute("aria-label", "Filter members");
      f.value = state.memberFilter;
      f.addEventListener("input", () => {
        state.memberFilter = f.value;
        draw();
      });
      f.addEventListener("keydown", (ev) => ev.stopPropagation());
      row.appendChild(f);
    }
    row.appendChild(list);
    draw();
    return row;
  }

  function renderDetails() {
    details.textContent = "";
    const m = state.model;
    if (!m) return;
    if (state.selectedEdge) {
      renderEdgeDetails(state.selectedEdge);
      return;
    }
    const n =
      state.selectedId && state.mode !== "gaps"
        ? m.nodes.get(state.selectedId)
        : null;
    if (!n) {
      showDetails(false);
      return;
    }
    showDetails(true);
    const head = h("div", "d-head");
    const kind = h("span", `d-kind k-${n.kind}${n.isTest ? " test" : ""}`);
    kind.textContent = n.external
      ? n.extKind
      : n.kind === "recursive_group"
        ? "recursive"
        : n.kind === "declaration"
          ? "decl"
          : n.isInitializer
            ? "init"
            : n.isTest
              ? "test"
              : "fn";
    head.appendChild(kind);
    head.appendChild(h("span", "d-title", n.label));
    if (!n.external) {
      head.appendChild(
        link(`${n.file}:${n.startLine}–${n.endLine}`, n.file, n.startLine),
      );
      head.appendChild(h("span", "d-muted", `layer ${n.layer}`));
    } else if (n.origin) {
      head.appendChild(h("span", "d-muted", n.origin));
    }
    const actions = h("span", "d-actions");
    if (!n.external && n.id !== state.focusId) {
      actions.appendChild(
        actionButton("Focus", "Re-centre the graph here (F)", () =>
          setFocus(n.id),
        ),
      );
    }
    if (!n.external) {
      actions.appendChild(
        actionButton("Open", "Open in the editor (Enter)", () =>
          vscode.postMessage({
            type: "open",
            file: n.file,
            line: n.startLine,
            preserveFocus: false,
          }),
        ),
      );
    }
    head.appendChild(actions);
    details.appendChild(head);

    const ins = G.callers(m, n.id);
    const outs = G.callees(m, n.id);
    const extOut = outs.filter((e) => m.nodes.get(e.to).external).length;
    const unres = G.unresolvedIn(m, n);
    const facts = h("div", "d-facts");
    facts.appendChild(
      h(
        "span",
        "",
        plural(
          uniqueCount(ins, (e) => e.from),
          "caller",
        ),
      ),
    );
    facts.appendChild(
      h(
        "span",
        "",
        plural(
          uniqueCount(outs, (e) => e.to),
          "callee",
        ) + (extOut ? ` (${extOut} external)` : ""),
      ),
    );
    const possible = ins.concat(outs).filter((e) => e.possible).length;
    if (possible) facts.appendChild(h("span", "warn", `${possible} possible`));
    if (unres.length) {
      facts.appendChild(h("span", "warn", `${unres.length} unresolved`));
    }
    details.appendChild(facts);

    if (n.kind === "recursive_group") {
      details.appendChild(memberRow(n));
      if (n.memberCalls.length) {
        const inner = h("div", "d-row");
        inner.appendChild(h("span", "d-label", "Inner calls"));
        const short = (q) => ownerless(G.splitQualified(q));
        const fileOf = new Map(n.memberSpans.map((s) => [s.id, s.file]));
        for (const c of n.memberCalls.slice(0, 12)) {
          const line = c.callLines[0] || 0;
          const file = fileOf.get(c.from) || n.file;
          const a = link(
            `${short(c.from)} → ${short(c.to)} :${line}`,
            file,
            line,
          );
          a.className = `chip loc-link${c.possible ? " possible" : ""}`;
          a.title = `${G.splitQualified(c.from)} calls ${G.splitQualified(c.to)} · ${dispatchText(c)}`;
          inner.appendChild(a);
        }
        if (n.memberCalls.length > 12) {
          inner.appendChild(
            h("span", "d-muted", `+${n.memberCalls.length - 12}`),
          );
        }
        details.appendChild(inner);
      }
    }
    if (!n.external && outs.length) {
      const row = h("div", "d-row");
      row.appendChild(h("span", "d-label", "Calls"));
      const internal = outs
        .filter((e) => !m.nodes.get(e.to).external)
        .slice(0, 8);
      for (const e of internal) {
        const t = m.nodes.get(e.to);
        const line = e.callLines[0] || n.startLine;
        const a = link(`${t.name} :${line}`, n.file, line);
        a.className = `chip loc-link${e.possible ? " possible" : ""}`;
        a.title = `${t.label} · ${dispatchText(e)} · lines ${e.callLines.join(", ")}`;
        row.appendChild(a);
      }
      if (outs.length - extOut > internal.length) {
        row.appendChild(
          h("span", "d-muted", `+${outs.length - extOut - internal.length}`),
        );
      }
      if (internal.length) details.appendChild(row);
    }
    if (unres.length) {
      const row = h("div", "d-row");
      row.appendChild(h("span", "d-label", "Unresolved"));
      for (const u of unres.slice(0, 6)) {
        const a = link(`${u.expression} :${u.line}`, u.file, u.line);
        a.className = "chip loc-link warn";
        a.title = u.reason;
        row.appendChild(a);
      }
      details.appendChild(row);
    }
  }

  function renderEdgeDetails(e) {
    const m = state.model;
    showDetails(true);
    const a = m.nodes.get(e.from);
    const b = m.nodes.get(e.to);
    const head = h("div", "d-head");
    head.appendChild(h("span", `d-kind edge-kind d-${e.dispatch}`, "call"));
    head.appendChild(h("span", "d-title", `${a.label} → ${b.label}`));
    head.appendChild(h("span", "d-muted", dispatchText(e)));
    details.appendChild(head);
    const row = h("div", "d-row");
    row.appendChild(h("span", "d-label", "Call sites"));
    for (const line of e.callLines) {
      const l = link(`${G.baseName(a.file)}:${line}`, a.file, line);
      l.className = "chip loc-link";
      row.appendChild(l);
    }
    if (!e.callLines.length) row.appendChild(h("span", "d-muted", "none"));
    details.appendChild(row);
  }

  function renderLegend() {
    const lg = $("legend");
    lg.textContent = "";
    lg.appendChild(h("span", "lg-dir", "caller → callee"));
    const items = [
      ["direct", "d-direct"],
      ["override", "d-override"],
      ["non-virtual", "d-non_virtual"],
      ["dynamic", "d-dynamic_dispatch"],
      ["fn ref", "d-function_ref"],
      ["possible", "possible"],
    ];
    for (const [label, cls] of items) {
      const s = h("span", "lg-item");
      const sw = document.createElementNS(SVG_NS, "svg");
      sw.setAttribute("width", "22");
      sw.setAttribute("height", "8");
      el("path", { d: "M1,4 L21,4", class: `edge ${cls}` }, sw);
      s.appendChild(sw);
      s.appendChild(document.createTextNode(label));
      lg.appendChild(s);
    }
    // A review's graph says what changed.
    const m = state.model;
    let statuses = false;
    if (m)
      for (const n of m.nodes.values())
        statuses = statuses || Boolean(n.status);
    if (!statuses) return;
    for (const st of ["added", "modified", "removed"]) {
      const s = h("span", "lg-item");
      s.appendChild(h("span", `lg-status st-${st}`));
      s.appendChild(document.createTextNode(STATUS_WORD[st]));
      lg.appendChild(s);
    }
  }

  // ---------------------------------------------------------------- hover

  function showNodeHover(n, ev) {
    const m = state.model;
    hover.textContent = "";
    hover.appendChild(h("div", "hv-title", n.label));
    hover.appendChild(h("div", "hv-muted", kindText(n)));
    if (!n.external) {
      hover.appendChild(
        h("div", "hv-mono", `${n.file}:${n.startLine}–${n.endLine}`),
      );
      hover.appendChild(
        h(
          "div",
          "hv-muted",
          `layer ${n.layer} · ${uniqueCount(G.callers(m, n.id), (e) => e.from)} callers · ` +
            `${uniqueCount(G.callees(m, n.id), (e) => e.to)} callees`,
        ),
      );
    }
    if (n.kind === "recursive_group") {
      for (const mem of n.members) {
        hover.appendChild(h("div", "hv-mono", `↻ ${G.splitQualified(mem)}`));
      }
    }
    hover.appendChild(
      h(
        "div",
        "hv-hint",
        n.external ? "" : "Click: open · Double-click: focus",
      ),
    );
    hover.hidden = false;
    moveHover(ev);
  }

  function showEdgeHover(e, ev) {
    const m = state.model;
    hover.textContent = "";
    hover.appendChild(
      h(
        "div",
        "hv-title",
        `${m.nodes.get(e.from).name} → ${m.nodes.get(e.to).name}`,
      ),
    );
    hover.appendChild(h("div", "hv-muted", dispatchText(e)));
    if (e.callLines.length) {
      hover.appendChild(h("div", "hv-mono", `line ${e.callLines.join(", ")}`));
    }
    hover.appendChild(h("div", "hv-hint", "Click: go to call site"));
    hover.hidden = false;
    moveHover(ev);
  }

  function moveHover(ev) {
    if (hover.hidden) return;
    const r = stage.getBoundingClientRect();
    let x = ev.clientX - r.left + 14;
    let y = ev.clientY - r.top + 16;
    const w = hover.offsetWidth;
    const hh = hover.offsetHeight;
    if (x + w > r.width - 8) x = ev.clientX - r.left - w - 10;
    if (y + hh > r.height - 8) y = ev.clientY - r.top - hh - 10;
    hover.style.transform = `translate(${Math.max(4, x)}px, ${Math.max(4, y)}px)`;
  }

  function hideHover() {
    hover.hidden = true;
  }

  // ---------------------------------------------------------------- view

  function applyView() {
    const v = state.view;
    viewport.setAttribute(
      "transform",
      `translate(${v.x.toFixed(1)},${v.y.toFixed(1)}) scale(${v.k.toFixed(4)})`,
    );
    $("zoom-val").textContent = `${Math.round(v.k * 100)}%`;
  }

  const FIT_PAD = 16;
  // Fits the drawing into the canvas with a margin, so every node shown is
  // in view. Only the whole graph may start zoomed in (read from the top
  // left) rather than as a thumbnail.
  function fit() {
    const lay = state.lay;
    if (!lay) return;
    const r = stage.getBoundingClientRect();
    const W = r.width || 800;
    const H = r.height || 600;
    state.fitted = true;
    let k = Math.min(
      (W - 2 * FIT_PAD) / lay.width,
      (H - 2 * FIT_PAD) / lay.height,
      1,
    );
    k = Math.max(k, 0.1);
    if (state.mode === "file") {
      // Beside a diff the panel is narrow and tall: fit the width, and let
      // a long file run off the bottom (scroll or drag) rather than shrink
      // everything to a thumbnail.
      k = Math.max(0.1, Math.min((W - 2 * FIT_PAD) / lay.width, 1));
      const tall = lay.height * k > H - 2 * FIT_PAD;
      state.view = {
        k,
        x: (W - lay.width * k) / 2,
        y: tall ? FIT_PAD : (H - lay.height * k) / 2,
      };
      applyView();
      return;
    }
    if (state.mode === "all" && k < 0.5) {
      state.view = { k: 0.5, x: 8, y: 8 };
      applyView();
      return;
    }
    state.view = {
      k,
      x: (W - lay.width * k) / 2,
      y: (H - lay.height * k) / 2,
    };
    applyView();
  }

  function zoomAt(factor, cx, cy) {
    const v = state.view;
    const k = Math.min(2.5, Math.max(0.08, v.k * factor));
    state.fitted = false;
    const f = k / v.k;
    state.view = { k, x: cx - (cx - v.x) * f, y: cy - (cy - v.y) * f };
    applyView();
  }

  function ensureVisible(id) {
    const b = state.lay && state.lay.nodes.get(id);
    if (!b) return;
    const r = stage.getBoundingClientRect();
    const v = state.view;
    const x0 = b.x * v.k + v.x;
    const y0 = b.y * v.k + v.y;
    const x1 = x0 + b.w * v.k;
    const y1 = y0 + b.h * v.k;
    let dx = 0;
    let dy = 0;
    if (x0 < 16) dx = 16 - x0;
    else if (x1 > r.width - 16) dx = r.width - 16 - x1;
    if (y0 < 16) dy = 16 - y0;
    else if (y1 > r.height - 16) dy = r.height - 16 - y1;
    if (dx || dy) {
      state.view = { k: v.k, x: v.x + dx, y: v.y + dy };
      applyView();
    }
  }

  let drag = null;
  svg.addEventListener("pointerdown", (ev) => {
    if (ev.button !== 0) return;
    if (ev.target.closest && ev.target.closest(".node, .edge-hit")) return;
    drag = { x: ev.clientX, y: ev.clientY, vx: state.view.x, vy: state.view.y };
    svg.setPointerCapture(ev.pointerId);
    svg.classList.add("panning");
  });
  svg.addEventListener("pointermove", (ev) => {
    if (!drag) return;
    state.fitted = false;
    state.view.x = drag.vx + ev.clientX - drag.x;
    state.view.y = drag.vy + ev.clientY - drag.y;
    applyView();
  });
  const endDrag = () => {
    drag = null;
    svg.classList.remove("panning");
  };
  svg.addEventListener("pointerup", endDrag);
  svg.addEventListener("pointercancel", endDrag);
  svg.addEventListener("click", (ev) => {
    if (ev.target === svg) {
      state.selectedEdge = null;
      applyClasses();
      renderDetails();
    }
  });
  svg.addEventListener(
    "wheel",
    (ev) => {
      ev.preventDefault();
      const r = stage.getBoundingClientRect();
      if (ev.ctrlKey || ev.metaKey) {
        zoomAt(
          Math.exp(-ev.deltaY * 0.01),
          ev.clientX - r.left,
          ev.clientY - r.top,
        );
      } else {
        state.fitted = false;
        state.view.x -= ev.deltaX;
        state.view.y -= ev.deltaY;
        applyView();
      }
    },
    { passive: false },
  );
  // Window resizes, the details strip opening, closing or being dragged:
  // keep a fitted view fitted.
  function stageChanged() {
    if (state.fitted && state.lay && state.mode !== "gaps") fit();
    else applyView();
  }
  new ResizeObserver(stageChanged).observe(stage);

  // Details strip: drag its bar to resize, click the label to collapse.
  {
    const bar = $("details-bar");
    let start = null;
    bar.addEventListener("pointerdown", (ev) => {
      if (ev.button !== 0 || ev.target.closest("button")) return;
      if (state.detailsCollapsed) return;
      start = { y: ev.clientY, h: details.getBoundingClientRect().height };
      bar.setPointerCapture(ev.pointerId);
      ev.preventDefault();
    });
    bar.addEventListener("pointermove", (ev) => {
      if (!start) return;
      const max = Math.round(window.innerHeight * 0.7);
      state.detailsH = Math.round(
        Math.min(max, Math.max(48, start.h + start.y - ev.clientY)),
      );
      showDetails(true);
      stageChanged();
    });
    const end = () => {
      if (!start) return;
      start = null;
      persist();
    };
    bar.addEventListener("pointerup", end);
    bar.addEventListener("pointercancel", end);
    // Double-click the bar: back to the default height.
    bar.addEventListener("dblclick", (ev) => {
      if (ev.target.closest("button")) return;
      state.detailsH = null;
      showDetails(true);
      stageChanged();
      persist();
    });
    $("details-toggle").addEventListener("click", () => {
      state.detailsCollapsed = !state.detailsCollapsed;
      showDetails(true);
      stageChanged();
      persist();
    });
  }

  // ---------------------------------------------------------------- keys

  function neighbourInView(id, dir) {
    const lay = state.lay;
    const b = lay && lay.nodes.get(id);
    if (!b) return null;
    let best = null;
    let bestD = Infinity;
    for (const x of state.edgeEls) {
      const other =
        dir < 0 ? (x.to === id ? x.from : null) : x.from === id ? x.to : null;
      if (!other || other.startsWith("more:")) continue;
      const ob = lay.nodes.get(other);
      if (!ob) continue;
      const d = Math.abs(ob.y + ob.h / 2 - (b.y + b.h / 2));
      if (d < bestD) {
        bestD = d;
        best = other;
      }
    }
    return best;
  }

  function columnNeighbour(id, delta) {
    const lay = state.lay;
    const b = lay && lay.nodes.get(id);
    if (!b) return null;
    const col = [];
    for (const [nid, nb] of lay.nodes) {
      if (nb.col === b.col && !nid.startsWith("more:")) col.push([nid, nb.y]);
    }
    col.sort((a, c) => a[1] - c[1]);
    const i = col.findIndex((x) => x[0] === id);
    const j = i + delta;
    return j >= 0 && j < col.length ? col[j][0] : null;
  }

  stage.addEventListener("keydown", (ev) => {
    if (ev.target === searchInput) return;
    const id = state.selectedId;
    let next = null;
    switch (ev.key) {
      case "ArrowLeft":
        next = id && neighbourInView(id, -1);
        break;
      case "ArrowRight":
        next = id && neighbourInView(id, 1);
        break;
      case "ArrowUp":
        next = id && columnNeighbour(id, -1);
        break;
      case "ArrowDown":
        next = id && columnNeighbour(id, 1);
        break;
      case "Enter":
        if (id) select(id, { reveal: true });
        ev.preventDefault();
        return;
      case "f":
      case " ":
        if (id) setFocus(id);
        ev.preventDefault();
        return;
      case "Escape":
        state.selectedEdge = null;
        state.selectedId = state.focusId;
        applyClasses();
        renderDetails();
        return;
      default:
        return;
    }
    ev.preventDefault();
    if (next) select(next, { focusEl: true });
  });

  document.addEventListener("keydown", (ev) => {
    if (ev.target === searchInput) return;
    if (ev.key === "/" || (ev.key === "f" && (ev.ctrlKey || ev.metaKey))) {
      ev.preventDefault();
      searchInput.focus();
      searchInput.select();
    } else if (ev.key === "+" || ev.key === "=") {
      const r = stage.getBoundingClientRect();
      zoomAt(1.2, r.width / 2, r.height / 2);
    } else if (ev.key === "-") {
      const r = stage.getBoundingClientRect();
      zoomAt(1 / 1.2, r.width / 2, r.height / 2);
    } else if (ev.key === "0") {
      fit();
    }
  });

  // ---------------------------------------------------------------- search

  function showResults() {
    resultsList.textContent = "";
    const q = searchInput.value;
    state.results = state.model ? G.search(state.model, q, 30) : [];
    state.resultIndex = 0;
    if (!q.trim()) {
      resultsList.hidden = true;
      searchInput.setAttribute("aria-expanded", "false");
      return;
    }
    if (!state.results.length) {
      resultsList.appendChild(h("li", "empty", "No matching symbols"));
    }
    state.results.forEach((n, i) => {
      const li = h("li", "result");
      li.id = `r${i}`;
      li.setAttribute("role", "option");
      li.appendChild(h("span", `r-kind k-${n.kind}${n.isTest ? " test" : ""}`));
      li.appendChild(h("span", "r-name", n.label));
      li.appendChild(h("span", "r-loc", n.external ? n.origin : n.file));
      li.addEventListener("mousedown", (ev) => {
        ev.preventDefault();
        pickResult(i);
      });
      resultsList.appendChild(li);
    });
    resultsList.hidden = false;
    searchInput.setAttribute("aria-expanded", "true");
    markResult();
  }
  function markResult() {
    Array.from(resultsList.children).forEach((li, i) => {
      li.setAttribute("aria-selected", String(i === state.resultIndex));
    });
    searchInput.setAttribute("aria-activedescendant", `r${state.resultIndex}`);
    const cur = resultsList.children[state.resultIndex];
    if (cur && cur.scrollIntoView) cur.scrollIntoView({ block: "nearest" });
  }
  function pickResult(i) {
    const n = state.results[i];
    if (!n) return;
    searchInput.value = "";
    resultsList.hidden = true;
    searchInput.setAttribute("aria-expanded", "false");
    if (n.external) {
      if (state.lay && state.lay.nodes.has(n.id))
        select(n.id, { focusEl: true });
      return;
    }
    setFocus(n.id);
    const g = state.els.get(n.id);
    if (g) g.focus({ preventScroll: true });
  }
  searchInput.addEventListener("input", showResults);
  searchInput.addEventListener("keydown", (ev) => {
    if (ev.key === "ArrowDown") {
      state.resultIndex = Math.min(
        state.results.length - 1,
        state.resultIndex + 1,
      );
      markResult();
      ev.preventDefault();
    } else if (ev.key === "ArrowUp") {
      state.resultIndex = Math.max(0, state.resultIndex - 1);
      markResult();
      ev.preventDefault();
    } else if (ev.key === "Enter") {
      pickResult(state.resultIndex);
      ev.preventDefault();
    } else if (ev.key === "Escape") {
      searchInput.value = "";
      showResults();
      stage.focus();
    }
  });
  searchInput.addEventListener("blur", () => {
    resultsList.hidden = true;
    searchInput.setAttribute("aria-expanded", "false");
  });

  // ---------------------------------------------------------------- toolbar

  const step = (key, d) => () => {
    state[key] = Math.max(0, Math.min(9, state[key] + d));
    state.depthTouched = true;
    persist();
    render(true);
  };
  $("up-dec").addEventListener("click", step("up", -1));
  $("up-inc").addEventListener("click", step("up", 1));
  $("down-dec").addEventListener("click", step("down", -1));
  $("down-inc").addEventListener("click", step("down", 1));
  $("mode-file").addEventListener("click", () => {
    if (!state.file) return;
    state.mode = "file";
    render(true);
  });
  $("mode-focus").addEventListener("click", () => {
    state.mode = "focus";
    persist();
    render(true);
  });
  $("mode-all").addEventListener("click", () => {
    state.mode = "all";
    persist();
    render(true);
  });
  $("mode-gaps").addEventListener("click", () => {
    state.mode = "gaps";
    persist();
    render(true);
  });
  $("toggle-ext").addEventListener("click", () => {
    state.showExternal = !state.showExternal;
    persist();
    render(true);
  });
  $("toggle-tests").addEventListener("click", () => {
    state.showTests = !state.showTests;
    persist();
    render(true);
  });
  $("toggle-edges").addEventListener("click", () => {
    state.allEdges = !state.allEdges;
    persist();
    render(true);
  });
  $("toggle-layers").addEventListener("click", () => {
    state.columns = state.columns === "hops" ? "layers" : "hops";
    persist();
    render(true);
  });
  $("zoom-fit").addEventListener("click", () => fit());
  $("zoom-in").addEventListener("click", () => {
    const r = stage.getBoundingClientRect();
    zoomAt(1.2, r.width / 2, r.height / 2);
  });
  $("zoom-out").addEventListener("click", () => {
    const r = stage.getBoundingClientRect();
    zoomAt(1 / 1.2, r.width / 2, r.height / 2);
  });

  // ---------------------------------------------------------------- host

  function showState(kind, text) {
    app.dataset.state = kind;
    svg.style.display = "none";
    message.hidden = false;
    message.textContent = "";
    message.appendChild(h("h2", "", text));
    postRendered(kind, { text });
  }

  window.addEventListener("message", (ev) => {
    const msg = ev.data;
    if (!msg || typeof msg !== "object") return;
    switch (msg.type) {
      case "graph":
        setGraph(msg);
        break;
      case "focus":
        if (state.model) setFocus(msg.id, { notify: false });
        break;
      case "scope":
        // Same model, another file (or none: back to the focus view).
        if (!state.model) break;
        state.file = msg.file || null;
        state.expanded.clear();
        if (state.file) {
          state.mode = "file";
          state.selectedEdge = null;
          state.selectedId =
            msg.select && state.model.nodes.has(msg.select) ? msg.select : null;
        } else if (state.mode === "file") {
          state.mode = state.focusId ? "focus" : "all";
        }
        render(true);
        break;
      case "select":
        if (state.model && state.els.has(msg.id))
          select(msg.id, { focusEl: true });
        break;
      case "cursor":
        state.cursorId = msg.id || null;
        applyClasses();
        break;
      case "view":
        if (state.model && (msg.mode === "gaps" || msg.mode === "all")) {
          state.mode = msg.mode;
          persist();
          render(true);
        }
        break;
      case "theme":
        readFonts();
        if (state.model) render(false);
        break;
      case "loading":
        if (!state.model)
          showState("loading", msg.text || "Building call graph…");
        break;
      case "error":
        showState("error", msg.text || "uh graph failed");
        break;
      default:
        break;
    }
  });

  makeMarkers();
  renderLegend();
  vscode.postMessage({ type: "ready" });
})();
