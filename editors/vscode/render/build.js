// Builds the render harness: a mock VS Code workbench page per scenario that
// embeds the real webview (media/*) in an iframe and feeds it real
// `uh graph --json` output. Sidebar trees and CodeLens text come from the
// same modules the extension uses (src/tree.js, src/lens.js).
//
// Usage: node build.js <outDir>   (outDir holds the graph JSON files named
// in scenarios.json; render.sh produces them)
const fs = require("node:fs");
const path = require("node:path");
const { pathToFileURL } = require("node:url");
const G = require("../media/graphModel");
const tree = require("../src/tree");
const { lensesForFile } = require("../src/lens");
const { webviewHtml } = require("../src/webviewHtml");

const here = __dirname;
const ext = path.resolve(here, "..");
const repo = path.resolve(ext, "../..");
const outDir = path.resolve(process.argv[2] || path.join(here, "out"));
const codiconTtf =
  process.env.CODICON_TTF ||
  "/Applications/Visual Studio Code.app/Contents/Resources/app/out/media/" +
    "codicon.ttf";

const CODICON = {
  "symbol-method": 0xea8c,
  "symbol-function": 0xea8c,
  "symbol-interface": 0xeb61,
  sync: 0xea77,
  package: 0xeb29,
  library: 0xeb9c,
  beaker: 0xea79,
  "call-incoming": 0xeb92,
  "call-outgoing": 0xeb93,
  "file-code": 0xeae9,
  question: 0xeb32,
  warning: 0xea6c,
  target: 0xebf8,
  refresh: 0xeb37,
  files: 0xeaf0,
  search: 0xea6d,
  "source-control": 0xea68,
  "debug-alt": 0xeb91,
  extensions: 0xeae6,
  "chevron-right": 0xeab6,
  "chevron-down": 0xeab4,
  ellipsis: 0xea7c,
  "collapse-all": 0xeac5,
  error: 0xea87,
  bell: 0xeaa2,
  account: 0xeb99,
  "settings-gear": 0xeb51,
  close: 0xea76,
  "split-horizontal": 0xeb56,
  "git-branch": 0xec07,
  eye: 0xea70,
  "type-hierarchy": 0xebb9,
  remote: 0xeb3a,
  check: 0xea72,
};

const url = (p) => pathToFileURL(p).href;
const esc = (s) =>
  String(s)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
const icon = (name, cls) =>
  `<span class="ci${cls ? ` ${cls}` : ""}">&#x${(CODICON[name] || 0xeb32).toString(16)};</span>`;

// ------------------------------------------------------------------ tree

function flatten(model, roots, childrenFn, itemFn, expand, limit) {
  const rows = [];
  const walk = (el, depth) => {
    if (rows.length >= limit) return;
    const item = itemFn(model, el);
    const open =
      item.collapsible === "expanded" ||
      (item.collapsible === "collapsed" && expand.has(el.nodeId));
    rows.push({ depth, item, open, el });
    if (open) {
      for (const c of childrenFn(model, el)) walk(c, depth + 1);
    }
  };
  for (const r of roots) walk(r, 0);
  return rows;
}

function treeRows(rows, selectedKey) {
  return rows
    .map(({ depth, item, open, el }) => {
      const twistie =
        item.collapsible === "none"
          ? '<span class="twistie"></span>'
          : icon(open ? "chevron-down" : "chevron-right", "twistie");
      const guides = Array.from(
        { length: depth },
        () => '<span class="guide"></span>',
      ).join("");
      const sel = el.key === selectedKey ? " selected" : "";
      return (
        `<div class="row${sel}" title="${esc(item.tooltip || "")}">` +
        `<span class="indent">${guides}</span>${twistie}` +
        `${icon(item.icon, `ti ti-${item.icon}`)}` +
        `<span class="label">${esc(item.label)}</span>` +
        `<span class="desc">${esc(item.description || "")}</span></div>`
      );
    })
    .join("\n");
}

// ------------------------------------------------------------------ code

const JAVA_KW = new Set(
  (
    "public private protected class interface extends implements static " +
    "final void long int boolean double float char byte short new this " +
    "super null true false package import abstract synchronized"
  ).split(" "),
);
const JAVA_CTRL = new Set(
  "if else for while do return throw try catch finally switch case break continue".split(
    " ",
  ),
);

const RUST_KW = new Set(
  (
    "fn let mut pub use struct enum impl trait mod where move dyn const " +
    "static type unsafe async await ref self Self crate super in as true false"
  ).split(" "),
);
const RUST_CTRL = new Set(
  "if else for while loop match return break continue".split(" "),
);

const GO_KW = new Set(
  (
    "func package import type struct interface var const map chan go defer " +
    "nil true false range select"
  ).split(" "),
);
const PY_KW = new Set(
  (
    "def class import from as return lambda None True False self with yield " +
    "async await pass global nonlocal in is not and or"
  ).split(" "),
);
const LANG = {
  rust: [RUST_KW, RUST_CTRL],
  java: [JAVA_KW, JAVA_CTRL],
  go: [GO_KW, JAVA_CTRL],
  python: [
    PY_KW,
    new Set(
      "if elif else for while return raise try except finally break continue".split(
        " ",
      ),
    ),
  ],
};

function langOf(file) {
  if (file.endsWith(".rs")) return "rust";
  if (file.endsWith(".go")) return "go";
  if (file.endsWith(".py")) return "python";
  return "java";
}

function highlight(line, lang) {
  const [kw, ctrl] = LANG[lang] || LANG.java;
  const re =
    lang === "python"
      ? /(#.*$)|("(?:[^"\\]|\\.)*")|(\b\d[\d_]*L?\b)|([A-Za-z_][A-Za-z0-9_]*)|(\s+)|(.)/g
      : /(\/\/.*$)|("(?:[^"\\]|\\.)*")|(\b\d[\d_]*L?\b)|([A-Za-z_][A-Za-z0-9_]*)|(\s+)|(.)/g;
  let out = "";
  for (let m = re.exec(line); m; m = re.exec(line)) {
    const [tok, comment, str, num, ident] = m;
    if (comment) out += `<span class="t-comment">${esc(tok)}</span>`;
    else if (str) out += `<span class="t-string">${esc(tok)}</span>`;
    else if (num) out += `<span class="t-number">${esc(tok)}</span>`;
    else if (ident) {
      const rest = line.slice(re.lastIndex);
      let cls = "t-var";
      if (ctrl.has(tok)) cls = "t-control";
      else if (kw.has(tok)) cls = "t-keyword";
      else if (/^(::<[^>]*>)?\s*\(|^!/.test(rest)) cls = "t-fn";
      else if (/^[A-Z]/.test(tok)) cls = "t-type";
      out += `<span class="${cls}">${esc(tok)}</span>`;
    } else out += esc(tok);
  }
  return out;
}

function codeView(sc, model) {
  const lang = langOf(sc.file);
  const src = fs
    .readFileSync(path.join(repo, sc.sourceRoot, sc.file), "utf8")
    .split("\n");
  const lenses = new Map(lensesForFile(model, sc.file).map((l) => [l.line, l]));
  const rows = [];
  const last = Math.min(src.length, sc.firstLine + 60);
  for (let ln = sc.firstLine; ln <= last; ln++) {
    const text = src[ln - 1] || "";
    const lens = lenses.get(ln);
    if (lens) {
      const indent = text.match(/^\s*/)[0].length;
      rows.push(
        `<div class="cl"><span class="gutter"></span>` +
          `<span class="lens" style="padding-left:${indent}ch">` +
          `${esc(lens.text)} | Show in call graph</span></div>`,
      );
    }
    const cur = sc.cursor && sc.cursor[0] === ln;
    const caret = cur
      ? `<span class="caret" style="left:calc(${sc.cursor[1] - 1}ch + 0px)"></span>`
      : "";
    rows.push(
      `<div class="cl${cur ? " current" : ""}">` +
        `<span class="gutter${cur ? " active" : ""}">${ln}</span>` +
        `<span class="src">${highlight(text, lang)}${caret}</span></div>`,
    );
  }
  return rows.join("\n");
}

// ------------------------------------------------------------------ page

function fileIcon(name) {
  if (name.endsWith(".rs")) return '<span class="fi fi-rs">rs</span>';
  if (name.endsWith(".go")) return '<span class="fi fi-go">go</span>';
  if (name.endsWith(".toml")) return '<span class="fi fi-toml">tm</span>';
  if (name.endsWith(".py")) return '<span class="fi fi-go">py</span>';
  return '<span class="fi fi-java">J</span>';
}

function workbench(sc, model, raw) {
  const focus = sc.focus ? model.nodes.get(sc.focus) : null;
  const expand = new Set(sc.expand || []);
  const hier = flatten(
    model,
    tree.hierarchyRoots(model, sc.focus),
    tree.hierarchyChildren,
    tree.hierarchyItem,
    expand,
    40,
  );
  const unres = flatten(
    model,
    tree.unresolvedRoots(model, sc.focus),
    tree.unresolvedChildren,
    tree.unresolvedItem,
    new Set(),
    40,
  );
  const s = model.stats;
  const f = (v) => v.toLocaleString("en-US");
  const status =
    `${f(s.nodes)} nodes · ${f(s.edges)} edges · ` +
    `${f(s.unresolved)} unresolved`;
  const fileBase = G.baseName(sc.file);
  const crumbs = sc.file
    .split("/")
    .concat(focus ? [focus.owner, focus.name].filter(Boolean) : [])
    .map((c) => `<span>${esc(c)}</span>`)
    .join(icon("chevron-right", "crumb-sep"));
  const message = {
    type: "graph",
    graph: raw,
    root: sc.workspace,
    focusId: sc.focus || null,
    options: { up: sc.up, down: sc.down },
  };
  const after = [];
  if (sc.view) after.push({ type: "view", mode: sc.view });
  if (sc.select) after.push({ type: "select", id: sc.select });
  const cursorNode = G.nodeAt(model, sc.file, sc.cursor[0]);
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<title>${esc(sc.name)}</title>
<style>
@font-face { font-family: codicon; src: url("${url(codiconTtf)}"); }
</style>
<link rel="stylesheet" href="${url(path.join(here, "workbench.css"))}" />
<script src="${url(path.join(here, "themes.js"))}"></script>
</head>
<body>
<div class="wb">
  <div class="titlebar">
    <span class="lights"><i></i><i></i><i></i></span>
    <span class="cmd-center">${icon("search")}<span>${esc(sc.workspace)}</span></span>
  </div>
  <div class="main">
    <nav class="activitybar">
      <div class="ab">${icon("files")}</div>
      <div class="ab">${icon("search")}</div>
      <div class="ab">${icon("source-control")}</div>
      <div class="ab">${icon("debug-alt")}</div>
      <div class="ab">${icon("extensions")}</div>
      <div class="ab active"><span class="uh-icon"></span></div>
      <div class="ab-fill"></div>
      <div class="ab">${icon("account")}</div>
      <div class="ab">${icon("settings-gear")}</div>
    </nav>
    <aside class="sidebar">
      <div class="sb-title"><span>UH CALL GRAPH</span>
        <span class="sb-actions">${icon("ellipsis")}</span></div>
      <section class="sb-section grow">
        <header>${icon("chevron-down", "twistie")}<span>CALL HIERARCHY</span>
          <span class="sb-actions">${icon("target")}${icon("refresh")}${icon("collapse-all")}</span></header>
        <div class="tree">${treeRows(hier, hier[0] ? hier[0].el.key : "")}</div>
      </section>
      <section class="sb-section">
        <header>${icon("chevron-down", "twistie")}<span>UNRESOLVED CALLS</span>
          <span class="count">${s.unresolved}</span></header>
        <div class="tree">${treeRows(unres, "")}</div>
      </section>
    </aside>
    <div class="editors">
      <div class="group left">
        <div class="tabs">
          <div class="tab active">${fileIcon(fileBase)}${esc(fileBase)}${icon("close", "tab-close")}</div>
          <div class="tab">${fileIcon(sc.otherTab)}${esc(sc.otherTab)}</div>
          <div class="tab-fill"></div>
          <div class="title-actions">${icon("split-horizontal")}${icon("ellipsis")}</div>
        </div>
        <div class="breadcrumbs">${crumbs}</div>
        <div class="code">${codeView(sc, model)}</div>
      </div>
      <div class="group right">
        <div class="tabs">
          <div class="tab active"><span class="uh-icon small"></span>Call Graph${icon("close", "tab-close")}</div>
          <div class="tab-fill"></div>
          <div class="title-actions">${icon("target")}${icon("eye")}${icon("refresh")}${icon("ellipsis")}</div>
        </div>
        <iframe id="webview" title="Call Graph"
          src="webview.html?theme=${esc(sc.theme)}"></iframe>
      </div>
    </div>
  </div>
  <footer class="statusbar">
    <span class="sb-item remote">${icon("remote")}</span>
    <span class="sb-item">${icon("git-branch")} main</span>
    <span class="sb-item">${icon("error")} 0 ${icon("warning")} 0</span>
    <span class="sb-item uh-status" title="uh call graph">${icon("type-hierarchy")} uh ${esc(status)}</span>
    <span class="sb-fill"></span>
    <span class="sb-item">Ln ${sc.cursor[0]}, Col ${sc.cursor[1]}</span>
    <span class="sb-item">Spaces: 4</span>
    <span class="sb-item">UTF-8</span>
    <span class="sb-item">LF</span>
    <span class="sb-item">{ } ${{ rust: "Rust", go: "Go", python: "Python", java: "Java" }[langOf(sc.file)]}</span>
    <span class="sb-item">${icon("bell")}</span>
  </footer>
</div>
<script>
uhApplyTheme(${JSON.stringify(sc.theme)}, document);
document.querySelectorAll(".uh-icon").forEach((e) => {
  e.style.webkitMaskImage = 'url("${url(path.join(ext, "media", "uh.svg"))}")';
});
const MSG = ${JSON.stringify(message)};
const AFTER = ${JSON.stringify(after)};
const CURSOR = ${JSON.stringify(cursorNode ? cursorNode.id : null)};
const frame = document.getElementById("webview");
// What the webview reports back ("rendered", "webviewError"), for
// render.sh's timing and error pass (--dump-dom).
const log = document.createElement("pre");
log.id = "uh-rendered";
log.hidden = true;
document.body.appendChild(log);
const seen = [];
window.addEventListener("message", (ev) => {
  const m = ev.data && ev.data.uhWebview;
  if (!m) return;
  if (m.type === "rendered" || m.type === "webviewError") {
    seen.push(m);
    log.textContent = JSON.stringify(seen);
  }
  if (m.type === "ready") {
    const t = performance.now();
    frame.contentWindow.postMessage(MSG, "*");
    for (const a of AFTER) frame.contentWindow.postMessage(a, "*");
    if (CURSOR) {
      frame.contentWindow.postMessage({ type: "cursor", id: CURSOR }, "*");
    }
    seen.push({ type: "posted", ms: Math.round(performance.now() - t) });
  }
});
</script>
</body>
</html>
`;
}

function main() {
  fs.mkdirSync(outDir, { recursive: true });
  const media = (f) => url(path.join(ext, "media", f));
  fs.writeFileSync(
    path.join(outDir, "webview.html"),
    webviewHtml({
      cspSource: "file:",
      nonce: "render0nonce0render0nonce0render0",
      styleUri: media("main.css"),
      scriptUris: [
        media("graphModel.js"),
        media("layout.js"),
        media("main.js"),
      ],
      prelude: [
        url(path.join(here, "themes.js")),
        url(path.join(here, "stub.js")),
      ],
    }),
  );
  const scenarios = JSON.parse(
    fs.readFileSync(path.join(here, "scenarios.json"), "utf8"),
  );
  const only = process.argv[3];
  for (const sc of scenarios) {
    if (only && sc.name !== only) continue;
    const raw = JSON.parse(
      fs.readFileSync(path.join(outDir, sc.graph), "utf8"),
    );
    const model = G.buildModel(raw);
    if (sc.focus && !model.nodes.has(sc.focus)) {
      throw new Error(`${sc.name}: focus ${sc.focus} not in ${sc.graph}`);
    }
    const file = path.join(outDir, `${sc.name}.html`);
    fs.writeFileSync(file, workbench(sc, model, raw));
    console.log(file);
  }
}

main();
