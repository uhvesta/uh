// Pure tree contents for the "Call Hierarchy" and "Unresolved Calls" views.
// extension.js wraps these descriptors in vscode.TreeItem; the render
// harness draws them directly, so both show the same data.
const G = require("../media/graphModel");

const KIND_ICON = {
  callable: "symbol-method",
  declaration: "symbol-interface",
  recursive_group: "sync",
  external: "package",
};

function nodeIcon(n) {
  if (n.isTest) return "beaker";
  if (n.external) return n.extKind === "stdlib" ? "library" : "package";
  if (n.kind === "callable" && !n.owner) return "symbol-function";
  return KIND_ICON[n.kind] || "symbol-method";
}

function kindLabel(n) {
  if (n.external) return `external ${n.extKind}`;
  if (n.kind === "recursive_group") {
    return `recursive group (${n.members.length})`;
  }
  if (n.isInitializer) return n.isTest ? "initializer, test" : "initializer";
  return n.isTest ? `${n.kind}, test` : n.kind;
}

function edgeTag(e) {
  const tags = [];
  if (e.dispatch !== "direct") tags.push(e.dispatch.replace(/_/g, " "));
  if (e.possible) tags.push("possible");
  return tags.join(", ");
}

function uniqueNeighbours(model, id, dir) {
  const list = dir < 0 ? G.callers(model, id) : G.callees(model, id);
  const seen = new Map();
  for (const e of list) {
    const other = dir < 0 ? e.from : e.to;
    if (!seen.has(other)) seen.set(other, e);
  }
  const items = [];
  for (const [other, e] of seen) {
    const n = model.nodes.get(other);
    if (n) items.push({ n, e });
  }
  items.sort(
    (a, b) =>
      Number(a.n.external) - Number(b.n.external) ||
      Number(a.n.isTest) - Number(b.n.isTest) ||
      a.n.label.localeCompare(b.n.label),
  );
  return items;
}

function hierarchyRoots(model, focusId) {
  if (!model || !focusId || !model.nodes.has(focusId)) return [];
  return [{ type: "focus", key: `f:${focusId}`, nodeId: focusId }];
}

function hierarchyChildren(model, el) {
  if (el.type === "focus") {
    return [-1, 1].map((dir) => ({
      type: "group",
      key: `${el.key}/${dir < 0 ? "callers" : "callees"}`,
      nodeId: el.nodeId,
      dir,
    }));
  }
  if (el.type === "group" || el.type === "node") {
    const dir = el.dir;
    return uniqueNeighbours(model, el.nodeId, dir).map(({ n, e }) => ({
      type: "node",
      key: `${el.key}/${n.id}`,
      nodeId: n.id,
      edge: e,
      dir,
    }));
  }
  return [];
}

function hierarchyItem(model, el) {
  const n = model.nodes.get(el.nodeId);
  if (el.type === "group") {
    const count = uniqueNeighbours(model, el.nodeId, el.dir).length;
    return {
      label: el.dir < 0 ? "Callers" : "Callees",
      description: String(count),
      icon: el.dir < 0 ? "call-incoming" : "call-outgoing",
      collapsible: count ? "expanded" : "none",
      contextValue: "group",
    };
  }
  const hasKids =
    !n.external &&
    (el.type === "focus" || uniqueNeighbours(model, n.id, el.dir).length > 0);
  let description = G.location(n);
  if (el.edge) {
    const tag = edgeTag(el.edge);
    if (tag) description += ` · ${tag}`;
  }
  const lines = [`${n.label}`, kindLabel(n)];
  if (!n.external) lines.push(`${n.file}:${n.startLine}-${n.endLine}`);
  if (el.edge && el.edge.callLines.length) {
    lines.push(`call lines ${el.edge.callLines.join(", ")}`);
  }
  if (el.edge && el.edge.reason) lines.push(`reason: ${el.edge.reason}`);
  let open = null;
  if (el.edge && el.edge.callLines.length && el.dir < 0) {
    const caller = model.nodes.get(el.edge.from);
    open = { file: caller.file, line: el.edge.callLines[0] };
  } else if (!n.external) {
    open = { file: n.file, line: n.startLine };
  }
  return {
    label: n.label,
    description,
    tooltip: lines.join("\n"),
    icon: nodeIcon(n),
    collapsible:
      el.type === "focus" ? "expanded" : hasKids ? "collapsed" : "none",
    contextValue: n.external ? "external" : "node",
    nodeId: n.id,
    open,
  };
}

function unresolvedRoots(model, focusId) {
  if (!model) return [];
  const byFile = new Map();
  for (const u of model.unresolved) {
    if (!byFile.has(u.file)) byFile.set(u.file, []);
    byFile.get(u.file).push(u);
  }
  const roots = [];
  const focus = focusId ? model.nodes.get(focusId) : null;
  const inFocus = G.unresolvedIn(model, focus);
  if (focus && inFocus.length) {
    roots.push({
      type: "ufocus",
      key: `uf:${focus.id}`,
      label: `In ${focus.label}`,
      items: inFocus,
    });
  }
  const files = Array.from(byFile.keys()).sort();
  for (const file of files) {
    const items = byFile.get(file).sort((a, b) => a.line - b.line);
    roots.push({ type: "ufile", key: `u:${file}`, label: file, items });
  }
  // Buckets this version has no special view for (for example calls on
  // opaque third-party values) are listed after the internal ones.
  for (const b of model.buckets || []) {
    const items = b.items
      .slice()
      .sort((x, y) => x.file.localeCompare(y.file) || x.line - y.line);
    roots.push({ type: "ubucket", key: `ub:${b.key}`, label: b.label, items });
  }
  return roots;
}

function unresolvedChildren(_model, el) {
  if (el.type !== "ufile" && el.type !== "ufocus" && el.type !== "ubucket") {
    return [];
  }
  return el.items.map((u, i) => ({
    type: "ucall",
    key: `${el.key}#${i}`,
    u,
    inBucket: el.type !== "ufile",
  }));
}

function unresolvedItem(_model, el) {
  if (el.type === "ucall") {
    return {
      label: el.u.expression,
      description: el.inBucket
        ? `${el.u.file}:${el.u.line} · ${el.u.reason}`
        : `L${el.u.line} · ${el.u.reason}`,
      tooltip: `${el.u.file}:${el.u.line}\n${el.u.expression}\n${el.u.reason}`,
      icon: "question",
      collapsible: "none",
      contextValue: "unresolved",
      open: { file: el.u.file, line: el.u.line },
    };
  }
  if (el.type === "ubucket") {
    return {
      label: el.label,
      description: String(el.items.length),
      tooltip: `${el.label}: ${el.items.length} call sites`,
      icon: "library",
      collapsible: "collapsed",
      contextValue: "unresolvedBucket",
    };
  }
  return {
    label: el.type === "ufocus" ? el.label : G.baseName(el.label),
    description:
      el.type === "ufocus"
        ? String(el.items.length)
        : `${dirName(el.label)} · ${el.items.length}`,
    tooltip: el.label,
    icon: el.type === "ufocus" ? "target" : "file-code",
    collapsible: el.type === "ufocus" ? "expanded" : "collapsed",
    contextValue: "unresolvedFile",
  };
}

function dirName(file) {
  const i = file.lastIndexOf("/");
  return i > 0 ? file.slice(0, i) : ".";
}

module.exports = {
  hierarchyRoots,
  hierarchyChildren,
  hierarchyItem,
  unresolvedRoots,
  unresolvedChildren,
  unresolvedItem,
  nodeIcon,
};
