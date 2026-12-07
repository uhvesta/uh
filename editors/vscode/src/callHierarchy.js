// VS Code's built-in Call Hierarchy (peek and view) answered from the graph
// `uh graph` built: "Show Call Hierarchy" / "Peek Call Hierarchy" on any
// callable lists its callers and callees with the call lines.
const path = require("node:path");
const G = require("../media/graphModel");

// VS Code language ids of the languages uh parses.
const LANGUAGES = [
  "c",
  "cpp",
  "go",
  "java",
  "javascript",
  "javascriptreact",
  "proto",
  "proto3",
  "python",
  "rust",
  "starlark",
  "swift",
  "typescript",
  "typescriptreact",
  "zig",
];

function createCallHierarchy(vscode, service) {
  const lineRange = (line) => {
    const l = Math.max(0, (line || 1) - 1);
    return new vscode.Range(l, 0, l, 0);
  };
  const toItem = (n) => {
    const span = G.spans(n)[0];
    if (!span || !span.file || !service.root) return null;
    const kind =
      n.kind === "recursive_group"
        ? vscode.SymbolKind.Namespace
        : n.kind === "declaration"
          ? vscode.SymbolKind.Interface
          : n.owner
            ? vscode.SymbolKind.Method
            : vscode.SymbolKind.Function;
    const item = new vscode.CallHierarchyItem(
      kind,
      n.label,
      span.file,
      vscode.Uri.file(path.join(service.root, span.file)),
      new vscode.Range(
        Math.max(0, span.startLine - 1),
        0,
        Math.max(0, span.endLine - 1),
        Number.MAX_SAFE_INTEGER,
      ),
      lineRange(span.startLine),
    );
    item.uhId = n.id;
    return item;
  };
  const nodeOf = (item) => {
    const m = service.model;
    if (!m) return null;
    if (item.uhId && m.nodes.has(item.uhId)) return m.nodes.get(item.uhId);
    const rel = service.relPath(item.uri);
    return rel ? G.nodeAt(m, rel, item.selectionRange.start.line + 1) : null;
  };
  // One entry per other callable, with every line the call is made on.
  const calls = (n, dir, make) => {
    const m = service.model;
    const lines = new Map();
    for (const e of dir < 0 ? G.callers(m, n.id) : G.callees(m, n.id)) {
      const other = dir < 0 ? e.from : e.to;
      if (!lines.has(other)) lines.set(other, []);
      lines.get(other).push(...e.callLines);
    }
    const out = [];
    for (const [id, callLines] of lines) {
      const other = m.nodes.get(id);
      const item = other && !other.external ? toItem(other) : null;
      if (item) out.push(make(item, callLines.map(lineRange)));
    }
    return out;
  };
  return {
    async prepareCallHierarchy(doc, position) {
      if (!(await service.ensure(false))) return undefined;
      const rel = service.relPath(doc.uri);
      const n = rel && G.nodeAt(service.model, rel, position.line + 1);
      return (n && toItem(n)) || undefined;
    },
    provideCallHierarchyIncomingCalls(item) {
      const n = nodeOf(item);
      if (!n) return [];
      return calls(n, -1, (i, r) => new vscode.CallHierarchyIncomingCall(i, r));
    },
    provideCallHierarchyOutgoingCalls(item) {
      const n = nodeOf(item);
      if (!n) return [];
      return calls(n, 1, (i, r) => new vscode.CallHierarchyOutgoingCall(i, r));
    },
  };
}

module.exports = { createCallHierarchy, LANGUAGES };
