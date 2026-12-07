// Pure CodeLens contents: one "N callers · M callees" lens per graph node
// declared in a file (one per member for a recursive group). extension.js
// turns these into vscode.CodeLens.
const G = require("../media/graphModel");

function plural(n, word) {
  return `${n} ${word}${n === 1 ? "" : "s"}`;
}

function lensesForFile(model, file) {
  const list = (model && model.byFile.get(file)) || [];
  const out = [];
  const counts = new Map();
  for (const s of list) {
    const n = s.node;
    let text = counts.get(n.id);
    if (text === undefined) {
      const callers = new Set(G.callers(model, n.id).map((e) => e.from)).size;
      const callees = new Set(G.callees(model, n.id).map((e) => e.to)).size;
      const parts = [plural(callers, "caller"), plural(callees, "callee")];
      const unresolved = G.unresolvedIn(model, n).length;
      if (unresolved) parts.push(`${unresolved} unresolved`);
      if (n.kind === "recursive_group") {
        parts.unshift(`↻ recursive group of ${n.members.length}`);
      }
      text = parts.join(" · ");
      counts.set(n.id, text);
    }
    out.push({ line: s.startLine, nodeId: n.id, text });
  }
  return out;
}

/**
 * Lenses on the changed functions of one file under review, counted in the
 * review's own graph: `changed · 3 callers · 5 callees · graph`.
 * @param {object} review parsed review (src/review/payload.js)
 * @param {string} file head-side path
 */
function reviewLensesForFile(review, file) {
  const out = [];
  const seen = new Set();
  for (const s of review.symbols) {
    if (s.file !== file || s.lens !== "flow" || s.status === "removed")
      continue;
    if (s.initializer || seen.has(s.startLine)) continue;
    const n = review.model.nodes.get(s.nodeId);
    if (!n) continue;
    seen.add(s.startLine);
    const callers = new Set(G.callers(review.model, n.id).map((e) => e.from))
      .size;
    const callees = new Set(G.callees(review.model, n.id).map((e) => e.to))
      .size;
    const word = s.status === "modified" ? "changed" : s.status;
    out.push({
      line: s.startLine,
      nodeId: n.id,
      text: `${word} · ${plural(callers, "caller")} · ${plural(callees, "callee")} · graph`,
    });
  }
  return out;
}

module.exports = { lensesForFile, reviewLensesForFile };
