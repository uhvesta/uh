// One line from a scenario's recorded webview messages (render.sh).
const fs = require("node:fs");

let msgs = [];
try {
  msgs = JSON.parse(fs.readFileSync(process.argv[2], "utf8") || "[]");
} catch (_err) {
  msgs = [];
}
const errors = msgs.filter((m) => m.type === "webviewError");
const r = msgs.filter((m) => m.type === "rendered").pop();
const posted = msgs.find((m) => m.type === "posted");
if (!r) {
  console.log("NO RENDER");
} else {
  const parts = [`${r.view}/${r.mode}`];
  if (r.view === "graph") {
    parts.push(
      `${r.nodes} nodes, ${r.edges} edges, ${r.parts} part(s), ` +
        `model ${r.modelMs} ms, draw ${r.ms} ms (layout ${r.layoutMs} ms)`,
    );
  } else if (r.rows !== undefined) {
    parts.push(`${r.rows} rows in ${r.ms} ms`);
  }
  if (posted) parts.push(`graph posted in ${posted.ms} ms`);
  parts.push(`of ${r.totalNodes} nodes`);
  if (!r.cssLoaded) parts.push("CSS NOT LOADED");
  if (errors.length)
    parts.push(`ERRORS: ${errors.map((e) => e.text).join("; ")}`);
  console.log(parts.join(" · "));
}
