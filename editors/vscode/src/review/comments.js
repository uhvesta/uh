// Draft review comments through VS Code's Comments API. Drafts stay in this
// workspace's state; nothing is sent anywhere. "Copy as Markdown" is the
// only way out.

const STORE_KEY = "uh.review.comments";

/** Markdown for a review's drafts: one section per file, in line order. */
function draftsMarkdown(title, threads) {
  const byFile = new Map();
  for (const t of threads) {
    if (!t.comments.length) continue;
    if (!byFile.has(t.path)) byFile.set(t.path, []);
    byFile.get(t.path).push(t);
  }
  const out = [`## Review notes: ${title}`, ""];
  for (const file of Array.from(byFile.keys()).sort()) {
    out.push(`### ${file}`, "");
    for (const t of byFile.get(file).sort((a, b) => a.line - b.line)) {
      const where =
        (t.endLine > t.line ? `L${t.line}-${t.endLine}` : `L${t.line}`) +
        (t.side === "base" ? " (before the change)" : "");
      t.comments.forEach((c, i) => {
        const body = c.body.trim().replace(/\n/g, "\n  ");
        out.push(i === 0 ? `- **${where}**: ${body}` : `  - ${body}`);
      });
    }
    out.push("");
  }
  return out.join("\n");
}

/**
 * @param {{current: () => object|null,
 *   locate: (uri) => {file: object, side: string}|null,
 *   sideUri: (review, file, side) => object}} deps
 */
function createComments(vscode, context, deps) {
  const store = context.workspaceState;
  const controller = vscode.comments.createCommentController(
    "uh.review",
    "uh review drafts",
  );
  controller.options = {
    prompt: "Add a draft comment",
    placeHolder:
      "Draft comment. Kept on this machine; use “Copy Draft Comments as Markdown” to take it elsewhere.",
  };
  controller.commentingRangeProvider = {
    provideCommentingRanges(doc) {
      if (!deps.locate(doc.uri)) return null;
      return [new vscode.Range(0, 0, Math.max(0, doc.lineCount - 1), 0)];
    },
  };
  // Live threads of the current review -> their stored record.
  const live = new Map();

  const all = () => Object.assign({}, store.get(STORE_KEY, {}));
  const drafts = (review) => (review ? all()[review.key] || [] : []);
  const save = (review, list) => {
    const data = all();
    if (list.length) data[review.key] = list;
    else delete data[review.key];
    return store.update(STORE_KEY, data);
  };
  const toComment = (c) => ({
    body: new vscode.MarkdownString(c.body),
    mode: vscode.CommentMode.Preview,
    author: { name: "Draft" },
    timestamp: new Date(c.at),
  });
  const dress = (thread, rec) => {
    thread.comments = rec.comments.map(toComment);
    thread.label = "Draft, not posted";
    thread.contextValue = "uhDraft";
    thread.canReply = true;
  };

  /** Drops the shown threads and recreates the current review's. */
  function restore() {
    for (const t of live.keys()) t.dispose();
    live.clear();
    const review = deps.current();
    if (!review) return;
    for (const rec of drafts(review)) {
      const file = review.byPath.get(rec.path);
      if (!file) continue;
      const uri = deps.sideUri(review, file, rec.side);
      const range = new vscode.Range(
        rec.line - 1,
        0,
        (rec.endLine || rec.line) - 1,
        0,
      );
      const thread = controller.createCommentThread(uri, range, []);
      dress(thread, rec);
      live.set(thread, rec);
    }
  }

  /** The "Add Draft" button of a comment box (new thread or reply). */
  async function add(reply) {
    const review = deps.current();
    const text = reply && String(reply.text || "").trim();
    if (!review || !text) return;
    const thread = reply.thread;
    let rec = live.get(thread);
    if (!rec) {
      const hit = deps.locate(thread.uri);
      if (!hit) return;
      const start = thread.range ? thread.range.start.line + 1 : 1;
      const end = thread.range ? thread.range.end.line + 1 : start;
      rec = {
        id: `${Date.now().toString(36)}${Math.random().toString(36).slice(2, 6)}`,
        path: hit.file.path,
        side: hit.side,
        line: start,
        endLine: end,
        comments: [],
      };
      live.set(thread, rec);
    }
    rec.comments.push({ body: text, at: Date.now() });
    dress(thread, rec);
    await save(review, Array.from(live.values()));
  }

  async function remove(thread) {
    const review = deps.current();
    if (!thread || !live.has(thread)) {
      if (thread && thread.dispose) thread.dispose();
      return;
    }
    live.delete(thread);
    thread.dispose();
    if (review) await save(review, Array.from(live.values()));
  }

  async function copy() {
    const review = deps.current();
    const list = drafts(review);
    const n = list.reduce((s, t) => s + t.comments.length, 0);
    if (!review || !n) {
      vscode.window.showInformationMessage(
        "No draft comments in this review. Add one from the + in a diff's gutter.",
      );
      return "";
    }
    const md = draftsMarkdown(review.title, list);
    try {
      await vscode.env.clipboard.writeText(md);
      vscode.window.showInformationMessage(
        `Copied ${n} draft comment${n === 1 ? "" : "s"} as Markdown.`,
      );
    } catch (_err) {
      // No clipboard (some remote and browser setups): show it instead.
      const doc = await vscode.workspace.openTextDocument({
        language: "markdown",
        content: md,
      });
      await vscode.window.showTextDocument(doc);
    }
    return md;
  }

  return {
    controller,
    restore,
    add,
    remove,
    copy,
    count: () =>
      drafts(deps.current()).reduce((s, t) => s + t.comments.length, 0),
    dispose() {
      for (const t of live.keys()) t.dispose();
      controller.dispose();
    },
  };
}

module.exports = { createComments, draftsMarkdown, STORE_KEY };
