// The opt-in real pull request check (UH_HOST_PR=<url>, see headless.js):
// the workspace is a fresh clone of the pull request's repository, `uh` and
// `gh` are the real ones, and the quick inputs and tree rows are driven
// with real keyboard and mouse input. Only reads from GitHub.
const assert = require("node:assert/strict");
const cp = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const vscode = require("vscode");
const G = require("../../media/graphModel");

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

// What the quick input shows: "list" for the open pull requests (first row
// "Enter a number or URL…"), "input" for the URL box.
const PR_INPUT = `(() => {
  const w = document.querySelector(".quick-input-widget");
  if (!w || w.style.display === "none") return null;
  const msg = w.querySelector(".quick-input-message");
  if (msg && /Pull request URL/.test(msg.textContent)) return "input";
  const rows = w.querySelectorAll(".quick-input-list .monaco-list-row");
  return rows.length && /Enter a number or URL/.test(rows[0].textContent) ? "list" : null;
})()`;
const QUICK_TITLE = `(() => {
  const w = document.querySelector(".quick-input-widget");
  return w && w.style.display !== "none" ? (w.querySelector(".quick-input-title") || {}).textContent || "" : "";
})()`;
const row = (label) =>
  `Array.from(document.querySelectorAll(".monaco-list-row .label-name")).find((e) => e.textContent === ${JSON.stringify(label)})`;

/**
 * @param {{step: Function, api: object, conf: object, root: string,
 *   waitFor: Function, snap: Function, rendered: Function}} t
 */
async function prSteps(t) {
  const { step, api, conf, root, waitFor, snap, rendered } = t;
  const R = api.review;
  const pr = conf.pr;
  const exec = (id, ...args) => vscode.commands.executeCommand(id, ...args);
  const run = (bin, args, cwd) =>
    cp
      .execFileSync(bin, args, {
        cwd: cwd || root,
        maxBuffer: 1 << 28,
        env: Object.assign({}, process.env, {
          GIT_NO_LAZY_FETCH: "1",
          GH_PROMPT_DISABLED: "1",
        }),
        stdio: ["ignore", "pipe", "pipe"],
      })
      .toString("utf8");
  const git = (...args) => run("git", ["-C", root].concat(args));
  // Read-only GitHub queries, for what the extension should agree with.
  const gh = (...args) => run("gh", args);
  const text = async (uri) =>
    (await vscode.workspace.openTextDocument(uri)).getText();
  const activeTab = () => vscode.window.tabGroups.activeTabGroup.activeTab;

  let n = 0;
  /** Real keyboard and mouse input, through headless.js. */
  async function input(steps) {
    const name = `input-${++n}`;
    const done = path.join(conf.shotsDir, `${name}.done`);
    fs.rmSync(done, { force: true });
    fs.writeFileSync(
      path.join(conf.shotsDir, `${name}.keys`),
      JSON.stringify(steps),
    );
    await waitFor(() => fs.existsSync(done), `input ${name}`, 60000);
    const r = JSON.parse(fs.readFileSync(done, "utf8"));
    if (!r.ok) throw new Error(r.error);
    return r.values;
  }

  // A real mouse click on a row of the Changes view. The pointer then
  // leaves, or the row's tooltip comes up over the rows below it.
  const clickRow = (label) =>
    input([
      { mouseTo: [700, 500] },
      { waitFor: `Boolean(${row(label)})` },
      { click: row(label) },
      { mouseTo: [700, 500] },
    ]);

  // A command that waits on a quick input nobody answers would hang the run.
  const within = (promise, what) =>
    Promise.race([
      promise,
      sleep(60000).then(async () => {
        await exec("workbench.action.closeQuickOpen");
        throw new Error(`${what} did not finish within 60 s`);
      }),
    ]);

  /** uh: Review… → Pull request… → the given text, all typed. */
  async function reviewTyped(what) {
    const done = exec("uh.review");
    await input([
      { waitFor: `${QUICK_TITLE} === "uh: Review"` },
      { text: "Pull request" },
      { wait: 400 },
      { key: "Enter" },
      { waitFor: PR_INPUT, ms: 30000 },
    ]).then(async (v) => {
      if (v[v.length - 1] === "list") {
        await input([
          { wait: 300 },
          { key: "Enter" },
          { waitFor: `${PR_INPUT} === "input"` },
        ]);
      }
    });
    await input([{ text: what }, { wait: 600 }, { key: "Enter" }]);
    return within(done, `the review of ${what}`);
  }

  const snapshot = () => ({
    refs: git("for-each-ref", "--format=%(refname) %(objectname)"),
    branches: git("branch", "--list"),
    head: git("rev-parse", "HEAD"),
    status: git("status", "--porcelain"),
  });
  const before = snapshot();
  assert.equal(before.status, "", "the clone starts clean");

  const facts = JSON.parse(
    gh(
      "pr",
      "view",
      pr.url,
      "--json",
      "number,title,state,files,baseRefOid,headRefOid,baseRefName",
    ),
  );
  const filesOf = (review) =>
    review.files.map((f) => `${f.path} +${f.added} −${f.removed}`).sort();
  const ghFiles = (f) =>
    f.files.map((x) => `${x.path} +${x.additions} −${x.deletions}`).sort();
  let mergeBase = "";

  await exec("workbench.action.closeAllEditors");
  await exec("workbench.view.extension.uh");
  await exec("uh.changes.focus");

  await step(
    `real PR by URL (${pr.owner}/${pr.repo}#${pr.number}, ${facts.state}): files and counts match GitHub`,
    async () => {
      assert.equal(
        await reviewTyped(pr.url),
        true,
        `${R.state.status}: ${R.state.error}`,
      );
      const review = R.state.review;
      assert.equal(review.kind, "pr");
      assert.equal(review.pr.number, pr.number);
      assert.equal(review.title, `#${pr.number} ${facts.title}`);
      assert.deepEqual(filesOf(review), ghFiles(facts));
      assert.equal(review.headRev, facts.headRefOid);
      return `${review.title}: ${filesOf(review).join(", ")}`;
    },
  );

  await step(
    "real PR: read with git from the merge base; the clone only gains refs/uh/pr/N",
    async () => {
      const review = R.state.review;
      mergeBase = git("merge-base", facts.baseRefOid, facts.headRefOid).trim();
      assert.equal(review.gitDir, root);
      assert.equal(review.baseRev, mergeBase);
      const after = snapshot();
      const added = after.refs
        .split("\n")
        .filter((l) => !before.refs.split("\n").includes(l));
      assert.deepEqual(added.sort(), [
        `refs/uh/pr/${pr.number}/base ${facts.baseRefOid}`,
        `refs/uh/pr/${pr.number}/head ${facts.headRefOid}`,
      ]);
      const gone = before.refs
        .split("\n")
        .filter((l) => !after.refs.split("\n").includes(l));
      assert.deepEqual(gone, [], "no ref moved or removed");
      assert.equal(after.branches, before.branches);
      assert.equal(after.head, before.head);
      assert.equal(after.status, "", "git status --porcelain is empty");
      return `merge base ${mergeBase.slice(0, 8)}, head ${facts.headRefOid.slice(0, 8)}; + ${added.map((l) => l.split(" ")[0]).join(", ")}`;
    },
  );

  await step(
    "real PR: clicking each file opens merge base against PR head",
    async () => {
      await exec("uh.changes.showFiles");
      await exec("uh.changes.viewAsList");
      const review = R.state.review;
      const out = [];
      for (const f of review.files.filter((x) => !x.binary).slice(0, 6)) {
        const label = path.posix.basename(f.path);
        // A real mouse click on the row.
        await clickRow(label);
        const tab = await waitFor(() => {
          const a = activeTab();
          return a &&
            a.input instanceof vscode.TabInputTextDiff &&
            a.label.startsWith(label)
            ? a
            : null;
        }, `the diff of ${f.path}`);
        assert.match(tab.label, new RegExp(`\\(PR #${pr.number}\\)$`));
        const { original, modified } = tab.input;
        assert.deepEqual(
          [original.scheme, modified.scheme],
          ["uh-review", "uh-review"],
        );
        if (f.change !== "added") {
          assert.equal(
            await text(original),
            git("show", `${mergeBase}:${f.oldPath || f.path}`),
            `base of ${f.path}`,
          );
        }
        if (f.change !== "removed") {
          assert.equal(
            await text(modified),
            git("show", `${facts.headRefOid}:${f.path}`),
            `head of ${f.path}`,
          );
        }
        out.push(f.path);
      }
      assert.ok(out.length > 0);
      await exec("uh.changes.viewAsTree");
      return `${out.length} files compared with git show: ${out.join(", ")}`;
    },
  );

  await step(
    "real PR: symbols, a symbol click, the file graph and the status bar",
    async () => {
      const review = R.state.review;
      assert.ok(review.symbols.length > 0, "changed symbols");
      await exec("uh.changes.showSymbols");
      const flow = review.symbols.filter(
        (s) => s.lens === "flow" && s.status !== "removed" && !s.initializer,
      );
      const sym = flow.find((s) => !s.isTest) || flow[0];
      assert.ok(sym, "a changed function");
      await clickRow(sym.label);
      await waitFor(() => {
        const e = vscode.window.activeTextEditor;
        return (
          e &&
          e.selection.active.line === sym.startLine - 1 &&
          R.locate(e.document.uri)
        );
      }, `the cursor on ${sym.label} (line ${sym.startLine})`);
      const line = vscode.window.activeTextEditor.document.lineAt(
        sym.startLine - 1,
      ).text;
      const short = sym.label.split(".").pop();
      assert.ok(
        line.includes(short),
        `line ${sym.startLine} is "${line.trim()}", expected ${short}`,
      );

      const next = rendered(
        (m) => m.mode === "file" && m.file === sym.file,
        "the file graph",
        30000,
      );
      await exec("uh.showFileGraph", { path: sym.file });
      const r = await next;
      const want = G.fileScope(review.model, sym.file, {});
      assert.equal(r.nodes, want.ids.length);
      assert.ok(r.changed > 0, `${r.changed} changed callables drawn`);
      assert.ok(
        r.drawnWidth <= r.stageWidth,
        `drawn ${r.drawnWidth}px in ${r.stageWidth}px`,
      );

      const [bar] = await input([
        {
          eval: `(Array.from(document.querySelectorAll(".statusbar-item")).find((e) => e.textContent.includes("#${pr.number}")) || {}).textContent || ""`,
        },
      ]);
      assert.ok(
        bar.includes(`#${pr.number} ${facts.title}`.slice(0, 30)),
        `status bar: "${bar}"`,
      );
      assert.match(String(R.view.message), new RegExp(`^#${pr.number} `));
      return `${review.symbols.length} symbols; ${sym.label} at line ${sym.startLine}; graph of ${sym.file}: ${r.nodes} nodes, ${r.changed} changed; status bar "${bar.trim()}"`;
    },
  );

  if (facts.state === "OPEN") {
    await step(
      "real PR picked from the open pull requests gh lists",
      async () => {
        const key = R.state.review.key;
        await R.close();
        const done = exec("uh.reviewPullRequest");
        const [, , rows] = await input([
          { waitFor: `${PR_INPUT} === "list"`, ms: 30000 },
          { text: String(pr.number) },
          {
            waitFor: `Array.from(document.querySelectorAll(".quick-input-widget .quick-input-list .monaco-list-row")).map((r) => r.getAttribute("aria-label") || r.textContent).filter((l) => l.includes("#${pr.number}")).join("|")`,
          },
          // A real click on its row (which row has the focus after
          // filtering is the quick pick's business).
          {
            click: `Array.from(document.querySelectorAll(".quick-input-widget .quick-input-list .monaco-list-row")).find((r) => (r.getAttribute("aria-label") || r.textContent).includes("#${pr.number}"))`,
          },
        ]);
        assert.equal(
          await within(done, "the picked pull request"),
          true,
          `${R.state.status}: ${R.state.error}`,
        );
        assert.equal(R.state.review.key, key);
        return rows.slice(0, 120);
      },
    );
  }

  await step("real PR by #N: the same review", async () => {
    const key = R.state.review.key;
    await R.close();
    assert.equal(
      await reviewTyped(`#${pr.number}`),
      true,
      `${R.state.status}: ${R.state.error}`,
    );
    assert.equal(R.state.review.key, key);
    assert.deepEqual(filesOf(R.state.review), ghFiles(facts));
    return R.state.review.title;
  });

  if (conf.foreignPr) {
    await step(
      "a PR of another repository: read without touching the open clone",
      async () => {
        const m = /^https:\/\/[^/]+\/([^/]+)\/([^/]+)\/pull\/(\d+)/.exec(
          conf.foreignPr,
        );
        const other = JSON.parse(
          gh(
            "pr",
            "view",
            conf.foreignPr,
            "--json",
            "number,title,state,files,baseRefOid,headRefOid",
          ),
        );
        const refs = snapshot();
        assert.equal(
          await reviewTyped(conf.foreignPr),
          true,
          `${R.state.status}: ${R.state.error}`,
        );
        const review = R.state.review;
        assert.equal(review.title, `#${other.number} ${other.title}`);
        assert.deepEqual(filesOf(review), ghFiles(other));
        assert.deepEqual(
          snapshot(),
          refs,
          "nothing fetched into the open clone",
        );
        // Where the text comes from is said in the view.
        const cache = path.join(
          conf.cacheDir,
          "github.com",
          m[1],
          `${m[2]}.git`,
        );
        assert.match(
          String(R.view.message),
          /read from uh's clone cache|text from the review payload/,
        );
        if (review.gitDir) assert.equal(review.gitDir, cache);
        // Against GitHub itself: the merge base and head blobs.
        const base = gh(
          "api",
          `repos/${m[1]}/${m[2]}/compare/${other.baseRefOid}...${other.headRefOid}`,
          "--jq",
          ".merge_base_commit.sha",
        ).trim();
        const raw = (sha, p) =>
          gh(
            "api",
            "-H",
            "Accept: application/vnd.github.raw",
            `repos/${m[1]}/${m[2]}/contents/${p.split("/").map(encodeURIComponent).join("/")}?ref=${sha}`,
          );
        const out = [];
        for (const f of review.files
          .filter((x) => !x.binary && x.change === "modified")
          .slice(0, 3)) {
          const [left, right, title] = R.diffArgs(f);
          assert.match(title, new RegExp(`\\(PR #${other.number}\\)$`));
          assert.deepEqual(
            [left.scheme, right.scheme],
            ["uh-review", "uh-review"],
          );
          assert.equal(
            await text(left),
            raw(base, f.path),
            `base of ${f.path}`,
          );
          assert.equal(
            await text(right),
            raw(other.headRefOid, f.path),
            `head of ${f.path}`,
          );
          out.push(f.path);
        }
        assert.ok(out.length > 0, "a modified text file to compare");
        const note = String(R.view.message).split(" · ").pop();
        return `${review.title} (${other.state}): ${review.files.length} files; ${out.length} compared with GitHub's blobs; ${note}`;
      },
    );
  }

  await step(
    "real PR by N: reviewed with the diff and the file graph side by side",
    async () => {
      await exec("workbench.action.closeAllEditors");
      if (api.panel()) api.panel().panel.dispose();
      assert.equal(
        await reviewTyped(String(pr.number)),
        true,
        `${R.state.status}: ${R.state.error}`,
      );
      const review = R.state.review;
      assert.equal(review.pr.number, pr.number);
      assert.deepEqual(snapshot().status, "");
      await exec("uh.changes.showFiles");
      const has = (x) =>
        review.symbols.some((s) => s.file === x.path && s.lens === "flow");
      const f =
        review.files.find((x) => has(x) && !x.isTest) ||
        review.files.find(has) ||
        review.files[0];
      const label = path.posix.basename(f.path);
      await clickRow(label);
      await waitFor(
        () =>
          activeTab() && activeTab().input instanceof vscode.TabInputTextDiff,
        "the diff",
      );
      const next = rendered(
        (m) => m.mode === "file" && m.file === f.path,
        "the file graph",
        30000,
      );
      await exec("uh.showFileGraph", { path: f.path });
      await next;
      await R.setViewed([review.files[review.files.length - 1].path], true);
      // For the picture: no workspace-trust banner, focus in the diff.
      const close = `Array.from(document.querySelectorAll(".part.banner *")).find((e) => /close/i.test(e.getAttribute("aria-label") || "") || /codicon-close/.test(String(e.className)))`;
      const [banner] = await input([{ eval: `Boolean(${close})` }]);
      if (banner) await input([{ click: close }, { mouseTo: [700, 500] }]);
      await exec("workbench.action.focusFirstEditorGroup");
      await sleep(1500);
      await snap("real-pr-dark");
      return `${review.title}; ${f.path}`;
    },
  );

  await exec("uh.changes.focus");
  return {
    key: R.state.review.key,
    files: R.state.review.files.length,
    viewed: R.state.review.files.filter((x) => R.isViewed(x.path)).length,
  };
}

module.exports = { prSteps };
