// Stub-host tests of the review flow (run by test/run.js): payload reading,
// both sides of a file through real `git`, the Changes tree, and the
// commands driven with a fake `uh`, a fake `gh` and scratch repositories.
const assert = require("node:assert/strict");
const cp = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");

const G = require("../media/graphModel");
const P = require("../src/review/payload");
const T = require("../src/review/changesTree");
const exec = require("../src/review/exec");
const { createContentProvider } = require("../src/review/contentProvider");
const { draftsMarkdown } = require("../src/review/comments");
const { reviewArgs } = require("../src/review/commands");
const { reviewLensesForFile } = require("../src/lens");
const { createCallHierarchy } = require("../src/callHierarchy");
const { createStub } = require("./vscode-stub");
const { makeReviewRepo, GIT_ENV } = require("./review-repo");

const fixture = JSON.parse(
  fs.readFileSync(path.join(__dirname, "review-fixture.json"), "utf8"),
);
const clone = (v) => JSON.parse(JSON.stringify(v));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
async function until(pred, what) {
  for (let i = 0; i < 400; i++) {
    const v = await pred();
    if (v) return v;
    await sleep(10);
  }
  throw new Error(`timed out waiting for ${what}`);
}

// ---------------------------------------------------------------- scratch

const tmp = fs.realpathSync(
  fs.mkdtempSync(path.join(os.tmpdir(), "uh-review-")),
);
process.on("exit", () => fs.rmSync(tmp, { recursive: true, force: true }));
// Nothing here may read the user's clone cache or git configuration.
process.env.UHDIFF_REPO_CACHE_DIR = path.join(tmp, "no-cache");
Object.assign(process.env, {
  GIT_CONFIG_GLOBAL: GIT_ENV.GIT_CONFIG_GLOBAL,
  GIT_CONFIG_NOSYSTEM: GIT_ENV.GIT_CONFIG_NOSYSTEM,
});

const gitIn = (dir, ...args) =>
  cp
    .execFileSync("git", ["-C", dir].concat(args), {
      env: Object.assign({}, process.env, GIT_ENV),
      maxBuffer: 1 << 28,
      stdio: ["ignore", "pipe", "pipe"],
    })
    .toString("utf8");

let shared = null;
/** The scratch repository of review-repo.js, built once. */
function repo() {
  if (!shared) shared = makeReviewRepo(path.join(tmp, "repo"));
  return shared;
}

/** A fixture payload as `uh` would print it for the scratch repository. */
function payload(name, r) {
  const raw = clone(fixture[name]);
  const src = raw.source;
  src.repo_path = r.dir;
  if (name === "branch") {
    src.compare.command = `uh review ${r.dir} main...feature/refunds`;
    src.merge_base_sha = r.initial;
    src.base_sha = r.mainTip;
    src.head_sha = r.head;
  } else {
    src.merge_base_sha = r.head;
    src.base_sha = r.head;
  }
  return raw;
}

/** The branch payload relabelled as pull request #7 of acme/ledger. */
function prPayload(r) {
  const raw = payload("branch", r);
  Object.assign(raw.source, {
    kind: "github_pr",
    title: "Refunds",
    repo: "acme/ledger",
    pr_number: 7,
    pr_url: "https://github.com/acme/ledger/pull/7",
    pr_state: "OPEN",
    // What GitHub reports: the base branch's tip, not the merge base.
    merge_base_sha: r.mainTip,
    base_sha: r.mainTip,
    compare: { kind: "pr", summary: "Pull request #7" },
  });
  delete raw.source.repo_path;
  delete raw.source.commits;
  return raw;
}

function script(file, text) {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
  fs.chmodSync(file, 0o755);
  return file;
}

let fakes = 0;
/**
 * A `uh` that logs its arguments and prints a canned payload: the pull
 * request for a URL, the branch comparison for a range, else the
 * uncommitted changes. `fail` and `garbage` in the arguments misbehave.
 */
function fakeUh(r) {
  const dir = path.join(tmp, `fake-${++fakes}`);
  fs.mkdirSync(dir, { recursive: true });
  const file = (name, data) => {
    const p = path.join(dir, `${name}.json`);
    fs.writeFileSync(p, JSON.stringify(data));
    return p;
  };
  const log = path.join(dir, "uh.log");
  const bin = script(
    path.join(dir, "uh"),
    `#!/bin/sh
echo "$*" >> '${log}'
case "$*" in
  graph*) echo '{"nodes":[],"edges":[]}' ;;
  *fail*) echo "uhdiff: no such revision" >&2; exit 2 ;;
  *garbage*) echo "not json" ;;
  *notareview*) echo '{"nodes":[],"edges":[]}' ;;
  *"/pull/"*) cat '${file("pr", prPayload(r))}' ;;
  *"..."*) cat '${file("branch", payload("branch", r))}' ;;
  *) cat '${file("uncommitted", payload("uncommitted", r))}' ;;
esac
`,
  );
  const calls = () =>
    fs.existsSync(log) ? fs.readFileSync(log, "utf8").trim().split("\n") : [];
  return { dir, bin, calls };
}

/** A `gh` that lists two open pull requests and refuses everything else. */
function fakeGh(dir) {
  const log = path.join(dir, "gh.log");
  const bin = script(
    path.join(dir, "gh"),
    `#!/bin/sh
echo "$*" >> '${log}'
case "$1 $2" in
  "pr list") echo '[{"number":7,"title":"Refunds","headRefName":"feature/refunds","author":{"login":"ada"},"isDraft":false,"url":"https://github.com/acme/ledger/pull/7"},{"number":9,"title":"SEPA fees","headRefName":"sepa","author":{"login":"lin"},"isDraft":true,"url":"https://github.com/acme/ledger/pull/9"}]' ;;
  *) echo "fake gh: unsupported: $*" >&2; exit 1 ;;
esac
`,
  );
  const calls = () =>
    fs.existsSync(log) ? fs.readFileSync(log, "utf8").trim().split("\n") : [];
  return { bin, calls };
}

async function withPath(dir, fn) {
  const before = process.env.PATH;
  process.env.PATH = `${dir}${path.delimiter}${before}`;
  try {
    return await fn();
  } finally {
    process.env.PATH = before;
  }
}

/**
 * @param {Function} test registers a test (run.js)
 * @param {{loadExtension: Function, fakeContext: Function, pkg: object}} h
 */
function register(test, h) {
  /** The extension activated on a folder, with a fake `uh`. */
  function host(folder, r, opts) {
    const o = opts || {};
    const fake = o.fake || fakeUh(r);
    const s = h.loadExtension(Object.assign({ path: fake.bin }, o.settings));
    s.vscode.workspace.workspaceFolders = [{ uri: { fsPath: folder } }];
    const ctx = h.fakeContext();
    if (o.workspaceState) ctx.workspaceState = o.workspaceState;
    const api = s.extension.activate(ctx);
    const cmd = (id, ...args) => s.rec.commands.get(id)(...args);
    const rows = () => {
      const out = [];
      const walk = (el) => {
        for (const c of api.review.provider.getChildren(el)) {
          out.push({ el: c, item: api.review.provider.getTreeItem(c) });
          walk(c);
        }
      };
      walk(undefined);
      return out;
    };
    const dispose = () => ctx.subscriptions.forEach((d) => d.dispose());
    return Object.assign({}, s, {
      ctx,
      api,
      R: api.review,
      fake,
      cmd,
      rows,
      dispose,
    });
  }

  // -------------------------------------------------------------- payload

  test("review payload: files, sides, keys and titles", () => {
    const r = repo();
    const branch = P.parseReview(payload("branch", r), {
      kind: "range",
      root: r.dir,
      base: "main",
      head: "feature/refunds",
    });
    assert.equal(branch.kind, "range");
    assert.equal(branch.title, "main ↔ feature/refunds");
    assert.equal(branch.key, `range:${r.dir}:main...feature/refunds`);
    assert.equal(branch.baseRev, r.initial, "the merge base, not main's tip");
    assert.equal(branch.baseTip, r.mainTip);
    assert.equal(branch.headRev, r.head);
    assert.equal(branch.workingTree, false);
    assert.equal(
      branch.summary,
      "Changes on feature/refunds since it left main",
    );
    assert.deepEqual(
      branch.files.map((f) => `${f.change[0]} ${f.path}`),
      [
        "m assets/logo.bin",
        "m docs/release notes.md",
        "m go/ledger.go",
        "r go/legacy.go",
        "a go/refund.go",
        "m go/service.go",
        "r python/fee_table.py",
        "m python/router.py",
        "m rust/pricing.rs",
        "m win/crlf.txt",
      ],
    );
    assert.equal(
      branch.byPath.get("python/fees.py").path,
      "python/fee_table.py",
    );
    assert.equal(
      branch.byPath.get("python/fee_table.py").oldPath,
      "python/fees.py",
    );
    assert.equal(branch.byPath.get("assets/logo.bin").binary, true);
    const ledger = branch.byPath.get("go/ledger.go");
    assert.deepEqual(
      [ledger.added, ledger.removed, ledger.hunks.length > 1],
      [18, 4, true],
    );
    assert.deepEqual(P.totals(branch), { files: 10, added: 94, removed: 19 });
    assert.ok(branch.model.nodes.has("go/ledger.go::MemoryLedger.Reverse"));

    const unc = P.parseReview(payload("uncommitted", r), {
      kind: "uncommitted",
      root: r.dir,
    });
    assert.equal(unc.kind, "uncommitted");
    assert.equal(unc.title, "Uncommitted changes");
    assert.equal(unc.sides, "HEAD ↔ Working Tree");
    assert.equal(unc.key, `uncommitted:${r.dir}`);
    assert.equal(unc.workingTree, true);
    assert.equal(unc.headRev, null);
    assert.equal(unc.baseRev, r.head);
    assert.equal(unc.untracked, 1);

    const pr = P.parseReview(prPayload(r), {
      kind: "pr",
      url: "https://github.com/acme/ledger/pull/7",
    });
    assert.equal(pr.kind, "pr");
    assert.equal(pr.title, "#7 Refunds");
    assert.equal(pr.sides, "PR #7");
    assert.equal(pr.key, "pr:https://github.com/acme/ledger/pull/7");
    assert.equal(pr.repoPath, "");

    // `a..b`: the two tips, when the CLI says that is what it compared.
    const direct = payload("branch", r);
    direct.source.compare.kind = "direct";
    assert.equal(P.parseReview(direct, {}).baseRev, r.mainTip);

    // "Uncommitted changes" on a clean tree: the CLI shows something else.
    const clean = P.parseReview(payload("branch", r), {
      kind: "uncommitted",
      root: r.dir,
    });
    assert.equal(clean.kind, "range");
    assert.equal(clean.title, "main ↔ feature/refunds");
    assert.equal(
      clean.note,
      "nothing uncommitted; showing feature/refunds vs main",
    );
    const old = payload("branch", r);
    delete old.source.compare;
    const last = P.parseReview(old, { kind: "uncommitted", root: r.dir });
    assert.match(last.title, /^Last commit [0-9a-f]{8}$/);
    assert.equal(last.note, "nothing uncommitted; showing the last commit");
  });

  test("review payload: unknown fields ignored, missing and malformed ones tolerated", () => {
    for (const raw of [null, undefined, 3, "x", [], {}]) {
      const r = P.parseReview(raw, null);
      assert.deepEqual(
        [r.files.length, r.symbols.length, r.model.stats.nodes],
        [0, 0, 0],
      );
      assert.equal(typeof r.title, "string");
    }
    const r = P.parseReview(
      {
        schema_version: 9,
        some_future_key: { deep: [1] },
        source: { kind: "git", base_ref: 7, head_ref: "topic", future: true },
        files: [
          null,
          "x",
          { path: 5 },
          { path: "same.go", change: "unchanged" },
          { path: "a.go", change: "weird", hunks: "nope", added: "3" },
          {
            path: "b.go",
            change: "deleted",
            hunks: [null, { lines: [null, { kind: "del" }] }],
            new_lines: [1, "x"],
          },
        ],
        functions_dag: {
          nodes: [
            null,
            { id: 5 },
            { id: "a.go::f", changed: true, file: "a.go", start_line: 3 },
            { id: "a.go::g", status: "added", members: "x" },
          ],
          edges: [
            null,
            { from: "a.go::f" },
            { from: "a.go::f", to: "a.go::g", call_lines: "x" },
          ],
          external_boundaries: "nope",
        },
        types_dag: "nope",
        base_source_cache: [],
      },
      { kind: "range", base: "main", head: "topic" },
    );
    assert.deepEqual(
      r.files.map((f) => [f.path, f.change, f.added, f.hunks.length]),
      [
        ["a.go", "modified", 0, 0],
        ["b.go", "removed", 0, 1],
      ],
    );
    assert.deepEqual(r.files[1].newLines, ["", "x"]);
    assert.deepEqual(
      r.symbols.map((s) => [s.label, s.status, s.startLine]),
      [
        ["g", "added", 0],
        ["f", "modified", 3],
      ],
    );
    assert.equal(r.title, "main ↔ topic");
    assert.equal(r.model.stats.nodes, 2);
    assert.equal(P.textFromPayload(r, r.files[0], "head"), null);
  });

  test("review payload: changed symbols are listed as docs/review.md says", () => {
    const r = repo();
    const branch = P.parseReview(payload("branch", r), {});
    assert.deepEqual(
      branch.symbols.map(
        (s) => `${s.file} ${s.label} ${s.status} ${s.startLine}`,
      ),
      [
        "go/ledger.go top-level code added 9",
        "go/ledger.go MemoryLedger.PostEntry modified 49",
        "go/ledger.go MemoryLedger.JournalLen removed 81",
        "go/ledger.go MemoryLedger.Reverse added 85",
        "go/legacy.go ledger.LegacyBalance removed 4",
        "go/legacy.go ledger.legacyHasFunds removed 8",
        "go/refund.go ledger.RefundRequest added 6",
        "go/refund.go TransferService.validateRefund added 13",
        "go/refund.go TransferService.ExecuteRefund added 27",
        "go/refund.go TransferService.refundedFee added 53",
        "go/service.go TransferService.ExecuteTransfer modified 97",
        "python/router.py PaymentRouter modified 37",
        "python/router.py PaymentRouter.estimate_fee_breakdown modified 100",
        "python/router.py PaymentRouter._fee_for added 106",
        "rust/pricing.rs apply_tier_discount modified 41",
      ],
    );
    const icon = (label) => branch.symbols.find((s) => s.label === label).icon;
    assert.equal(icon("ledger.RefundRequest"), "symbol-struct");
    assert.equal(icon("PaymentRouter"), "symbol-class");
    assert.equal(icon("MemoryLedger.Reverse"), "symbol-method");
    assert.equal(icon("apply_tier_discount"), "symbol-function");
    assert.equal(icon("top-level code"), "symbol-namespace");

    // A recursive group: one row per member whose own lines changed.
    const hunk = (start, text) => ({
      header: `@@ -${start},1 +${start},2 @@`,
      old_start: start,
      old_count: 1,
      new_start: start,
      new_count: 2,
      lines: [
        { kind: "context", text: "x" },
        { kind: "add", text },
      ],
    });
    const group = (members) => ({
      id: "scc::r.go::ping",
      kind: "recursive_group",
      name: "ping",
      qualified_name: "ping",
      file: "r.go",
      start_line: 1,
      end_line: 5,
      changed: true,
      status: "modified",
      members,
    });
    const member = (name, a, b) => ({
      id: `r.go::${name}`,
      name,
      qualified_name: name,
      file: "r.go",
      start_line: a,
      end_line: b,
      changed: true,
    });
    const file = {
      path: "r.go",
      change: "modified",
      hunks: [hunk(20, "pong()")],
    };
    let got = P.changedSymbols({
      files: [file],
      functions_dag: {
        nodes: [group([member("ping", 1, 5), member("pong", 20, 24)])],
      },
    });
    assert.deepEqual(
      got.map((s) => [s.label, s.startLine, s.endLine, s.group]),
      [["pong", 20, 24, "scc::r.go::ping"]],
    );
    // An older binary repeats the group's lines on every member: one row.
    got = P.changedSymbols({
      files: [file],
      functions_dag: {
        nodes: [group([member("ping", 1, 5), member("pong", 1, 5)])],
      },
    });
    assert.deepEqual(
      got.map((s) => [s.label, s.startLine, s.icon]),
      [["ping ⇄ pong", 1, "sync"]],
    );

    // Initializer code: only for a changed line outside every other symbol.
    const init = (name, flag) =>
      Object.assign(
        {
          id: `m.py::${name}`,
          name,
          qualified_name: name,
          file: "m.py",
          start_line: 1,
          end_line: 40,
          changed: true,
          status: "modified",
        },
        flag ? { is_initializer: true } : {},
      );
    const fn = {
      id: "m.py::run",
      name: "run",
      qualified_name: "run",
      file: "m.py",
      start_line: 10,
      end_line: 30,
      changed: true,
      status: "modified",
    };
    const inside = {
      path: "m.py",
      change: "modified",
      hunks: [hunk(12, "y = 1")],
    };
    const outside = {
      path: "m.py",
      change: "modified",
      hunks: [hunk(12, "y = 1"), hunk(35, "main()")],
    };
    const labels = (f, n) =>
      P.changedSymbols({ files: [f], functions_dag: { nodes: [n, fn] } }).map(
        (s) => s.label,
      );
    assert.deepEqual(labels(inside, init("module-init", true)), ["run"]);
    assert.deepEqual(labels(outside, init("module-init", true)), [
      "top-level code",
      "run",
    ]);
    const java = Object.assign(init("static_init", true), {
      qualified_name: "com/acme/Pay.static_init",
    });
    assert.deepEqual(labels(outside, java), [
      "static initializer (Pay)",
      "run",
    ]);
    // Only the flag counts: a function may be called `module_init`.
    assert.deepEqual(labels(inside, init("module_init", false)), [
      "module_init",
      "run",
    ]);
  });

  test("review payload: base lines map to head lines across hunks", () => {
    const add = { kind: "add", text: "+" };
    const del = { kind: "del", text: "-" };
    const file = {
      hunks: [
        // Lines 3-4 replaced by one line; two lines inserted after old 10;
        // old 20-21 deleted.
        {
          oldStart: 3,
          oldCount: 2,
          newStart: 3,
          newCount: 1,
          lines: [del, del, add],
        },
        {
          oldStart: 10,
          oldCount: 0,
          newStart: 10,
          newCount: 2,
          lines: [add, add],
        },
        {
          oldStart: 20,
          oldCount: 2,
          newStart: 20,
          newCount: 0,
          lines: [del, del],
        },
      ],
    };
    const at = (n) => P.newLineForOld(file, n);
    assert.deepEqual(
      [1, 2, 3, 4, 5, 10, 11, 19, 20, 21, 22, 30].map(at),
      [1, 2, 3, 3, 4, 9, 12, 20, 21, 21, 21, 29],
    );
    // A removed function is shown where it used to be on the head side.
    const r = repo();
    const review = P.parseReview(payload("branch", r), {});
    const gone = review.symbols.find(
      (s) => s.label === "MemoryLedger.JournalLen",
    );
    const line = P.symbolLine(review, gone);
    const head = gitIn(r.dir, "show", `${r.head}:go/ledger.go`).split("\n");
    assert.match(head[line - 1], /Reverse posts the opposite/);
    const kept = review.symbols.find((s) => s.label === "MemoryLedger.Reverse");
    assert.equal(P.symbolLine(review, kept), 85);
  });

  test("review payload: both sides of every text file rebuild exactly", () => {
    const r = repo();
    const review = P.parseReview(payload("branch", r), {});
    let checked = 0;
    for (const f of review.files) {
      if (f.binary) continue;
      const lf = (s) => s.replace(/\r\n/g, "\n");
      if (f.change !== "removed") {
        assert.equal(
          P.textFromPayload(review, f, "head"),
          lf(gitIn(r.dir, "show", `${r.head}:${f.path}`)),
          `head of ${f.path}`,
        );
        checked++;
      } else assert.equal(P.textFromPayload(review, f, "head"), null);
      if (f.change !== "added") {
        assert.equal(
          P.textFromPayload(review, f, "base"),
          lf(gitIn(r.dir, "show", `${r.initial}:${f.oldPath || f.path}`)),
          `base of ${f.path}`,
        );
        checked++;
      } else assert.equal(P.textFromPayload(review, f, "base"), null);
    }
    assert.equal(checked, 16);
    // Without the full head text, only the hunks can be shown, and say so.
    const partial = Object.assign({}, review.byPath.get("go/ledger.go"), {
      newLines: null,
    });
    const text = P.textFromPayload(
      Object.assign({}, review, { baseCache: {} }),
      partial,
      "base",
    );
    assert.match(
      text,
      /^\(only the changed parts of this file are in the review payload\)\n\n@@ /,
    );
  });

  // ------------------------------------------------------- content provider

  test("content provider: base and head of each kind of file through git", async () => {
    const r = repo();
    const { vscode } = createStub();
    const content = createContentProvider(vscode);
    const review = P.parseReview(payload("branch", r), {});
    Object.assign(review, {
      gitDir: r.dir,
      headCheckedOut: true,
      dirty: new Set(["go/refund.go"]),
    });
    content.register(review);
    const side = (p, s) => content.sideUri(review, review.byPath.get(p), s);
    const read = (p, s) => content.read(side(p, s));
    const show = (rev, p) => gitIn(r.dir, "show", `${rev}:${p}`);

    // Modified, not edited since the head commit: the file itself.
    let base = side("go/ledger.go", "base");
    let head = side("go/ledger.go", "head");
    assert.equal(base.scheme, "uh-review");
    assert.deepEqual(JSON.parse(base.query), {
      p: "go/ledger.go",
      side: "base",
      rev: r.initial,
      dir: r.dir,
      n: 1,
    });
    assert.equal(head.scheme, "file");
    assert.equal(head.fsPath, path.join(r.dir, "go/ledger.go"));
    // Same path on both sides, as with `git:` documents.
    assert.equal(base.path, head.path);
    assert.equal(await content.read(base), show(r.initial, "go/ledger.go"));
    assert.deepEqual(content.parse(base).path, "go/ledger.go");

    // Edited locally: the head commit's blob, not the working tree.
    head = side("go/refund.go", "head");
    assert.equal(head.scheme, "uh-review");
    assert.equal(await content.read(head), show(r.head, "go/refund.go"));
    assert.notEqual(
      await content.read(head),
      fs.readFileSync(path.join(r.dir, "go/refund.go"), "utf8"),
    );
    // Added: nothing on the base side. Removed: nothing on the head side.
    assert.equal(JSON.parse(side("go/refund.go", "base").query).empty, true);
    assert.equal(await read("go/refund.go", "base"), "");
    assert.equal(await read("go/legacy.go", "head"), "");
    assert.equal(
      await read("go/legacy.go", "base"),
      show(r.initial, "go/legacy.go"),
    );
    // Renamed: the base side is the old path.
    base = side("python/fee_table.py", "base");
    assert.equal(content.parse(base).path, "python/fees.py");
    assert.equal(await content.read(base), show(r.initial, "python/fees.py"));
    // A path with spaces; CRLF line endings survive; binary is not dumped.
    assert.equal(
      await read("docs/release notes.md", "base"),
      show(r.initial, "docs/release notes.md"),
    );
    const crlf = await read("win/crlf.txt", "base");
    assert.equal(crlf, show(r.initial, "win/crlf.txt"));
    assert.match(crlf, /\r\n/);
    assert.equal(
      await read("assets/logo.bin", "base"),
      "Binary file (14 bytes): not shown.\n",
    );

    // Uncommitted changes: HEAD against the files themselves.
    const unc = P.parseReview(payload("uncommitted", r), {});
    Object.assign(unc, { gitDir: r.dir });
    content.register(unc);
    const f = unc.byPath.get("go/refund.go");
    assert.equal(content.sideUri(unc, f, "head").scheme, "file");
    assert.equal(
      await content.read(content.sideUri(unc, f, "base")),
      show("HEAD", "go/refund.go"),
    );

    // No git directory to read from (a pull request of another
    // repository): rebuilt from the payload.
    const far = P.parseReview(prPayload(r), {});
    Object.assign(far, { gitDir: "" });
    content.register(far);
    const ledger = far.byPath.get("go/ledger.go");
    const farBase = content.sideUri(far, ledger, "base");
    assert.equal(farBase.path, "/go/ledger.go");
    assert.equal(await content.read(farBase), show(r.initial, "go/ledger.go"));
    assert.equal(
      await content.read(content.sideUri(far, ledger, "head")),
      show(r.head, "go/ledger.go"),
    );
    assert.equal(
      await content.read(
        content.sideUri(far, far.byPath.get("assets/logo.bin"), "head"),
      ),
      "Binary file: not shown.\n",
    );
    // A revision git does not have falls back to the payload as well.
    Object.assign(review, { baseRev: "0".repeat(40) });
    assert.equal(
      await read("go/ledger.go", "base"),
      show(r.initial, "go/ledger.go"),
    );
    // A tab left over from a review this window no longer knows.
    const stale = vscode.Uri.from({
      scheme: "uh-review",
      path: "/x.go",
      query: '{"side":"base","n":99}',
    });
    assert.equal(
      await content.read(stale),
      "Open the review again to load x.go.\n",
    );
    assert.equal(
      await content.provider.provideTextDocumentContent(stale),
      "Open the review again to load x.go.\n",
    );
  });

  // ------------------------------------------------------------ tree model

  test("changes tree: folders, flat list, symbols and their rows", () => {
    const r = repo();
    const review = P.parseReview(payload("branch", r), {});
    const viewed = new Set(["go/ledger.go"]);
    const ctx = (layout) => ({ viewed: (p) => viewed.has(p), layout });
    const item = (el, layout) => T.item(review, el, ctx(layout || "tree"));

    const tree = T.roots(review, "files", "tree");
    assert.deepEqual(
      tree.map((e) => `${e.type} ${e.label}`),
      [
        "folder assets",
        "folder docs",
        "folder go",
        "folder python",
        "folder rust",
        "folder win",
      ],
    );
    const go = tree[2];
    assert.deepEqual(
      T.children(review, go).map((e) => e.path),
      ["go/ledger.go", "go/legacy.go", "go/refund.go", "go/service.go"],
    );
    assert.deepEqual(T.filesOf(go), [
      "go/ledger.go",
      "go/legacy.go",
      "go/refund.go",
      "go/service.go",
    ]);
    let d = item(go);
    assert.deepEqual(
      [d.label, d.description, d.checked, d.collapsible, d.folder],
      ["go", "4", false, "expanded", "go"],
    );
    viewed.add("go/legacy.go").add("go/refund.go").add("go/service.go");
    assert.equal(
      item(go).checked,
      true,
      "a folder is viewed when every file in it is",
    );

    const [ledger, legacy] = T.children(review, go);
    d = item(ledger);
    assert.deepEqual(
      [d.label, d.description, d.file, d.checked, d.contextValue, d.open.path],
      ["ledger.go", "+18 −4", "go/ledger.go", true, "file", "go/ledger.go"],
    );
    assert.match(
      d.tooltip,
      /^go\/ledger\.go \(changed\)\n18 added, 4 removed$/,
    );
    assert.equal(item(legacy).contextValue, "removedFile");

    const list = T.roots(review, "files", "list");
    assert.equal(list.length, 10);
    assert.ok(list.every((e) => e.type === "file"));
    const by = (p) =>
      item(
        list.find((e) => e.path === p),
        "list",
      );
    assert.equal(
      by("python/fee_table.py").description,
      "python · ← fees.py · +1 −0",
    );
    assert.equal(by("assets/logo.bin").description, "assets · binary");
    assert.equal(by("docs/release notes.md").label, "release notes.md");
    assert.deepEqual(
      [T.BADGE.added, T.BADGE.modified, T.BADGE.removed, T.BADGE.renamed],
      ["A", "M", "D", "R"],
    );

    // A chain of single folders is one row, as in the Explorer.
    const deep = T.folderTree(
      [
        "src/main/java/A.java",
        "src/main/java/B.java",
        "src/test/T.java",
        "top.md",
      ].map((p) => ({ path: p })),
    );
    assert.deepEqual(
      deep.map((e) => e.label || e.path),
      ["src", "top.md"],
    );
    assert.deepEqual(
      deep[0].children.map((e) => e.label),
      ["main/java", "test"],
    );
    assert.equal(deep[0].files.length, 3);

    const syms = T.roots(review, "symbols", "tree");
    assert.deepEqual(
      syms.map((e) => `${e.type} ${e.path || ""}`.trim()),
      [
        "symfile go/ledger.go",
        "symfile go/legacy.go",
        "symfile go/refund.go",
        "symfile go/service.go",
        "symfile python/router.py",
        "symfile rust/pricing.rs",
        "others",
      ],
    );
    d = item(syms[0]);
    assert.deepEqual(
      [d.label, d.description, d.collapsible, d.checked],
      ["ledger.go", "go · 4 symbols", "expanded", true],
    );
    const rows = T.children(review, syms[0]).map((e) => item(e));
    assert.deepEqual(
      rows.map((x) => [
        x.label,
        x.description,
        x.status,
        x.icon,
        x.contextValue,
      ]),
      [
        ["top-level code", "L9", "added", "symbol-namespace", "symbol"],
        [
          "MemoryLedger.PostEntry",
          "L49–69",
          "modified",
          "symbol-method",
          "symbol",
        ],
        [
          "MemoryLedger.JournalLen",
          "L81–85",
          "removed",
          "symbol-method",
          "symbol",
        ],
        ["MemoryLedger.Reverse", "L85–99", "added", "symbol-method", "symbol"],
      ],
    );
    assert.equal(rows[3].open.symbol.label, "MemoryLedger.Reverse");
    assert.equal(rows[0].checked, undefined, "only files are marked viewed");
    const others = syms[syms.length - 1];
    assert.deepEqual(
      T.children(review, others).map((e) => e.path),
      [
        "assets/logo.bin",
        "docs/release notes.md",
        "python/fee_table.py",
        "win/crlf.txt",
      ],
    );
    assert.deepEqual(T.roots(null, "files", "tree"), []);
  });

  // -------------------------------------------------------------- commands

  test("review commands: uncommitted changes, native diff, viewed files kept across reloads", async () => {
    const r = repo();
    const t = host(r.dir, r);
    const { R, rec, vscode } = t;
    assert.equal(rec.context.get("uh.reviewActive"), false);
    assert.equal(await t.cmd("uh.reviewUncommitted"), true);
    assert.deepEqual(t.fake.calls(), [`review ${r.dir} --json`]);
    assert.equal(R.state.review.workingTree, true);
    assert.equal(R.state.review.note, "");
    assert.equal(rec.context.get("uh.reviewActive"), true);
    assert.equal(rec.context.get("uh.changesView"), "files");
    assert.equal(rec.context.get("uh.changesLayout"), "tree");
    assert.equal(R.view.description, "Files · 0/2 viewed");
    assert.match(
      R.view.message,
      /^Uncommitted changes · 2 files · \+\d+ −\d+ · 1 untracked file is not included$/,
    );
    assert.equal(R.view.badge.value, 2);
    const status = rec.statusItems.find((i) => i.id === "uh.review");
    assert.deepEqual(
      [status.visible, status.text, status.command],
      [true, "$(git-compare) Uncommitted changes · 0/2", "uh.review"],
    );
    assert.ok(rec.progress.length >= 1, "ran under withProgress");

    // A file row is a `vscode.diff` of HEAD against the file itself.
    const rows = t.rows();
    assert.deepEqual(
      rows.map((x) => x.item.label),
      ["go", "refund.go", "java", "PaymentProcessor.java"],
    );
    const row = rows[1];
    assert.equal(row.item.resourceUri.scheme, "uh-review");
    assert.equal(row.item.iconPath, vscode.ThemeIcon.File);
    assert.equal(row.item.contextValue, "file");
    assert.equal(
      row.item.checkboxState.state,
      vscode.TreeItemCheckboxState.Unchecked,
    );
    const { command, arguments: args } = row.item.command;
    assert.equal(command, "vscode.diff");
    assert.equal(args[0].scheme, "uh-review");
    assert.equal(args[1].scheme, "file");
    assert.equal(args[1].fsPath, path.join(r.dir, "go/refund.go"));
    assert.equal(args[2], "refund.go (HEAD ↔ Working Tree)");
    assert.equal(args[3].preview, true);
    assert.equal(
      await rec.contentProviders
        .get("uh-review")
        .provideTextDocumentContent(args[0]),
      gitIn(r.dir, "show", "HEAD:go/refund.go"),
    );
    // The badge and colour of a row come from the decoration provider.
    const deco = rec.decorationProviders[0].provideFileDecoration(
      row.item.resourceUri,
    );
    assert.deepEqual(
      [deco.badge, deco.tooltip, deco.color.id],
      ["M", "changed", "gitDecoration.modifiedResourceForeground"],
    );
    assert.equal(
      rec.decorationProviders[0].provideFileDecoration(vscode.Uri.file("/x")),
      undefined,
    );

    // Ticking a row marks the file viewed; a folder marks all below it.
    assert.equal(R.view.options.manageCheckboxStateManually, true);
    R.view.check(row.el, vscode.TreeItemCheckboxState.Checked);
    await until(() => R.isViewed("go/refund.go"), "the file to be viewed");
    assert.equal(R.view.description, "Files · 1/2 viewed");
    assert.equal(R.view.badge.value, 1);
    assert.equal(
      t.rows()[1].item.checkboxState.state,
      vscode.TreeItemCheckboxState.Checked,
    );
    R.view.check(rows[2].el, vscode.TreeItemCheckboxState.Checked);
    await until(
      () => R.isViewed("java/PaymentProcessor.java"),
      "the folder's file to be viewed",
    );
    assert.equal(R.view.badge, undefined);
    R.view.check(rows[2].el, vscode.TreeItemCheckboxState.Unchecked);
    await until(
      () => !R.isViewed("java/PaymentProcessor.java"),
      "the folder to be unviewed",
    );
    const stored = t.ctx.workspaceState.get("uh.review.viewed");
    assert.deepEqual(Object.keys(stored[`uncommitted:${r.dir}`]), [
      "go/refund.go",
    ]);

    // A new window on the same workspace comes back to the same review.
    t.dispose();
    const again = host(r.dir, r, {
      workspaceState: t.ctx.workspaceState,
      fake: t.fake,
    });
    await until(() => again.R.state.review, "the review to be restored");
    assert.equal(again.R.state.review.key, `uncommitted:${r.dir}`);
    assert.equal(again.R.isViewed("go/refund.go"), true);
    assert.equal(again.R.isViewed("java/PaymentProcessor.java"), false);
    // A file that changed since it was viewed needs another look.
    again.R.state.review.byPath.get("go/refund.go").added += 1;
    assert.equal(again.R.isViewed("go/refund.go"), false);
    again.dispose();
  });

  test("review commands: two refs through the pickers, symbols, open all, recents, close", async () => {
    const r = repo();
    const t = host(r.dir, r);
    const { R, rec, vscode } = t;
    rec.picks.push(
      (items) => items.find((i) => i.rev === "main"),
      (items) => items.find((i) => i.rev === "feature/refunds"),
    );
    assert.equal(await t.cmd("uh.reviewRefs"), true);
    assert.deepEqual(t.fake.calls(), [
      `review ${r.dir} main...feature/refunds --json`,
    ]);
    const refs = rec.quickPicks[0].items;
    assert.deepEqual(
      refs.filter((i) => i.kind === -1).map((i) => i.label),
      ["Branches", "Tags", "Recent commits", ""],
    );
    assert.ok(refs.some((i) => i.rev === "v0.1"));
    assert.match(rec.quickPicks[1].options.title, /2\/2.*since it left main/);
    const review = R.state.review;
    assert.equal(review.title, "main ↔ feature/refunds");
    assert.equal(review.baseRev, r.initial);
    assert.equal(review.headCheckedOut, true);
    assert.deepEqual(Array.from(review.dirty).sort(), [
      "go/refund.go",
      "java/PaymentProcessor.java",
    ]);
    assert.equal(R.view.message, "main ↔ feature/refunds · 10 files · +94 −19");
    // The tooltip says it in the CLI's words, with the command to repeat it.
    assert.equal(
      rec.statusItems.find((i) => i.id === "uh.review").tooltip,
      [
        "uh review: Changes on feature/refunds since it left main",
        "10 files, 0 viewed",
        `$ uh review ${r.dir} main...feature/refunds`,
        "Click to review something else",
      ].join("\n"),
    );

    // Files: clean files compare with the file itself, edited ones with
    // the head commit.
    const file = (p) =>
      t.rows().find((x) => x.el.type === "file" && x.el.path === p).item;
    assert.equal(file("go/ledger.go").command.arguments[1].scheme, "file");
    assert.equal(file("go/refund.go").command.arguments[1].scheme, "uh-review");
    assert.equal(
      file("go/ledger.go").command.arguments[2],
      "ledger.go (main ↔ feature/refunds)",
    );
    await t.cmd("uh.changes.viewAsList");
    assert.equal(rec.context.get("uh.changesLayout"), "list");
    assert.equal(t.rows().length, 10);
    assert.equal(t.ctx.workspaceState.get("uh.review.layout"), "list");

    // Symbols: a row opens the same diff at the symbol's line.
    await t.cmd("uh.changes.showSymbols");
    assert.equal(rec.context.get("uh.changesView"), "symbols");
    assert.equal(R.view.description, "Symbols · 15");
    const sym = (label) => t.rows().find((x) => x.item.label === label).item;
    const reverse = sym("MemoryLedger.Reverse");
    assert.equal(reverse.command.command, "vscode.diff");
    assert.equal(
      reverse.command.arguments[1].fsPath,
      path.join(r.dir, "go/ledger.go"),
    );
    assert.equal(reverse.command.arguments[3].selection.start.line, 84);
    assert.equal(reverse.iconPath.id, "symbol-method");
    assert.equal(
      reverse.iconPath.color.id,
      "gitDecoration.addedResourceForeground",
    );
    assert.equal(
      rec.decorationProviders[0].provideFileDecoration(reverse.resourceUri)
        .badge,
      "A",
    );
    assert.equal(
      rec.decorationProviders[0].provideFileDecoration(
        sym("MemoryLedger.JournalLen").resourceUri,
      ).badge,
      "D",
    );
    assert.equal(sym("MemoryLedger.Reverse").checkboxState, undefined);
    assert.equal(
      sym("ledger.go").checkboxState.state,
      vscode.TreeItemCheckboxState.Unchecked,
    );

    // Lenses on the head side of a changed file, and only there.
    const doc = (uri) => ({ uri, lineCount: 200 });
    const [left, right] = R.diffArgs(review.byPath.get("go/ledger.go"));
    const lenses = rec.codeLensProviders[1].provideCodeLenses(doc(right));
    assert.deepEqual(
      lenses.map((l) => l.range.start.line),
      [48, 84],
    );
    assert.match(
      lenses[1].command.title,
      /^added · \d+ callers? · \d+ callees? · graph$/,
    );
    assert.deepEqual(lenses[1].command.arguments, [
      { path: "go/ledger.go", select: "go/ledger.go::MemoryLedger.Reverse" },
    ]);
    assert.deepEqual(rec.codeLensProviders[1].provideCodeLenses(doc(left)), []);
    assert.deepEqual(R.locate(left).side, "base");
    assert.equal(
      R.locate(vscode.Uri.file(path.join(r.dir, "README.md"))),
      null,
    );

    // Open All Changes: one `vscode.changes` with a row per file.
    await t.cmd("uh.changes.openAll");
    const all = rec.executed.filter((e) => e[0] === "vscode.changes").pop();
    assert.equal(all[1], "uh: main ↔ feature/refunds");
    assert.equal(all[2].length, 10);
    const rowOf = (p) => all[2][review.files.findIndex((f) => f.path === p)];
    assert.equal(
      rowOf("go/refund.go")[1],
      undefined,
      "an added file has no original",
    );
    assert.equal(
      rowOf("go/legacy.go")[2],
      undefined,
      "a removed file has no modified side",
    );
    assert.equal(rowOf("go/ledger.go")[1].path, rowOf("go/ledger.go")[2].path);
    assert.notEqual(
      rowOf("python/fee_table.py")[1].path,
      rowOf("python/fee_table.py")[2].path,
    );

    // The file graph: the review's own graph, scoped to one file.
    await t.cmd("uh.showFileGraph", { path: "go/ledger.go" });
    const panel = t.api.panel();
    assert.equal(panel.scope.file, "go/ledger.go");
    panel.panel.receive({ type: "ready" });
    const sent = panel.panel.posted.filter((m) => m.type === "graph").pop();
    assert.deepEqual(sent.scope, { file: "go/ledger.go", select: null });
    assert.equal(sent.graph, review.graph);
    panel.panel.receive({
      type: "rendered",
      mode: "file",
      file: "go/ledger.go",
    });
    assert.equal(panel.panel.title, "File Graph: ledger.go");
    // A click on a node shows it in the diff, not in a plain editor.
    panel.panel.receive({
      type: "open",
      id: "go/ledger.go::MemoryLedger.Reverse",
      file: "go/ledger.go",
      line: 85,
    });
    const shown = rec.executed.filter((e) => e[0] === "vscode.diff").pop();
    assert.equal(shown[2].fsPath, path.join(r.dir, "go/ledger.go"));
    assert.equal(shown[4].selection.start.line, 84);

    // Review…: the ways in, the recent reviews, and this review.
    await t.cmd("uh.reviewBranch");
    assert.equal(
      t.fake.calls().pop(),
      `review ${r.dir} main...feature/refunds --json`,
    );
    rec.picks.push((items) => items.find((i) => /Close Review/.test(i.label)));
    await t.cmd("uh.review");
    const menu = rec.quickPicks[rec.quickPicks.length - 1];
    assert.equal(menu.options.title, "uh: Review");
    assert.deepEqual(
      menu.items.map((i) => i.label),
      [
        "$(diff) Uncommitted changes",
        "$(git-branch) Current branch vs main",
        "$(git-compare) Compare two refs…",
        "$(git-pull-request) Pull request…",
        "Recent",
        "$(history) main ↔ feature/refunds",
        "This review",
        "$(refresh) Refresh",
        "$(close) Close Review",
      ],
    );
    assert.equal(menu.items[0].description, "2 changed files");
    assert.equal(R.state.review, null);
    assert.equal(rec.context.get("uh.reviewActive"), false);
    assert.equal(
      rec.statusItems.find((i) => i.id === "uh.review").visible,
      false,
    );
    assert.equal(t.ctx.workspaceState.get("uh.review.current"), undefined);
    assert.equal(
      t.api.panel().scope,
      null,
      "the file graph goes with the review",
    );

    // A typed revision is checked with git before uh runs.
    rec.picks.push(
      (items) => items.find((i) => i.typed),
      (items) => items.find((i) => i.rev === "feature/refunds"),
    );
    rec.inputs.push("v0.1");
    assert.equal(await t.cmd("uh.reviewRefs"), true);
    assert.equal(
      t.fake.calls().pop(),
      `review ${r.dir} v0.1...feature/refunds --json`,
    );
    rec.picks.push((items) => items.find((i) => i.typed));
    rec.inputs.push("no-such-rev");
    const before = t.fake.calls().length;
    assert.equal(await t.cmd("uh.reviewRefs"), false);
    assert.deepEqual(rec.messages.pop(), [
      "invalid",
      "git does not know this revision",
    ]);
    assert.equal(t.fake.calls().length, before);
    t.dispose();
  });

  test("review commands: failures are reported, not thrown", async () => {
    const r = repo();
    const t = host(r.dir, r);
    const { R, rec } = t;
    assert.equal(
      await R.load({ kind: "range", root: r.dir, base: "fail", head: "x" }),
      false,
    );
    assert.equal(R.state.status, "error");
    assert.equal(
      R.state.error,
      "uh review exited with code 2: uhdiff: no such revision",
    );
    assert.equal(rec.context.get("uh.reviewState"), "error");
    assert.deepEqual(rec.messages.pop(), ["error", R.state.error]);
    assert.equal(
      await R.load({ kind: "range", root: r.dir, base: "garbage", head: "x" }),
      false,
    );
    assert.match(R.state.error, /^uh review printed invalid JSON: /);
    // Some other JSON (a `uh graph` wrapper as uh.path, say) is no review.
    assert.equal(
      await R.load({
        kind: "range",
        root: r.dir,
        base: "notareview",
        head: "x",
      }),
      false,
    );
    assert.equal(
      R.state.error,
      "uh review printed JSON that is not a review. Is this uh up to date?",
    );
    // A restore in the background fails quietly.
    const n = rec.messages.length;
    assert.equal(
      await R.load(
        { kind: "range", root: r.dir, base: "fail", head: "x" },
        { interactive: false },
      ),
      false,
    );
    assert.equal(rec.messages.length, n);
    // A later review clears the error.
    assert.equal(await R.load({ kind: "uncommitted", root: r.dir }), true);
    assert.deepEqual([R.state.status, R.state.error], ["idle", null]);
    t.dispose();

    const missing = host(r.dir, r, {
      settings: { path: path.join(tmp, "no-such-uh") },
    });
    assert.equal(await missing.cmd("uh.reviewUncommitted"), false);
    assert.match(
      missing.R.state.error,
      /^uh binary not found: '.*no-such-uh'\. Install uh or set "uh\.path"\.$/,
    );
    missing.dispose();

    // A folder that is not in a git repository.
    const plain = path.join(tmp, "plain");
    fs.mkdirSync(plain, { recursive: true });
    const none = host(plain, r);
    await none.cmd("uh.reviewUncommitted");
    assert.match(none.rec.messages.pop()[1], /needs a git repository/);
    assert.deepEqual(none.fake.calls(), []);
    none.dispose();
  });

  test("review commands: how a request becomes a uh command line", () => {
    assert.deepEqual(reviewArgs({ kind: "uncommitted", root: "/r" }), [
      "review",
      "/r",
      "--json",
    ]);
    assert.deepEqual(
      reviewArgs({ kind: "range", root: "/r", base: "main", head: "topic" }),
      ["review", "/r", "main...topic", "--json"],
    );
    assert.deepEqual(
      reviewArgs({ kind: "pr", url: "https://github.com/a/b/pull/3" }),
      ["review", "https://github.com/a/b/pull/3", "--json"],
    );
    assert.deepEqual(
      reviewArgs({
        kind: "commit",
        url: "https://github.com/a/b/commit/abc1234",
      }),
      ["review", "https://github.com/a/b/commit/abc1234", "--json"],
    );
  });

  // --------------------------------------------------------- pull requests

  test("pull requests: the ways to name one, and gh used only to list", async () => {
    const origin = exec.parseRemote("git@github.com:acme/ledger.git");
    assert.deepEqual(origin, {
      host: "github.com",
      owner: "acme",
      repo: "ledger",
    });
    assert.deepEqual(
      exec.parseRemote("https://github.example.com/team/sub/repo.git"),
      { host: "github.example.com", owner: "team/sub", repo: "repo" },
    );
    assert.deepEqual(
      exec.parseRemote("ssh://git@github.com:22/acme/ledger"),
      origin,
    );
    assert.equal(exec.parseRemote("/srv/git/ledger.git"), null);
    const url = "https://github.com/acme/ledger/pull/123";
    for (const text of [
      url,
      `${url}/files#diff-1`,
      "#123",
      "123",
      " 123 ",
      "acme/ledger#123",
    ]) {
      const ref = exec.parsePrRef(text, origin);
      assert.deepEqual([ref.kind, ref.url, ref.number], ["pr", url, 123], text);
    }
    assert.equal(
      exec.parsePrRef("other/repo#5", null).url,
      "https://github.com/other/repo/pull/5",
    );
    assert.deepEqual(
      exec.parsePrRef("https://github.com/acme/ledger/commit/abc1234def", null),
      {
        kind: "commit",
        url: "https://github.com/acme/ledger/commit/abc1234def",
      },
    );
    assert.match(exec.parsePrRef("123", null).error, /no `origin` remote/);
    assert.match(
      exec.parsePrRef("fix the bug", origin).error,
      /^Enter a pull request URL/,
    );

    const gh = fakeGh(path.join(tmp, "gh-list"));
    const prs = await exec.listPullRequests(tmp, gh.bin);
    assert.deepEqual(
      prs.map((p) => p.number),
      [7, 9],
    );
    assert.deepEqual(gh.calls(), [
      "pr list --limit 30 --json number,title,headRefName,author,isDraft,updatedAt,url",
    ]);
    assert.deepEqual(
      await exec.listPullRequests(tmp, path.join(tmp, "no-gh")),
      [],
    );
  });

  test("pull requests: of another repository, both sides come from the payload", async () => {
    const r = repo();
    const t = host(r.dir, r);
    const { R, rec } = t;
    // No `origin` here: nothing to list, so the input box asks.
    rec.inputs.push("#7");
    assert.equal(await t.cmd("uh.reviewPullRequest"), false);
    assert.match(rec.messages.pop()[1], /no `origin` remote/);
    rec.inputs.push("https://github.com/acme/ledger/pull/7");
    assert.equal(await t.cmd("uh.reviewPullRequest"), true);
    assert.deepEqual(t.fake.calls(), [
      "review https://github.com/acme/ledger/pull/7 --json",
    ]);
    const review = R.state.review;
    assert.equal(review.title, "#7 Refunds");
    assert.equal(review.gitDir, "");
    // No clone has these commits, and the view says where the text is from.
    assert.match(
      R.view.message,
      /^#7 Refunds · 10 files · \+94 −19 · text from the review payload$/,
    );
    const [left, right, title] = R.diffArgs(review.byPath.get("go/ledger.go"));
    assert.equal(title, "ledger.go (PR #7)");
    assert.deepEqual([left.scheme, right.scheme], ["uh-review", "uh-review"]);
    assert.equal(
      await R.content.read(left),
      gitIn(r.dir, "show", `${r.initial}:go/ledger.go`),
    );
    assert.equal(
      await R.content.read(right),
      gitIn(r.dir, "show", `${r.head}:go/ledger.go`),
    );
    assert.equal(
      t.ctx.workspaceState.get("uh.review.recent")[0].label,
      "acme/ledger#7 Refunds",
    );

    // With the commits in uh's clone cache, git reads them from there (from
    // the merge base), and the open repository is left alone.
    const cache = path.join(
      process.env.UHDIFF_REPO_CACHE_DIR,
      "github.com/acme/ledger.git",
    );
    cp.execFileSync("git", ["clone", "-q", "--bare", r.dir, cache], {
      env: Object.assign({}, process.env, GIT_ENV),
    });
    const refs = gitIn(r.dir, "for-each-ref");
    try {
      assert.equal(await t.cmd("uh.reviewRefresh"), true);
      const cached = R.state.review;
      assert.equal(cached.gitDir, cache);
      assert.equal(cached.baseRev, r.initial);
      assert.match(R.view.message, / · read from uh's clone cache$/);
      const [base] = R.diffArgs(cached.byPath.get("win/crlf.txt"));
      assert.equal(JSON.parse(base.query).dir, cache);
      assert.equal(
        await R.content.read(base),
        gitIn(r.dir, "show", `${r.initial}:win/crlf.txt`),
      );
      assert.equal(gitIn(r.dir, "for-each-ref"), refs);
    } finally {
      fs.rmSync(cache, { recursive: true, force: true });
    }
    t.dispose();
  });

  test("pull requests: of the open repository, fetched into refs/uh/pr/N and read with git", async () => {
    const r = repo();
    // `origin` has the pull request; the clone on disk only has main.
    const origin = path.join(tmp, "origin.git");
    cp.execFileSync("git", ["clone", "-q", "--bare", r.dir, origin], {
      env: Object.assign({}, process.env, GIT_ENV),
    });
    gitIn(origin, "update-ref", "refs/pull/7/head", r.head);
    const work = path.join(tmp, "work");
    // (file://: a clone by path would copy every object, the PR's too.)
    cp.execFileSync(
      "git",
      [
        "clone",
        "-q",
        "--single-branch",
        "--branch",
        "main",
        `file://${origin}`,
        work,
      ],
      {
        env: Object.assign({}, process.env, GIT_ENV),
      },
    );
    assert.throws(
      () => gitIn(work, "cat-file", "-e", r.head),
      "the clone does not have the head commit yet",
    );
    const refsBefore = gitIn(
      work,
      "for-each-ref",
      "refs/heads",
      "refs/remotes",
      "refs/tags",
    );
    const headBefore = gitIn(work, "rev-parse", "HEAD");
    const statusBefore = gitIn(work, "status", "--porcelain");

    // On PATH for this test: a `gh` that can only list, and a `git` that
    // reports a GitHub URL for `origin` (which is the bare repository).
    const bin = path.join(tmp, "pr-bin");
    const gh = fakeGh(bin);
    const realGit = cp
      .execFileSync("/usr/bin/which", ["git"])
      .toString()
      .trim();
    script(
      path.join(bin, "git"),
      `#!/bin/sh
case "$*" in *"remote get-url origin") echo "https://github.com/acme/ledger.git"; exit 0 ;; esac
exec '${realGit}' "$@"
`,
    );
    await withPath(bin, async () => {
      const t = host(work, r);
      const { R, rec } = t;
      rec.picks.push((items) =>
        items.find((i) => /pull\/7$/.test(i.text || "")),
      );
      assert.equal(await t.cmd("uh.reviewPullRequest"), true);
      const list = rec.quickPicks[0];
      assert.deepEqual(
        list.items.map((i) => [i.label, i.description || ""]),
        [
          ["$(edit) Enter a number or URL…", ""],
          ["$(git-pull-request) #7 Refunds", "feature/refunds · ada"],
          ["$(git-pull-request) #9 SEPA fees", "sepa · lin · draft"],
        ],
      );
      assert.deepEqual(t.fake.calls(), [
        "review https://github.com/acme/ledger/pull/7 --json",
      ]);
      const review = R.state.review;
      assert.equal(review.gitDir, work);
      assert.equal(
        review.baseRev,
        r.initial,
        "read from the merge base, not from main's tip",
      );
      assert.equal(review.headCheckedOut, false);
      const [left, right] = R.diffArgs(review.byPath.get("win/crlf.txt"));
      assert.deepEqual([left.scheme, right.scheme], ["uh-review", "uh-review"]);
      assert.equal(
        await R.content.read(left),
        gitIn(origin, "show", `${r.initial}:win/crlf.txt`),
      );
      assert.equal(
        await R.content.read(right),
        gitIn(origin, "show", `${r.head}:win/crlf.txt`),
      );
      // By number: the same request, no second fetch.
      rec.picks.push((items) => items.find((i) => i.typed));
      rec.inputs.push("#7");
      assert.equal(await t.cmd("uh.reviewPullRequest"), true);
      const fetches = t.api.service.output.lines.filter((l) =>
        l.startsWith("$ git fetch"),
      );
      assert.deepEqual(fetches, [
        "$ git fetch --no-tags origin +refs/pull/7/head:refs/uh/pr/7/head +refs/heads/main:refs/uh/pr/7/base",
      ]);
      t.dispose();
    });
    // What the fetch left behind: two refs of our own and nothing else.
    assert.equal(gitIn(work, "rev-parse", "refs/uh/pr/7/head").trim(), r.head);
    assert.equal(
      gitIn(work, "rev-parse", "refs/uh/pr/7/base").trim(),
      r.mainTip,
    );
    assert.equal(
      gitIn(work, "for-each-ref", "refs/heads", "refs/remotes", "refs/tags"),
      refsBefore,
    );
    assert.equal(gitIn(work, "rev-parse", "HEAD"), headBefore);
    assert.equal(gitIn(work, "status", "--porcelain"), statusBefore);
    // `gh` was asked to list, twice, and nothing else.
    assert.deepEqual(Array.from(new Set(gh.calls())), [
      "pr list --limit 30 --json number,title,headRefName,author,isDraft,updatedAt,url",
    ]);
  });

  // ------------------------------------------------------------ file graph

  test("file graph scope: the file's callables, changed first, long leaf runs and outside calls collapsed", () => {
    const node = (id, file, line, status) => ({
      id: `${file}::${id}`,
      name: id,
      qualified_name: id,
      file,
      start_line: line,
      end_line: line + 2,
      status: status || "unchanged",
      changed: Boolean(status),
    });
    const nodes = [
      node("hub", "a.go", 1, "modified"),
      node("lonely", "a.go", 300),
    ];
    const edges = [];
    for (let i = 0; i < 10; i++) {
      nodes.push(node(`leaf${i}`, "a.go", 10 + i * 5, i === 7 ? "added" : ""));
      edges.push({ from: "a.go::hub", to: `a.go::leaf${i}`, call_lines: [2] });
    }
    for (let i = 0; i < 3; i++) {
      nodes.push(node(`caller${i}`, "b.go", 1 + i * 5));
      edges.push({
        from: `b.go::caller${i}`,
        to: "a.go::hub",
        call_lines: [2],
      });
    }
    nodes.push(node("sink", "c.go", 1));
    edges.push({ from: "a.go::leaf7", to: "c.go::sink", call_lines: [46] });
    for (let i = 0; i < 3; i++)
      nodes.push(
        node(`alone${i}`, "a.go", 400 + i * 5, i === 0 ? "modified" : ""),
      );
    const m = G.buildModel({ nodes, edges });
    const sub = G.fileScope(m, "a.go", {});
    assert.equal(sub.total, 15);
    assert.equal(sub.changed, 3);
    // Unchanged callables with no calls in the file are one chip; a changed
    // one is drawn.
    assert.ok(
      sub.ids.includes("a.go::hub") && sub.ids.includes("a.go::alone0"),
    );
    assert.ok(
      !sub.ids.includes("a.go::lonely") && !sub.ids.includes("a.go::alone1"),
    );
    const chip = sub.more.find((x) => x.key === "unchanged");
    assert.deepEqual(
      [chip.label, chip.count, chip.parents],
      ["+3 unchanged", 3, []],
    );
    const all = G.fileScope(m, "a.go", { expanded: new Set(["unchanged"]) });
    assert.ok(
      all.ids.includes("a.go::lonely") && all.ids.includes("a.go::alone2"),
    );
    assert.ok(!all.more.some((x) => x.key === "unchanged"));
    // Nothing changed (a file opened for context): nothing to set apart.
    const calm = G.buildModel({
      nodes: nodes.map((n) =>
        Object.assign({}, n, { status: "unchanged", changed: false }),
      ),
      edges,
    });
    assert.ok(G.fileScope(calm, "a.go", {}).ids.includes("a.go::lonely"));
    assert.ok(
      sub.ids.includes("a.go::leaf7"),
      "a changed leaf is the last to be collapsed",
    );
    const shownLeaves = sub.ids.filter((id) => /leaf/.test(id));
    assert.equal(shownLeaves.length, 6);
    const run = sub.more.find((x) => x.key.startsWith("leaves:"));
    assert.equal(run.count, 4);
    assert.equal(shownLeaves.length + run.count, 10);
    // Calls from and to other files are counted, not drawn.
    const up = sub.more.find((x) => x.key === "up:a.go::hub");
    const down = sub.more.find((x) => x.key === "down:a.go::leaf7");
    assert.deepEqual([up.count, down.count], [3, 1]);
    assert.ok(sub.ids.every((id) => sub.inFile.has(id)));
    assert.equal(sub.edges.length, 6);
    assert.ok(sub.layerOf.get("a.go::hub") > sub.layerOf.get("a.go::leaf7"));

    // Expanding a stub shows what it stood for.
    const open = G.fileScope(m, "a.go", {
      expanded: new Set([run.key, up.key]),
    });
    assert.equal(open.ids.filter((id) => /leaf/.test(id)).length, 10);
    assert.equal(open.ids.filter((id) => /caller/.test(id)).length, 3);
    assert.ok(!open.more.some((x) => x.key === run.key || x.key === up.key));
    assert.deepEqual(G.fileScope(m, "nope.go", {}).ids, []);

    // The real payload: go/ledger.go, with the removed function kept.
    const r = repo();
    const review = P.parseReview(payload("branch", r), {});
    const ledger = G.fileScope(review.model, "go/ledger.go", {});
    assert.ok(
      ledger.ids.includes("removed::go/ledger.go::MemoryLedger.JournalLen") ||
        ledger.ids.some((id) => /JournalLen/.test(id)),
    );
    assert.ok(ledger.changed >= 3);
    assert.deepEqual(
      reviewLensesForFile(review, "go/ledger.go").map((l) => [
        l.line,
        l.text.split(" · ")[0],
      ]),
      [
        [49, "changed"],
        [85, "added"],
      ],
    );
    assert.deepEqual(reviewLensesForFile(review, "go/legacy.go"), []);
  });

  // -------------------------------------------------------- call hierarchy

  test("call hierarchy provider answers from the graph", async () => {
    const r = repo();
    const review = P.parseReview(payload("branch", r), {});
    const { vscode } = createStub();
    const service = {
      root: "/r",
      model: review.model,
      ensure: async () => true,
      relPath: (uri) => path.relative("/r", uri.fsPath),
    };
    const provider = createCallHierarchy(vscode, service);
    const doc = { uri: vscode.Uri.file("/r/go/refund.go") };
    const item = await provider.prepareCallHierarchy(
      doc,
      new vscode.Position(30, 2),
    );
    assert.equal(item.name, "TransferService.ExecuteRefund");
    assert.equal(item.kind, vscode.SymbolKind.Method);
    assert.equal(item.uri.fsPath, "/r/go/refund.go");
    assert.equal(item.selectionRange.start.line, 26);
    const out = provider.provideCallHierarchyOutgoingCalls(item);
    const names = out.map((c) => c.to.name).sort();
    assert.ok(
      names.includes("TransferService.validateRefund") &&
        names.includes("TransferService.refundedFee"),
      names.join(", "),
    );
    assert.ok(
      out.every((c) => c.fromRanges.length > 0 && c.to.uri.scheme === "file"),
    );
    const callee = out.find(
      (c) => c.to.name === "TransferService.validateRefund",
    ).to;
    const back = provider.provideCallHierarchyIncomingCalls(callee);
    assert.deepEqual(
      back.map((c) => c.from.name),
      ["TransferService.ExecuteRefund"],
    );
    assert.equal(back[0].fromRanges[0].start.line, 27);
    // Outside any callable, or with no graph: nothing, not an error.
    assert.equal(
      await provider.prepareCallHierarchy(doc, new vscode.Position(1, 0)),
      undefined,
    );
    service.ensure = async () => false;
    assert.equal(
      await provider.prepareCallHierarchy(doc, new vscode.Position(30, 2)),
      undefined,
    );
  });

  // -------------------------------------------------------------- comments

  test("draft comments: kept per review in workspace state, copied as Markdown, never sent", async () => {
    const r = repo();
    const t = host(r.dir, r);
    const { R, rec, vscode } = t;
    await R.load({
      kind: "range",
      root: r.dir,
      base: "main",
      head: "feature/refunds",
    });
    const controller = rec.commentControllers[0];
    assert.equal(controller.id, "uh.review");
    const review = R.state.review;
    const [left, right] = R.diffArgs(review.byPath.get("go/ledger.go"));
    // The + in the gutter appears in documents of the review only.
    const ranges = controller.commentingRangeProvider;
    assert.equal(
      ranges.provideCommentingRanges({ uri: right, lineCount: 120 }).length,
      1,
    );
    assert.equal(
      ranges.provideCommentingRanges({
        uri: vscode.Uri.file("/elsewhere.go"),
        lineCount: 3,
      }),
      null,
    );

    const thread = controller.createCommentThread(
      right,
      new vscode.Range(84, 0, 86, 0),
      [],
    );
    await t.cmd("uh.comments.add", {
      thread,
      text: "Why scan the journal again?",
    });
    await t.cmd("uh.comments.add", {
      thread,
      text: "An index per account would do.",
    });
    await t.cmd("uh.comments.add", { thread, text: "   " });
    const old = controller.createCommentThread(
      left,
      new vscode.Range(80, 0, 80, 0),
      [],
    );
    await t.cmd("uh.comments.add", {
      thread: old,
      text: "Who still called this?",
    });
    assert.equal(R.comments.count(), 3);
    assert.deepEqual(
      thread.comments.map((c) => [c.body.value, c.author.name]),
      [
        ["Why scan the journal again?", "Draft"],
        ["An index per account would do.", "Draft"],
      ],
    );
    assert.equal(thread.label, "Draft, not posted");
    const md = await t.cmd("uh.comments.copy");
    assert.equal(rec.clipboard, md);
    assert.equal(
      md,
      [
        "## Review notes: main ↔ feature/refunds",
        "",
        "### go/ledger.go",
        "",
        "- **L81 (before the change)**: Who still called this?",
        "- **L85-87**: Why scan the journal again?",
        "  - An index per account would do.",
        "",
      ].join("\n"),
    );
    const stored = t.ctx.workspaceState.get("uh.review.comments");
    assert.deepEqual(Object.keys(stored), [review.key]);

    // Another review has its own drafts; coming back restores these.
    await R.load({ kind: "uncommitted", root: r.dir });
    assert.equal(R.comments.count(), 0);
    assert.ok(thread.disposed);
    await t.cmd("uh.comments.copy");
    assert.match(rec.messages.pop()[1], /^No draft comments in this review/);
    await R.load({
      kind: "range",
      root: r.dir,
      base: "main",
      head: "feature/refunds",
    });
    assert.equal(R.comments.count(), 3);
    const live = controller.threads.filter((x) => !x.disposed);
    assert.deepEqual(
      live.map((x) => [x.range.start.line, x.comments.length]).sort(),
      [
        [80, 1],
        [84, 2],
      ],
    );
    await t.cmd(
      "uh.comments.delete",
      live.find((x) => x.comments.length === 1),
    );
    assert.equal(R.comments.count(), 2);
    assert.equal(draftsMarkdown("t", []), "## Review notes: t\n");
    t.dispose();
  });

  // ---------------------------------------------------------- package.json

  test("package.json: the review contributions hang together", () => {
    const c = h.pkg.contributes;
    const declared = new Map(c.commands.map((x) => [x.command, x]));
    assert.deepEqual(
      c.views.uh.map((v) => v.id),
      ["uh.changes", "uh.hierarchy", "uh.unresolved"],
    );
    // Title-bar and inline buttons need an icon; links in welcome texts
    // and comment menus need a declared command.
    for (const menu of ["view/title", "view/item/context", "editor/title"]) {
      for (const item of c.menus[menu]) {
        const inline = /^(navigation|inline)/.test(item.group || "");
        if (inline)
          assert.ok(
            declared.get(item.command).icon,
            `${menu}: ${item.command} has no icon`,
          );
        assert.ok(item.when, `${menu}: ${item.command} has no when clause`);
      }
    }
    for (const w of c.viewsWelcome) {
      for (const m of w.contents.matchAll(/\(command:([\w.]+)\)/g)) {
        assert.ok(declared.has(m[1]), `welcome link to ${m[1]}`);
      }
    }
    // The Files/Symbols and tree/list toggles show one button of each pair.
    const title = c.menus["view/title"].filter((i) =>
      i.when.includes("view == uh.changes"),
    );
    const when = (cmd) => title.find((i) => i.command === cmd).when;
    assert.match(when("uh.changes.showSymbols"), /uh\.changesView == files/);
    assert.match(when("uh.changes.showFiles"), /uh\.changesView == symbols/);
    assert.match(when("uh.changes.viewAsList"), /uh\.changesLayout == tree/);
    assert.match(when("uh.changes.viewAsTree"), /uh\.changesLayout == list/);
    // `uh.*` context keys used in when clauses are ones the extension sets.
    const sources = ["../extension.js", "../src/review/commands.js"]
      .map((f) => fs.readFileSync(path.join(__dirname, f), "utf8"))
      .join("\n");
    const set = new Set(
      Array.from(sources.matchAll(/["'`](uh\.[A-Za-z]+)["'`]/g), (m) => m[1]),
    );
    const clauses = [];
    for (const items of Object.values(c.menus))
      for (const i of items) if (i.when) clauses.push(i.when);
    for (const k of c.keybindings) {
      assert.ok(k.when, `${k.command} is bound without a when clause`);
      clauses.push(k.when);
    }
    for (const w of c.viewsWelcome) if (w.when) clauses.push(w.when);
    let checked = 0;
    for (const clause of clauses) {
      // Left-hand sides only: `view == uh.changes` names a view, not a key.
      for (const m of clause.matchAll(/(^|[\s!(])(uh\.[A-Za-z]+)/g)) {
        const before = clause.slice(0, m.index + m[1].length).trimEnd();
        if (/[=!]=$/.test(before)) continue;
        assert.ok(
          set.has(m[2]),
          `context key ${m[2]} in "${clause}" is never set`,
        );
        checked++;
      }
    }
    assert.ok(checked > 10, `${checked} context keys checked`);
    assert.equal(c.configuration.properties["uh.callHierarchy"].default, true);
    // Nothing here posts to GitHub.
    for (const f of [
      "exec.js",
      "commands.js",
      "comments.js",
      "contentProvider.js",
      "payload.js",
      "changesTree.js",
    ]) {
      const src = fs.readFileSync(
        path.join(__dirname, "../src/review", f),
        "utf8",
      );
      assert.doesNotMatch(
        src,
        /pr (comment|review|merge|close|edit|create)|api\.github|--method|-X POST/,
        f,
      );
    }
  });
}

module.exports = { register };
