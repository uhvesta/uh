// Shared by launch.js (desktop VS Code) and headless.js (VS Code server +
// headless Chrome): the scratch workspace (a git repository, see
// ../review-repo.js), fake `uh` and `gh` scripts and the settings both hosts
// start from.
const cp = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const { makeReviewRepo } = require("../review-repo");

const ext = path.resolve(__dirname, "../..");
const repo = path.resolve(ext, "../..");

const SETTINGS = {
  "uh.refreshOnSave": false,
  "workbench.colorTheme": "Default Dark Modern",
  "workbench.startupEditor": "none",
  "workbench.tips.enabled": false,
  "workbench.enableExperiments": false,
  "window.restoreWindows": "none",
  "security.workspace.trust.enabled": false,
  "security.workspace.trust.banner": "never",
  "extensions.autoCheckUpdates": false,
  "extensions.autoUpdate": false,
  "update.mode": "none",
  "telemetry.telemetryLevel": "off",
  "chat.disableAIFeatures": true,
  "git.enabled": false,
  // Off by default in VS Code; the review's lenses are checked in a diff.
  "diffEditor.codeLens": true,
  "comments.openView": "never",
  "workbench.editor.empty.hint": "hidden",
};

/**
 * Environment for every `uh`, `git` and `gh` the tests start: the CLI's
 * config and caches under <work>, and <work>/bin first on PATH so `gh` is
 * the fake one (the real `gh` and its login are never touched).
 */
function scratchEnv(work) {
  return {
    UHDIFF_CONFIG: path.join(work, "uh-config/config.toml"),
    UHDIFF_REPO_CACHE_DIR: path.join(work, "uh-cache/repos"),
    XDG_CACHE_HOME: path.join(work, "uh-cache"),
    XDG_CONFIG_HOME: path.join(work, "uh-config"),
    GIT_CONFIG_GLOBAL: "/dev/null",
    GIT_CONFIG_NOSYSTEM: "1",
    PATH: `${path.join(work, "bin")}${path.delimiter}${process.env.PATH}`,
  };
}

/**
 * The real pull request check: <work>/ws is a fresh clone of the pull
 * request's repository (public, over https, no credentials), and nothing
 * shadows `gh`.
 */
function prepareRealPr(work, uhBin, extra, at) {
  const m = /^https:\/\/([^/]+)\/([^/]+)\/([^/]+)\/pull\/(\d+)/.exec(extra.pr);
  if (!m) throw new Error(`UH_HOST_PR: not a pull request URL: ${extra.pr}`);
  const [, host, owner, name, number] = m;
  const t = Date.now();
  cp.execFileSync(
    "git",
    ["clone", "-q", `https://${host}/${owner}/${name}.git`, at.ws],
    {
      env: Object.assign({}, at.env, {
        PATH: process.env.PATH,
        GIT_TERMINAL_PROMPT: "0",
      }),
      stdio: ["ignore", "inherit", "inherit"],
    },
  );
  console.log(`cloned ${owner}/${name} in ${Date.now() - t} ms`);
  fs.writeFileSync(
    path.join(work, "host-config.json"),
    JSON.stringify(
      Object.assign({ results: at.results, binDir: at.bin, uhBin }, extra, {
        pr: { url: m[0], host, owner, repo: name, number: Number(number) },
        cacheDir: scratchEnv(work).UHDIFF_REPO_CACHE_DIR,
      }),
      null,
      2,
    ),
  );
  return at;
}

/**
 * Prepares <work>/ws (the review test repository: examples/demo with a
 * feature branch and uncommitted edits, plus an empty folder), <work>/bin
 * (fake `uh` and `gh` scripts) and <work>/host-config.json, which
 * test/host/index.js reads from next to the workspace folder.
 */
function prepare(work, uhBin, extra) {
  const ws = path.join(work, "ws");
  const bin = path.join(work, "bin");
  const results = path.join(work, "results.json");
  for (const d of [ws, bin]) fs.rmSync(d, { recursive: true, force: true });
  fs.rmSync(results, { force: true });
  fs.mkdirSync(bin, { recursive: true });
  const env = Object.assign({}, process.env, scratchEnv(work));
  if (extra && extra.pr)
    return prepareRealPr(work, uhBin, extra, { ws, bin, results, env });
  const made = makeReviewRepo(ws);
  // A directory with nothing uh can parse, for the "no supported files" case.
  fs.mkdirSync(path.join(ws, "zz-empty"), { recursive: true });
  fs.writeFileSync(path.join(ws, "zz-empty/notes.txt"), "nothing to parse\n");

  let huge = process.env.UH_HUGE_JSON;
  if (!huge) {
    huge = path.join(work, "huge.json");
    const t = Date.now();
    const out = cp.execFileSync(
      uhBin,
      ["graph", path.join(repo, "crates"), "--json", "--progress", "off"],
      { maxBuffer: 1 << 30, env },
    );
    fs.writeFileSync(huge, out);
    console.log(
      `huge graph: ${(out.length / 1e6).toFixed(1)} MB from crates in ${Date.now() - t} ms`,
    );
  }
  const script = (name, body) => {
    const p = path.join(bin, name);
    fs.writeFileSync(p, `#!/bin/sh\n${body}\n`);
    fs.chmodSync(p, 0o755);
    return p;
  };
  script(
    "uh-fail",
    'echo "error: simulated failure for the host test" >&2\nexit 3',
  );
  script("uh-huge", `cat '${huge.replace(/'/g, "'\\''")}'`);
  script("uh-garbage", 'echo "this is not json"');
  const sq = (v) => `'${v.replace(/'/g, "'\\''")}'`;

  // A pull request without GitHub: the branch's own review payload, relabelled
  // the way `uh review <PR URL> --json` labels one. `uh-pr review ...` prints
  // it; anything else goes to the real binary.
  const payload = JSON.parse(
    cp.execFileSync(uhBin, ["review", ws, "main...feature/refunds", "--json"], {
      maxBuffer: 1 << 30,
      env,
    }),
  );
  Object.assign(payload.source, {
    kind: "github_pr",
    title: "Refunds",
    repo: "acme/ledger",
    base_ref: "main",
    head_ref: "feature/refunds",
    // The CLI reports the base branch's tip in both fields for a PR.
    merge_base_sha: made.mainTip,
    base_sha: made.mainTip,
    head_sha: made.head,
    pr_number: 7,
    pr_url: "https://github.com/acme/ledger/pull/7",
    pr_state: "OPEN",
    author: "octo",
  });
  delete payload.source.repo_path;
  const prJson = path.join(work, "pr.json");
  fs.writeFileSync(prJson, JSON.stringify(payload));
  script(
    "uh-pr",
    `case "$1" in\n  review) cat ${sq(prJson)} ;;\n  *) exec ${sq(uhBin)} "$@" ;;\nesac`,
  );
  // `gh`: lists two open pull requests and logs every call, so the tests
  // can check nothing but read-only queries was asked of it.
  const ghLog = path.join(work, "gh.log");
  fs.rmSync(ghLog, { force: true });
  const prs = [
    {
      number: 7,
      title: "Refunds",
      headRefName: "feature/refunds",
      author: { login: "octo" },
      isDraft: false,
      url: "https://github.com/acme/ledger/pull/7",
    },
    {
      number: 9,
      title: "Tier discounts",
      headRefName: "tiers",
      author: { login: "hubot" },
      isDraft: true,
      url: "https://github.com/acme/ledger/pull/9",
    },
  ];
  script(
    "gh",
    `echo "$*" >> ${sq(ghLog)}\ncase "$1 $2" in\n  "pr list") echo ${sq(JSON.stringify(prs))} ;;\n  "auth status") exit 0 ;;\n  *) echo "fake gh: unsupported: $*" >&2; exit 1 ;;\nesac`,
  );

  fs.writeFileSync(
    path.join(work, "host-config.json"),
    JSON.stringify(
      Object.assign(
        { results, binDir: bin, uhBin, repo: made, ghLog },
        extra || {},
      ),
      null,
      2,
    ),
  );
  return { ws, bin, results };
}

module.exports = { prepare, scratchEnv, SETTINGS, ext, repo };
