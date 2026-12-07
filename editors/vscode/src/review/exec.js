// Child processes for the review flow: `uh review`, read-only `git`
// queries and read-only `gh` lookups. No `vscode` import.
const cp = require("node:child_process");

/**
 * Runs a program to completion.
 * @param {string} bin
 * @param {string[]} args
 * @param {{cwd?: string, env?: object, timeout?: number,
 *   token?: {onCancellationRequested: Function}}} [opts]
 * @returns {Promise<{code: number|null, signal: string|null, stdout: Buffer,
 *   stderr: string, err?: Error}>} never rejects
 */
function run(bin, args, opts) {
  const o = opts || {};
  return new Promise((resolve) => {
    let proc;
    const none = Buffer.alloc(0);
    try {
      proc = cp.spawn(bin, args, {
        cwd: o.cwd,
        env: o.env ? Object.assign({}, process.env, o.env) : process.env,
        stdio: ["ignore", "pipe", "pipe"],
      });
    } catch (err) {
      resolve({ code: null, signal: null, stdout: none, stderr: "", err });
      return;
    }
    const out = [];
    const errOut = [];
    let timer;
    let settled = false;
    const done = (r) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      resolve(r);
    };
    proc.stdout.on("data", (b) => out.push(b));
    proc.stderr.on("data", (b) => errOut.push(b));
    proc.on("error", (err) =>
      done({ code: null, signal: null, stdout: none, stderr: "", err }),
    );
    proc.on("close", (code, signal) =>
      done({
        code,
        signal,
        stdout: Buffer.concat(out),
        stderr: Buffer.concat(errOut).toString("utf8"),
      }),
    );
    if (o.timeout) timer = setTimeout(() => proc.kill(), o.timeout);
    if (o.token) o.token.onCancellationRequested(() => proc.kill());
  });
}

// Never prompt, never take the index lock, never fetch a missing blob from a
// partial clone behind the user's back.
const GIT_ENV = {
  GIT_TERMINAL_PROMPT: "0",
  GIT_OPTIONAL_LOCKS: "0",
  GIT_NO_LAZY_FETCH: "1",
};

/** `git -C <dir> ...`; `dir` may also be a bare repository. */
function git(dir, args, opts) {
  return run(
    "git",
    ["-C", dir].concat(args),
    Object.assign({ env: GIT_ENV, timeout: 30000 }, opts || {}),
  );
}

/** stdout of a git query, trimmed; null when it fails. */
async function gitText(dir, args, opts) {
  const r = await git(dir, args, opts);
  if (r.err || r.code !== 0) return null;
  return r.stdout.toString("utf8").trim();
}

async function repoRoot(dir) {
  return gitText(dir, ["rev-parse", "--show-toplevel"]);
}

async function currentBranch(root) {
  const b = await gitText(root, ["rev-parse", "--abbrev-ref", "HEAD"]);
  return b && b !== "HEAD" ? b : null;
}

async function revParse(dir, rev) {
  return gitText(dir, ["rev-parse", "--verify", "--quiet", `${rev}^{commit}`]);
}

/**
 * What "the default branch" is here: the remote's HEAD when it is known,
 * else the first of origin/main, origin/master, main, master that exists.
 * The remote-tracking branch comes first because that is what a pull
 * request would be compared with.
 */
async function defaultBranch(root) {
  const head = await gitText(root, [
    "symbolic-ref",
    "--quiet",
    "--short",
    "refs/remotes/origin/HEAD",
  ]);
  const candidates = [head, "origin/main", "origin/master", "main", "master"];
  for (const c of candidates) {
    if (c && (await revParse(root, c))) return c;
  }
  return null;
}

/** Tracked files with uncommitted changes, and how many are untracked. */
async function workingTreeStatus(root) {
  const r = await git(root, ["status", "--porcelain=v1", "-z"]);
  const dirty = new Set();
  let untracked = 0;
  if (r.err || r.code !== 0) return { dirty, untracked };
  const parts = r.stdout.toString("utf8").split("\0");
  for (let i = 0; i < parts.length; i++) {
    const e = parts[i];
    if (e.length < 4) continue;
    const xy = e.slice(0, 2);
    if (xy === "??") untracked++;
    else dirty.add(e.slice(3));
    // A rename or copy is followed by its old path.
    if (xy[0] === "R" || xy[0] === "C") {
      i++;
      if (parts[i]) dirty.add(parts[i]);
    }
  }
  return { dirty, untracked };
}

/**
 * Branches, tags and recent commits for the "compare two refs" pickers,
 * newest first within each group.
 */
async function listRefs(root) {
  const fmt =
    "%(refname)%09%(objectname:short)%09%(committerdate:relative)%09%(subject)";
  const out = await gitText(root, [
    "for-each-ref",
    "--sort=-committerdate",
    `--format=${fmt}`,
    "refs/heads",
    "refs/remotes",
    "refs/tags",
  ]);
  const refs = [];
  for (const line of (out || "").split("\n")) {
    const [full, sha, when, subject] = line.split("\t");
    if (!full || /\/HEAD$/.test(full)) continue;
    const m = /^refs\/(heads|remotes|tags)\/(.+)$/.exec(full);
    if (!m) continue;
    refs.push({
      group:
        m[1] === "heads" ? "branch" : m[1] === "remotes" ? "remote" : "tag",
      name: m[2],
      sha,
      when: when || "",
      subject: subject || "",
    });
  }
  const log = await gitText(root, [
    "log",
    "-n",
    "15",
    "--format=%h%x09%cr%x09%s",
  ]);
  for (const line of (log || "").split("\n")) {
    const [sha, when, subject] = line.split("\t");
    if (sha)
      refs.push({
        group: "commit",
        name: sha,
        sha,
        when,
        subject: subject || "",
      });
  }
  return refs;
}

/** `{host, owner, repo}` of a remote URL, or null. */
function parseRemote(url) {
  const u = String(url || "").trim();
  const m =
    /^(?:https?|ssh|git):\/\/(?:[^@/]+@)?([^/:]+)(?::\d+)?\/(.+?)\/([^/]+?)(?:\.git)?\/?$/.exec(
      u,
    ) || /^(?:[^@/]+@)?([^/:]+):(.+?)\/([^/]+?)(?:\.git)?\/?$/.exec(u);
  if (!m) return null;
  return { host: m[1], owner: m[2], repo: m[3] };
}

async function originRemote(root) {
  return parseRemote(await gitText(root, ["remote", "get-url", "origin"]));
}

/**
 * A pull request or commit named the ways people name them: a URL, `#123`,
 * `123`, `owner/repo#123`. A bare number needs the `origin` remote.
 * @returns {{kind: "pr", host, owner, repo, number, url}|
 *   {kind: "commit", url}|{error: string}}
 */
function parsePrRef(text, origin) {
  const t = String(text || "").trim();
  let m = /^(https?):\/\/([^/]+)\/([^/]+)\/([^/]+)\/pull\/(\d+)/.exec(t);
  if (m) {
    return {
      kind: "pr",
      host: m[2],
      owner: m[3],
      repo: m[4],
      number: Number(m[5]),
      url: `${m[1]}://${m[2]}/${m[3]}/${m[4]}/pull/${m[5]}`,
    };
  }
  m = /^https:\/\/([^/]+)\/([^/]+)\/([^/]+)\/commit\/([0-9a-f]{7,40})/.exec(t);
  if (m) return { kind: "commit", url: m[0] };
  m = /^([\w.-]+)\/([\w.-]+)#(\d+)$/.exec(t);
  if (m) {
    const host = (origin && origin.host) || "github.com";
    return {
      kind: "pr",
      host,
      owner: m[1],
      repo: m[2],
      number: Number(m[3]),
      url: `https://${host}/${m[1]}/${m[2]}/pull/${m[3]}`,
    };
  }
  m = /^#?(\d+)$/.exec(t);
  if (m) {
    if (!origin) {
      return {
        error:
          "This folder has no `origin` remote to find the pull request in. Paste the pull request's URL instead.",
      };
    }
    return {
      kind: "pr",
      host: origin.host,
      owner: origin.owner,
      repo: origin.repo,
      number: Number(m[1]),
      url: `https://${origin.host}/${origin.owner}/${origin.repo}/pull/${m[1]}`,
    };
  }
  return {
    error: "Enter a pull request URL, #123, 123 or owner/repo#123.",
  };
}

/**
 * Open pull requests of the repository in `root`, through `gh pr list`
 * (read-only). Empty when `gh` is missing, not logged in, or slow.
 */
async function listPullRequests(root, ghBin) {
  const r = await run(
    ghBin || "gh",
    [
      "pr",
      "list",
      "--limit",
      "30",
      "--json",
      "number,title,headRefName,author,isDraft,updatedAt,url",
    ],
    {
      cwd: root,
      timeout: 8000,
      env: { GH_PROMPT_DISABLED: "1", NO_COLOR: "1" },
    },
  );
  if (r.err || r.code !== 0) return [];
  try {
    const list = JSON.parse(r.stdout.toString("utf8"));
    return Array.isArray(list)
      ? list.filter((p) => p && typeof p.number === "number")
      : [];
  } catch (_err) {
    return [];
  }
}

module.exports = {
  run,
  git,
  gitText,
  repoRoot,
  currentBranch,
  revParse,
  defaultBranch,
  workingTreeStatus,
  listRefs,
  parseRemote,
  originRemote,
  parsePrRef,
  listPullRequests,
  GIT_ENV,
};
