// The two sides of a reviewed file as documents the native diff editor can
// open. A `uh-review:` URI names one side of one file:
//
//   uh-review:/<path>?{"p":"<repo-relative path>","side":"base","rev":"<sha>","dir":"<git dir>","n":3}
//
// As with the built-in `git:` scheme, the URI's path is the file's absolute
// path when the repository is on disk, so both sides of an unrenamed file
// have the same path (the multi-diff editor calls anything else a rename).
//
// Its text is `git show <rev>:<path>` in `dir` (the workspace repository, or
// the bare clone `uh` keeps for GitHub reviews). When git cannot supply it,
// the text is rebuilt from the review payload (see payload.js). A side on
// which the file does not exist is an empty document. For uncommitted
// changes, and for files of a checked-out head that have no local edits, the
// head side is the real workspace file, so it stays editable.
const path = require("node:path");
const exec = require("./exec");
const P = require("./payload");

const SCHEME = "uh-review";

function isBinary(buf) {
  const n = Math.min(buf.length, 8000);
  for (let i = 0; i < n; i++) if (buf[i] === 0) return true;
  return false;
}

function binaryNote(bytes) {
  return `Binary file (${bytes.toLocaleString("en-US")} bytes): not shown.\n`;
}

function createContentProvider(vscode) {
  // Reviews opened in this window, by session number, for payload fallbacks.
  const sessions = new Map();
  let counter = 0;

  function register(review) {
    counter++;
    sessions.set(counter, review);
    // Tabs of the previous review may still be open; older ones are gone.
    for (const n of sessions.keys()) if (n < counter - 2) sessions.delete(n);
    review.session = counter;
    return counter;
  }

  function uri(relPath, query) {
    return vscode.Uri.from({
      scheme: SCHEME,
      path: `/${relPath}`,
      query: JSON.stringify(query),
    });
  }

  function parse(u) {
    let q = {};
    try {
      q = JSON.parse(u.query || "{}") || {};
    } catch (_err) {
      q = {};
    }
    const rel =
      typeof q.p === "string" ? q.p : String(u.path || "").replace(/^\//, "");
    return { path: rel, q };
  }

  // One side of a file: absolute path when the repository is on disk.
  function sideOf(review, rel, query) {
    if (!review.repoPath) return uri(rel, query);
    return vscode.Uri.from({
      scheme: SCHEME,
      path: path
        .join(review.repoPath, rel)
        .split(path.sep)
        .join("/")
        .replace(/^(?!\/)/, "/"),
      query: JSON.stringify(Object.assign({ p: rel }, query)),
    });
  }

  /** The URI of one side (`base` or `head`) of a file of `review`. */
  function sideUri(review, file, side) {
    const exists =
      side === "base" ? file.change !== "added" : file.change !== "removed";
    const rel = side === "base" ? file.oldPath || file.path : file.path;
    if (!exists)
      return sideOf(review, file.path, {
        side,
        empty: true,
        n: review.session,
      });
    if (side === "head" && review.repoPath) {
      const live =
        review.workingTree ||
        (review.headCheckedOut &&
          !(review.dirty && review.dirty.has(file.path)));
      if (live) return vscode.Uri.file(path.join(review.repoPath, file.path));
    }
    return sideOf(review, rel, {
      side,
      rev: side === "base" ? review.baseRev : review.headRev,
      dir: review.gitDir || "",
      n: review.session,
    });
  }

  /**
   * What the Changes tree hands the theme for a row's icon and badge: a
   * file, or with `status` a symbol in it (`added`, `modified`, ...).
   */
  function treeUri(review, file, status) {
    const q = { tree: review.session };
    if (status) q.sym = status;
    return uri(file.path, q);
  }

  async function read(u) {
    const { path: rel, q } = parse(u);
    if (q.empty) return "";
    const review = sessions.get(q.n);
    const file = review ? review.byPath.get(rel) : null;
    if (q.dir && q.rev) {
      const r = await exec.git(q.dir, ["show", `${q.rev}:${rel}`]);
      if (!r.err && r.code === 0) {
        return isBinary(r.stdout)
          ? binaryNote(r.stdout.length)
          : r.stdout.toString("utf8");
      }
    }
    if (file && file.binary) return "Binary file: not shown.\n";
    if (file) {
      const text = P.textFromPayload(
        review,
        file,
        q.side === "base" ? "base" : "head",
      );
      if (text !== null) return text;
    }
    return review
      ? `uh could not read ${rel} at ${P.shortSha(String(q.rev || "?"))}.\n`
      : `Open the review again to load ${rel}.\n`;
  }

  return {
    scheme: SCHEME,
    register,
    sideUri,
    treeUri,
    parse,
    read,
    provider: { provideTextDocumentContent: (u) => read(u) },
  };
}

module.exports = { createContentProvider, SCHEME, isBinary };
