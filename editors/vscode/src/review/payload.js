// Pure reading of the `uh review --json` payload: changed files, changed
// symbols, the call graph in the shape media/graphModel.js loads, and the
// text of each side rebuilt from the payload when git cannot supply it.
// Unknown fields are ignored and missing optional ones tolerated; nothing
// here imports `vscode`.
const G = require("../../media/graphModel");

const arr = (v) => (Array.isArray(v) ? v : []);
const str = (v) => (typeof v === "string" ? v : "");
const num = (v) => (typeof v === "number" && Number.isFinite(v) ? v : 0);
const obj = (v) => (v && typeof v === "object" ? v : {});

const CHANGE = {
  added: "added",
  modified: "modified",
  removed: "removed",
  deleted: "removed",
  renamed: "renamed",
};
// Synthetic nodes for top-level and class initializer code. Only the flag
// says so: a function may well be called `module_init`.
const isInitializer = (n) => Boolean(n.is_initializer);

function parseFile(raw) {
  const hunks = arr(raw.hunks)
    .filter((h) => h && typeof h === "object")
    .map((h) => ({
      header: str(h.header),
      oldStart: num(h.old_start),
      oldCount: num(h.old_count),
      newStart: num(h.new_start),
      newCount: num(h.new_count),
      lines: arr(h.lines)
        .filter((l) => l && typeof l === "object")
        .map((l) => ({ kind: str(l.kind), text: str(l.text) })),
    }));
  return {
    path: raw.path,
    oldPath: str(raw.old_path) || null,
    change: CHANGE[raw.change] || "modified",
    language: str(raw.language),
    isTest: Boolean(raw.is_test),
    isGenerated: Boolean(raw.is_generated),
    added: num(raw.added),
    removed: num(raw.removed),
    binary: Boolean(raw.binary),
    oldMode: str(raw.old_mode),
    newMode: str(raw.new_mode),
    hunks,
    newLines: Array.isArray(raw.new_lines) ? raw.new_lines.map(str) : null,
  };
}

/** What a file's change looked like when it was marked viewed. */
function fileSignature(f) {
  const hunks = f.hunks.map((h) => h.header).join("|");
  return `${f.change}:${f.oldPath || ""}:${f.added}:${f.removed}:${hunks}`;
}

/**
 * Head-side lines a file's hunks change: every added line, and for a run of
 * deletions the line that now stands where it was.
 */
function changedLines(file) {
  const out = new Set();
  for (const h of file.hunks) {
    let line = h.newStart || 1;
    // A hunk that only deletes names the line before the deletion.
    if (h.newCount === 0) line += 1;
    for (const l of h.lines) {
      if (l.kind === "add") out.add(line++);
      else if (l.kind === "del") out.add(line);
      else line++;
    }
  }
  return out;
}

function touches(lines, start, end) {
  for (const l of lines) if (l >= start && l <= end) return true;
  return false;
}

// A recursive group's members with their own lines: `members[]` when their
// lines differ (older binaries repeat the group's lines on every member),
// or `member_spans` if a payload carries the graph's own.
function memberSpans(raw) {
  const members = arr(raw.members).filter((m) => m && typeof m === "object");
  const changed = new Map(members.map((m) => [m.id, m.changed !== false]));
  let spans = arr(raw.member_spans).filter((s) => s && typeof s === "object");
  if (!spans.length) {
    const distinct = new Set(
      members.map((m) => `${m.file}:${m.start_line}:${m.end_line}`),
    );
    if (members.length > 1 && distinct.size > 1) spans = members;
  }
  return spans
    .filter((s) => typeof s.id === "string" && num(s.start_line) > 0)
    .map((s) => ({
      id: s.id,
      kind: str(s.kind) || "callable",
      file: str(s.file) || str(raw.file),
      start_line: num(s.start_line),
      end_line: num(s.end_line) || num(s.start_line),
      changed: changed.has(s.id) ? changed.get(s.id) : Boolean(raw.changed),
    }));
}

/** A review DAG in the shape `uh graph --json` has (what buildModel reads). */
function toGraphJson(dag) {
  const d = obj(dag);
  return {
    nodes: arr(d.nodes)
      .filter((n) => n && typeof n.id === "string")
      .map((n) =>
        Object.assign({}, n, {
          members: arr(n.members).map((m) => (m && m.id) || m),
          member_spans: memberSpans(n),
          is_initializer: isInitializer(n),
        }),
      ),
    edges: arr(d.edges),
    external_boundaries: arr(d.external_boundaries),
    intra_scc_edges: arr(d.intra_scc_edges),
  };
}

const TYPE_ICON = {
  struct: "symbol-struct",
  class: "symbol-class",
  interface: "symbol-interface",
  trait: "symbol-interface",
  protocol: "symbol-interface",
  enum: "symbol-enum",
  union: "symbol-struct",
  message: "symbol-struct",
};

function symbolIcon(lens, kind, typeKind, label, initializer) {
  if (lens === "structure") return TYPE_ICON[typeKind] || "symbol-class";
  if (initializer) return "symbol-namespace";
  if (kind === "recursive_group") return "sync";
  return label.includes(".") ? "symbol-method" : "symbol-function";
}

function symbolRow(n, lens, over) {
  const label = G.splitQualified(str(n.qualified_name) || n.id);
  const initializer = isInitializer(n);
  const words = G.initializerWords(str(n.name));
  const status = str(n.status) || (n.changed ? "modified" : "unchanged");
  const row = {
    id: n.id,
    nodeId: n.id,
    lens,
    // "top-level code", or "static initializer (PaymentProcessor)".
    label: !initializer
      ? label
      : words === "top-level code" || !label.includes(".")
        ? words
        : `${words} (${label.slice(0, label.lastIndexOf("."))})`,
    kind: str(n.kind) || "callable",
    file: str(n.file),
    oldFile: str(n.old_file) || null,
    startLine: num(n.start_line),
    endLine: num(n.end_line) || num(n.start_line),
    oldStartLine: num(n.old_start_line),
    status,
    isTest: Boolean(n.is_test),
    initializer,
    signature: str(n.signature),
    group: null,
  };
  Object.assign(row, over || {});
  row.icon = symbolIcon(
    lens,
    row.kind,
    str(n.type_kind),
    row.label,
    initializer,
  );
  return row;
}

/**
 * The changed functions and types, as docs/review.md says to list them: the
 * nodes whose status is not `unchanged`; of a recursive group, the members
 * whose own lines hold a changed line; initializer code only when a changed
 * line lies outside every other symbol of its file.
 */
function changedSymbols(raw) {
  const rows = [];
  // path -> changed head-side lines, for files whose hunks the payload has.
  const changed = new Map();
  for (const f of arr(raw.files)) {
    if (!f || typeof f.path !== "string" || !arr(f.hunks).length) continue;
    changed.set(f.path, changedLines(parseFile(f)));
  }
  // path -> [start, end] of every symbol that is not initializer code.
  const spansIn = new Map();
  const each = (dag, lens) => {
    for (const n of arr(obj(dag).nodes)) {
      if (!n || typeof n.id !== "string") continue;
      const own = n.kind === "recursive_group" ? memberSpans(n) : [];
      if (!isInitializer(n) && str(n.status) !== "removed") {
        const list = own.length ? own : [n];
        for (const s of list) {
          const file = str(s.file) || str(n.file);
          if (!spansIn.has(file)) spansIn.set(file, []);
          spansIn
            .get(file)
            .push([num(s.start_line), num(s.end_line) || num(s.start_line)]);
        }
      }
      const status = str(n.status);
      if (!n.changed && (!status || status === "unchanged")) continue;
      const live = own.filter((s) =>
        changed.has(s.file)
          ? touches(changed.get(s.file), s.start_line, s.end_line)
          : s.changed,
      );
      if (!live.length) {
        const names = arr(n.members).map((m) =>
          G.splitQualified(
            str(m && m.qualified_name) || str(m && m.id) || str(m),
          ),
        );
        rows.push(
          symbolRow(
            n,
            lens,
            n.kind === "recursive_group" && names.length
              ? { label: names.join(" ⇄ ") }
              : null,
          ),
        );
        continue;
      }
      // One row per member, each at its own lines.
      for (const s of live) {
        rows.push(
          symbolRow(n, lens, {
            id: `${n.id}#${s.id}`,
            label: G.splitQualified(s.id),
            kind: s.kind,
            file: s.file,
            startLine: s.start_line,
            endLine: s.end_line,
            group: n.id,
            initializer: false,
          }),
        );
      }
    }
  };
  each(raw.functions_dag, "flow");
  each(raw.types_dag, "structure");
  // Initializer code encloses the file's other symbols and is reported as
  // changed whenever one of them is: keep it only for a change of its own.
  const out = rows.filter((r) => {
    if (!r.initializer) return true;
    if (changed.has(r.file)) {
      const others = spansIn.get(r.file) || [];
      for (const l of changed.get(r.file)) {
        if (l < r.startLine || l > r.endLine) continue;
        if (!others.some(([a, b]) => l >= a && l <= b)) return true;
      }
      return false;
    }
    // No hunks to go by: keep it when no other changed symbol is inside it.
    return !rows.some(
      (o) =>
        o !== r &&
        !o.initializer &&
        o.file === r.file &&
        o.startLine >= r.startLine &&
        o.endLine <= r.endLine,
    );
  });
  out.sort(
    (a, b) =>
      a.file.localeCompare(b.file) ||
      a.startLine - b.startLine ||
      b.endLine - a.endLine ||
      a.label.localeCompare(b.label),
  );
  return out;
}

function shortSha(s) {
  return /^[0-9a-f]{12,}$/.test(s) ? s.slice(0, 8) : s;
}

/**
 * @param {object} raw parsed `uh review --json`
 * @param {{kind: string, root?: string, base?: string, head?: string,
 *   pr?: object, url?: string}} request what was asked for (see commands.js)
 */
function parseReview(raw, request) {
  raw = obj(raw);
  const req = obj(request);
  const src = obj(raw.source);
  const compare = obj(src.compare);
  const files = arr(raw.files)
    .filter((f) => f && typeof f.path === "string" && f.change !== "unchanged")
    .map(parseFile)
    .sort((a, b) => a.path.localeCompare(b.path));
  const workingTree =
    str(src.head_ref) === "working-tree" ||
    /^(uncommitted|staged|unstaged)$/.test(str(compare.kind));
  // Every comparison this extension asks for starts at the merge base,
  // except a direct `a..b` one that a newer CLI says it made.
  const direct = str(compare.kind) === "direct";
  const baseRev =
    (direct ? "" : str(src.merge_base_sha)) ||
    str(src.base_sha) ||
    str(src.base_ref);
  const headRev = workingTree ? null : str(src.head_sha) || str(src.head_ref);
  const pr = src.pr_number
    ? {
        number: num(src.pr_number),
        url: str(src.pr_url),
        state: str(src.pr_state),
        author: str(src.author),
      }
    : null;

  let kind = req.kind || (pr ? "pr" : workingTree ? "uncommitted" : "range");
  let title;
  let sides;
  let note = "";
  if (pr) {
    kind = "pr";
    title = `#${pr.number} ${str(src.title)}`.trim();
    sides = `PR #${pr.number}`;
  } else if (src.kind === "github_commit" || kind === "commit") {
    kind = "commit";
    title = `Commit ${shortSha(str(src.head_sha) || str(src.head_ref))}`;
    sides = title;
  } else if (workingTree) {
    title = "Uncommitted changes";
    sides = "HEAD ↔ Working Tree";
  } else if (kind === "uncommitted") {
    // Nothing uncommitted: the CLI shows the branch against the default
    // branch instead (binaries without `compare`: the last commit).
    kind = "range";
    if (
      compare.kind &&
      compare.kind !== "commit" &&
      str(src.base_ref) &&
      str(src.head_ref)
    ) {
      title = `${str(src.base_ref)} ↔ ${str(src.head_ref)}`;
      sides = title;
      note = `nothing uncommitted; showing ${str(src.head_ref)} vs ${str(src.base_ref)}`;
    } else {
      title = `Last commit ${shortSha(str(src.head_sha))}`;
      sides = `${shortSha(baseRev)} ↔ ${shortSha(str(src.head_sha))}`;
      note = "nothing uncommitted; showing the last commit";
    }
  } else {
    const b = req.base || str(src.base_ref) || shortSha(baseRev);
    const h = req.head || str(src.head_ref) || "HEAD";
    title = `${b} ↔ ${h}`;
    sides = title;
  }
  const key =
    kind === "pr"
      ? `pr:${pr.url || pr.number}`
      : kind === "commit"
        ? `commit:${str(src.head_sha) || req.url || ""}`
        : workingTree
          ? `uncommitted:${str(src.repo_path) || req.root || ""}`
          : `range:${str(src.repo_path) || req.root || ""}:${req.base || str(src.base_ref)}...${req.head || str(src.head_ref)}`;

  const graph = toGraphJson(raw.functions_dag);
  const review = {
    key,
    kind,
    title,
    sides,
    request: req,
    source: src,
    repoPath: str(src.repo_path) || req.root || "",
    repoName: str(src.repo),
    workingTree,
    baseRev,
    headRev,
    // The base branch tip, when it is not the merge base.
    baseTip: str(src.base_sha),
    pr,
    untracked: num(compare.untracked),
    // One plain sentence from the CLI, and what this reader has to add.
    summary: str(compare.summary),
    // The `uh review ...` command line that opens this comparison again.
    command: str(compare.command),
    note,
    files,
    byPath: new Map(),
    symbols: changedSymbols(raw),
    graph,
    model: G.buildModel(graph),
    baseCache: obj(raw.base_source_cache),
  };
  for (const f of files) {
    review.byPath.set(f.path, f);
    if (f.oldPath && !review.byPath.has(f.oldPath)) {
      review.byPath.set(f.oldPath, f);
    }
  }
  return review;
}

function totals(review) {
  let added = 0;
  let removed = 0;
  for (const f of review.files) {
    added += f.added;
    removed += f.removed;
  }
  return { files: review.files.length, added, removed };
}

// ---------------------------------------------------------------- lines

/**
 * The head-side line that an old-side line became: itself shifted by the
 * hunks above it, or, inside a hunk, the head line at the same place (for a
 * deleted line: the next line that is still there).
 */
function newLineForOld(file, oldLine) {
  let delta = 0;
  for (const h of file.hunks) {
    if (h.oldCount === 0) {
      // Pure insertion after old line `oldStart`.
      if (oldLine <= h.oldStart) break;
      delta += h.newCount;
      continue;
    }
    if (oldLine < h.oldStart) break;
    if (oldLine > h.oldStart + h.oldCount - 1) {
      delta += h.newCount - h.oldCount;
      continue;
    }
    let o = h.oldStart;
    let n = h.newCount === 0 ? h.newStart + 1 : h.newStart;
    for (const l of h.lines) {
      if (l.kind === "add") {
        n++;
        continue;
      }
      if (o === oldLine) return Math.max(1, n);
      o++;
      if (l.kind !== "del") n++;
    }
    return Math.max(1, n);
  }
  return Math.max(1, oldLine + delta);
}

/** The head-side line to show for a symbol row (1-based). */
function symbolLine(review, sym) {
  if (sym.status !== "removed") return sym.startLine || 1;
  const f = review.byPath.get(sym.file);
  if (!f || f.change === "removed") return sym.startLine || 1;
  return newLineForOld(f, sym.oldStartLine || sym.startLine || 1);
}

// ---------------------------------------------------------------- text

const PARTIAL =
  "(only the changed parts of this file are in the review payload)";

function joinLines(lines) {
  return lines.length ? `${lines.join("\n")}\n` : "";
}

// Hunk lines of one side, with a marker where the payload has a gap.
function hunksOnly(file, side) {
  const out = [PARTIAL];
  for (const h of file.hunks) {
    out.push("", h.header);
    for (const l of h.lines) {
      if (
        l.kind === "context" ||
        l.kind === (side === "head" ? "add" : "del")
      ) {
        out.push(l.text);
      }
    }
  }
  return joinLines(out);
}

/**
 * One side of a file from the payload alone: the head side is `new_lines`,
 * the base side is `new_lines` with every hunk undone (or the base source
 * the payload carries for removed and renamed files). Line endings and a
 * missing final newline are not recorded in the payload: text comes back
 * with `\n` everywhere.
 * @returns {string|null} null when the file does not exist on that side
 */
function textFromPayload(review, file, side) {
  if (side === "head") {
    if (file.change === "removed") return null;
    if (file.newLines) return joinLines(file.newLines);
    return file.hunks.length ? hunksOnly(file, "head") : null;
  }
  if (file.change === "added") return null;
  const cached = review.baseCache[file.oldPath || file.path];
  if (Array.isArray(cached)) return joinLines(cached.map(str));
  if (!file.newLines) {
    const whole =
      file.hunks.length === 1 &&
      file.hunks[0].oldStart <= 1 &&
      file.change === "removed";
    if (whole) {
      return joinLines(
        file.hunks[0].lines.filter((l) => l.kind !== "add").map((l) => l.text),
      );
    }
    return file.hunks.length ? hunksOnly(file, "base") : null;
  }
  const out = [];
  let next = 1; // next head line (1-based) not yet copied
  for (const h of file.hunks) {
    // A hunk that adds nothing names the line before it.
    const upto = h.newCount === 0 ? h.newStart : h.newStart - 1;
    while (next <= upto && next <= file.newLines.length) {
      out.push(file.newLines[next - 1]);
      next++;
    }
    for (const l of h.lines) if (l.kind !== "add") out.push(l.text);
    next = upto + h.newCount + 1;
  }
  while (next <= file.newLines.length) {
    out.push(file.newLines[next - 1]);
    next++;
  }
  return joinLines(out);
}

module.exports = {
  parseReview,
  toGraphJson,
  changedSymbols,
  fileSignature,
  totals,
  newLineForOld,
  symbolLine,
  textFromPayload,
  shortSha,
};
