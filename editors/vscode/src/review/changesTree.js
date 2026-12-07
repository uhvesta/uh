// Pure contents of the Changes view: changed files (as a folder tree or a
// flat list) or changed symbols grouped by file. commands.js wraps these
// descriptors in vscode.TreeItem; no `vscode` import here.

const STATUS_WORD = {
  added: "added",
  modified: "changed",
  removed: "removed",
  renamed: "renamed",
  moved: "moved",
};
const BADGE = {
  added: "A",
  modified: "M",
  removed: "D",
  renamed: "R",
  moved: "R",
};
const COLOR = {
  added: "gitDecoration.addedResourceForeground",
  modified: "gitDecoration.modifiedResourceForeground",
  removed: "gitDecoration.deletedResourceForeground",
  renamed: "gitDecoration.renamedResourceForeground",
  moved: "gitDecoration.renamedResourceForeground",
};

function baseName(p) {
  const i = p.lastIndexOf("/");
  return i >= 0 ? p.slice(i + 1) : p;
}
function dirName(p) {
  const i = p.lastIndexOf("/");
  return i >= 0 ? p.slice(0, i) : "";
}

function fileEl(f) {
  return { type: "file", key: `f:${f.path}`, path: f.path };
}

/**
 * Folders first, then files, by name; a folder whose only child is another
 * folder is shown as one row (`src/review`), as the Explorer does.
 */
function folderTree(files) {
  const root = { dirs: new Map(), files: [] };
  for (const f of files) {
    const parts = f.path.split("/");
    let at = root;
    for (const part of parts.slice(0, -1)) {
      if (!at.dirs.has(part)) at.dirs.set(part, { dirs: new Map(), files: [] });
      at = at.dirs.get(part);
    }
    at.files.push(f);
  }
  const build = (node, prefix) => {
    const out = [];
    for (const name of Array.from(node.dirs.keys()).sort()) {
      let dir = node.dirs.get(name);
      let label = name;
      let full = prefix ? `${prefix}/${name}` : name;
      while (dir.dirs.size === 1 && !dir.files.length) {
        const [only] = dir.dirs.keys();
        dir = dir.dirs.get(only);
        label += `/${only}`;
        full += `/${only}`;
      }
      const children = build(dir, full);
      const below = [];
      for (const c of children) {
        if (c.type === "file") below.push(c.path);
        else below.push(...c.files);
      }
      out.push({
        type: "folder",
        key: `d:${full}`,
        path: full,
        label,
        children,
        files: below,
      });
    }
    for (const f of node.files
      .slice()
      .sort((a, b) => a.path.localeCompare(b.path))) {
      out.push(fileEl(f));
    }
    return out;
  };
  return build(root, "");
}

/**
 * @param {object} review parsed review (payload.js)
 * @param {"files"|"symbols"} view
 * @param {"tree"|"list"} layout
 */
function roots(review, view, layout) {
  if (!review) return [];
  if (view !== "symbols") {
    return layout === "list"
      ? review.files.map(fileEl)
      : folderTree(review.files);
  }
  const byFile = new Map();
  for (const s of review.symbols) {
    if (!byFile.has(s.file)) byFile.set(s.file, []);
    byFile.get(s.file).push(s);
  }
  const out = [];
  for (const [file, symbols] of byFile) {
    out.push({
      type: "symfile",
      key: `sf:${file}`,
      path: (review.byPath.get(file) || { path: file }).path,
      symbols,
    });
  }
  out.sort((a, b) => a.path.localeCompare(b.path));
  const rest = review.files.filter((f) => !out.some((o) => o.path === f.path));
  if (rest.length) {
    out.push({ type: "others", key: "others", children: rest.map(fileEl) });
  }
  return out;
}

function children(_review, el) {
  if (el.type === "folder" || el.type === "others") return el.children;
  if (el.type === "symfile") {
    return el.symbols.map((s) => ({
      type: "symbol",
      key: `s:${s.lens}:${s.id}`,
      sym: s,
    }));
  }
  return [];
}

function counts(f) {
  if (f.binary) return "binary";
  return `+${f.added} −${f.removed}`;
}

/** Every file path under an element (itself for a file). */
function filesOf(el) {
  if (el.type === "folder") return el.files;
  if (el.type === "others") return el.children.map((c) => c.path);
  if (el.type === "file" || el.type === "symfile") return [el.path];
  return [];
}

/**
 * @param {{viewed: (path: string) => boolean, layout: string}} ctx
 * @returns a descriptor: label, description, tooltip, collapsible, icon,
 *   color, contextValue, checked (undefined: no checkbox), file (path whose
 *   icon and badge the row takes), open ({path, symbol?})
 */
function item(review, el, ctx) {
  if (el.type === "folder") {
    return {
      label: el.label,
      folder: el.path,
      description: String(el.files.length),
      tooltip: `${el.path}: ${el.files.length} changed file${el.files.length === 1 ? "" : "s"}`,
      collapsible: "expanded",
      contextValue: "folder",
      checked: el.files.every((p) => ctx.viewed(p)),
    };
  }
  if (el.type === "others") {
    return {
      label: "Files without symbol changes",
      description: String(el.children.length),
      tooltip: "Changed files in which uh found no changed function or type",
      icon: "files",
      collapsible: "collapsed",
      contextValue: "others",
    };
  }
  if (el.type === "symbol") {
    const s = el.sym;
    const word = STATUS_WORD[s.status] || s.status;
    const lines =
      s.endLine > s.startLine
        ? `${s.startLine}–${s.endLine}`
        : `${s.startLine}`;
    const tip = [`${s.label} (${word})`, `${s.file}:${lines}`];
    if (s.signature) tip.push(s.signature);
    if (s.group) tip.push("member of a recursive group");
    return {
      label: s.label,
      description: `L${lines}`,
      tooltip: tip.join("\n"),
      icon: s.icon,
      color: COLOR[s.status],
      status: s.status,
      collapsible: "none",
      contextValue: s.lens === "flow" ? "symbol" : "typeSymbol",
      open: { path: s.file, symbol: s },
    };
  }
  const f = review.byPath.get(el.path);
  if (!f) {
    // A changed symbol in a file the payload does not list as changed.
    return {
      label: baseName(el.path),
      file: el.path,
      description: dirName(el.path),
      tooltip: el.path,
      collapsible: el.type === "symfile" ? "expanded" : "none",
      contextValue: "contextFile",
      open: el.type === "symfile" ? undefined : { path: el.path },
    };
  }
  const word = STATUS_WORD[f.change] || f.change;
  const parts = [];
  if (el.type === "symfile") {
    parts.push(dirName(f.path));
    parts.push(
      `${el.symbols.length} symbol${el.symbols.length === 1 ? "" : "s"}`,
    );
  } else {
    if (ctx.layout === "list") parts.push(dirName(f.path));
    if (f.oldPath)
      parts.push(
        `← ${dirName(f.oldPath) === dirName(f.path) ? baseName(f.oldPath) : f.oldPath}`,
      );
    parts.push(counts(f));
  }
  const tip = [`${f.path} (${word})`];
  if (f.oldPath) tip.push(`was ${f.oldPath}`);
  tip.push(f.binary ? "binary file" : `${f.added} added, ${f.removed} removed`);
  if (f.oldMode && f.newMode) tip.push(`mode ${f.oldMode} → ${f.newMode}`);
  return {
    label: baseName(f.path),
    file: f.path,
    description: parts.filter(Boolean).join(" · "),
    tooltip: tip.join("\n"),
    collapsible: el.type === "symfile" ? "expanded" : "none",
    contextValue: f.change === "removed" ? "removedFile" : "file",
    checked: ctx.viewed(f.path),
    open: el.type === "symfile" ? undefined : { path: f.path },
  };
}

module.exports = {
  roots,
  children,
  item,
  filesOf,
  folderTree,
  BADGE,
  COLOR,
  STATUS_WORD,
};
