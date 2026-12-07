(function () {
  "use strict";

  const rawEl = document.getElementById("uhdiff-data");
  let DATA = {};
  try {
    DATA = JSON.parse(rawEl ? rawEl.textContent || "{}" : "{}");
  } catch (err) {
    console.error("Failed to parse uhdiff payload:", err);
    DATA = {};
  }

  const LANG_LABELS = {
    rust: "Rust",
    go: "Go",
    python: "Python",
    typescript: "TypeScript",
    tsx: "TSX",
    javascript: "JavaScript",
    jsx: "JSX",
    java: "Java",
    cpp: "C++",
    swift: "Swift",
    zig: "Zig",
    proto: "Protobuf",
    starlark: "Starlark",
    sql: "SQL",
    markdown: "Markdown",
    toml: "TOML",
    yaml: "YAML",
    json: "JSON",
    shell: "Shell",
    other: "Other",
  };

  function langDisplay(id) {
    if (!id) return "Other";
    const key = String(id).toLowerCase();
    return LANG_LABELS[key] || id.charAt(0).toUpperCase() + id.slice(1);
  }

  function escapeHtml(str) {
    if (str == null) return "";
    const s = typeof str === "string" ? str : String(str);
    const len = s.length;
    let first = -1;
    for (let i = 0; i < len; i++) {
      const c = s.charCodeAt(i);
      if (c === 38 || c === 60 || c === 62 || c === 34 || c === 39) {
        first = i;
        break;
      }
    }
    if (first === -1) return s;
    let out = s.slice(0, first);
    let last = first;
    for (let i = first; i < len; i++) {
      const c = s.charCodeAt(i);
      let esc = null;
      if (c === 38) esc = "&amp;";
      else if (c === 60) esc = "&lt;";
      else if (c === 62) esc = "&gt;";
      else if (c === 34) esc = "&quot;";
      else if (c === 39) esc = "&#39;";
      if (esc !== null) {
        if (i > last) out += s.slice(last, i);
        out += esc;
        last = i + 1;
      }
    }
    if (last < len) out += s.slice(last);
    return out;
  }

  function fastStrCmp(a, b) {
    return a < b ? -1 : a > b ? 1 : 0;
  }

  function splitPath(path) {
    const s = String(path || "");
    const idx = s.lastIndexOf("/");
    if (idx === -1) return { dir: "", name: s };
    return { dir: s.slice(0, idx + 1), name: s.slice(idx + 1) };
  }

  function edgeStatus(e) {
    if (!e) return "preserved";
    if (
      e.status === "added" ||
      e.status === "removed" ||
      e.status === "preserved"
    ) {
      return e.status;
    }
    return e.dispatch === "removed" ? "removed" : "preserved";
  }

  function isExploreMode() {
    return DATA.mode === "explore";
  }

  let _anonBaseMap = null;
  function getAnonBaseMap() {
    if (_anonBaseMap) return _anonBaseMap;
    _anonBaseMap = new Map();
    const td = DATA && DATA.types_dag;
    if (!td || !Array.isArray(td.nodes)) return _anonBaseMap;
    const nodeById = new Map(td.nodes.map((n) => [n.id, n]));
    const outEdges = new Map();
    for (const e of td.edges || []) {
      if (e.dispatch === "implements" || e.dispatch === "embeds") {
        if (!outEdges.has(e.from)) outEdges.set(e.from, []);
        outEdges.get(e.from).push(e.to);
      }
    }
    const shortType = (s) => {
      if (!s) return "";
      const clean = String(s)
        .replace(/^ext::/, "")
        .replace(/^type_scc::/, "");
      const afterColon = clean.includes("::") ? clean.split("::").pop() : clean;
      return (afterColon || clean).split(/[./$]/).pop() || "";
    };
    for (const n of td.nodes) {
      const q = (n.qualified_name || n.name || "").split("::").pop() || "";
      const segs = q.split(".");
      if (segs.length < 2 || !/^\d+$/.test(segs[segs.length - 1])) continue;
      const anonKey = `${segs[segs.length - 2]}.${segs[segs.length - 1]}`;
      let base = "";
      for (const f of n.internal_fields || []) {
        if (f.kind === "implements" || f.kind === "embeds") {
          base = shortType(f.type_name || f.name);
          if (base) break;
        }
      }
      if (!base) {
        const targets = outEdges.get(n.id) || [];
        if (targets.length > 0) {
          const tn = nodeById.get(targets[0]);
          base = shortType(tn ? tn.name || tn.qualified_name : targets[0]);
        }
      }
      if (!base && Array.isArray(n.externals) && n.externals.length > 0) {
        base = shortType(n.externals[0].target || n.externals[0].id);
      }
      if (base && !_anonBaseMap.has(anonKey)) {
        _anonBaseMap.set(anonKey, base);
      }
    }
    return _anonBaseMap;
  }

  function annotateAnonName(str) {
    if (!str || !/\.\d+(?:\b|$)/.test(str)) return str;
    const map = getAnonBaseMap();
    if (map.size === 0) return str;
    return str.replace(/([A-Za-z_]\w*\.\d+)(?=\.|$)/g, (m) => {
      const base = map.get(m);
      return base ? `${m} (${base})` : m;
    });
  }

  function displayQualName(node) {
    if (!node) return "";
    if (node.kind === "recursive_group" && (node.members || []).length >= 2) {
      return node.members
        .map((m) => m.name)
        .slice(0, 3)
        .join(" ⇄ ");
    }
    let q = node.qualified_name || node.name || node.id || "";
    if (q.startsWith("type_scc::")) q = q.slice(10);
    else if (q.startsWith("scc::")) q = q.slice(5);
    if (node.file && q.startsWith(`${node.file}::`)) {
      return annotateAnonName(q.slice(node.file.length + 2));
    }
    const sep = q.indexOf("::");
    if (sep !== -1 && q.slice(0, sep).includes(".")) {
      return annotateAnonName(q.slice(sep + 2));
    }
    return annotateAnonName(q);
  }

  function ownerSplit(qualified, name) {
    if (!qualified || !name || !qualified.endsWith(name)) {
      return { owner: "", ownerName: "", shortName: name || qualified || "" };
    }
    const prefix = qualified.slice(0, qualified.length - name.length);
    if (!prefix) return { owner: "", ownerName: "", shortName: name };
    let sep = "";
    if (prefix.endsWith("::")) sep = "::";
    else if (prefix.endsWith(".")) sep = ".";
    else if (prefix.endsWith("#")) sep = "#";
    if (!sep) return { owner: "", ownerName: "", shortName: name };
    const cleanPrefix = prefix.slice(0, prefix.length - sep.length);
    const parts = cleanPrefix.split(/[.:/]/);
    const tail = parts[parts.length - 1] || "";
    if (/^\d+$/.test(tail) && parts.length >= 2) {
      const anon = annotateAnonName(`${parts[parts.length - 2]}.${tail}`);
      return { owner: anon + ".", ownerName: anon, shortName: name };
    }
    if (
      tail &&
      tail[0] === tail[0].toUpperCase() &&
      tail[0] !== tail[0].toLowerCase()
    ) {
      return {
        owner: tail + ".",
        ownerName: tail,
        shortName: annotateAnonName(name),
      };
    }
    return { owner: "", ownerName: "", shortName: annotateAnonName(name) };
  }

  function statusGlyphInfo(node, viaEdge) {
    if (isExploreMode()) {
      if (node && node.kind === "recursive_group")
        return { glyph: "↺", cls: "glyph-scc" };
      return { glyph: "•", cls: "glyph-unchanged" };
    }
    if (node && node.kind === "recursive_group")
      return { glyph: "↺", cls: "glyph-scc" };
    const st = (node && node.status) || "modified";
    if (st === "removed" || (viaEdge && edgeStatus(viaEdge) === "removed")) {
      return { glyph: "−", cls: "glyph-removed" };
    }
    if (st === "added" || (viaEdge && edgeStatus(viaEdge) === "added")) {
      return { glyph: "+", cls: "glyph-added" };
    }
    if (st === "moved") return { glyph: "⇄", cls: "glyph-moved" };
    if (st === "unchanged" || (node && !node.changed))
      return { glyph: "↳", cls: "glyph-bridge" };
    return { glyph: "~", cls: "glyph-modified" };
  }

  function formatMoveLocation(node) {
    if (!node) return "moved";
    const oldStart = node.old_start_line || 0;
    const oldEnd = node.old_end_line || oldStart;
    const newStart = node.start_line || 0;
    const newEnd = node.end_line || newStart;
    if (node.old_file && node.old_file !== node.file) {
      if (oldStart > 0 && newStart > 0) {
        return `moved from ${node.old_file}:L${oldStart}–${oldEnd} → L${newStart}–${newEnd}`;
      }
      return `moved from ${node.old_file}`;
    }
    if (
      oldStart > 0 &&
      newStart > 0 &&
      (oldStart !== newStart || oldEnd !== newEnd)
    ) {
      return `moved L${oldStart}–${oldEnd} → L${newStart}–${newEnd}`;
    }
    return "moved";
  }

  function hasNodeMoved(node) {
    if (!node) return false;
    if (node.status === "moved") return true;
    if (node.moved) return true;
    if (node.old_file && node.old_file !== node.file) return true;
    return false;
  }

  function renderNodeStatusTags(node, explore) {
    if (explore || !node) return "";
    const st = node.status || "modified";
    // The tag always spells out the full from -> to location: it is the one
    // place the move stays visible when a hunk is collapsed or scrolled away.
    const movedTag = () =>
      `<span class="status-tag st-moved" title="${escapeHtml(formatMoveLocation(node))}">${escapeHtml(formatMoveLocation(node))}</span>`;
    if (st === "moved") return movedTag();
    const baseTag = `<span class="status-tag st-${escapeHtml(st)}">${escapeHtml(st)}</span>`;
    if (st === "modified" && hasNodeMoved(node)) {
      return `${baseTag}${movedTag()}`;
    }
    return baseTag;
  }

  function fileStatusGlyph(change) {
    if (isExploreMode()) return { glyph: "•", cls: "glyph-unchanged" };
    const ch = String(change || "modified").toLowerCase();
    if (ch === "added") return { glyph: "+", cls: "glyph-added" };
    if (ch === "removed") return { glyph: "−", cls: "glyph-removed" };
    return { glyph: "~", cls: "glyph-modified" };
  }

  const KW_SET = new Set([
    "fn",
    "pub",
    "async",
    "await",
    "let",
    "mut",
    "const",
    "struct",
    "enum",
    "trait",
    "impl",
    "for",
    "in",
    "if",
    "else",
    "elif",
    "while",
    "do",
    "loop",
    "match",
    "return",
    "use",
    "mod",
    "where",
    "ref",
    "move",
    "unsafe",
    "extern",
    "crate",
    "dyn",
    "type",
    "func",
    "package",
    "import",
    "interface",
    "defer",
    "go",
    "select",
    "chan",
    "map",
    "range",
    "fallthrough",
    "def",
    "class",
    "from",
    "with",
    "as",
    "try",
    "except",
    "finally",
    "raise",
    "pass",
    "yield",
    "lambda",
    "assert",
    "del",
    "global",
    "nonlocal",
    "and",
    "or",
    "not",
    "is",
    "function",
    "export",
    "extends",
    "implements",
    "new",
    "throw",
    "throws",
    "catch",
    "switch",
    "case",
    "default",
    "break",
    "continue",
    "public",
    "private",
    "protected",
    "static",
    "final",
    "abstract",
    "synchronized",
    "volatile",
    "transient",
    "native",
    "instanceof",
    "record",
    "sealed",
    "void",
    "boolean",
    "byte",
    "short",
    "int",
    "long",
    "float",
    "double",
    "char",
    "typeof",
    "keyof",
    "readonly",
    "declare",
    "namespace",
    "template",
    "typename",
    "virtual",
    "constexpr",
    "noexcept",
    "nullptr",
    "auto",
    "using",
    "union",
    "sizeof",
    "guard",
    "extension",
    "actor",
    "fileprivate",
    "internal",
    "open",
    "override",
    "mutating",
    "inout",
    "rethrows",
    "some",
    "any",
    "comptime",
    "orelse",
    "errdefer",
    "unreachable",
    "undefined",
    "message",
    "service",
    "rpc",
    "returns",
    "syntax",
    "option",
    "true",
    "false",
    "True",
    "False",
    "nil",
    "null",
    "None",
    "self",
    "Self",
    "this",
    "super",
    "var",
    "val",
    "protocol",
  ]);

  function cssEscapeAttr(val) {
    if (typeof CSS !== "undefined" && typeof CSS.escape === "function") {
      return CSS.escape(String(val));
    }
    return String(val).replace(/["\\]/g, "\\$&");
  }

  const _highlightCache = new Map();
  const HIGHLIGHT_CACHE_MAX = 24000;

  function isIdentStartCode(c) {
    return (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c === 95;
  }

  function isIdentCode(c) {
    return (
      (c >= 65 && c <= 90) ||
      (c >= 97 && c <= 122) ||
      (c >= 48 && c <= 57) ||
      c === 95
    );
  }

  function isDigitCode(c) {
    return c >= 48 && c <= 57;
  }

  function isNumContCode(c) {
    return (
      (c >= 48 && c <= 57) ||
      (c >= 65 && c <= 70) ||
      (c >= 97 && c <= 102) ||
      c === 120 ||
      c === 88 ||
      c === 98 ||
      c === 66 ||
      c === 95 ||
      c === 46
    );
  }

  function isSpacePrefix(text, end) {
    for (let k = 0; k < end; k++) {
      const c = text.charCodeAt(k);
      if (c !== 32 && c !== 9 && c !== 13 && c !== 10) return false;
    }
    return true;
  }

  function isPascalWord(text, start, end) {
    const first = text.charCodeAt(start);
    if (first < 65 || first > 90) return false;
    for (let k = start + 1; k < end; k++) {
      const c = text.charCodeAt(k);
      if (c >= 97 && c <= 122) return true;
    }
    return false;
  }

  function highlightTokens(text) {
    if (!text) return "";
    const cached = _highlightCache.get(text);
    if (cached !== undefined) return cached;
    let out = "";
    let i = 0;
    let plainStart = 0;
    const n = text.length;

    while (i < n) {
      const c = text.charCodeAt(i);
      if (c === 47) {
        // '/'
        const c1 = i + 1 < n ? text.charCodeAt(i + 1) : 0;
        if (c1 === 47) {
          // '//'
          if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
          out +=
            '<span class="tok-com">' + escapeHtml(text.slice(i)) + "</span>";
          plainStart = n;
          break;
        }
        if (c1 === 42) {
          // '/*'
          if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
          const end = text.indexOf("*/", i + 2);
          const j = end === -1 ? n : end + 2;
          out +=
            '<span class="tok-com">' + escapeHtml(text.slice(i, j)) + "</span>";
          i = j;
          plainStart = j;
          continue;
        }
      } else if (c === 35 && (i === 0 || isSpacePrefix(text, i))) {
        // '#'
        if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
        out += '<span class="tok-com">' + escapeHtml(text.slice(i)) + "</span>";
        plainStart = n;
        break;
      } else if (
        c === 64 &&
        i + 1 < n &&
        isIdentStartCode(text.charCodeAt(i + 1))
      ) {
        // '@'
        if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
        let j = i + 2;
        while (j < n) {
          const jc = text.charCodeAt(j);
          if (!isIdentCode(jc) && jc !== 46) break;
          j++;
        }
        out +=
          '<span class="tok-kw">' + escapeHtml(text.slice(i, j)) + "</span>";
        i = j;
        plainStart = j;
        continue;
      } else if (c === 34 || c === 39 || c === 96) {
        // '"', "'", '`'
        if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
        let j = i + 1;
        while (j < n) {
          const jc = text.charCodeAt(j);
          if (jc === 92) {
            // '\\'
            j += 2;
            continue;
          }
          if (jc === c) {
            j++;
            break;
          }
          j++;
        }
        out +=
          '<span class="tok-str">' + escapeHtml(text.slice(i, j)) + "</span>";
        i = j;
        plainStart = j;
        continue;
      } else if (
        isDigitCode(c) &&
        (i === 0 || !isIdentCode(text.charCodeAt(i - 1)))
      ) {
        if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
        let j = i + 1;
        while (j < n && isNumContCode(text.charCodeAt(j))) j++;
        out += '<span class="tok-num">' + text.slice(i, j) + "</span>";
        i = j;
        plainStart = j;
        continue;
      } else if (isIdentStartCode(c)) {
        let j = i + 1;
        while (j < n && isIdentCode(text.charCodeAt(j))) j++;
        const word = text.slice(i, j);
        if (KW_SET.has(word)) {
          if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
          out += '<span class="tok-kw">' + word + "</span>";
          plainStart = j;
        } else if (j < n && text.charCodeAt(j) === 40) {
          // '('
          if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
          out += '<span class="tok-fn">' + word + "</span>";
          plainStart = j;
        } else if (isPascalWord(text, i, j)) {
          if (i > plainStart) out += escapeHtml(text.slice(plainStart, i));
          out += '<span class="tok-type">' + word + "</span>";
          plainStart = j;
        }
        i = j;
        continue;
      }
      i++;
    }
    if (n > plainStart) out += escapeHtml(text.slice(plainStart, n));
    if (_highlightCache.size >= HIGHLIGHT_CACHE_MAX) {
      let evict = HIGHLIGHT_CACHE_MAX >> 2;
      for (const k of _highlightCache.keys()) {
        _highlightCache.delete(k);
        if (--evict <= 0) break;
      }
    }
    _highlightCache.set(text, out);
    return out;
  }

  function findTokenRanges(line, token) {
    if (!token || line.indexOf(token) === -1) return [];
    const ranges = [];
    const len = line.length;
    const tLen = token.length;
    const tFirst = token.charCodeAt(0);
    let quote = 0;
    let i = 0;
    while (i < len) {
      const c = line.charCodeAt(i);
      if (quote !== 0) {
        if (c === 92) {
          // '\\'
          i += 2;
          continue;
        }
        if (c === quote) quote = 0;
        i++;
        continue;
      }
      if (c === 34 || c === 96) {
        // '"' or '`'
        quote = c;
        i++;
        continue;
      }
      if (c === 47 && i + 1 < len && line.charCodeAt(i + 1) === 47) break;
      if (c === 35 && (i === 0 || isSpacePrefix(line, i))) break;
      if (
        c === tFirst &&
        i + tLen <= len &&
        (i === 0 || !isIdentCode(line.charCodeAt(i - 1))) &&
        (i + tLen === len || !isIdentCode(line.charCodeAt(i + tLen))) &&
        line.startsWith(token, i)
      ) {
        ranges.push([i, i + tLen]);
        i += tLen;
        continue;
      }
      i++;
    }
    return ranges;
  }

  // ===== State =====
  const initialTheme = (() => {
    const pref = DATA.gh_auth && DATA.gh_auth.theme;
    if (pref === "dark" || pref === "light") return pref;
    if (
      window.matchMedia &&
      window.matchMedia("(prefers-color-scheme: dark)").matches
    ) {
      return "dark";
    }
    return "light";
  })();

  const hasFlowNodes = (() => {
    const nodes = (DATA.functions_dag && DATA.functions_dag.nodes) || [];
    return isExploreMode() ? nodes.length > 0 : nodes.some((n) => n.changed);
  })();

  function isMobileViewport() {
    return (
      typeof window !== "undefined" &&
      typeof window.matchMedia === "function" &&
      window.matchMedia("(max-width: 768px)").matches
    );
  }

  const initialDisplayMode = (() => {
    if (DATA.mode === "home") return "home";
    try {
      const qs = new URLSearchParams(window.location.search || "");
      const reqView = (qs.get("view") || qs.get("mode") || "").toLowerCase();
      if (reqView === "classic" && DATA.mode !== "explore") return "classic";
      if (reqView === "simple" && DATA.mode === "diff") return "simple";
      if (reqView === "overview" && DATA.mode === "diff") return "overview";
      if (reqView === "reader") return "reader";
      if (reqView === "graph") return "graph";
    } catch (_) {
      // ignore invalid URLSearchParams
    }
    return defaultDisplayModeFor(DATA);
  })();

  // The screen a payload opens on: the simple review screen for a diff, unless the saved
  // "default_view" setting (or a command-line flag) asks for "advanced" or "classic".
  function defaultDisplayModeFor(payload) {
    if (!payload || payload.mode === "home") return "home";
    if (payload.mode !== "diff") return "reader";
    const prefs = payload.ui_settings || {};
    if (prefs.default_view === "classic" || prefs.classic === true) {
      return "classic";
    }
    if (prefs.default_view === "advanced") {
      const kind = payload.source && payload.source.kind;
      return kind === "github_pr" || kind === "github_commit"
        ? "overview"
        : "reader";
    }
    return "simple";
  }

  const state = {
    lens: hasFlowNodes ? "flow" : "files", // "flow" | "structure" | "files"
    displayMode: initialDisplayMode, // "home" | "overview" | "reader" | "graph" | "classic"
    classicCollapsed: new Set(),
    classicFilter: "",
    queueEnabled: Boolean(
      DATA.mode === "home" || (DATA.source && DATA.source.queue_id),
    ),
    queue: DATA.queue || {
      schema_version: 1,
      pull_requests: [],
      local_diffs: [],
    },
    homeStatus: null,
    homeBusy: false,
    staleInfo: null,
    refreshingReview: false,
    reviewedHeadSha: (DATA.source && DATA.source.head_sha) || "",
    draftComments: [],
    activeCommentAnchor: null, // { file, line, side, symbol, code_line }
    commentsOpen: false,
    postReviewEvent: "COMMENT",
    postReviewBody: "",
    postReviewConfirm: false,
    postReviewBusy: false,
    postReviewStatus: null,
    copiedCommentsNotice: false,
    scope: "both", // "both" | "impl" | "test"
    selectedLangs: new Set(),
    certainOnly: false,
    hideViewed: false,
    collapseBridges: true,
    expandPeeksInline: true,
    showPlaceStrip: false,
    showInternalsBar: false,
    dedentSymbols: true,
    autoHideTopBar: true,
    scrollAlign: "center", // "center" | "top"
    topBarCollapsed: false,
    showLeftRail: !isMobileViewport(),
    leftRailWidth: null,
    drawerWidth: null,
    diffMode: "unified", // "unified" | "split"
    astDiff: false,
    inlayDiffs: true,
    wrapLines: isMobileViewport(),
    wholeBody: true,
    symbolFullFile: false,
    filesFullView: true,
    fileGraphOpen: false,
    fileGraphTall: false,
    fileGraphView: { tx: 16, ty: 16, scale: 1, lastFile: "" },
    exploreFullFile: false,
    internalsOpen: false,
    drawerInternalsOpen: false,
    theme: initialTheme,

    selectedFile: null,
    selectedFileSymbolId: null,
    selectedNodeId: { flow: null, structure: null },
    selectedMemberId: null,
    graphSelectedNodeId: null,

    expandedFiles: new Set(),
    collapsedFolders: new Set(),
    collapsedBranches: new Set(),
    expandedRailBridges: new Set(),
    expandedCanvasBridges: new Set(),
    expandedPlaceBridges: new Set(),
    testsSectionOpen: false,
    sharedSectionOpen: true,
    removedSectionOpen: true,
    movedSectionOpen: false,

    lookedFiles: new Set(),
    lookedNodes: new Set(),
    lookedPaths: new Set(),
    collapsedHunks: new Set(),
    collapsedDiffRuns: new Set(),
    gapExpands: new Map(),

    // Inline code peeks: Map<peekKey, { lineKey, targetId, targetLens, anchorLine }>
    openPeeks: new Map(),
    collapsedPeeks: new Set(),
    // Inline references drawers: Set<panelKey> (e.g. "main:<nodeId>" or "peek:<peekKey>")
    openRefsPanels: new Set(),
    // Expanded caller previews inside a references drawer: Map<refRowKey, { targetId, targetLens }>
    openRefPeeks: new Map(),
    // On-demand repo-wide links, symbol peeks & references fetched from local server
    remoteLinksByFile: new Map(), // filePath -> { status: "loading"|"ready"|"err", links }
    remotePeeksById: new Map(), // nodeId -> { status: "loading"|"ready"|"err", node, lens, lines }
    remoteRefsById: new Map(), // nodeId -> { status: "loading"|"ready"|"err", total, references }
    astDiffByKey: new Map(), // scopeKey -> { status: "loading"|"ready"|"err", fallback, fallbackReason, baseByLine, headByLine }
    // Breadcrumb trail: Array<{ lens, displayMode, nodeId, file, symbolId }>
    trail: [],

    // Graph pan/zoom transform
    graphView: { tx: 24, ty: 24, scale: 1, initialized: false, lastKey: "" },
    graphShowAll: false,
    modelRevision: 0,

    filtersOpen: false,
    cmdkOpen: false,
    cmdkQuery: "",
    cmdkIndex: 0,
    settingsOpen: false,
    pendingScrollLine: null,
  };

  function computeStorageKey() {
    const src = DATA.source || {};
    const fingerprint = JSON.stringify({
      mode: DATA.mode || "review",
      kind: src.kind || "",
      repo: src.repo || "",
      pr: src.pr_number || null,
      base: src.base_ref || "",
      head: src.head_ref || "",
      files: (DATA.files || [])
        .map(
          (f) =>
            `${f.path}:${f.change || ""}:${f.added || 0}:${f.removed || 0}`,
        )
        .sort(),
    });
    let hash = 2166136261;
    for (let i = 0; i < fingerprint.length; i++) {
      hash ^= fingerprint.charCodeAt(i);
      hash = Math.imul(hash, 16777619) >>> 0;
    }
    return `uhdiff.ui.v2.${hash.toString(16).padStart(8, "0")}`;
  }

  let STORAGE_KEY = computeStorageKey();

  function loadPersisted() {
    try {
      if (window.localStorage) {
        const raw = window.localStorage.getItem(STORAGE_KEY);
        if (raw) {
          const p = JSON.parse(raw);
          if (Array.isArray(p.lookedFiles))
            state.lookedFiles = new Set(p.lookedFiles.map(String));
          if (Array.isArray(p.lookedNodes))
            state.lookedNodes = new Set(p.lookedNodes.map(String));
          if (Array.isArray(p.lookedPaths))
            state.lookedPaths = new Set(p.lookedPaths.map(String));
          if (Array.isArray(p.draftComments))
            state.draftComments = p.draftComments;
          if (typeof p.showLeftRail === "boolean")
            state.showLeftRail = p.showLeftRail;
          if (typeof p.leftRailWidth === "number" && p.leftRailWidth >= 170)
            state.leftRailWidth = p.leftRailWidth;
          if (typeof p.drawerWidth === "number" && p.drawerWidth >= 320)
            state.drawerWidth = p.drawerWidth;
          if (typeof p.collapseBridges === "boolean")
            state.collapseBridges = p.collapseBridges;
          if (typeof p.expandPeeksInline === "boolean")
            state.expandPeeksInline = p.expandPeeksInline;
          if (typeof p.showPlaceStrip === "boolean")
            state.showPlaceStrip = p.showPlaceStrip;
          if (typeof p.showInternalsBar === "boolean")
            state.showInternalsBar = p.showInternalsBar;
          if (typeof p.dedentSymbols === "boolean")
            state.dedentSymbols = p.dedentSymbols;
          if (typeof p.autoHideTopBar === "boolean")
            state.autoHideTopBar = p.autoHideTopBar;
          if (typeof p.astDiff === "boolean") state.astDiff = p.astDiff;
          if (p.scrollAlign === "center" || p.scrollAlign === "top")
            state.scrollAlign = p.scrollAlign;
        }
      }
    } catch (_) {}
    // Durable global config (~/.config/uhdiff/config.toml) overrides localStorage defaults
    const uiCfg = DATA && DATA.ui_settings;
    if (uiCfg && typeof uiCfg === "object") {
      if (uiCfg.scroll_align === "center" || uiCfg.scroll_align === "top")
        state.scrollAlign = uiCfg.scroll_align;
      if (typeof uiCfg.auto_hide_topbar === "boolean")
        state.autoHideTopBar = uiCfg.auto_hide_topbar;
      if (typeof uiCfg.dedent_symbols === "boolean")
        state.dedentSymbols = uiCfg.dedent_symbols;
      if (typeof uiCfg.show_place_strip === "boolean")
        state.showPlaceStrip = uiCfg.show_place_strip;
      if (typeof uiCfg.show_internals_bar === "boolean")
        state.showInternalsBar = uiCfg.show_internals_bar;
      if (typeof uiCfg.ast_diff === "boolean") state.astDiff = uiCfg.ast_diff;
      if (typeof uiCfg.inlay_diffs === "boolean")
        state.inlayDiffs = uiCfg.inlay_diffs;
    }
  }

  function savePersisted() {
    try {
      if (!window.localStorage) return;
      window.localStorage.setItem(
        STORAGE_KEY,
        JSON.stringify({
          lookedFiles: Array.from(state.lookedFiles),
          lookedNodes: Array.from(state.lookedNodes),
          lookedPaths: Array.from(state.lookedPaths),
          draftComments: state.draftComments,
          showLeftRail: state.showLeftRail,
          leftRailWidth: state.leftRailWidth,
          drawerWidth: state.drawerWidth,
          collapseBridges: state.collapseBridges,
          expandPeeksInline: state.expandPeeksInline,
          showPlaceStrip: state.showPlaceStrip,
          showInternalsBar: state.showInternalsBar,
          dedentSymbols: state.dedentSymbols,
          autoHideTopBar: state.autoHideTopBar,
          astDiff: state.astDiff,
          scrollAlign: state.scrollAlign,
        }),
      );
    } catch (_) {}
  }

  loadPersisted();

  // ===== Data Accessors =====
  const _fileMap = new Map();
  for (const f of DATA.files || []) _fileMap.set(f.path, f);

  function dagForLens(lens) {
    if (lens === "structure")
      return DATA.types_dag || { nodes: [], edges: [], intra_scc_edges: [] };
    return DATA.functions_dag || { nodes: [], edges: [], intra_scc_edges: [] };
  }

  function activeGraphLens() {
    return state.lens === "structure" ? "structure" : "flow";
  }

  const _nodeMapCache = new WeakMap();
  function buildNodeMap(dag) {
    if (!dag) return new Map();
    let m = _nodeMapCache.get(dag);
    if (m) return m;
    m = new Map();
    for (const n of dag.nodes || []) m.set(n.id, n);
    _nodeMapCache.set(dag, m);
    return m;
  }

  const _edgesByFileCache = new WeakMap();
  function getEdgesForFile(dag, filePath) {
    if (!dag || !filePath) return [];
    let byFile = _edgesByFileCache.get(dag);
    if (!byFile) {
      byFile = new Map();
      const nodeById = buildNodeMap(dag);
      for (const e of dag.edges || []) {
        const fromNode = nodeById.get(e.from);
        if (!fromNode || !fromNode.file) continue;
        let arr = byFile.get(fromNode.file);
        if (!arr) {
          arr = [];
          byFile.set(fromNode.file, arr);
        }
        arr.push(e);
      }
      _edgesByFileCache.set(dag, byFile);
    }
    return byFile.get(filePath) || [];
  }

  function scopeMatches(isTest) {
    if (state.scope === "impl") return !isTest;
    if (state.scope === "test") return !!isTest;
    return true;
  }

  function langMatches(lang) {
    if (state.selectedLangs.size === 0) return true;
    return state.selectedLangs.has(String(lang || "other").toLowerCase());
  }

  function filterFiles(ignoreLang = false) {
    return (DATA.files || []).filter((f) => {
      if (!scopeMatches(f.is_test)) return false;
      if (!ignoreLang && !langMatches(f.language)) return false;
      return true;
    });
  }

  function computeLanguageCounts() {
    const counts = new Map();
    if (state.lens === "files") {
      for (const f of filterFiles(true)) {
        const k = String(f.language || "other").toLowerCase();
        counts.set(k, (counts.get(k) || 0) + 1);
      }
    } else {
      const dag = dagForLens(state.lens);
      const explore = isExploreMode();
      for (const n of dag.nodes || []) {
        if (!explore && !n.changed) continue;
        if (!scopeMatches(n.is_test)) continue;
        const k = String(n.language || "other").toLowerCase();
        counts.set(k, (counts.get(k) || 0) + 1);
      }
    }
    return counts;
  }

  // ===== Focus Rail Model (Two-tier cache: graph structure vs. tree rows) =====
  const _lensGraphCache = {
    flow: { key: null, graph: null },
    structure: { key: null, graph: null },
  };
  const _lensModelCache = {
    flow: { key: null, model: null },
    structure: { key: null, model: null },
  };

  function lensGraphCacheKey(lens) {
    const langs =
      state.selectedLangs.size > 0
        ? Array.from(state.selectedLangs).sort().join(",")
        : "";
    return `${lens}|${state.scope}|${state.certainOnly ? 1 : 0}|${state.modelRevision}|${langs}`;
  }

  function buildLensGraph(normLens, graphKey) {
    const gSlot = _lensGraphCache[normLens];
    if (gSlot.key === graphKey && gSlot.graph) {
      return gSlot.graph;
    }

    const dag = dagForLens(normLens);
    const explore = isExploreMode();
    const nodeById = buildNodeMap(dag);

    const visibleIds = new Set();
    const hiddenIds = new Set();
    const ordered = [];
    const movedNodes = [];
    for (const n of dag.nodes || []) {
      if (!explore && n.status === "moved" && !n.changed) {
        if (scopeMatches(n.is_test) && langMatches(n.language)) {
          movedNodes.push(n);
        }
        continue;
      }
      if (!explore && !n.changed) continue;
      if (scopeMatches(n.is_test) && langMatches(n.language)) {
        visibleIds.add(n.id);
        ordered.push(n);
      } else {
        hiddenIds.add(n.id);
      }
    }

    const adjOut = new Map();
    const incomingVisible = new Map();
    const allIncoming = new Map();
    const allOutgoing = new Map();
    for (const n of dag.nodes || []) {
      allIncoming.set(n.id, []);
      allOutgoing.set(n.id, []);
    }
    for (const id of visibleIds) {
      adjOut.set(id, []);
      incomingVisible.set(id, []);
    }

    const hiddenOut = new Map();
    const rawIntoHidden = [];

    for (const e of dag.edges || []) {
      if (state.certainOnly && e.confidence === "possible") continue;
      if (e.from !== e.to && nodeById.has(e.from) && nodeById.has(e.to)) {
        allOutgoing.get(e.from).push(e);
        allIncoming.get(e.to).push(e);
      }
      const fromVis = visibleIds.has(e.from);
      const toVis = visibleIds.has(e.to);
      const fromHid = hiddenIds.has(e.from);
      const toHid = hiddenIds.has(e.to);

      if (fromHid) {
        if (toVis || toHid) {
          let arr = hiddenOut.get(e.from);
          if (!arr) {
            arr = [];
            hiddenOut.set(e.from, arr);
          }
          arr.push(e);
        }
        continue;
      }
      if (fromVis && toHid) {
        rawIntoHidden.push(e);
        continue;
      }
      if (fromVis && toVis && e.from !== e.to) {
        adjOut.get(e.from).push(e);
      }
    }

    // Reconnect across hidden changed nodes (e.g. scope/language filter)
    for (let si = 0; si < rawIntoHidden.length; si++) {
      const startEdge = rawIntoHidden[si];
      const queue = [
        {
          id: startEdge.to,
          possible: startEdge.confidence === "possible",
          reason: startEdge.reason || null,
        },
      ];
      let qHead = 0;
      const seen = new Set();
      while (qHead < queue.length) {
        const cur = queue[qHead++];
        if (seen.has(cur.id)) continue;
        seen.add(cur.id);
        if (visibleIds.has(cur.id) && cur.id !== startEdge.from) {
          adjOut.get(startEdge.from).push({
            from: startEdge.from,
            to: cur.id,
            dispatch: startEdge.dispatch,
            status: edgeStatus(startEdge),
            call_lines: startEdge.call_lines || [],
            confidence: cur.possible ? "possible" : "certain",
            reason: cur.reason,
            bridge_hops: startEdge.bridge_hops || [],
          });
          continue;
        }
        const nextList = hiddenOut.get(cur.id);
        if (nextList) {
          for (let ni = 0; ni < nextList.length; ni++) {
            const nextEdge = nextList[ni];
            queue.push({
              id: nextEdge.to,
              possible: cur.possible || nextEdge.confidence === "possible",
              reason: cur.reason || nextEdge.reason || null,
            });
          }
        }
      }
    }

    // Deduplicate outgoing edges per caller & count incoming parents
    for (const [fromId, list] of adjOut.entries()) {
      if (list.length > 1) {
        list.sort((a, b) => {
          const la =
            (a.call_lines && a.call_lines[0]) ||
            (a.old_call_lines && a.old_call_lines[0]) ||
            999999;
          const lb =
            (b.call_lines && b.call_lines[0]) ||
            (b.old_call_lines && b.old_call_lines[0]) ||
            999999;
          if (la !== lb) return la - lb;
          return fastStrCmp(a.to, b.to);
        });
      }
      const seenKey = list.length > 1 ? new Set() : null;
      const deduped = [];
      for (let ei = 0; ei < list.length; ei++) {
        const e = list[ei];
        if (seenKey !== null) {
          const hops = e.bridge_hops;
          const k =
            hops && hops.length > 0
              ? `${e.to}:${edgeStatus(e)}:${hops.join(",")}`
              : `${e.to}:${edgeStatus(e)}`;
          if (seenKey.has(k)) continue;
          seenKey.add(k);
        }
        deduped.push(e);
        const incArr = incomingVisible.get(e.to);
        if (incArr) incArr.push(e);
      }
      adjOut.set(fromId, deduped);
    }

    ordered.sort((a, b) => {
      const ta = a.topo_layer || 0;
      const tb = b.topo_layer || 0;
      if (tb !== ta) return tb - ta;
      if (a.file !== b.file) return fastStrCmp(a.file || "", b.file || "");
      return (a.start_line || 0) - (b.start_line || 0);
    });

    const separateTests = state.scope !== "test";
    const testIds = new Set();
    if (separateTests) {
      for (let oi = 0; oi < ordered.length; oi++) {
        const n = ordered[oi];
        if (n.is_test) testIds.add(n.id);
      }
    }

    movedNodes.sort((a, b) => {
      if (a.file !== b.file) return fastStrCmp(a.file || "", b.file || "");
      return (a.start_line || 0) - (b.start_line || 0);
    });

    const reviewableIds = ordered.map((n) => n.id);
    const graph = {
      dag,
      nodeById,
      visibleIds,
      adjOut,
      incomingVisible,
      allIncoming,
      allOutgoing,
      ordered,
      movedNodes,
      separateTests,
      testIds,
      reviewableIds,
    };
    gSlot.key = graphKey;
    gSlot.graph = graph;
    return graph;
  }

  function buildLensModel(lens) {
    const normLens = lens === "structure" ? "structure" : "flow";
    const graphKey = lensGraphCacheKey(normLens);
    const collapsed =
      state.collapsedBranches.size > 0
        ? Array.from(state.collapsedBranches).join("\0")
        : "";
    const bridges =
      state.expandedRailBridges.size > 0
        ? Array.from(state.expandedRailBridges).join("\0")
        : "";
    const cacheKey = `${graphKey}|${state.collapseBridges ? 1 : 0}|${collapsed}|${bridges}`;
    const slot = _lensModelCache[normLens];
    if (slot.key === cacheKey && slot.model) {
      return slot.model;
    }

    const {
      dag,
      nodeById,
      visibleIds,
      adjOut,
      incomingVisible,
      allIncoming,
      allOutgoing,
      ordered,
      movedNodes,
      separateTests,
      testIds,
      reviewableIds,
    } = buildLensGraph(normLens, graphKey);

    const placed = new Set();
    const expandedOnce = new Set();
    const sourceOccurrences = new Map(); // nodeId -> pathKey[] (source section)
    const testOccurrences = new Map(); // nodeId -> pathKey[] (Tests section)
    const mainRows = [];
    const sharedRows = [];
    const testRows = [];
    const orphanRemovedRows = [];
    const movedRows = [];
    const activeBranch = new Set();

    function emitTree(
      nodeId,
      depth,
      viaEdge,
      targetRows,
      allowTest,
      pathPrefix,
    ) {
      const node = nodeById.get(nodeId);
      if (!node) return;
      if (!allowTest && testIds.has(nodeId)) return;
      if (activeBranch.has(nodeId)) return;

      // Never skip node.status === "removed" — removed codepaths nest directly under their caller!
      const alreadyExpanded = expandedOnce.has(nodeId);
      placed.add(nodeId);
      expandedOnce.add(nodeId);
      activeBranch.add(nodeId);

      const isTestRow = Boolean(allowTest);
      const bucketTag = isTestRow ? "test" : "src";
      const pathKey = pathPrefix
        ? `${pathPrefix} -> ${nodeId}`
        : `${lens}:${bucketTag}:${nodeId}`;
      const occMap = isTestRow ? testOccurrences : sourceOccurrences;
      let occArr = occMap.get(nodeId);
      if (!occArr) {
        occArr = [];
        occMap.set(nodeId, occArr);
      }
      occArr.push(pathKey);

      let kids = null;
      if (!alreadyExpanded) {
        const rawKids = adjOut.get(nodeId);
        if (rawKids && rawKids.length > 0) {
          for (let ki = 0; ki < rawKids.length; ki++) {
            const e = rawKids[ki];
            if (!allowTest && testIds.has(e.to)) continue;
            if (activeBranch.has(e.to)) continue;
            if (!kids) kids = [];
            kids.push(e);
          }
        }
      }
      const hasKids = kids !== null && kids.length > 0;

      targetRows.push({
        kind: "node",
        key: pathKey,
        pathKey,
        isTestRow,
        nodeId: node.id,
        node,
        depth,
        viaEdge,
        hasKids,
      });

      function markSubtreePlaced(startId, allowTestFlag) {
        const stack = [startId];
        while (stack.length > 0) {
          const curId = stack.pop();
          const outEdges = adjOut.get(curId);
          if (!outEdges) continue;
          for (let ei = 0; ei < outEdges.length; ei++) {
            const nextId = outEdges[ei].to;
            if (!allowTestFlag && testIds.has(nextId)) continue;
            if (placed.has(nextId)) continue;
            placed.add(nextId);
            stack.push(nextId);
          }
        }
      }

      if (hasKids && state.collapsedBranches.has(pathKey)) {
        markSubtreePlaced(nodeId, allowTest);
      } else if (hasKids) {
        for (let ki = 0; ki < kids.length; ki++) {
          const edge = kids[ki];
          const hops = edge.bridge_hops || [];
          if (hops.length > 0) {
            const bridgeKey = `${pathKey}->${edge.to}:${hops.join(",")}`;
            const expanded =
              !state.collapseBridges ||
              state.expandedRailBridges.has(bridgeKey);
            if (!expanded) {
              targetRows.push({
                kind: "bridge-pill",
                key: `bp:${bridgeKey}`,
                bridgeKey,
                fromId: nodeId,
                toId: edge.to,
                hops,
                depth: depth + 1,
                viaEdge: edge,
              });
              emitTree(
                edge.to,
                depth + 2,
                edge,
                targetRows,
                allowTest,
                pathKey,
              );
            } else {
              // Render expanded bridge pill toggle (to collapse back) + intermediate hops
              targetRows.push({
                kind: "bridge-pill",
                key: `bp:${bridgeKey}`,
                bridgeKey,
                fromId: nodeId,
                toId: edge.to,
                hops,
                expanded: true,
                depth: depth + 1,
                viaEdge: edge,
              });
              for (let h = 0; h < hops.length; h++) {
                const hopId = hops[h];
                const hopNode = nodeById.get(hopId) || {
                  id: hopId,
                  name: hopId.split("::").pop() || hopId,
                  qualified_name: hopId,
                  file: "",
                  start_line: 0,
                  end_line: 0,
                  status: "unchanged",
                  changed: false,
                };
                targetRows.push({
                  kind: "bridge-hop",
                  key: `bh:${bridgeKey}:${h}:${hopId}`,
                  nodeId: hopNode.id,
                  node: hopNode,
                  depth: depth + 2 + h,
                  viaEdge: edge,
                });
              }
              emitTree(
                edge.to,
                depth + 2 + hops.length,
                edge,
                targetRows,
                allowTest,
                pathKey,
              );
            }
          } else {
            emitTree(edge.to, depth + 1, edge, targetRows, allowTest, pathKey);
          }
        }
      }
      activeBranch.delete(nodeId);
    }

    // 1. Main roots (non-test, no non-test parents, non-removed first)
    for (let oi = 0; oi < ordered.length; oi++) {
      const n = ordered[oi];
      if (testIds.has(n.id) || n.status === "removed") continue;
      const parents = incomingVisible.get(n.id);
      let hasNonTestParent = false;
      if (parents) {
        for (let pi = 0; pi < parents.length; pi++) {
          if (!testIds.has(parents[pi].from)) {
            hasNonTestParent = true;
            break;
          }
        }
      }
      if (!hasNonTestParent) {
        emitTree(n.id, 0, null, mainRows, false, "");
      }
    }
    // Any remaining non-test, non-removed nodes (e.g. cycle-connected)
    for (let oi = 0; oi < ordered.length; oi++) {
      const n = ordered[oi];
      if (testIds.has(n.id) || n.status === "removed" || placed.has(n.id))
        continue;
      emitTree(n.id, 0, null, mainRows, false, "");
    }

    // 2. Orphan removed nodes (removed nodes that had no visible caller)
    for (let oi = 0; oi < ordered.length; oi++) {
      const n = ordered[oi];
      if (testIds.has(n.id) || n.status !== "removed" || placed.has(n.id))
        continue;
      emitTree(n.id, 0, null, orphanRemovedRows, false, "");
    }

    // 3. Test section (if separated)
    if (separateTests && testIds.size > 0) {
      for (let oi = 0; oi < ordered.length; oi++) {
        const n = ordered[oi];
        if (!testIds.has(n.id)) continue;
        const parents = incomingVisible.get(n.id);
        let hasTestParent = false;
        if (parents) {
          for (let pi = 0; pi < parents.length; pi++) {
            if (testIds.has(parents[pi].from)) {
              hasTestParent = true;
              break;
            }
          }
        }
        if (!hasTestParent) {
          emitTree(n.id, 0, null, testRows, true, "");
        }
      }
      for (let oi = 0; oi < ordered.length; oi++) {
        const n = ordered[oi];
        if (testIds.has(n.id) && !placed.has(n.id)) {
          emitTree(n.id, 0, null, testRows, true, "");
        }
      }
    }

    // 4. Purely moved / reordered nodes (excluded from changed count & transitive propagation)
    for (let mi = 0; mi < (movedNodes || []).length; mi++) {
      const mn = movedNodes[mi];
      const pathKey = `${lens}:moved:${mn.id}`;
      movedRows.push({
        kind: "node",
        key: pathKey,
        pathKey,
        isTestRow: Boolean(mn.is_test),
        nodeId: mn.id,
        node: mn,
        depth: 0,
        viaEdge: null,
        hasKids: false,
      });
    }

    const result = {
      lens: normLens,
      dag,
      nodeById,
      visibleIds,
      adjOut,
      incomingVisible,
      allIncoming,
      allOutgoing,
      sourceOccurrences,
      testOccurrences,
      mainRows,
      sharedRows,
      orphanRemovedRows,
      testRows,
      movedRows,
      reviewableIds,
    };
    slot.key = cacheKey;
    slot.model = result;
    return result;
  }

  // ===== Review Progress Helpers =====
  function isNodeLooked(nodeId) {
    return state.lookedNodes.has(nodeId);
  }

  function toggleNodeLooked(nodeId) {
    if (!nodeId) return;
    if (state.lookedNodes.has(nodeId)) state.lookedNodes.delete(nodeId);
    else state.lookedNodes.add(nodeId);
    savePersisted();
  }

  function isFileLooked(filePath) {
    return state.lookedFiles.has(filePath);
  }

  function toggleFileLooked(filePath) {
    if (!filePath) return;
    if (state.lookedFiles.has(filePath)) state.lookedFiles.delete(filePath);
    else state.lookedFiles.add(filePath);
    savePersisted();
  }

  function currentProgress(model) {
    if (state.lens === "files") {
      const files = filterFiles();
      const done = files.filter((f) => isFileLooked(f.path)).length;
      return { done, total: files.length };
    }
    const ids = model.reviewableIds;
    const done = ids.filter((id) => isNodeLooked(id)).length;
    return { done, total: ids.length };
  }

  // ===== Cross-Axis Lookup (Control Flow <-> Structure) =====
  const _typesByNameCache = new WeakMap();
  function getTypesByNameMap(typesDag) {
    let map = _typesByNameCache.get(typesDag);
    if (map) return map;
    map = new Map();
    for (const t of typesDag.nodes || []) {
      const keys = new Set();
      if (t.name) keys.add(t.name);
      const q = t.qualified_name || "";
      if (q) {
        const dotIdx = q.lastIndexOf(".");
        if (dotIdx !== -1) keys.add(q.slice(dotIdx + 1));
        const colIdx = q.lastIndexOf("::");
        if (colIdx !== -1) keys.add(q.slice(colIdx + 2));
      }
      for (const k of keys) {
        let arr = map.get(k);
        if (!arr) {
          arr = [];
          map.set(k, arr);
        }
        arr.push(t);
      }
    }
    _typesByNameCache.set(typesDag, map);
    return map;
  }

  const _methodsByOwnerCache = new WeakMap();
  function getMethodsByOwnerMap(fnDag) {
    let map = _methodsByOwnerCache.get(fnDag);
    if (map) return map;
    map = new Map();
    for (const fn of fnDag.nodes || []) {
      const { ownerName } = ownerSplit(fn.qualified_name || "", fn.name || "");
      if (!ownerName) continue;
      let arr = map.get(ownerName);
      if (!arr) {
        arr = [];
        map.set(ownerName, arr);
      }
      arr.push(fn);
    }
    _methodsByOwnerCache.set(fnDag, map);
    return map;
  }

  function findOwnerTypeForFunction(fnNode) {
    if (!fnNode) return null;
    const { ownerName } = ownerSplit(
      fnNode.qualified_name || "",
      fnNode.name || "",
    );
    if (!ownerName) return null;
    const candidates = getTypesByNameMap(dagForLens("structure")).get(
      ownerName,
    );
    if (!candidates || candidates.length === 0) return null;
    for (let i = 0; i < candidates.length; i++) {
      if (candidates[i].file === fnNode.file) return candidates[i];
    }
    return candidates[0];
  }

  function findMethodsForType(typeNode) {
    if (!typeNode || !typeNode.name) return [];
    const list = getMethodsByOwnerMap(dagForLens("flow")).get(typeNode.name);
    if (!list || list.length === 0) return [];
    if (!typeNode.file) return list;
    const out = [];
    for (let i = 0; i < list.length; i++) {
      if (list[i].file === typeNode.file) out.push(list[i]);
    }
    return out;
  }

  // ===== Navigation & Breadcrumb Trail =====
  function pushTrail() {
    const cur = {
      lens: state.lens,
      displayMode: state.displayMode,
      nodeId: state.lens === "files" ? null : state.selectedNodeId[state.lens],
      file: state.selectedFile,
      symbolId: state.selectedFileSymbolId,
    };
    const top = state.trail[state.trail.length - 1];
    if (
      top &&
      top.lens === cur.lens &&
      top.nodeId === cur.nodeId &&
      top.file === cur.file &&
      top.displayMode === cur.displayMode
    ) {
      return;
    }
    state.trail.push(cur);
    if (state.trail.length > 30) state.trail.shift();
  }

  function popTrail() {
    if (state.trail.length === 0) return;
    const prev = state.trail.pop();
    state.lens = prev.lens;
    state.displayMode = prev.displayMode;
    if (prev.lens === "files") {
      state.selectedFile = prev.file;
      state.selectedFileSymbolId = prev.symbolId;
    } else if (prev.nodeId) {
      state.selectedNodeId[prev.lens] = prev.nodeId;
      if (prev.displayMode === "graph") state.graphSelectedNodeId = prev.nodeId;
    }
    state.openPeeks.clear();
    renderAll();
  }

  function navigateToNode(targetLens, nodeId, options = {}) {
    if (options.pushHistory !== false) pushTrail();
    const lens = targetLens === "structure" ? "structure" : "flow";
    const sameLens = state.lens === lens;
    const nextDisplay = options.displayMode || state.displayMode;
    const sameDisplay = state.displayMode === nextDisplay;
    state.lens = lens;
    state.displayMode = nextDisplay;
    state.selectedNodeId[lens] = nodeId;
    if (state.displayMode === "graph") {
      state.graphSelectedNodeId = nodeId;
    }
    state.selectedMemberId = null;
    state.openPeeks.clear();
    closeLinkPopover();
    if (sameLens && sameDisplay) {
      selectNodeFast(nodeId, { scrollIntoView: true });
    } else {
      renderAll();
    }
  }

  // ===== Diff & Source Slicing (Preserves `added`-symbol deletion bleed fix + `base_source_cache` for removed!) =====
  function getSourceFileForNode(node) {
    if (!node || !node.file) return null;
    const f = _fileMap.get(node.file);
    if (f) return f;
    const srcCache = DATA.source_cache || {};
    const baseCache = DATA.base_source_cache || {};
    if (srcCache[node.file] || baseCache[node.file]) {
      return {
        path: node.file,
        hunks: [],
        new_lines: srcCache[node.file] || [],
        old_lines: baseCache[node.file] || [],
      };
    }
    return null;
  }

  function sliceLinesForExploreFile(
    file,
    highlightStart,
    highlightEnd,
    symbolOnly,
  ) {
    if (!file || !file.new_lines || file.new_lines.length === 0)
      return { segments: [], canToggleFull: false };
    const total = file.new_lines.length;
    const hasSpan = highlightStart > 0 && highlightEnd >= highlightStart;
    const start = symbolOnly && hasSpan ? Math.max(1, highlightStart) : 1;
    const end = symbolOnly && hasSpan ? Math.min(total, highlightEnd) : total;
    const lines = [];
    for (let ln = start; ln <= end; ln++) {
      lines.push({
        kind: "context",
        old_line: ln,
        new_line: ln,
        text: file.new_lines[ln - 1] || "",
        highlight: hasSpan && ln >= highlightStart && ln <= highlightEnd,
      });
    }
    const header =
      hasSpan && symbolOnly
        ? `@@ L${start}–L${end} (${end - start + 1} lines) @@`
        : `@@ L1–L${total} (${total} lines) @@ ${file.path}`;
    return {
      segments: [
        { hunkKey: `explore:${file.path}:${start}:${end}`, header, lines },
      ],
      canToggleFull: hasSpan && (start > 1 || end < total || !symbolOnly),
    };
  }

  function reconstructBaseLines(headLines, hunks) {
    if (!Array.isArray(headLines)) return null;
    if (!Array.isArray(hunks) || hunks.length === 0) return headLines;
    const base = [];
    let headCursor = 0;
    for (let hi = 0; hi < hunks.length; hi++) {
      const h = hunks[hi];
      const targetHeadIdx =
        h.new_count === 0
          ? Math.max(0, h.new_start || 0)
          : Math.max(0, (h.new_start || 1) - 1);
      if (targetHeadIdx > headCursor) {
        const copyEnd = Math.min(targetHeadIdx, headLines.length);
        for (let k = headCursor; k < copyEnd; k++) base.push(headLines[k]);
        headCursor = copyEnd;
      }
      const hLines = h.lines || [];
      for (let li = 0; li < hLines.length; li++) {
        const l = hLines[li];
        if (l.kind === "context") {
          base.push(l.text || "");
          headCursor++;
        } else if (l.kind === "del") {
          base.push(l.text || "");
        } else if (l.kind === "add") {
          headCursor++;
        }
      }
    }
    for (let k = headCursor; k < headLines.length; k++) base.push(headLines[k]);
    return base;
  }

  function getBaseLinesForNode(file, node) {
    if (!node) return null;
    const baseCache = DATA.base_source_cache || {};
    const basePath = node.old_file || (file && file.old_path) || node.file;
    if (basePath && Array.isArray(baseCache[basePath])) {
      return baseCache[basePath];
    }
    const targetFile =
      node.old_file && node.old_file !== node.file
        ? _fileMap.get(node.old_file)
        : file;
    if (targetFile) {
      if (
        Array.isArray(targetFile.old_lines) &&
        targetFile.old_lines.length > 0
      ) {
        return targetFile.old_lines;
      }
      if (Array.isArray(targetFile._baseLines)) {
        return targetFile._baseLines;
      }
      if (
        Array.isArray(targetFile.new_lines) &&
        targetFile.new_lines.length > 0
      ) {
        const reconstructed = reconstructBaseLines(
          targetFile.new_lines,
          targetFile.hunks || [],
        );
        targetFile._baseLines = reconstructed;
        return reconstructed;
      }
    }
    return null;
  }

  function computeLcsLineDiff(baseSlice, oldStart, headSlice, newStart) {
    const m = baseSlice.length;
    const n = headSlice.length;
    let prefix = 0;
    while (
      prefix < m &&
      prefix < n &&
      baseSlice[prefix] === headSlice[prefix]
    ) {
      prefix++;
    }
    let suffix = 0;
    while (
      suffix < m - prefix &&
      suffix < n - prefix &&
      baseSlice[m - 1 - suffix] === headSlice[n - 1 - suffix]
    ) {
      suffix++;
    }

    const out = [];
    for (let i = 0; i < prefix; i++) {
      out.push({
        kind: "context",
        old_line: oldStart + i,
        new_line: newStart + i,
        text: headSlice[i],
      });
    }

    const midM = m - prefix - suffix;
    const midN = n - prefix - suffix;
    if (midM === 0) {
      for (let j = 0; j < midN; j++) {
        out.push({
          kind: "add",
          old_line: null,
          new_line: newStart + prefix + j,
          text: headSlice[prefix + j],
        });
      }
    } else if (midN === 0) {
      for (let i = 0; i < midM; i++) {
        out.push({
          kind: "del",
          old_line: oldStart + prefix + i,
          new_line: null,
          text: baseSlice[prefix + i],
        });
      }
    } else if (midM * midN <= 250000) {
      const cols = midN + 1;
      const dp = new Int32Array((midM + 1) * cols);
      for (let i = midM - 1; i >= 0; i--) {
        const bi = baseSlice[prefix + i];
        const rowOff = i * cols;
        const nextRowOff = (i + 1) * cols;
        for (let j = midN - 1; j >= 0; j--) {
          if (bi === headSlice[prefix + j]) {
            dp[rowOff + j] = dp[nextRowOff + j + 1] + 1;
          } else {
            const down = dp[nextRowOff + j];
            const right = dp[rowOff + j + 1];
            dp[rowOff + j] = down >= right ? down : right;
          }
        }
      }
      let i = 0;
      let j = 0;
      while (i < midM && j < midN) {
        if (baseSlice[prefix + i] === headSlice[prefix + j]) {
          out.push({
            kind: "context",
            old_line: oldStart + prefix + i,
            new_line: newStart + prefix + j,
            text: headSlice[prefix + j],
          });
          i++;
          j++;
        } else if (dp[(i + 1) * cols + j] >= dp[i * cols + j + 1]) {
          out.push({
            kind: "del",
            old_line: oldStart + prefix + i,
            new_line: null,
            text: baseSlice[prefix + i],
          });
          i++;
        } else {
          out.push({
            kind: "add",
            old_line: null,
            new_line: newStart + prefix + j,
            text: headSlice[prefix + j],
          });
          j++;
        }
      }
      while (i < midM) {
        out.push({
          kind: "del",
          old_line: oldStart + prefix + i,
          new_line: null,
          text: baseSlice[prefix + i],
        });
        i++;
      }
      while (j < midN) {
        out.push({
          kind: "add",
          old_line: null,
          new_line: newStart + prefix + j,
          text: headSlice[prefix + j],
        });
        j++;
      }
    } else {
      for (let i = 0; i < midM; i++) {
        out.push({
          kind: "del",
          old_line: oldStart + prefix + i,
          new_line: null,
          text: baseSlice[prefix + i],
        });
      }
      for (let j = 0; j < midN; j++) {
        out.push({
          kind: "add",
          old_line: null,
          new_line: newStart + prefix + j,
          text: headSlice[prefix + j],
        });
      }
    }

    for (let k = 0; k < suffix; k++) {
      const bi = m - suffix + k;
      const hj = n - suffix + k;
      out.push({
        kind: "context",
        old_line: oldStart + bi,
        new_line: newStart + hj,
        text: headSlice[hj],
      });
    }
    return out;
  }

  function sliceLinesForNode(file, node, member, wholeBody) {
    if (!node) return { segments: [], canToggleWhole: false };
    const isRemoved = node.status === "removed";
    const isMoved = node.status === "moved";
    const isBridge = node.status === "unchanged" || (!isMoved && !node.changed);
    const spanStart = isRemoved
      ? node.old_start_line || node.start_line
      : member
        ? member.start_line
        : node.start_line;
    const spanEnd = isRemoved
      ? node.old_end_line || node.end_line
      : member
        ? member.end_line
        : node.end_line;

    const baseCache = DATA.base_source_cache || {};
    const srcCache = DATA.source_cache || {};

    // Removed node: try file hunks first, else fallback to base_source_cache!
    if (isRemoved) {
      const hunks = (file && file.hunks) || [];
      const matching = [];
      for (let idx = 0; idx < hunks.length; idx++) {
        const h = hunks[idx];
        const rel = (h.lines || []).filter(
          (l) =>
            l.kind === "del" &&
            l.old_line >= spanStart &&
            l.old_line <= spanEnd,
        );
        if (rel.length > 0) {
          matching.push({
            hunkKey: `${node.file}#del-${idx}`,
            header: h.header,
            lines: rel,
          });
        }
      }
      if (matching.length > 0)
        return { segments: matching, canToggleWhole: false };
      const oldLines = (file && file.old_lines) || baseCache[node.file];
      if (oldLines && spanStart > 0 && spanEnd >= spanStart) {
        const lines = [];
        for (
          let ln = spanStart;
          ln <= Math.min(oldLines.length, spanEnd);
          ln++
        ) {
          lines.push({
            kind: "del",
            old_line: ln,
            new_line: null,
            text: oldLines[ln - 1] || "",
          });
        }
        if (lines.length > 0) {
          return {
            segments: [
              {
                hunkKey: `removed:${node.id}`,
                header: `@@ -${spanStart},${lines.length} @@ ${displayQualName(node)} (removed)`,
                lines,
              },
            ],
            canToggleWhole: false,
          };
        }
      }
      return { segments: [], canToggleWhole: false };
    }

    const newLines =
      file && file.new_lines && file.new_lines.length > 0
        ? file.new_lines
        : srcCache[node.file];

    // Purely moved / reordered node: render neutral context lines with move location header (ZERO fake green '+' lines!)
    if (isMoved && newLines && spanStart > 0 && spanEnd >= spanStart) {
      const lines = [];
      const oldStart = node.old_start_line || spanStart;
      const oldEnd = node.old_end_line || spanEnd;
      const sameLen = oldEnd - oldStart === spanEnd - spanStart;
      for (let ln = spanStart; ln <= Math.min(newLines.length, spanEnd); ln++) {
        const oldLn = sameLen ? oldStart + (ln - spanStart) : ln;
        lines.push({
          kind: "context",
          old_line: oldLn,
          new_line: ln,
          text: newLines[ln - 1] || "",
        });
      }
      return {
        segments: [
          {
            hunkKey: `moved:${node.id}`,
            header: `@@ ${formatMoveLocation(node)} (${lines.length} lines) @@ ${displayQualName(node)}`,
            lines,
            moveMeta: {
              oldFile: node.old_file || node.file,
              newFile: node.file,
              oldStart,
              oldEnd,
              newStart: spanStart,
              newEnd: spanEnd,
              crossFile: Boolean(node.old_file && node.old_file !== node.file),
              unchanged: true,
            },
          },
        ],
        canToggleWhole: false,
      };
    }

    // Unchanged bridge / context node
    if (isBridge && newLines && spanStart > 0 && spanEnd >= spanStart) {
      const lines = [];
      for (let ln = spanStart; ln <= Math.min(newLines.length, spanEnd); ln++) {
        lines.push({
          kind: "context",
          old_line: ln,
          new_line: ln,
          text: newLines[ln - 1] || "",
        });
      }
      return {
        segments: [
          {
            hunkKey: `bridge:${node.id}`,
            header: `@@ +${spanStart},${lines.length} @@ ${displayQualName(node)}`,
            lines,
          },
        ],
        canToggleWhole: false,
      };
    }

    if (!file) return { segments: [], canToggleWhole: false };
    const hunks = file.hunks || [];

    if (newLines && spanStart > 0 && spanEnd >= spanStart) {
      // Preserve `added`-symbol deletion bleed fix:
      // Newly added symbols have no old lines, so NEVER attach unrelated deletions from adjacent symbols.
      const isAdded = node.status === "added";
      const hasOldSpan = !!(
        node.old_start_line &&
        node.old_end_line &&
        node.old_end_line >= node.old_start_line
      );
      const delBelongsToNode = (l) => {
        if (isAdded) return false;
        if (hasOldSpan)
          return (
            l.old_line >= node.old_start_line && l.old_line <= node.old_end_line
          );
        return true;
      };

      const byNewLine = new Map();
      const delsBeforeNew = new Map();
      for (const h of hunks) {
        let pendingDels = [];
        let hunkTouchesNode = false;
        for (const l of h.lines || []) {
          if (l.kind === "del") {
            if (delBelongsToNode(l)) pendingDels.push(l);
          } else {
            if (l.new_line >= spanStart && l.new_line <= spanEnd) {
              hunkTouchesNode = true;
              if (pendingDels.length > 0) {
                delsBeforeNew.set(
                  l.new_line,
                  (delsBeforeNew.get(l.new_line) || []).concat(pendingDels),
                );
              }
              byNewLine.set(l.new_line, l);
            }
            pendingDels = [];
          }
        }
        if (pendingDels.length > 0 && (hasOldSpan || hunkTouchesNode)) {
          delsBeforeNew.set(
            spanEnd + 1,
            (delsBeforeNew.get(spanEnd + 1) || []).concat(pendingDels),
          );
        }
      }

      let full = [];
      let newAddCount = 0;
      const spanLen = spanEnd - spanStart + 1;
      for (let ln = spanStart; ln <= spanEnd; ln++) {
        const before = delsBeforeNew.get(ln);
        if (before) for (const d of before) full.push(d);
        if (byNewLine.has(ln)) {
          const entry = byNewLine.get(ln);
          if (entry.kind === "add") newAddCount++;
          full.push(entry);
        } else if (newLines[ln - 1] !== undefined) {
          full.push({
            kind: "context",
            old_line: ln,
            new_line: ln,
            text: newLines[ln - 1],
          });
        }
      }
      const trailing = delsBeforeNew.get(spanEnd + 1);
      if (trailing) for (const d of trailing) full.push(d);

      // Moved + edited symbol (same-file or cross-file): ALWAYS compute a real Base-vs-Head LCS
      // line diff between old_start..=old_end and start..=end so the user can directly verify
      // what moved unchanged vs. what actually changed (never polluted by unrelated git-diff lines).
      let headerText = `@@ +${spanStart},${spanLen} @@ ${displayQualName(node)}`;
      const isCrossFileMove = Boolean(
        node.old_file && node.old_file !== node.file,
      );
      const isMovedModified =
        !member &&
        node.status === "modified" &&
        hasOldSpan &&
        hasNodeMoved(node);
      let moveMeta = null;
      if (isMovedModified) {
        const baseLines = getBaseLinesForNode(file, node);
        if (baseLines && baseLines.length >= node.old_start_line) {
          const baseSlice = baseLines.slice(
            node.old_start_line - 1,
            Math.min(baseLines.length, node.old_end_line),
          );
          const headSlice = newLines.slice(
            spanStart - 1,
            Math.min(newLines.length, spanEnd),
          );
          if (baseSlice.length > 0 && headSlice.length > 0) {
            full = computeLcsLineDiff(
              baseSlice,
              node.old_start_line,
              headSlice,
              spanStart,
            );
            headerText = `@@ ${formatMoveLocation(node)} @@ ${displayQualName(node)}`;
            moveMeta = {
              oldFile: node.old_file || node.file,
              newFile: node.file,
              oldStart: node.old_start_line,
              oldEnd: node.old_end_line,
              newStart: spanStart,
              newEnd: spanEnd,
              crossFile: isCrossFileMove,
              unchanged: false,
            };
          }
        }
      }

      const changedMask = full.map((l) => l.kind === "add" || l.kind === "del");
      let hasFolds = false;
      let run = 0;
      for (let i = 0; i < full.length; i++) {
        const near = changedMask[i] || changedMask[i - 1] || changedMask[i + 1];
        if (!near) {
          run++;
          if (run >= 3) {
            hasFolds = true;
            break;
          }
        } else {
          run = 0;
        }
      }

      if (wholeBody || !hasFolds) {
        return {
          segments: [
            {
              hunkKey: `fn:${node.id}`,
              header: headerText,
              lines: full,
              moveMeta,
            },
          ],
          canToggleWhole: hasFolds,
        };
      }

      const foldedLines = [];
      let idx = 0;
      while (idx < full.length) {
        const near =
          changedMask[idx] || changedMask[idx - 1] || changedMask[idx + 1];
        if (near) {
          foldedLines.push(full[idx++]);
        } else {
          let end = idx;
          while (
            end < full.length &&
            !(changedMask[end] || changedMask[end - 1] || changedMask[end + 1])
          )
            end++;
          const foldId = `fold:${node.id}:${idx}`;
          if (end - idx >= 3) {
            for (const item of expandLinesSlice(
              foldId,
              full.slice(idx, end),
              idx > 0,
              end < full.length,
            )) {
              foldedLines.push(item);
            }
          } else {
            for (let k = idx; k < end; k++) foldedLines.push(full[k]);
          }
          idx = end;
        }
      }
      return {
        segments: [
          {
            hunkKey: `fn:${node.id}`,
            header: headerText,
            lines: foldedLines,
            moveMeta,
          },
        ],
        canToggleWhole: true,
      };
    }

    // Fallback to matching hunks
    const segs = [];
    for (let idx = 0; idx < hunks.length; idx++) {
      const h = hunks[idx];
      const relevant = (h.lines || []).filter((l) => {
        if (l.new_line && l.new_line >= spanStart && l.new_line <= spanEnd)
          return true;
        if (
          l.kind === "del" &&
          node.status !== "added" &&
          node.old_start_line &&
          node.old_end_line &&
          l.old_line >= node.old_start_line &&
          l.old_line <= node.old_end_line
        )
          return true;
        return false;
      });
      if (relevant.length > 0)
        segs.push({
          hunkKey: `${file.path}#hunk-${idx}`,
          header: h.header,
          lines: relevant,
        });
    }
    return { segments: segs, canToggleWhole: false };
  }

  function buildFullFileDiffSegments(file, lineHighlighted) {
    if (!file || !file.new_lines || file.new_lines.length === 0) return [];
    const maxLn = file.new_lines.length;
    const hunks = (file.hunks || [])
      .slice()
      .sort((a, b) => a.new_start - b.new_start);
    const byNewLine = new Map();
    const delsBeforeNew = new Map();
    const deltaBeforeNew = new Map();
    let curDelta = 0;

    for (const h of hunks) {
      const hNewStart = Math.max(1, h.new_start || 1);
      deltaBeforeNew.set(hNewStart, curDelta);
      let pendingDels = [];
      for (const l of h.lines || []) {
        if (l.kind === "del") {
          pendingDels.push(l);
        } else if (l.new_line) {
          if (pendingDels.length > 0) {
            delsBeforeNew.set(
              l.new_line,
              (delsBeforeNew.get(l.new_line) || []).concat(pendingDels),
            );
            pendingDels = [];
          }
          const prev = byNewLine.get(l.new_line);
          if (!prev || l.kind === "add") byNewLine.set(l.new_line, l);
        }
      }
      if (pendingDels.length > 0) {
        const anchor =
          h.new_count > 0
            ? Math.min(maxLn + 1, h.new_start + h.new_count)
            : Math.min(maxLn + 1, (h.new_start || 0) + 1);
        delsBeforeNew.set(
          anchor,
          (delsBeforeNew.get(anchor) || []).concat(pendingDels),
        );
      }
      const hNewEnd =
        h.new_count > 0 ? h.new_start + h.new_count - 1 : h.new_start;
      const hOldEnd =
        h.old_count > 0 ? h.old_start + h.old_count - 1 : h.old_start;
      curDelta = hOldEnd - hNewEnd;
      deltaBeforeNew.set(hNewEnd + 1, curDelta);
    }

    const fullLines = [];
    let activeDelta = 0;
    const mapDel = (d) =>
      lineHighlighted(null, d.old_line, "del")
        ? Object.assign({}, d, { highlight: true })
        : d;

    for (let ln = 1; ln <= maxLn; ln++) {
      if (deltaBeforeNew.has(ln)) activeDelta = deltaBeforeNew.get(ln);
      const before = delsBeforeNew.get(ln);
      if (before) for (const d of before) fullLines.push(mapDel(d));
      const hl = byNewLine.get(ln);
      if (hl) {
        if (hl.kind === "context" && hl.old_line)
          activeDelta = hl.old_line - hl.new_line;
        const hit = lineHighlighted(hl.new_line, hl.old_line, hl.kind);
        fullLines.push(hit ? Object.assign({}, hl, { highlight: true }) : hl);
      } else {
        const oldLn = Math.max(1, ln + activeDelta);
        const hit = lineHighlighted(ln, oldLn, "context");
        fullLines.push({
          kind: "context",
          old_line: oldLn,
          new_line: ln,
          text: file.new_lines[ln - 1] || "",
          highlight: hit,
        });
      }
    }
    const trailing = delsBeforeNew.get(maxLn + 1);
    if (trailing) for (const d of trailing) fullLines.push(mapDel(d));

    return [
      {
        hunkKey: `${file.path}#full`,
        header: `@@ L1–L${maxLn} (Full file · +${file.added || 0} -${file.removed || 0}) @@ ${file.path}`,
        lines: fullLines,
      },
    ];
  }

  function expandLinesSlice(gapKey, allGapLines, allowDown, allowUp) {
    if (!allGapLines || allGapLines.length === 0) return [];
    const exp = state.gapExpands.get(gapKey) || {
      top: 0,
      bottom: 0,
      all: false,
    };
    if (exp.all || exp.top + exp.bottom >= allGapLines.length)
      return allGapLines;
    const top = exp.top > 0 ? allGapLines.slice(0, exp.top) : [];
    const bottom =
      exp.bottom > 0 ? allGapLines.slice(allGapLines.length - exp.bottom) : [];
    const rem = allGapLines.length - top.length - bottom.length;
    return [
      ...top,
      { kind: "fold", foldId: gapKey, count: rem, allowDown, allowUp },
      ...bottom,
    ];
  }

  function renderFoldRow(line) {
    const downBtn = line.allowDown
      ? `<button type="button" class="fold-action-btn" data-expand-gap="${escapeHtml(line.foldId)}" data-expand-dir="down">↓ Expand down</button>`
      : "";
    const upBtn = line.allowUp
      ? `<button type="button" class="fold-action-btn" data-expand-gap="${escapeHtml(line.foldId)}" data-expand-dir="up">↑ Expand up</button>`
      : "";
    const label =
      line.count === 1 ? "1 unchanged line" : `${line.count} unchanged lines`;
    const allBtn = `<button type="button" class="fold-action-btn fold-main-btn" data-expand-gap="${escapeHtml(line.foldId)}" data-expand-dir="all">··· ${label} · Expand all ···</button>`;
    return `<div class="fold-bar-row" data-gap-key="${escapeHtml(line.foldId)}">${downBtn}${allBtn}${upBtn}</div>`;
  }

  // ===== Jump Links & Inline Code Peeks =====
  let _remoteApiUnavailable = false;

  function canFetchRemoteApi() {
    return (
      !DATA.static_data &&
      !_remoteApiUnavailable &&
      typeof window !== "undefined" &&
      window.location &&
      window.location.protocol !== "file:" &&
      typeof fetch === "function"
    );
  }

  function hydrateStaticExportData() {
    const sd = DATA && DATA.static_data;
    if (!sd || typeof sd !== "object") return;
    if (sd.links && typeof sd.links === "object") {
      for (const [filePath, list] of Object.entries(sd.links)) {
        state.remoteLinksByFile.set(filePath, {
          status: "ready",
          links: Array.isArray(list) ? list : [],
        });
      }
    }
    if (sd.peeks && typeof sd.peeks === "object") {
      for (const [symId, data] of Object.entries(sd.peeks)) {
        if (!data || !data.node) continue;
        state.remotePeeksById.set(symId, {
          status: "ready",
          node: data.node,
          lens: data.lens || "flow",
          lines: Array.isArray(data.lines) ? data.lines : [],
        });
      }
    }
    if (sd.refs && typeof sd.refs === "object") {
      for (const [symId, data] of Object.entries(sd.refs)) {
        if (!data || typeof data !== "object") continue;
        state.remoteRefsById.set(symId, {
          status: "ready",
          total:
            typeof data.total === "number"
              ? data.total
              : (data.references || []).length,
          references: Array.isArray(data.references) ? data.references : [],
        });
      }
    }
    if (sd.ast_diffs && typeof sd.ast_diffs === "object") {
      for (const [key, data] of Object.entries(sd.ast_diffs)) {
        if (!data || typeof data !== "object") continue;
        state.astDiffByKey.set(key, {
          status: "ready",
          fallback: Boolean(data.fallback),
          fallbackReason: data.fallback_reason || null,
          baseByLine: data.fallback
            ? null
            : indexAstSpansByLine(data.base_spans),
          headByLine: data.fallback
            ? null
            : indexAstSpansByLine(data.head_spans),
        });
      }
    }
  }

  function renderAllPreservingScroll() {
    const reader = document.getElementById("reader-pane");
    const vp = document.getElementById("diff-viewport");
    const rail = document.getElementById("rail-list");
    const drawer = document.getElementById("graph-inspector-drawer");
    const readerTop = reader ? reader.scrollTop : 0;
    const vpLeft = vp ? vp.scrollLeft : 0;
    const railTop = rail ? rail.scrollTop : 0;
    const drawerTop = drawer ? drawer.scrollTop : 0;
    renderAll();
    if (reader) reader.scrollTop = readerTop;
    if (vp) vp.scrollLeft = vpLeft;
    if (rail) rail.scrollTop = railTop;
    if (drawer) drawer.scrollTop = drawerTop;
  }

  function ensureRemoteLinks(filePath) {
    if (
      !filePath ||
      state.remoteLinksByFile.has(filePath) ||
      !canFetchRemoteApi()
    )
      return;
    state.remoteLinksByFile.set(filePath, { status: "loading", links: [] });
    fetch("/api/links?file=" + encodeURIComponent(filePath))
      .then((resp) => {
        if (!resp.ok) {
          if (resp.status === 404) _remoteApiUnavailable = true;
          state.remoteLinksByFile.set(filePath, { status: "err", links: [] });
          return null;
        }
        return resp.json();
      })
      .then((data) => {
        if (!data) return;
        const links = Array.isArray(data.links) ? data.links : [];
        state.remoteLinksByFile.set(filePath, { status: "ready", links });
        if (links.length > 0) renderReaderOnly(true);
      })
      .catch(() => {
        state.remoteLinksByFile.set(filePath, { status: "err", links: [] });
      });
  }

  function buildFallbackRefsFromDags(nodeId) {
    const refs = [];
    const seen = new Set();
    for (const lens of ["flow", "structure"]) {
      const dag = dagForLens(lens);
      if (!dag || !dag.edges) continue;
      const nodeMap = buildNodeMap(dag);
      for (let i = 0; i < dag.edges.length; i++) {
        const e = dag.edges[i];
        if (e.to !== nodeId) continue;
        const fromNode = nodeMap.get(e.from);
        if (!fromNode) continue;
        const lines =
          e.call_lines && e.call_lines.length > 0
            ? e.call_lines
            : [fromNode.start_line || 1];
        for (let li = 0; li < lines.length; li++) {
          const ln = lines[li];
          const k = `${fromNode.file}:${ln}:${fromNode.id}`;
          if (seen.has(k)) continue;
          seen.add(k);
          refs.push({
            from_id: fromNode.id,
            from_name: fromNode.name,
            from_qualified_name: fromNode.qualified_name || fromNode.name,
            lens,
            dispatch: e.dispatch || "direct",
            file: fromNode.file || "",
            line: ln,
            snippet: "",
          });
        }
      }
    }
    return refs;
  }

  function ensureRemoteRefs(nodeId) {
    if (!nodeId || state.remoteRefsById.has(nodeId)) return;
    if (!canFetchRemoteApi()) {
      const fallback = buildFallbackRefsFromDags(nodeId);
      state.remoteRefsById.set(nodeId, {
        status: "ready",
        total: fallback.length,
        references: fallback,
      });
      return;
    }
    state.remoteRefsById.set(nodeId, {
      status: "loading",
      total: 0,
      references: [],
    });
    fetch("/api/refs?id=" + encodeURIComponent(nodeId))
      .then((resp) => {
        if (!resp.ok) {
          const fallback = buildFallbackRefsFromDags(nodeId);
          state.remoteRefsById.set(nodeId, {
            status: "ready",
            total: fallback.length,
            references: fallback,
          });
          renderReaderOnly(true);
          return null;
        }
        return resp.json();
      })
      .then((data) => {
        if (!data || typeof data !== "object") return;
        const list = Array.isArray(data.references) ? data.references : [];
        state.remoteRefsById.set(nodeId, {
          status: "ready",
          total: typeof data.total === "number" ? data.total : list.length,
          references: list,
        });
        renderReaderOnly(true);
      })
      .catch(() => {
        const fallback = buildFallbackRefsFromDags(nodeId);
        state.remoteRefsById.set(nodeId, {
          status: "ready",
          total: fallback.length,
          references: fallback,
        });
        renderReaderOnly(true);
      });
  }

  function formatRefsButtonLabel(nodeId) {
    const cached = state.remoteRefsById.get(nodeId);
    if (cached && cached.status === "ready") {
      return `Refs (${cached.total})`;
    }
    return "Refs";
  }

  function renderReferencesPanelHtml(
    panelKey,
    symbolId,
    symbolName,
    depth = 0,
    isInlinePeek = false,
  ) {
    ensureRemoteRefs(symbolId);
    const entry = state.remoteRefsById.get(symbolId);
    let bodyHtml = "";
    let countText = "";
    if (!entry || entry.status === "loading") {
      bodyHtml = `<div class="refs-empty">Loading references…</div>`;
    } else if (!entry.references || entry.references.length === 0) {
      countText = "0";
      bodyHtml = `<div class="refs-empty">No references found in this repository.</div>`;
    } else {
      countText =
        entry.total > entry.references.length
          ? `${entry.references.length} of ${entry.total}`
          : String(entry.total);
      const rows = [];
      for (let i = 0; i < entry.references.length; i++) {
        const ref = entry.references[i];
        const refRowKey = `${panelKey}::ref:${i}:${ref.from_id}:${ref.line}`;
        const isOpen = state.openRefPeeks.has(refRowKey);
        const dispatchTag =
          ref.dispatch && ref.dispatch !== "direct"
            ? `<span class="refs-dispatch-tag">${escapeHtml(ref.dispatch === "function_ref" ? "ref" : ref.dispatch.replace(/_/g, " "))}</span>`
            : "";
        const inDag = Boolean(
          buildNodeMap(dagForLens(ref.lens || "flow")).get(ref.from_id),
        );
        const followHtml = inDag
          ? `<button type="button" class="pill-btn refs-follow-btn" data-follow-peek="${escapeHtml(ref.lens || "flow")}|${escapeHtml(ref.from_id)}" title="Jump to ${escapeHtml(ref.from_name)} in review">Follow →</button>`
          : "";
        const snippetHtml = ref.snippet
          ? `<div class="refs-row-snippet"><code>${escapeHtml(ref.snippet)}</code></div>`
          : "";
        const nestedPeekHtml = isOpen
          ? `<div class="refs-nested-peek">${renderInlinePeekCard(
              refRowKey,
              {
                lineKey: refRowKey,
                targetId: ref.from_id,
                targetLens: ref.lens || "flow",
              },
              depth + 1,
              symbolId,
            )}</div>`
          : "";
        rows.push(`
          <div class="refs-row-wrap${isOpen ? " is-open" : ""}">
            <div class="refs-row" data-toggle-ref-peek="${escapeHtml(refRowKey)}" data-ref-target="${escapeHtml(ref.from_id)}" data-ref-lens="${escapeHtml(ref.lens || "flow")}" title="Click to peek ${escapeHtml(ref.from_qualified_name)} inline">
              <div class="refs-row-top">
                <span class="refs-row-chev">${chevronSvg(!isOpen)}</span>
                <span class="refs-row-caller">${escapeHtml(ref.from_name || ref.from_qualified_name)}</span>
                ${dispatchTag}
                <span class="refs-row-loc">${escapeHtml(ref.file)}${ref.line ? `:${ref.line}` : ""}</span>
                ${followHtml}
              </div>
              ${snippetHtml}
            </div>
            ${nestedPeekHtml}
          </div>
        `);
      }
      bodyHtml = `<div class="refs-list">${rows.join("")}</div>`;
    }
    const closeAttr = isInlinePeek
      ? `data-close-peek="${escapeHtml(panelKey)}"`
      : `data-close-refs="${escapeHtml(panelKey)}"`;
    return `
      <div class="inline-refs-panel${depth > 0 ? " is-nested-refs" : ""}" data-refs-panel="${escapeHtml(panelKey)}"${isInlinePeek ? ` data-peek-card="${escapeHtml(panelKey)}"` : ""}>
        <div class="inline-refs-header">
          <span class="inline-refs-title">References to <strong>${escapeHtml(symbolName)}</strong>${countText ? ` <span class="inline-refs-count">${escapeHtml(countText)}</span>` : ""}</span>
          <button type="button" class="icon-btn" ${closeAttr} aria-label="Close references">✕</button>
        </div>
        ${bodyHtml}
      </div>
    `;
  }

  function ensureRemotePeek(nodeId, fallbackLens) {
    if (!nodeId || state.remotePeeksById.has(nodeId)) return;
    if (!canFetchRemoteApi()) {
      state.remotePeeksById.set(nodeId, {
        status: "err",
        node: null,
        lens: fallbackLens || "flow",
        lines: [],
      });
      return;
    }
    state.remotePeeksById.set(nodeId, {
      status: "loading",
      node: null,
      lens: fallbackLens || "flow",
      lines: [],
    });
    fetch("/api/peek?id=" + encodeURIComponent(nodeId))
      .then((resp) => {
        if (!resp.ok) {
          state.remotePeeksById.set(nodeId, {
            status: "err",
            node: null,
            lens: fallbackLens || "flow",
            lines: [],
          });
          renderReaderOnly(true);
          return null;
        }
        return resp.json();
      })
      .then((data) => {
        if (!data || !data.node) return;
        state.remotePeeksById.set(nodeId, {
          status: "ready",
          node: data.node,
          lens: data.lens || fallbackLens || "flow",
          lines: Array.isArray(data.lines) ? data.lines : [],
        });
        renderReaderOnly(true);
      })
      .catch(() => {
        state.remotePeeksById.set(nodeId, {
          status: "err",
          node: null,
          lens: fallbackLens || "flow",
          lines: [],
        });
        renderReaderOnly(true);
      });
  }

  const _transitivelyChangedCache = new WeakMap();
  function getTransitivelyChangedIds(dag) {
    if (!dag || isExploreMode()) return new Set();
    let cached = _transitivelyChangedCache.get(dag);
    if (cached) return cached;
    const directChanged = new Set();
    const queue = [];
    for (const n of dag.nodes || []) {
      if (
        n.changed ||
        n.status === "modified" ||
        n.status === "added" ||
        n.status === "removed"
      ) {
        directChanged.add(n.id);
        queue.push(n.id);
      }
    }
    const revAdj = new Map();
    const addRev = (toId, fromId) => {
      if (!toId || !fromId || toId === fromId) return;
      let arr = revAdj.get(toId);
      if (!arr) {
        arr = [];
        revAdj.set(toId, arr);
      }
      arr.push(fromId);
    };
    for (const e of dag.edges || []) {
      const hops = e.bridge_hops;
      if (hops && hops.length > 0) {
        let prev = e.from;
        for (let hi = 0; hi < hops.length; hi++) {
          addRev(hops[hi], prev);
          prev = hops[hi];
        }
        addRev(e.to, prev);
      } else {
        addRev(e.to, e.from);
      }
    }
    const visited = new Set(directChanged);
    const transitive = new Set();
    let head = 0;
    while (head < queue.length) {
      const cur = queue[head++];
      const parents = revAdj.get(cur);
      if (!parents) continue;
      for (let pi = 0; pi < parents.length; pi++) {
        const p = parents[pi];
        if (!visited.has(p)) {
          visited.add(p);
          if (!directChanged.has(p)) transitive.add(p);
          queue.push(p);
        }
      }
    }
    _transitivelyChangedCache.set(dag, transitive);
    return transitive;
  }

  const _inlayDiffsByFile = (() => {
    const byFile = new Map();
    const nodes = (DATA.functions_dag && DATA.functions_dag.nodes) || [];
    for (const node of nodes) {
      if (!node || !node.file || !Array.isArray(node.inlay_diffs)) continue;
      if (node.inlay_diffs.length === 0) continue;
      let lineMap = byFile.get(node.file);
      if (!lineMap) {
        lineMap = new Map();
        byFile.set(node.file, lineMap);
      }
      for (const inlay of node.inlay_diffs) {
        if (!inlay || !inlay.line) continue;
        let arr = lineMap.get(inlay.line);
        if (!arr) {
          arr = [];
          lineMap.set(inlay.line, arr);
        }
        if (
          !arr.some(
            (x) =>
              x.token === inlay.token &&
              x.old_label === inlay.old_label &&
              x.new_label === inlay.new_label,
          )
        ) {
          arr.push(inlay);
        }
      }
    }
    return byFile;
  })();

  const _jumpLinksCache = new Map();
  let _jumpTargetTable = [];

  function buildJumpLinksForFile(filePath) {
    if (filePath) ensureRemoteLinks(filePath);
    const remote = filePath ? state.remoteLinksByFile.get(filePath) : null;
    const remoteTag = remote
      ? remote.status === "ready"
        ? `r${remote.links.length}`
        : remote.status
      : "n";
    const cacheKey = `${filePath || ""}|${state.certainOnly ? 1 : 0}|${remoteTag}`;
    const cached = _jumpLinksCache.get(cacheKey);
    if (cached) return cached;

    const byLine = new Map();
    const byOldLine = new Map();
    const flowDag = dagForLens("flow");
    const structDag = dagForLens("structure");
    const flowTrans = getTransitivelyChangedIds(flowDag);
    const structTrans = getTransitivelyChangedIds(structDag);

    const collectFrom = (dag, targetLens, transSet) => {
      if (!dag || !filePath) return;
      const nodeById = buildNodeMap(dag);
      const fileEdges = getEdgesForFile(dag, filePath);
      for (let ei = 0; ei < fileEdges.length; ei++) {
        const e = fileEdges[ei];
        if (state.certainOnly && e.confidence === "possible") continue;
        const targetNode = nodeById.get(e.to);
        if (!targetNode) continue;

        const isBridge = (e.bridge_hops || []).length > 0;
        const eStat = edgeStatus(e);
        let token = targetNode.name;
        let destId = e.to;
        let destNode = targetNode;
        if (isBridge) {
          const hopNode = nodeById.get(e.bridge_hops[0]);
          if (hopNode) {
            token = hopNode.name;
            destId = hopNode.id;
            destNode = hopNode;
          }
        }
        if (!token) continue;

        const directlyChanged = !isBridge && Boolean(destNode.changed);
        const nodeStatus =
          destNode.status || (directlyChanged ? "modified" : "unchanged");
        const transitivelyChanged =
          !directlyChanged && (isBridge || transSet.has(destId));

        const targetObj = {
          nodeId: destId,
          lens: targetLens,
          label: displayQualName(destNode),
          file: destNode.file || "",
          status: eStat === "removed" ? "removed" : nodeStatus,
          changed: directlyChanged,
          transitivelyChanged,
          bridge: isBridge,
          possible: e.confidence === "possible",
          reason: e.reason || null,
          dispatch: e.dispatch || "",
        };

        const cLines = e.call_lines;
        if (cLines) {
          for (let li = 0; li < cLines.length; li++) {
            const lineNo = cLines[li];
            let tm = byLine.get(lineNo);
            if (!tm) {
              tm = new Map();
              byLine.set(lineNo, tm);
            }
            let arr = tm.get(token);
            if (!arr) {
              arr = [];
              tm.set(token, arr);
            }
            if (!arr.some((t) => t.nodeId === destId && t.lens === targetLens))
              arr.push(targetObj);
          }
        }
        const oLines = e.old_call_lines;
        if (oLines) {
          for (let li = 0; li < oLines.length; li++) {
            const oldLn = oLines[li];
            let tm = byOldLine.get(oldLn);
            if (!tm) {
              tm = new Map();
              byOldLine.set(oldLn, tm);
            }
            let arr = tm.get(token);
            if (!arr) {
              arr = [];
              tm.set(token, arr);
            }
            if (!arr.some((t) => t.nodeId === destId && t.lens === targetLens))
              arr.push(targetObj);
          }
        }
      }
    };

    collectFrom(flowDag, "flow", flowTrans);
    collectFrom(structDag, "structure", structTrans);

    const fileTypeByToken = new Map();
    if (remote && remote.status === "ready" && remote.links.length > 0) {
      const flowNodes = buildNodeMap(flowDag);
      const structNodes = buildNodeMap(structDag);
      for (let ri = 0; ri < remote.links.length; ri++) {
        const rl = remote.links[ri];
        if (!rl || !rl.line || !rl.token || !rl.target_id) continue;
        const targetLens = rl.lens === "structure" ? "structure" : "flow";
        const existingNode =
          targetLens === "structure"
            ? structNodes.get(rl.target_id)
            : flowNodes.get(rl.target_id);
        const transSet = targetLens === "structure" ? structTrans : flowTrans;
        const inDiffDag = Boolean(existingNode);
        const directlyChanged = Boolean(existingNode && existingNode.changed);
        const transitivelyChanged = Boolean(
          !directlyChanged && transSet.has(rl.target_id),
        );
        const targetObj = {
          nodeId: rl.target_id,
          lens: targetLens,
          label: existingNode
            ? displayQualName(existingNode)
            : displayQualName({
                qualified_name: rl.qualified_name,
                name: rl.token,
                file: rl.file,
              }),
          file: rl.file || "",
          status: existingNode
            ? existingNode.status || "unchanged"
            : "unchanged",
          changed: directlyChanged,
          transitivelyChanged,
          bridge: false,
          possible: false,
          reason: null,
          dispatch: rl.kind || "",
          isRemote: !inDiffDag,
        };
        let tm = byLine.get(rl.line);
        if (!tm) {
          tm = new Map();
          byLine.set(rl.line, tm);
        }
        let arr = tm.get(rl.token);
        if (!arr) {
          arr = [];
          tm.set(rl.token, arr);
        }
        if (
          !arr.some((t) => t.nodeId === rl.target_id && t.lens === targetLens)
        ) {
          arr.push(targetObj);
        }
        if (targetLens === "structure") {
          let ftArr = fileTypeByToken.get(rl.token);
          if (!ftArr) {
            ftArr = [];
            fileTypeByToken.set(rl.token, ftArr);
          }
          if (
            !ftArr.some(
              (t) => t.nodeId === rl.target_id && t.lens === targetLens,
            )
          ) {
            ftArr.push(targetObj);
          }
        }
      }
    }

    // Add clickable declaration-site tokens so clicking a function/method/type name where it is
    // defined opens an inline Peek References drawer directly underneath that line.
    const collectDecls = (dag, targetLens) => {
      if (!dag || !dag.nodes || !filePath) return;
      for (let ni = 0; ni < dag.nodes.length; ni++) {
        const n = dag.nodes[ni];
        if (
          !n ||
          n.file !== filePath ||
          n.status === "removed" ||
          !n.start_line ||
          !n.name
        )
          continue;
        const shortName = n.name.includes(".")
          ? n.name.split(".").pop()
          : n.name;
        if (!shortName || shortName.length < 2) continue;
        const maxSigLine = Math.min(
          n.end_line || n.start_line,
          n.start_line + 3,
        );
        const declTarget = {
          nodeId: n.id,
          lens: targetLens,
          label: displayQualName(n),
          file: n.file,
          status: n.status || "unchanged",
          changed: Boolean(n.changed),
          transitivelyChanged: false,
          bridge: false,
          possible: false,
          reason: null,
          dispatch: "decl_refs",
          isRemote: false,
          isDeclRefs: true,
        };
        for (let ln = n.start_line; ln <= maxSigLine; ln++) {
          let tm = byLine.get(ln);
          if (!tm) {
            tm = new Map();
            byLine.set(ln, tm);
          }
          if (!tm.has(shortName)) {
            tm.set(shortName, [declTarget]);
          }
        }
      }
    };
    collectDecls(flowDag, "flow");
    collectDecls(structDag, "structure");

    const res = {
      byLine,
      byOldLine,
      byContextMerged: new Map(),
      byDelMerged: new Map(),
      fileTypeByToken,
      inlaysByLine: filePath ? _inlayDiffsByFile.get(filePath) || null : null,
    };
    if (_jumpLinksCache.size >= 256) _jumpLinksCache.clear();
    _jumpLinksCache.set(cacheKey, res);
    return res;
  }

  function astDiffScopeForNode(node) {
    if (!node || !node.file) return null;
    if (
      node.status === "added" ||
      node.status === "removed" ||
      node.status === "unchanged"
    )
      return null;
    const oldStart = node.old_start_line || node.start_line || 0;
    const oldEnd = node.old_end_line || node.end_line || 0;
    const newStart = node.start_line || 0;
    const newEnd = node.end_line || 0;
    if (!oldStart || oldEnd < oldStart || !newStart || newEnd < newStart)
      return null;
    return {
      file: node.file,
      oldFile: node.old_file || node.file,
      oldStart,
      oldEnd,
      newStart,
      newEnd,
      lang: node.language || "",
    };
  }

  function indexAstSpansByLine(spans) {
    const byLine = new Map();
    if (!Array.isArray(spans)) return byLine;
    for (let i = 0; i < spans.length; i++) {
      const sp = spans[i];
      if (!sp || !sp.start_line) continue;
      let list = byLine.get(sp.start_line);
      if (!list) {
        list = [];
        byLine.set(sp.start_line, list);
      }
      list.push(sp);
    }
    return byLine;
  }

  function ensureAstDiffForNode(node) {
    if (!state.astDiff || isExploreMode()) return null;
    const scope = astDiffScopeForNode(node);
    if (!scope) return null;
    const key = `${scope.file}|${scope.oldFile}|${scope.oldStart}:${scope.oldEnd}|${scope.newStart}:${scope.newEnd}|${scope.lang}`;
    const existing = state.astDiffByKey.get(key);
    if (existing) return existing;
    if (!canFetchRemoteApi()) return null;

    const pending = {
      status: "loading",
      fallback: false,
      fallbackReason: null,
      baseByLine: null,
      headByLine: null,
    };
    state.astDiffByKey.set(key, pending);
    const qs =
      `file=${encodeURIComponent(scope.file)}` +
      (scope.oldFile && scope.oldFile !== scope.file
        ? `&old_file=${encodeURIComponent(scope.oldFile)}`
        : "") +
      `&old_start=${scope.oldStart}&old_end=${scope.oldEnd}` +
      `&new_start=${scope.newStart}&new_end=${scope.newEnd}` +
      (scope.lang ? `&lang=${encodeURIComponent(scope.lang)}` : "");
    fetch(`/api/ast-diff?${qs}`)
      .then((res) => (res.ok ? res.json() : null))
      .then((data) => {
        if (!data || typeof data !== "object") {
          state.astDiffByKey.set(key, {
            status: "err",
            fallback: true,
            fallbackReason: "request_failed",
            baseByLine: null,
            headByLine: null,
          });
        } else {
          state.astDiffByKey.set(key, {
            status: "ready",
            fallback: Boolean(data.fallback),
            fallbackReason: data.fallback_reason || null,
            baseByLine: data.fallback
              ? null
              : indexAstSpansByLine(data.base_spans),
            headByLine: data.fallback
              ? null
              : indexAstSpansByLine(data.head_spans),
          });
        }
        if (state.astDiff) renderReaderOnly(true);
      })
      .catch(() => {
        state.astDiffByKey.set(key, {
          status: "err",
          fallback: true,
          fallbackReason: "network_error",
          baseByLine: null,
          headByLine: null,
        });
        if (state.astDiff) renderReaderOnly(true);
      });
    return pending;
  }

  function astSpansForLine(astContext, lineKind, oldLineNo, newLineNo) {
    if (!astContext || astContext.status !== "ready" || astContext.fallback)
      return null;
    if (lineKind === "del") {
      return oldLineNo && astContext.baseByLine
        ? astContext.baseByLine.get(oldLineNo) || []
        : [];
    }
    if (lineKind === "add") {
      return newLineNo && astContext.headByLine
        ? astContext.headByLine.get(newLineNo) || []
        : [];
    }
    return null;
  }

  function normalizeAstSpans(text, astSpans, dedentOffset) {
    const shift = dedentOffset || 0;
    const normalized = [];
    for (let i = 0; i < astSpans.length; i++) {
      const sp = astSpans[i];
      const s = Math.max(
        0,
        Math.min(text.length, (sp.start_col || 1) - 1 - shift),
      );
      const e = Math.max(
        s,
        Math.min(text.length, (sp.end_col || 1) - 1 - shift),
      );
      if (e > s) normalized.push({ start: s, end: e, kind: sp.kind });
    }
    if (normalized.length > 1) {
      normalized.sort((a, b) => a.start - b.start || a.end - b.end);
    }
    return normalized;
  }

  function renderSliceWithAst(
    text,
    sliceStart,
    sliceEnd,
    lineKind,
    normAstSpans,
    syntaxHighlight,
  ) {
    if (sliceEnd <= sliceStart) return "";
    const fmtCtx = (s) =>
      syntaxHighlight ? highlightTokens(s) : escapeHtml(s);
    if (!normAstSpans || normAstSpans.length === 0) {
      return `<span class="ast-tok-ctx">${fmtCtx(text.slice(sliceStart, sliceEnd))}</span>`;
    }
    const parts = [];
    let pos = sliceStart;
    for (let i = 0; i < normAstSpans.length; i++) {
      const sp = normAstSpans[i];
      if (sp.end <= pos) continue;
      if (sp.start >= sliceEnd) break;
      const segStart = Math.max(pos, sp.start);
      const segEnd = Math.min(sliceEnd, sp.end);
      if (segStart > pos) {
        parts.push(
          `<span class="ast-tok-ctx">${fmtCtx(text.slice(pos, segStart))}</span>`,
        );
      }
      let tokCls = lineKind === "del" ? "ast-tok-del" : "ast-tok-add";
      if (sp.kind === "replaced") {
        tokCls = lineKind === "del" ? "ast-tok-rep-del" : "ast-tok-rep-add";
      }
      parts.push(
        `<span class="${tokCls}">${escapeHtml(text.slice(segStart, segEnd))}</span>`,
      );
      pos = segEnd;
    }
    if (pos < sliceEnd) {
      parts.push(
        `<span class="ast-tok-ctx">${fmtCtx(text.slice(pos, sliceEnd))}</span>`,
      );
    }
    return parts.join("");
  }

  function renderCodeLineWithLinks(
    text,
    lineKind,
    oldLineNo,
    newLineNo,
    linkMaps,
    lineKey,
    astContext = null,
    dedentOffset = 0,
  ) {
    if (!text) return "&nbsp;";
    const astSpans = astSpansForLine(
      astContext,
      lineKind,
      oldLineNo,
      newLineNo,
    );
    const normAstSpans =
      astSpans !== null
        ? normalizeAstSpans(text, astSpans, dedentOffset)
        : null;
    const renderGap = (start, end) =>
      normAstSpans !== null
        ? renderSliceWithAst(text, start, end, lineKind, normAstSpans, true)
        : highlightTokens(text.slice(start, end));
    let tokenMap = null;
    if (lineKind === "del") {
      const oldMap = oldLineNo ? linkMaps.byOldLine.get(oldLineNo) : null;
      const ftMap =
        linkMaps.fileTypeByToken && linkMaps.fileTypeByToken.size > 0
          ? linkMaps.fileTypeByToken
          : null;
      if (oldMap && ftMap) {
        tokenMap = linkMaps.byDelMerged && linkMaps.byDelMerged.get(oldLineNo);
        if (!tokenMap) {
          tokenMap = new Map();
          for (const [tok, arr] of oldMap.entries())
            tokenMap.set(tok, arr.slice());
          for (const [tok, arr] of ftMap.entries()) {
            if (!tokenMap.has(tok)) {
              tokenMap.set(tok, arr.slice());
            } else {
              const merged = tokenMap.get(tok);
              for (const t of arr) {
                if (
                  !merged.some(
                    (x) => x.nodeId === t.nodeId && x.lens === t.lens,
                  )
                )
                  merged.push(t);
              }
            }
          }
          if (linkMaps.byDelMerged)
            linkMaps.byDelMerged.set(oldLineNo, tokenMap);
        }
      } else {
        tokenMap = oldMap || ftMap || null;
      }
    } else if (lineKind === "context" && oldLineNo && newLineNo) {
      const oldMap = linkMaps.byOldLine.get(oldLineNo);
      const newMap = linkMaps.byLine.get(newLineNo);
      if (oldMap && newMap) {
        const mergeKey =
          oldLineNo === newLineNo ? oldLineNo : `${oldLineNo}:${newLineNo}`;
        tokenMap =
          linkMaps.byContextMerged && linkMaps.byContextMerged.get(mergeKey);
        if (!tokenMap) {
          tokenMap = new Map();
          for (const [tok, arr] of oldMap.entries())
            tokenMap.set(tok, arr.slice());
          for (const [tok, arr] of newMap.entries()) {
            if (!tokenMap.has(tok)) {
              tokenMap.set(tok, arr.slice());
            } else {
              const merged = tokenMap.get(tok);
              for (const t of arr) {
                if (
                  !merged.some(
                    (x) => x.nodeId === t.nodeId && x.lens === t.lens,
                  )
                )
                  merged.push(t);
              }
            }
          }
          if (linkMaps.byContextMerged)
            linkMaps.byContextMerged.set(mergeKey, tokenMap);
        }
      } else {
        tokenMap = newMap || oldMap || null;
      }
    } else {
      tokenMap = newLineNo
        ? linkMaps.byLine.get(newLineNo)
        : oldLineNo
          ? linkMaps.byOldLine.get(oldLineNo)
          : null;
    }
    if (!tokenMap || tokenMap.size === 0) return renderGap(0, text.length);

    const spans = [];
    for (const [token, targets] of tokenMap.entries()) {
      const ranges = findTokenRanges(text, token);
      for (let ri = 0; ri < ranges.length; ri++) {
        spans.push({
          start: ranges[ri][0],
          end: ranges[ri][1],
          token,
          targets,
        });
      }
    }
    if (spans.length === 0) return renderGap(0, text.length);

    if (spans.length > 1)
      spans.sort((a, b) => a.start - b.start || a.end - b.end);
    const nonOverlapping = [];
    let cursor = 0;
    for (let si = 0; si < spans.length; si++) {
      const sp = spans[si];
      if (sp.start >= cursor) {
        nonOverlapping.push(sp);
        cursor = sp.end;
      }
    }

    const inlayInsertions = [];
    if (
      state.inlayDiffs &&
      lineKind !== "del" &&
      newLineNo &&
      linkMaps &&
      linkMaps.inlaysByLine
    ) {
      const inlays = linkMaps.inlaysByLine.get(newLineNo);
      if (inlays && inlays.length > 0) {
        const isIdentCh = (ch) => Boolean(ch) && /[A-Za-z0-9_$]/.test(ch);
        const findInlayOffset = (inlay) => {
          const tok = inlay.token || "";
          if (!tok) return text.length;
          const anchor =
            inlay.anchor ||
            (inlay.kind === "type" ? "after_token" : "after_token");
          const findMatchingToken = (predicate) => {
            let fallback = -1;
            let searchFrom = 0;
            while (searchFrom <= text.length - tok.length) {
              const idx = text.indexOf(tok, searchFrom);
              if (idx === -1) break;
              const prevCh = idx > 0 ? text[idx - 1] : "";
              const nextCh =
                idx + tok.length < text.length ? text[idx + tok.length] : "";
              if (!isIdentCh(prevCh) && !isIdentCh(nextCh)) {
                if (predicate(idx)) return idx;
                if (fallback === -1) fallback = idx;
              }
              searchFrom = idx + 1;
            }
            return fallback;
          };

          if (anchor === "after_binding") {
            const eqIdx = text.indexOf("=");
            const idx = findMatchingToken((i) => eqIdx === -1 || i < eqIdx);
            return idx === -1 ? text.length : idx + tok.length;
          }
          if (anchor === "after_field") {
            const idx = findMatchingToken((i) => {
              const dot = i >= 1 && text[i - 1] === ".";
              const arrow = i >= 2 && text.slice(i - 2, i) === "->";
              const after = text.slice(i + tok.length).trimStart();
              return (dot || arrow) && !after.startsWith("(");
            });
            return idx === -1 ? text.length : idx + tok.length;
          }
          if (anchor === "before_dot") {
            const idx = findMatchingToken((i) => {
              const dot = i >= 1 && text[i - 1] === ".";
              const arrow = i >= 2 && text.slice(i - 2, i) === "->";
              return dot || arrow;
            });
            if (idx === -1) return text.length;
            if (idx >= 2 && text.slice(idx - 2, idx) === "->") return idx - 2;
            if (idx >= 1 && text[idx - 1] === ".") return idx - 1;
            return idx + tok.length;
          }
          const idx = findMatchingToken((i) => {
            const after = text.slice(i + tok.length).trimStart();
            return (
              after.startsWith("(") ||
              after.startsWith("::<") ||
              after.startsWith("<")
            );
          });
          return idx === -1 ? text.length : idx + tok.length;
        };
        for (const inlay of inlays) {
          const prefix = inlay.kind === "type" ? ":" : "→";
          const title =
            inlay.kind === "type"
              ? `Type changed on unchanged line: ${inlay.old_label} → ${inlay.new_label}`
              : `Call target rebound on unchanged line: ${inlay.old_label} → ${inlay.new_label}`;
          const newHtml = inlay.target_id
            ? `<button type="button" class="inlay-new" data-inlay-target="${escapeHtml(inlay.target_id)}" data-inlay-lens="${escapeHtml(inlay.target_lens || "flow")}" title="Jump to ${escapeHtml(inlay.new_label)}">+${escapeHtml(inlay.new_label)}</button>`
            : `<span class="inlay-new">+${escapeHtml(inlay.new_label)}</span>`;
          const html = `<span class="inlay-diff-pill" title="${escapeHtml(title)}"><span class="inlay-prefix">${prefix}</span><span class="inlay-old">−${escapeHtml(inlay.old_label)}</span>${newHtml}</span>`;
          inlayInsertions.push({ offset: findInlayOffset(inlay), html });
        }
        inlayInsertions.sort((a, b) => a.offset - b.offset);
      }
    }

    const parts = [];
    let pos = 0;
    let inlayCursor = 0;
    const emitInlaysUpTo = (limit, inclusive) => {
      while (inlayCursor < inlayInsertions.length) {
        const ins = inlayInsertions[inlayCursor];
        if (inclusive ? ins.offset > limit : ins.offset >= limit) break;
        if (ins.offset > pos) {
          parts.push(renderGap(pos, ins.offset));
          pos = ins.offset;
        }
        parts.push(ins.html);
        inlayCursor++;
      }
    };
    const escLineKey = escapeHtml(lineKey);
    for (let si = 0; si < nonOverlapping.length; si++) {
      const sp = nonOverlapping[si];
      emitInlaysUpTo(sp.start, true);
      if (sp.start > pos) parts.push(renderGap(pos, sp.start));
      const targets = sp.targets;
      const isDeclRefsLink =
        targets.length === 1 && Boolean(targets[0].isDeclRefs);
      let allRemote = true;
      let allRemoved = true;
      let anyAdded = false;
      let anyModified = false;
      let anyTransitive = false;
      let allPossible = true;
      for (let ti = 0; ti < targets.length; ti++) {
        const t = targets[ti];
        if (!t.isRemote) allRemote = false;
        if (t.status !== "removed") allRemoved = false;
        if (t.changed) {
          if (t.status === "added") anyAdded = true;
          else if (t.status !== "removed") anyModified = true;
        }
        if (t.transitivelyChanged) anyTransitive = true;
        if (!t.possible) allPossible = false;
      }
      const anyRemoved = !allRemote && allRemoved;
      const anyPossible = !allRemote && allPossible;
      let kindCls = "is-repo-link";
      if (isDeclRefsLink) {
        kindCls = "link-decl-refs";
      } else if (!allRemote) {
        if (anyRemoved) kindCls = "link-removed";
        else if (anyModified) kindCls = "link-changed";
        else if (anyAdded) kindCls = "link-added";
        else if (anyTransitive) kindCls = "link-transitive";
      }
      const cls = isDeclRefsLink
        ? "decl-refs-link code-jump-link link-decl-refs"
        : anyPossible
          ? `jump-link code-jump-link ${kindCls} link-possible`
          : `jump-link code-jump-link ${kindCls}`;
      const jumpIdx = _jumpTargetTable.push(targets) - 1;
      const hint = isDeclRefsLink
        ? "Click to peek references"
        : allRemote
          ? "Click to peek"
          : "Click to peek, ⌘+Click to follow";
      const fmtTarget = (t) =>
        isDeclRefsLink
          ? `References to ${t.label}`
          : `${t.label}${t.transitivelyChanged ? " (transitively modified)" : ""}${t.possible ? " (possible)" : ""}`;
      const title =
        (targets.length === 1
          ? fmtTarget(targets[0])
          : targets.map(fmtTarget).join(", ")) +
        " · " +
        hint;
      const symInner =
        normAstSpans !== null
          ? renderSliceWithAst(
              text,
              sp.start,
              sp.end,
              lineKind,
              normAstSpans,
              false,
            )
          : escapeHtml(text.slice(sp.start, sp.end));
      parts.push(
        `<span class="${cls}" data-jump-idx="${jumpIdx}" data-peek-line-key="${escLineKey}" title="${escapeHtml(title)}">${symInner}</span>`,
      );
      pos = sp.end;
      emitInlaysUpTo(sp.end, true);
    }
    emitInlaysUpTo(text.length, false);
    if (pos < text.length) parts.push(renderGap(pos, text.length));
    emitInlaysUpTo(text.length, true);
    return parts.join("");
  }

  function chevronSvg(collapsed) {
    return collapsed
      ? '<svg width="12" height="12" viewBox="0 0 12 12" fill="none" aria-hidden="true"><path d="M4.25 2.5L7.75 6L4.25 9.5" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"/></svg>'
      : '<svg width="12" height="12" viewBox="0 0 12 12" fill="none" aria-hidden="true"><path d="M2.5 4.25L6 7.75L9.5 4.25" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"/></svg>';
  }

  function dedentSegments(segments) {
    if (!state.dedentSymbols || !segments || segments.length === 0)
      return segments;
    let minCols = Infinity;
    for (const seg of segments) {
      for (const l of seg.lines || []) {
        if (!l || l.kind === "fold") continue;
        const t = l.text || "";
        if (!t.trim()) continue;
        let cols = 0;
        for (let i = 0; i < t.length; i++) {
          const ch = t[i];
          if (ch === " ") cols += 1;
          else if (ch === "\t") cols += 4;
          else break;
        }
        if (cols < minCols) minCols = cols;
        if (minCols === 0) return segments;
      }
    }
    if (!Number.isFinite(minCols) || minCols <= 0) return segments;
    const stripCols = (text) => {
      let rem = minCols;
      let i = 0;
      while (i < text.length && rem > 0) {
        const ch = text[i];
        if (ch === " ") {
          rem -= 1;
          i += 1;
        } else if (ch === "\t") {
          if (rem >= 4) {
            rem -= 4;
            i += 1;
          } else {
            return " ".repeat(4 - rem) + text.slice(i + 1);
          }
        } else {
          break;
        }
      }
      return text.slice(i);
    };
    return segments.map((seg) => ({
      ...seg,
      lines: (seg.lines || []).map((l) => {
        if (!l || l.kind === "fold" || typeof l.text !== "string") return l;
        const stripped = stripCols(l.text);
        return {
          ...l,
          text: stripped,
          _dedentOffset: l.text.length - stripped.length,
        };
      }),
    }));
  }

  function renderInlinePeekCard(peekKey, peek, depth = 0, parentNodeId = null) {
    if (depth > 32) return "";
    if (peek && peek.mode === "refs") {
      return renderReferencesPanelHtml(
        peekKey,
        peek.targetId,
        peek.label || peek.targetId.split("::").pop() || peek.targetId,
        depth,
        true,
      );
    }
    const dag = dagForLens(peek.targetLens);
    let node = buildNodeMap(dag).get(peek.targetId);
    if (!node) {
      const otherDag = dagForLens(
        peek.targetLens === "structure" ? "flow" : "structure",
      );
      node = buildNodeMap(otherDag).get(peek.targetId) || null;
    }
    let isRemoteNode = false;
    let segments = [];
    let emptyMsg = "";
    const explore = isExploreMode();

    if (!node) {
      ensureRemotePeek(peek.targetId, peek.targetLens);
      const remotePeek = state.remotePeeksById.get(peek.targetId);
      if (!remotePeek || remotePeek.status === "loading") {
        const label = peek.targetId.split("::").pop() || peek.targetId;
        return `
          <div class="inline-peek-card${depth > 0 ? " is-nested-peek" : ""}" data-peek-card="${escapeHtml(peekKey)}">
            <div class="inline-peek-header">
              <div class="inline-peek-title">
                <span class="status-glyph glyph-unchanged">•</span>
                <span>${escapeHtml(label)}</span>
              </div>
              <div class="inline-peek-actions">
                <button type="button" class="icon-btn" data-close-peek="${escapeHtml(peekKey)}" aria-label="Close peek">✕</button>
              </div>
            </div>
            <div class="inline-peek-body"><div style="padding:8px 10px;color:var(--text-tertiary)">Loading...</div></div>
          </div>
        `;
      }
      if (remotePeek.status !== "ready" || !remotePeek.node) {
        const label = peek.targetId.split("::").pop() || peek.targetId;
        return `
          <div class="inline-peek-card${depth > 0 ? " is-nested-peek" : ""}" data-peek-card="${escapeHtml(peekKey)}">
            <div class="inline-peek-header">
              <div class="inline-peek-title">
                <span class="status-glyph glyph-unchanged">•</span>
                <span>${escapeHtml(label)}</span>
              </div>
              <div class="inline-peek-actions">
                <button type="button" class="icon-btn" data-close-peek="${escapeHtml(peekKey)}" aria-label="Close peek">✕</button>
              </div>
            </div>
            <div class="inline-peek-body"><div style="padding:8px 10px;color:var(--text-tertiary)">Source unavailable for ${escapeHtml(label)}</div></div>
          </div>
        `;
      }
      node = remotePeek.node;
      isRemoteNode = true;
      segments = [
        {
          hunkKey: `remote:${node.id}`,
          header: "",
          lines: remotePeek.lines || [],
        },
      ];
    } else {
      const file = getSourceFileForNode(node);
      if (explore) {
        segments = sliceLinesForExploreFile(
          file,
          node.start_line,
          node.end_line,
          true,
        ).segments;
      } else {
        segments = sliceLinesForNode(file, node, null, true).segments;
      }
    }

    const linkMaps = node.file
      ? buildJumpLinksForFile(node.file)
      : { byLine: new Map(), byOldLine: new Map() };
    const peekAstCtx =
      !explore && !isRemoteNode ? ensureAstDiffForNode(node) : null;
    segments = dedentSegments(segments);
    const g = statusGlyphInfo(node, null);
    let bodyHtml = "";
    let peekLineCount = 0;
    if (segments.length === 0 || (segments[0].lines || []).length === 0) {
      bodyHtml = `<div style="padding:8px 10px;color:var(--text-tertiary)">${escapeHtml(emptyMsg || `Source not cached for ${displayQualName(node)}`)}</div>`;
    } else {
      const allLines = segments.flatMap((s) => s.lines || []);
      const lines = state.expandPeeksInline ? allLines : allLines.slice(0, 40);
      peekLineCount = lines.length;
      const childPeeksByLine = buildOpenPeeksByLine();
      let hasAdd = false;
      let hasDel = false;
      for (let li = 0; li < lines.length; li++) {
        const k = lines[li].kind;
        if (k === "add") hasAdd = true;
        else if (k === "del") hasDel = true;
        if (hasAdd && hasDel) break;
      }
      if (
        !explore &&
        state.diffMode === "split" &&
        !isRemoteNode &&
        hasAdd &&
        hasDel
      ) {
        bodyHtml = renderSplitLines(
          node.file,
          lines,
          linkMaps,
          `${peekKey}>>`,
          true,
          childPeeksByLine,
          depth + 1,
          node.id,
          peekAstCtx,
        );
      } else {
        const bodyParts = [];
        for (let li = 0; li < lines.length; li++) {
          const l = lines[li];
          if (l.kind === "fold") continue;
          const lineAstSpans = astSpansForLine(
            peekAstCtx,
            l.kind,
            l.old_line,
            l.new_line,
          );
          const astCls =
            lineAstSpans !== null
              ? lineAstSpans.length === 0
                ? " is-ast-active is-ast-reformatted"
                : " is-ast-active"
              : "";
          const cls =
            (l.kind === "add"
              ? "kind-add"
              : l.kind === "del"
                ? "kind-del"
                : "kind-ctx") + astCls;
          const sign = explore
            ? ""
            : l.kind === "add"
              ? "+"
              : l.kind === "del"
                ? "-"
                : " ";
          const lnNum = l.new_line || l.old_line || "";
          const childLineKey = `${peekKey}>>${l.kind}:${l.old_line || 0}:${l.new_line || 0}`;
          const codeHtml = renderCodeLineWithLinks(
            l.text || "",
            l.kind,
            l.old_line,
            l.new_line,
            linkMaps,
            childLineKey,
            peekAstCtx,
            l._dedentOffset || 0,
          );
          const cSide = l.kind === "del" ? "LEFT" : "RIGHT";
          const cLine = l.kind === "del" ? l.old_line : l.new_line;
          const peekCommentBtn =
            !explore && node.file && cLine
              ? `<button type="button" class="line-comment-btn" data-comment-add="1" data-c-file="${escapeHtml(node.file)}" data-c-line="${cLine}" data-c-side="${cSide}" data-c-code="${escapeHtml(l.text || "")}" title="Add draft comment on L${cLine}">+</button>`
              : "";
          bodyParts.push(
            `<div class="diff-line ${cls}">${peekCommentBtn}<span class="ln">${lnNum}</span>${explore ? "" : `<span class="sign">${sign}</span>`}<span class="code-text">${codeHtml}</span></div>`,
          );
          if (!explore && node.file && cLine) {
            bodyParts.push(
              renderInlineCommentsForLine(node.file, cLine, cSide),
            );
          }
          if (childPeeksByLine !== null) {
            const matchedChildren = childPeeksByLine.get(childLineKey);
            if (matchedChildren) {
              for (let ci = 0; ci < matchedChildren.length; ci++) {
                bodyParts.push(
                  renderInlinePeekCard(
                    matchedChildren[ci][0],
                    matchedChildren[ci][1],
                    depth + 1,
                    node.id,
                  ),
                );
              }
            }
          }
        }
        bodyHtml = bodyParts.join("");
      }
    }
    const loc = node.file
      ? `${splitPath(node.file).name}:${node.status === "removed" ? node.old_start_line || node.start_line || 1 : node.start_line || 1}`
      : "";
    const isCollapsed = state.collapsedPeeks.has(peekKey);
    let lookBtnHtml = "";
    if (!explore && !isRemoteNode) {
      const model = window.__UHDIFF_ACTIVE_MODEL;
      const rootId = state.selectedNodeId[state.lens];
      const rootNode = model && model.nodeById && model.nodeById.get(rootId);
      const isTestBucket = Boolean(rootNode && rootNode.is_test);
      const bucket = isTestBucket ? "test" : "source";
      const occMap = isTestBucket
        ? model && model.testOccurrences
        : model && model.sourceOccurrences;
      const paths = (occMap && occMap.get(node.id)) || [];
      const callerId = parentNodeId || rootId || "";
      const matchedPathKey =
        (callerId &&
          paths.find(
            (pk) =>
              pk.endsWith(`-> ${callerId} -> ${node.id}`) ||
              pk.endsWith(`:${callerId} -> ${node.id}`),
          )) ||
        paths.find((pk) => pk.endsWith(`-> ${node.id}`)) ||
        paths[0] ||
        "";
      const inheritsGlobal = isTestBucket ? Boolean(node.is_test) : true;
      const isPkLooked = (pk) =>
        state.lookedPaths.has(pk) || (inheritsGlobal && isNodeLooked(node.id));
      const totalPaths = paths.length;
      const donePaths =
        totalPaths > 0
          ? paths.filter(isPkLooked).length
          : isNodeLooked(node.id)
            ? 1
            : 0;
      const isLooked = matchedPathKey
        ? isPkLooked(matchedPathKey)
        : isNodeLooked(node.id);
      const countSuffix = totalPaths > 1 ? ` (${donePaths}/${totalPaths})` : "";
      const btnCls = `pill-btn peek-look-btn${isLooked ? " is-looked" : ""}${isTestBucket ? " is-test" : ""}`;
      lookBtnHtml = `<button type="button" class="${btnCls}" data-toggle-node-looked="${escapeHtml(node.id)}"${matchedPathKey ? ` data-toggle-path-key="${escapeHtml(matchedPathKey)}"` : ""} data-toggle-bucket="${bucket}" title="${isLooked ? "Unmark looked" : "Mark this nested path looked"}">${isLooked ? `✓ Looked${countSuffix}` : `Mark looked${countSuffix}`}</button>`;
    }
    const followBtnHtml = isRemoteNode
      ? ""
      : `<button type="button" class="pill-btn" data-follow-peek="${escapeHtml(peek.targetLens)}|${escapeHtml(peek.targetId)}">Follow →</button>`;
    const peekRefsKey = `peek:${peekKey}`;
    const isPeekRefsOpen = state.openRefsPanels.has(peekRefsKey);
    const peekRefsBtnHtml = `<button type="button" class="pill-btn refs-toggle-btn${isPeekRefsOpen ? " is-on" : ""}" data-toggle-refs="${escapeHtml(peekRefsKey)}" data-refs-symbol="${escapeHtml(node.id)}" title="Peek all references to ${escapeHtml(displayQualName(node))} across the repo">${escapeHtml(formatRefsButtonLabel(node.id))}</button>`;
    const peekRefsPanelHtml =
      !isCollapsed && isPeekRefsOpen
        ? renderReferencesPanelHtml(
            peekRefsKey,
            node.id,
            displayQualName(node),
            depth + 1,
          )
        : "";
    // The footer repeats the header's collapse + "looked" controls for peeks
    // tall enough that the header has scrolled away; a short peek has its
    // header in view, so a second action bar is only noise.
    const footerHtml =
      isCollapsed || peekLineCount < PEEK_FOOTER_MIN_LINES
        ? ""
        : `<div class="inline-peek-footer">
          <button type="button" class="inline-peek-collapse-bar" data-toggle-peek-collapse="${escapeHtml(peekKey)}" title="Collapse preview">
            <svg width="12" height="12" viewBox="0 0 12 12" fill="none" aria-hidden="true"><path d="M2.5 7.75L6 4.25L9.5 7.75" stroke="currentColor" stroke-width="1.9" stroke-linecap="round" stroke-linejoin="round"/></svg>
            <span>Collapse ${escapeHtml(displayQualName(node))}</span>
          </button>
          <div class="inline-peek-actions">
            ${lookBtnHtml}
          </div>
        </div>`;
    const peekMoveBadge =
      !explore && !isRemoteNode && hasNodeMoved(node)
        ? `<span class="status-tag st-moved">${escapeHtml(formatMoveLocation(node))}</span>`
        : "";
    return `
      <div class="inline-peek-card${depth > 0 ? " is-nested-peek" : ""}" data-peek-card="${escapeHtml(peekKey)}">
        <div class="inline-peek-header">
          <div class="inline-peek-title" data-toggle-peek-collapse="${escapeHtml(peekKey)}" style="cursor:pointer" title="${isCollapsed ? "Expand preview" : "Collapse preview"}">
            <button type="button" class="inline-peek-chevron" data-toggle-peek-collapse="${escapeHtml(peekKey)}" aria-expanded="${!isCollapsed}" aria-label="${isCollapsed ? "Expand preview" : "Collapse preview"}">${chevronSvg(isCollapsed)}</button>
            <span class="status-glyph ${g.cls}">${g.glyph}</span>
            <span class="inline-peek-name">${escapeHtml(displayQualName(node))}</span>
            ${peekMoveBadge}
            <span class="inline-peek-file">${escapeHtml(loc)}</span>
          </div>
          <div class="inline-peek-actions">
            ${peekRefsBtnHtml}
            ${lookBtnHtml}
            ${followBtnHtml}
            <button type="button" class="icon-btn" data-close-peek="${escapeHtml(peekKey)}" aria-label="Close peek">✕</button>
          </div>
        </div>
        ${peekRefsPanelHtml}
        ${isCollapsed ? "" : `<div class="inline-peek-body${state.expandPeeksInline ? " is-expanded" : ""}">${bodyHtml}</div>`}
        ${footerHtml}
      </div>
    `;
  }

  function buildOpenPeeksByLine() {
    if (state.openPeeks.size === 0) return null;
    const byLine = new Map();
    const entries = Array.from(state.openPeeks.entries());
    for (let i = entries.length - 1; i >= 0; i--) {
      const pair = entries[i];
      const lk = pair[1].lineKey;
      let arr = byLine.get(lk);
      if (!arr) {
        arr = [];
        byLine.set(lk, arr);
      }
      arr.push(pair);
    }
    return byLine;
  }

  const PEEK_FOOTER_MIN_LINES = 14;
  const DIFF_CHUNK_SIZE = 250;
  const DIFF_CHUNK_THRESHOLD = 300;

  function renderDiffSegments(
    filePath,
    segments,
    linkMaps,
    allowPeeks = true,
    astContext = null,
  ) {
    _jumpTargetTable.length = 0;
    if (!segments || segments.length === 0) {
      return `<div class="empty-state"><div class="empty-state-title">No lines to display</div><div>Binary, metadata-only, or uncached symbol.</div></div>`;
    }
    const explore = isExploreMode();
    const peeksByLine = allowPeeks ? buildOpenPeeksByLine() : null;
    const parentId = state.selectedNodeId[state.lens] || null;
    const parts = [];
    for (let si = 0; si < segments.length; si++) {
      const seg = segments[si];
      const collapsed = state.collapsedHunks.has(seg.hunkKey);
      const chevron = collapsed ? "▸" : "▾";
      const escHunkKey = escapeHtml(seg.hunkKey);
      parts.push(`<div class="hunk-block" data-hunk-key="${escHunkKey}">`);
      if (!seg.isGapBlock) {
        parts.push(
          `<button type="button" class="hunk-header" data-toggle-hunk="${escHunkKey}" aria-expanded="${!collapsed}"><span>${chevron}</span><span>${escapeHtml(seg.header)}</span></button>`,
        );
      }
      if (seg.isGapBlock || !collapsed) {
        if (!explore && state.diffMode === "split") {
          parts.push(
            renderSplitLines(
              filePath,
              seg.lines || [],
              linkMaps,
              seg.hunkKey,
              allowPeeks,
              peeksByLine,
              0,
              null,
              astContext,
              seg.moveMeta || null,
            ),
          );
        } else {
          if (!explore && seg.moveMeta) {
            parts.push(renderMoveHeaderHtml(seg.moveMeta, false));
          }
          parts.push(`<div class="hunk-lines">`);
          const segLines = seg.lines || [];
          const useChunks =
            segLines.length > DIFF_CHUNK_THRESHOLD &&
            state.openPeeks.size === 0;
          let inChunk = false;
          for (let li = 0; li < segLines.length; li++) {
            if (useChunks && li % DIFF_CHUNK_SIZE === 0) {
              if (inChunk) parts.push(`</div>`);
              parts.push(`<div class="diff-chunk">`);
              inChunk = true;
            }
            const line = segLines[li];
            if (line.kind === "fold") {
              parts.push(renderFoldRow(line));
              continue;
            }
            let runToggleHtml = "";
            if (!explore && (line.kind === "add" || line.kind === "del")) {
              const prevKind = li > 0 ? segLines[li - 1].kind : null;
              if (prevKind !== line.kind) {
                let runEnd = li + 1;
                while (
                  runEnd < segLines.length &&
                  segLines[runEnd].kind === line.kind
                )
                  runEnd++;
                const runLen = runEnd - li;
                if (runLen >= 2) {
                  const runKey = `${seg.hunkKey}:${line.kind}:${li}`;
                  const labelWord = line.kind === "add" ? "added" : "deleted";
                  if (state.collapsedDiffRuns.has(runKey)) {
                    let snippet = "";
                    for (let k = li; k < runEnd; k++) {
                      const t = String(segLines[k].text || "").trim();
                      if (t) {
                        snippet = t.length > 80 ? t.slice(0, 80) + "…" : t;
                        break;
                      }
                    }
                    const badge =
                      line.kind === "add"
                        ? `+ ${runLen} added lines`
                        : `− ${runLen} deleted lines`;
                    parts.push(
                      `<button type="button" class="diff-run-collapsed ${line.kind === "add" ? "kind-add" : "kind-del"}" data-toggle-diff-run="${escapeHtml(runKey)}" aria-expanded="false" title="Expand ${runLen} ${labelWord} lines">${chevronSvg(true)}<span class="diff-run-badge">${badge}</span>${snippet ? `<span class="diff-run-snippet">${escapeHtml(snippet)}</span>` : ""}</button>`,
                    );
                    li = runEnd - 1;
                    continue;
                  }
                  runToggleHtml = `<button type="button" class="diff-run-toggle" data-toggle-diff-run="${escapeHtml(runKey)}" aria-expanded="true" title="Collapse ${runLen} ${labelWord} lines">${chevronSvg(false)}</button>`;
                }
              }
            }
            const lineAstSpans = astSpansForLine(
              astContext,
              line.kind,
              line.old_line,
              line.new_line,
            );
            const astCls =
              lineAstSpans !== null
                ? lineAstSpans.length === 0
                  ? " is-ast-active is-ast-reformatted"
                  : " is-ast-active"
                : "";
            const cls =
              (line.kind === "add"
                ? "kind-add"
                : line.kind === "del"
                  ? "kind-del"
                  : "kind-ctx") + astCls;
            const hlCls = line.highlight ? " is-symbol-highlight" : "";
            const oldAttr = line.old_line
              ? ` data-old-line="${line.old_line}"`
              : "";
            const newAttr = line.new_line
              ? ` data-new-line="${line.new_line}"`
              : "";
            const lineKey = `${seg.hunkKey}:${line.kind}:${line.old_line || 0}:${line.new_line || 0}`;
            const codeHtml = renderCodeLineWithLinks(
              line.text || "",
              line.kind,
              line.old_line,
              line.new_line,
              linkMaps,
              lineKey,
              astContext,
              line._dedentOffset || 0,
            );
            if (explore) {
              parts.push(
                `<div class="diff-line kind-ctx${hlCls}"${newAttr}><span class="ln">${line.new_line || ""}</span><span class="code-text">${codeHtml}</span></div>`,
              );
            } else {
              const sign =
                line.kind === "add" ? "+" : line.kind === "del" ? "-" : " ";
              const cSide = line.kind === "del" ? "LEFT" : "RIGHT";
              const cLine = line.kind === "del" ? line.old_line : line.new_line;
              const commentBtnHtml = cLine
                ? `<button type="button" class="line-comment-btn" data-comment-add="1" data-c-file="${escapeHtml(filePath)}" data-c-line="${cLine}" data-c-side="${cSide}" data-c-code="${escapeHtml(line.text || "")}" title="Add draft comment on L${cLine}">+</button>`
                : "";
              parts.push(
                `<div class="diff-line ${cls}${hlCls}"${oldAttr}${newAttr}>${commentBtnHtml}${runToggleHtml}<span class="ln">${line.old_line || ""}</span><span class="ln">${line.new_line || ""}</span><span class="sign">${sign}</span><span class="code-text">${codeHtml}</span></div>`,
              );
              if (cLine) {
                parts.push(renderInlineCommentsForLine(filePath, cLine, cSide));
              }
            }
            if (peeksByLine !== null) {
              const matchedPeeks = peeksByLine.get(lineKey);
              if (matchedPeeks) {
                for (let pi = 0; pi < matchedPeeks.length; pi++) {
                  parts.push(
                    renderInlinePeekCard(
                      matchedPeeks[pi][0],
                      matchedPeeks[pi][1],
                      0,
                      parentId,
                    ),
                  );
                }
              }
            }
          }
          if (inChunk) parts.push(`</div>`);
          parts.push(`</div>`);
        }
      }
      parts.push(`</div>`);
    }
    return parts.join("");
  }

  function renderMoveHeaderHtml(moveMeta, isSplit) {
    if (!moveMeta) return "";
    const oldLoc = `L${moveMeta.oldStart}–${moveMeta.oldEnd}`;
    const newLoc = `L${moveMeta.newStart}–${moveMeta.newEnd}`;
    const lineDelta = (moveMeta.newStart || 0) - (moveMeta.oldStart || 0);
    const shiftText =
      !moveMeta.crossFile && lineDelta !== 0
        ? lineDelta > 0
          ? `↓ +${lineDelta} lines`
          : `↑ ${lineDelta} lines`
        : moveMeta.crossFile
          ? "Moved file"
          : "";
    const bodyText = moveMeta.unchanged ? "Unchanged body" : "Moved + edited";
    const summaryText = shiftText ? `${shiftText} · ${bodyText}` : bodyText;
    const pathCls = moveMeta.crossFile ? " is-changed" : "";
    const linesCls =
      !moveMeta.crossFile && lineDelta !== 0 ? " is-changed" : "";
    if (isSplit) {
      return (
        `<div class="split-row split-move-header">` +
        `<div class="split-cell split-move-pane is-base">` +
        `<span class="move-side-pill is-base">Base</span>` +
        `<span class="move-path${pathCls}" title="${escapeHtml(moveMeta.oldFile)}">${escapeHtml(moveMeta.oldFile)}</span>` +
        `<span class="move-lines${linesCls}">${escapeHtml(oldLoc)}</span>` +
        `</div>` +
        `<div class="split-cell split-move-pane is-head">` +
        `<span class="move-side-pill is-head">Head</span>` +
        `<span class="move-path${pathCls}" title="${escapeHtml(moveMeta.newFile)}">${escapeHtml(moveMeta.newFile)}</span>` +
        `<span class="move-lines${linesCls}">${escapeHtml(newLoc)}</span>` +
        `<span class="move-summary-pill${moveMeta.unchanged ? " is-unchanged" : " is-edited"}">${escapeHtml(summaryText)}</span>` +
        `</div>` +
        `</div>`
      );
    }
    return (
      `<div class="unified-move-banner">` +
      `<span class="move-side-pill is-base">Base</span>` +
      `<span class="move-path${pathCls}" title="${escapeHtml(moveMeta.oldFile)}">${escapeHtml(moveMeta.oldFile)}</span>` +
      `<span class="move-lines${linesCls}">${escapeHtml(oldLoc)}</span>` +
      `<span class="move-arrow">→</span>` +
      `<span class="move-side-pill is-head">Head</span>` +
      `<span class="move-path${pathCls}" title="${escapeHtml(moveMeta.newFile)}">${escapeHtml(moveMeta.newFile)}</span>` +
      `<span class="move-lines${linesCls}">${escapeHtml(newLoc)}</span>` +
      `<span class="move-summary-pill${moveMeta.unchanged ? " is-unchanged" : " is-edited"}">${escapeHtml(summaryText)}</span>` +
      `</div>`
    );
  }

  function renderSplitLines(
    filePath,
    lines,
    linkMaps,
    hunkKey,
    allowPeeks = true,
    peeksByLine = null,
    peekDepth = 0,
    peekParentId = null,
    astContext = null,
    moveMeta = null,
  ) {
    const pairs = [];
    let i = 0;
    while (i < lines.length) {
      const cur = lines[i];
      if (cur.kind === "fold") {
        pairs.push({ fold: cur });
        i++;
        continue;
      }
      if (cur.kind === "context") {
        pairs.push({ left: cur, right: cur });
        i++;
        continue;
      }
      if (cur.kind === "del") {
        const dels = [];
        while (i < lines.length && lines[i].kind === "del")
          dels.push(lines[i++]);
        const adds = [];
        while (i < lines.length && lines[i].kind === "add")
          adds.push(lines[i++]);
        const maxLen = Math.max(dels.length, adds.length);
        for (let k = 0; k < maxLen; k++)
          pairs.push({ left: dels[k] || null, right: adds[k] || null });
        continue;
      }
      if (cur.kind === "add") {
        pairs.push({ left: null, right: cur });
        i++;
      }
    }
    const activePeeksByLine = allowPeeks
      ? peeksByLine || buildOpenPeeksByLine()
      : null;
    const parentId = peekParentId || state.selectedNodeId[state.lens] || null;

    const parts = [`<div class="split-grid">`];
    if (moveMeta) {
      parts.push(renderMoveHeaderHtml(moveMeta, true));
    }
    const useChunks =
      pairs.length > DIFF_CHUNK_THRESHOLD && state.openPeeks.size === 0;
    let inChunk = false;
    const hk = hunkKey || "";
    for (let pi = 0; pi < pairs.length; pi++) {
      if (useChunks && pi % DIFF_CHUNK_SIZE === 0) {
        if (inChunk) parts.push(`</div>`);
        parts.push(`<div class="diff-chunk">`);
        inChunk = true;
      }
      const p = pairs[pi];
      if (p.fold) {
        parts.push(renderFoldRow(p.fold));
        continue;
      }
      const l = p.left;
      const r = p.right;
      const lAstSpans = l
        ? astSpansForLine(
            astContext,
            l.kind,
            l.old_line,
            l.kind === "context" ? l.new_line : null,
          )
        : null;
      const rAstSpans = r
        ? astSpansForLine(astContext, r.kind, null, r.new_line)
        : null;
      const lAstCls =
        lAstSpans !== null
          ? lAstSpans.length === 0
            ? " is-ast-active is-ast-reformatted"
            : " is-ast-active"
          : "";
      const rAstCls =
        rAstSpans !== null
          ? rAstSpans.length === 0
            ? " is-ast-active is-ast-reformatted"
            : " is-ast-active"
          : "";
      const lCls = !l
        ? "kind-empty"
        : `${l.kind === "del" ? "kind-del" : "kind-ctx"}${l.highlight ? " is-symbol-highlight" : ""}${lAstCls}`;
      const rCls = !r
        ? "kind-empty"
        : `${r.kind === "add" ? "kind-add" : "kind-ctx"}${r.highlight ? " is-symbol-highlight" : ""}${rAstCls}`;
      const leftLineKey = l ? `${hk}:splitL:${l.old_line || 0}` : "";
      const rightLineKey = r ? `${hk}:splitR:${r.new_line || 0}` : "";
      const lCode = l
        ? renderCodeLineWithLinks(
            l.text || "",
            l.kind,
            l.old_line,
            l.kind === "context" ? l.new_line : null,
            linkMaps,
            leftLineKey,
            astContext,
            l._dedentOffset || 0,
          )
        : "";
      const rCode = r
        ? renderCodeLineWithLinks(
            r.text || "",
            r.kind,
            null,
            r.new_line,
            linkMaps,
            rightLineKey,
            astContext,
            r._dedentOffset || 0,
          )
        : "";
      const lCommentBtn =
        !isExploreMode() && l && l.old_line
          ? `<button type="button" class="line-comment-btn" data-comment-add="1" data-c-file="${escapeHtml(filePath)}" data-c-line="${l.old_line}" data-c-side="LEFT" data-c-code="${escapeHtml(l.text || "")}" title="Add draft comment on base L${l.old_line}">+</button>`
          : "";
      const rCommentBtn =
        !isExploreMode() && r && r.new_line
          ? `<button type="button" class="line-comment-btn" data-comment-add="1" data-c-file="${escapeHtml(filePath)}" data-c-line="${r.new_line}" data-c-side="RIGHT" data-c-code="${escapeHtml(r.text || "")}" title="Add draft comment on head L${r.new_line}">+</button>`
          : "";
      parts.push(
        `<div class="split-row"><div class="split-cell ${lCls}"${l && l.old_line ? ` data-old-line="${l.old_line}"` : ""}>${lCommentBtn}<span class="ln">${l && l.old_line ? l.old_line : ""}</span><span class="sign">${!l ? "" : l.kind === "del" ? "-" : " "}</span><span class="code-text">${lCode}</span></div><div class="split-cell ${rCls}"${r && r.new_line ? ` data-new-line="${r.new_line}"` : ""}>${rCommentBtn}<span class="ln">${r && r.new_line ? r.new_line : ""}</span><span class="sign">${!r ? "" : r.kind === "add" ? "+" : " "}</span><span class="code-text">${rCode}</span></div></div>`,
      );
      if (!isExploreMode()) {
        if (l && l.old_line)
          parts.push(renderInlineCommentsForLine(filePath, l.old_line, "LEFT"));
        if (r && r.new_line)
          parts.push(
            renderInlineCommentsForLine(filePath, r.new_line, "RIGHT"),
          );
      }

      if (activePeeksByLine !== null) {
        const leftMatches = leftLineKey
          ? activePeeksByLine.get(leftLineKey)
          : null;
        const rightMatches = rightLineKey
          ? activePeeksByLine.get(rightLineKey)
          : null;
        if (leftMatches || rightMatches) {
          const rowPeeks = [];
          const seenTargets = new Set();
          const pushMatches = (matches) => {
            if (!matches) return;
            for (let mi = 0; mi < matches.length; mi++) {
              const [pk, peek] = matches[mi];
              if (seenTargets.has(peek.targetId)) continue;
              seenTargets.add(peek.targetId);
              rowPeeks.push(
                renderInlinePeekCard(pk, peek, peekDepth, parentId),
              );
            }
          };
          pushMatches(leftMatches);
          pushMatches(rightMatches);
          if (rowPeeks.length > 0) {
            parts.push(
              `<div class="split-peek-full">${rowPeeks.join("")}</div>`,
            );
          }
        }
      }
    }
    if (inChunk) parts.push(`</div>`);
    parts.push(`</div>`);
    return parts.join("");
  }

  // ===== Place Strip & Internals Panel Builders (Shared by Reader & Graph Inspector Drawer) =====
  function renderPlaceStripHtml(node, lens, model) {
    if (!node) return "";
    const nodeById = model.nodeById;
    const incoming = (model.allIncoming.get(node.id) || []).slice(0, 6);
    const outgoing = (model.allOutgoing.get(node.id) || []).slice(0, 8);
    const explore = isExploreMode();

    let html = "";
    // Upstream chips
    if (incoming.length === 0) {
      html += `<span class="place-sep">root</span>`;
    } else {
      for (const e of incoming) {
        const src = nodeById.get(e.from);
        const label = src ? displayQualName(src) : e.from;
        const hops = e.bridge_hops || [];
        const poss = e.confidence === "possible";
        if (hops.length > 0) {
          const pk = `up:${e.from}->${node.id}`;
          const exp = state.expandedPlaceBridges.has(pk);
          html += `<button type="button" class="place-chip ${poss ? "edge-possible" : ""}" data-nav-node="${escapeHtml(lens)}|${escapeHtml(e.from)}" title="Jump to upstream ${escapeHtml(label)}">← ${escapeHtml(label)}</button>`;
          html += `<button type="button" class="place-chip is-bridge" data-toggle-place-bridge="${escapeHtml(pk)}">via ${hops.length} unchanged ${exp ? "▾" : "▸"}</button>`;
          if (exp) {
            for (const h of hops) {
              const hn = nodeById.get(h);
              html += `<button type="button" class="place-chip is-bridge" data-nav-node="${escapeHtml(lens)}|${escapeHtml(h)}">${escapeHtml(hn ? displayQualName(hn) : h)}</button>`;
            }
          }
        } else {
          const eCls =
            !explore && edgeStatus(e) === "removed"
              ? "edge-removed"
              : !explore && edgeStatus(e) === "added"
                ? "edge-added"
                : poss
                  ? "edge-possible"
                  : "";
          html += `<button type="button" class="place-chip ${eCls}" data-nav-node="${escapeHtml(lens)}|${escapeHtml(e.from)}" title="Jump to upstream ${escapeHtml(label)}">← ${escapeHtml(label)}</button>`;
        }
      }
    }

    html += `<span class="place-sep">▸</span>`;
    html += `<span class="place-chip is-current">● ${escapeHtml(displayQualName(node))}</span>`;

    // Downstream chips
    if (outgoing.length > 0) {
      html += `<span class="place-sep">▸</span>`;
      for (const e of outgoing) {
        const dst = nodeById.get(e.to);
        const label = dst ? displayQualName(dst) : e.to;
        const st = edgeStatus(e);
        const poss = e.confidence === "possible";
        const glyph = explore
          ? "•"
          : st === "removed"
            ? "−"
            : st === "added"
              ? "+"
              : poss
                ? "?"
                : "•";
        const eCls = explore
          ? ""
          : st === "removed"
            ? "edge-removed"
            : st === "added"
              ? "edge-added"
              : poss
                ? "edge-possible"
                : "";
        html += `<button type="button" class="place-chip ${eCls}" data-nav-node="${escapeHtml(lens)}|${escapeHtml(e.to)}" title="Jump to downstream ${escapeHtml(label)}">${glyph} ${escapeHtml(label)}</button>`;
      }
    }

    // 1-click cross-axis jump between Control Flow and Structure
    if (lens === "flow") {
      const ownerType = findOwnerTypeForFunction(node);
      if (ownerType) {
        html += `<button type="button" class="place-chip place-cross-axis" data-nav-node="structure|${escapeHtml(ownerType.id)}" title="Jump to owner type in Structure">Owner Type ↗</button>`;
      }
    } else if (lens === "structure") {
      const methods = findMethodsForType(node);
      if (methods.length > 0) {
        html += `<button type="button" class="place-chip place-cross-axis" data-nav-node="flow|${escapeHtml(methods[0].id)}" title="Jump to methods in Control Flow">Methods (${methods.length}) ↗</button>`;
      }
    }

    return html;
  }

  function buildFunctionInternalCalls(node, model) {
    if (Array.isArray(node.internal_calls) && node.internal_calls.length > 0) {
      return node.internal_calls
        .slice()
        .sort(
          (a, b) => (a.line || a.old_line || 0) - (b.line || b.old_line || 0),
        );
    }
    // Graceful fallback synthesized from outgoing edges + unresolved_calls
    const items = [];
    const nodeById = model.nodeById;
    for (const e of model.allOutgoing.get(node.id) || []) {
      const dst = nodeById.get(e.to);
      const tName = dst ? displayQualName(dst) : e.to;
      const st = edgeStatus(e);
      const lines =
        e.call_lines && e.call_lines.length > 0
          ? e.call_lines
          : e.old_call_lines || [0];
      for (const ln of lines) {
        items.push({
          line: st === "removed" ? 0 : ln,
          old_line: st === "removed" ? ln : 0,
          target_id: e.to,
          target_name: tName,
          dispatch: e.dispatch || "direct",
          status: st,
          confidence: e.confidence || "certain",
          reason: e.reason || null,
        });
      }
    }
    for (const u of node.unresolved_calls || []) {
      items.push({
        line: u.line || 0,
        old_line: 0,
        target_id: null,
        target_name: u.expression || "unresolved",
        dispatch: "unresolved",
        status: "unresolved",
        confidence: "possible",
        reason: u.reason || "unresolved",
      });
    }
    items.sort(
      (a, b) => (a.line || a.old_line || 0) - (b.line || b.old_line || 0),
    );
    return items;
  }

  function renderInternalsPanelHtml(node, lens, model, isOpen, toggleAttr) {
    if (!node) return "";
    const explore = isExploreMode();

    if (lens === "flow") {
      const calls = buildFunctionInternalCalls(node, model);
      const remN = calls.filter((c) => c.status === "removed").length;
      const addN = calls.filter((c) => c.status === "added").length;
      const presN = calls.filter((c) => c.status === "preserved").length;
      const unresN = calls.filter((c) => c.status === "unresolved").length;

      const parts = [];
      if (!explore && remN) parts.push(`−${remN}`);
      if (!explore && addN) parts.push(`+${addN}`);
      if (presN) parts.push(`•${presN}`);
      if (unresN) parts.push(`?${unresN}`);
      const detail = parts.length > 0 ? ` (${parts.join(" ")})` : "";
      const summary = `Internals ${isOpen ? "▾" : "▸"} · ${calls.length} ${calls.length === 1 ? "call" : "calls"}${detail}`;

      let html = `<button type="button" class="internals-summary-bar" ${toggleAttr} aria-expanded="${isOpen}"><span>${escapeHtml(summary)}</span><span class="kbd-hint" style="margin-left:auto">i</span></button>`;
      if (isOpen) {
        html += `<div class="internals-body">`;
        if (calls.length === 0) {
          html += `<div style="color:var(--text-tertiary);font-size:11px">No internal calls recorded.</div>`;
        } else {
          for (const c of calls) {
            const ln = c.line || c.old_line || 0;
            const st = c.status || "preserved";
            const glyph =
              st === "unresolved"
                ? "?"
                : explore
                  ? "•"
                  : st === "removed"
                    ? "−"
                    : st === "added"
                      ? "+"
                      : "•";
            const gCls =
              st === "removed"
                ? "glyph-removed"
                : st === "added"
                  ? "glyph-added"
                  : st === "unresolved"
                    ? "glyph-scc"
                    : "glyph-unchanged";
            const rCls =
              st === "removed"
                ? "st-removed"
                : st === "added"
                  ? "st-added"
                  : "";
            const lineAttr = ln > 0 ? `data-scroll-line="${ln}"` : "";
            const targetAttr = c.target_id
              ? `data-internal-target="flow|${escapeHtml(c.target_id)}"`
              : "";
            const targetNode =
              c.target_id && model && model.nodeById
                ? model.nodeById.get(c.target_id)
                : null;
            const rawTarget = String(c.target_name || c.target_id || "");
            const cleanTarget = targetNode
              ? displayQualName(targetNode)
              : rawTarget
                  .replace(/^scc::/, "")
                  .split("::")
                  .pop() || rawTarget;
            html += `<button type="button" class="internal-row ${rCls}" ${lineAttr} ${targetAttr} title="${escapeHtml(rawTarget)}">
              <span class="internal-line">${ln > 0 ? `L${ln}` : "—"}</span>
              <span class="status-glyph ${gCls}">${glyph}</span>
              <span class="internal-target">${escapeHtml(cleanTarget)}</span>
              <span class="internal-meta">${escapeHtml(c.reason || c.dispatch || "")}</span>
            </button>`;
          }
        }
        html += `</div>`;
      }
      return html;
    }

    // Structure (Types / Schemas): Hierarchy + Fields + Methods
    const edgesOut = model.allOutgoing.get(node.id) || [];
    const fields = Array.isArray(node.internal_fields)
      ? node.internal_fields
      : [];
    const methods = findMethodsForType(node);
    const counts = [];
    if (edgesOut.length > 0) counts.push(`${edgesOut.length} relations`);
    if (fields.length > 0) counts.push(`${fields.length} fields`);
    if (methods.length > 0) counts.push(`${methods.length} methods`);
    const summary = `Internals ${isOpen ? "▾" : "▸"} · ${counts.length > 0 ? counts.join(", ") : "no members"}`;

    let html = `<button type="button" class="internals-summary-bar" ${toggleAttr} aria-expanded="${isOpen}"><span>${escapeHtml(summary)}</span><span class="kbd-hint" style="margin-left:auto">i</span></button>`;
    if (isOpen) {
      html += `<div class="internals-body">`;
      if (edgesOut.length > 0) {
        html += `<div class="internals-group-title">Hierarchy &amp; References</div>`;
        for (const e of edgesOut) {
          const dst = model.nodeById.get(e.to);
          const st = edgeStatus(e);
          const glyph = explore
            ? "•"
            : st === "removed"
              ? "−"
              : st === "added"
                ? "+"
                : "•";
          const gCls =
            st === "removed"
              ? "glyph-removed"
              : st === "added"
                ? "glyph-added"
                : "glyph-unchanged";
          html += `<button type="button" class="internal-row st-${escapeHtml(st)}" data-nav-node="structure|${escapeHtml(e.to)}">
            <span class="status-glyph ${gCls}">${glyph}</span>
            <span class="internal-target">${escapeHtml(dst ? displayQualName(dst) : e.to)}</span>
            <span class="internal-meta">${escapeHtml(e.dispatch || "ref")}</span>
          </button>`;
        }
      }
      if (fields.length > 0) {
        html += `<div class="internals-group-title">Fields</div>`;
        for (const f of fields) {
          const st = f.status || "preserved";
          const glyph = explore
            ? "•"
            : st === "removed"
              ? "−"
              : st === "added"
                ? "+"
                : "•";
          const gCls =
            st === "removed"
              ? "glyph-removed"
              : st === "added"
                ? "glyph-added"
                : "glyph-unchanged";
          const ln = f.line || f.old_line || 0;
          html += `<button type="button" class="internal-row st-${escapeHtml(st)}" ${ln > 0 ? `data-scroll-line="${ln}"` : ""}>
            <span class="internal-line">${ln > 0 ? `L${ln}` : "—"}</span>
            <span class="status-glyph ${gCls}">${glyph}</span>
            <span class="internal-target">${escapeHtml(f.name)}${f.type_name ? `: ${escapeHtml(f.type_name)}` : ""}</span>
            <span class="internal-meta">${escapeHtml(f.kind || "field")}</span>
          </button>`;
        }
      }
      if (methods.length > 0) {
        html += `<div class="internals-group-title">Methods</div>`;
        for (const m of methods) {
          const g = statusGlyphInfo(m, null);
          html += `<button type="button" class="internal-row st-${escapeHtml(m.status || "modified")}" data-nav-node="flow|${escapeHtml(m.id)}">
            <span class="internal-line">${m.start_line ? `L${m.start_line}` : "—"}</span>
            <span class="status-glyph ${g.cls}">${g.glyph}</span>
            <span class="internal-target">${escapeHtml(m.name)}</span>
            <span class="internal-meta">Control Flow ↗</span>
          </button>`;
        }
      }
      if (
        edgesOut.length === 0 &&
        fields.length === 0 &&
        methods.length === 0
      ) {
        html += `<div style="color:var(--text-tertiary);font-size:11px">No structured members recorded.</div>`;
      }
      html += `</div>`;
    }
    return html;
  }

  // ===== Render Top Bar & Filters Popover =====
  function renderTopBar(flowModel, structModel, activeModel) {
    const src = DATA.source || {};
    const titleEl = document.getElementById("source-title");
    const subEl = document.getElementById("source-subtitle");
    const explore = isExploreMode();
    const isHome = state.displayMode === "home";
    const isOverview = state.displayMode === "overview";

    const homeBtn = document.getElementById("home-btn");
    if (homeBtn) {
      homeBtn.classList.toggle("is-hidden", !state.queueEnabled || isHome);
    }

    const overviewBtn = document.getElementById("mode-overview");
    if (overviewBtn) {
      overviewBtn.classList.toggle("is-hidden", explore || isHome);
    }

    if (isHome) {
      titleEl.textContent = "uh";
      subEl.textContent = "Review Queue";
    } else if (explore) {
      titleEl.textContent = src.repo || "Codebase";
      subEl.innerHTML = `<span class="mode-badge">Explore</span>${escapeHtml(src.title || "")}`;
    } else if (src.kind === "github_pr") {
      titleEl.textContent = `${src.repo || "PR"} #${src.pr_number || ""}`;
      const conflictHtml = src.has_conflict
        ? ` <span class="code-conflict-strip">Merge conflict</span>`
        : "";
      subEl.innerHTML = `${escapeHtml(`${src.base_ref || "base"} ← ${src.head_ref || "head"}`)}${conflictHtml}`;
    } else if (src.kind === "github_commit") {
      const shortSha = src.head_sha ? src.head_sha.slice(0, 7) : "";
      titleEl.textContent = shortSha
        ? `${src.repo || "Commit"} @ ${shortSha}`
        : src.repo || "Commit";
      subEl.textContent = src.title || "";
    } else {
      titleEl.textContent = src.repo || "Repository";
      const refText =
        src.base_ref && src.head_ref
          ? `${src.base_ref} ← ${src.head_ref}`
          : src.base_ref || src.title || "";
      const conflictCount = (src.conflicts || []).length;
      const conflictHtml =
        src.has_conflict || conflictCount > 0
          ? ` <span class="code-conflict-strip">Merge conflict${conflictCount > 0 ? ` (${conflictCount})` : ""}</span>`
          : "";
      subEl.innerHTML = `${escapeHtml(refText)}${conflictHtml}`;
    }

    document.documentElement.setAttribute("data-theme", state.theme);
    document.getElementById("theme-icon").textContent =
      state.theme === "dark" ? "☀" : "☾";

    const railBtn = document.getElementById("rail-toggle-btn");
    railBtn.classList.toggle("is-hidden", isHome || isOverview);
    railBtn.classList.toggle("is-on", state.showLeftRail);
    railBtn.setAttribute("aria-pressed", String(state.showLeftRail));

    const lensSwitch = document.getElementById("lens-switch");
    if (lensSwitch)
      lensSwitch.classList.toggle("is-hidden", isHome || isOverview);
    const dispSwitch = document.getElementById("display-mode-switch");
    if (dispSwitch) dispSwitch.classList.toggle("is-hidden", isHome);

    document.getElementById("count-flow").textContent = String(
      flowModel.reviewableIds.length,
    );
    document.getElementById("count-structure").textContent = String(
      structModel.reviewableIds.length,
    );
    document.getElementById("count-files").textContent = String(
      filterFiles().length,
    );

    document.querySelectorAll("#lens-switch .seg-btn").forEach((btn) => {
      const on = btn.dataset.lens === state.lens;
      btn.classList.toggle("is-active", on);
      btn.setAttribute("aria-selected", String(on));
    });

    const modeClassicBtn = document.getElementById("mode-classic");
    if (modeClassicBtn) {
      modeClassicBtn.classList.toggle("is-hidden", explore || isHome);
    }
    const modeSimpleBtn = document.getElementById("mode-simple");
    if (modeSimpleBtn) {
      modeSimpleBtn.classList.toggle("is-hidden", DATA.mode !== "diff");
    }
    const lensSwitchEl = document.getElementById("lens-switch");
    if (lensSwitchEl && state.displayMode === "classic") {
      lensSwitchEl.classList.add("is-hidden");
    }

    document
      .querySelectorAll("#display-mode-switch .seg-btn")
      .forEach((btn) => {
        const on = btn.dataset.display === state.displayMode;
        btn.classList.toggle("is-active", on);
        btn.setAttribute("aria-pressed", String(on));
      });

    // Filters button badge
    const activeFilters =
      (state.scope !== "both" ? 1 : 0) +
      (state.certainOnly ? 1 : 0) +
      (state.hideViewed ? 1 : 0) +
      (!state.collapseBridges ? 1 : 0) +
      (state.selectedLangs.size > 0 ? 1 : 0);
    const fBtn = document.getElementById("filters-btn");
    const fWrap = document.getElementById("filters-wrap");
    const cmdkBtn = document.getElementById("cmdk-btn");
    if (fWrap) fWrap.classList.toggle("is-hidden", isHome || isOverview);
    if (cmdkBtn) cmdkBtn.classList.toggle("is-hidden", isHome);
    fBtn.classList.toggle("is-on", activeFilters > 0 || state.filtersOpen);
    fBtn.setAttribute("aria-expanded", String(state.filtersOpen));
    document.getElementById("filters-btn-label").textContent =
      activeFilters > 0 ? `Filters (${activeFilters}) ▾` : "Filters ▾";
    renderFiltersPopover();

    // Diff-only review controls (hidden in Explore, Home, and Overview modes)
    const hideDiffCtrls = explore || isHome || isOverview;
    const progEl = document.getElementById("progress-badge");
    const commentsBtn = document.getElementById("comments-btn");
    const nextBtn = document.getElementById("next-unreviewed-btn");
    const lgBtn = document.getElementById("looks-good-btn");
    progEl.classList.toggle("is-hidden", hideDiffCtrls);
    if (commentsBtn) {
      commentsBtn.classList.toggle("is-hidden", explore || isHome);
      commentsBtn.textContent = `Comments (${state.draftComments.length})`;
      commentsBtn.classList.toggle(
        "is-on",
        state.draftComments.length > 0 || state.commentsOpen,
      );
    }
    nextBtn.classList.toggle("is-hidden", hideDiffCtrls);
    lgBtn.classList.toggle("is-hidden", hideDiffCtrls);
    // Group dividers only make sense next to the group they separate.
    const sepReview = document.getElementById("top-sep-review");
    const sepTools = document.getElementById("top-sep-tools");
    if (sepReview) sepReview.classList.toggle("is-hidden", hideDiffCtrls);
    if (sepTools) sepTools.classList.toggle("is-hidden", isHome);

    if (!hideDiffCtrls) {
      updateTopBarProgress(activeModel);
    }
  }

  function updateTopBarProgress(activeModel) {
    if (isExploreMode()) return;
    const progEl = document.getElementById("progress-badge");
    const lgBtn = document.getElementById("looks-good-btn");
    if (!progEl || !lgBtn) return;
    const prog = currentProgress(activeModel);
    const complete = prog.total > 0 && prog.done === prog.total;
    progEl.textContent = `${prog.done}/${prog.total}`;
    progEl.classList.toggle("is-complete", complete);
    lgBtn.classList.toggle("is-complete", complete);
    lgBtn.textContent = complete ? "✓ Looks good" : "Looks good";
    lgBtn.setAttribute("aria-pressed", String(complete));
    lgBtn.disabled = prog.total === 0;
  }

  function renderFiltersPopover() {
    const pop = document.getElementById("filters-popover");
    pop.classList.toggle("is-hidden", !state.filtersOpen);
    if (!state.filtersOpen) return;

    const explore = isExploreMode();
    const langCounts = computeLanguageCounts();
    const sortedLangs = Array.from(langCounts.entries()).sort(
      (a, b) => b[1] - a[1] || a[0].localeCompare(b[0]),
    );
    // Hide Languages section completely when only 1 language exists!
    const showLangs = sortedLangs.length > 1 || state.selectedLangs.size > 0;

    let html = `
      <div>
        <div class="filter-section-title">Scope</div>
        <div class="segmented-control" role="group" aria-label="Scope filter" style="width:100%">
          <button type="button" class="seg-btn ${state.scope === "both" ? "is-active" : ""}" data-scope="both" style="flex:1;justify-content:center">Both</button>
          <button type="button" class="seg-btn ${state.scope === "impl" ? "is-active" : ""}" data-scope="impl" style="flex:1;justify-content:center">Impl</button>
          <button type="button" class="seg-btn ${state.scope === "test" ? "is-active" : ""}" data-scope="test" style="flex:1;justify-content:center">Test</button>
        </div>
      </div>
      <div>
        <div class="filter-section-title">Display</div>
        <label class="filter-check-row"><input type="checkbox" id="flt-certain" ${state.certainOnly ? "checked" : ""} /><span>Certain edges only</span></label>
        ${explore ? "" : `<label class="filter-check-row"><input type="checkbox" id="flt-hide-viewed" ${state.hideViewed ? "checked" : ""} /><span>Hide viewed</span></label>`}
        ${explore ? "" : `<label class="filter-check-row"><input type="checkbox" id="flt-collapse-bridges" ${state.collapseBridges ? "checked" : ""} /><span>Collapse bridges</span></label>`}
        <label class="filter-check-row"><input type="checkbox" id="flt-expand-peeks" ${state.expandPeeksInline ? "checked" : ""} /><span>Expand peeks inline</span></label>
      </div>
    `;

    if (showLangs) {
      html += `<div id="filter-lang-section"><div class="filter-section-title">Languages</div><div class="filter-lang-list">`;
      for (const [lang, count] of sortedLangs) {
        const checked = state.selectedLangs.has(lang);
        html += `<label class="filter-check-row"><input type="checkbox" data-lang-check="${escapeHtml(lang)}" ${checked ? "checked" : ""} /><span>${escapeHtml(langDisplay(lang))}</span><span class="filter-lang-count">${count}</span></label>`;
      }
      html += `</div></div>`;
    }

    const dirty =
      state.scope !== "both" ||
      state.certainOnly ||
      state.hideViewed ||
      !state.collapseBridges ||
      state.selectedLangs.size > 0;
    if (dirty) {
      html += `<button type="button" class="link-btn" id="reset-filters-btn">Reset all filters</button>`;
    }

    pop.innerHTML = html;
  }

  // ===== Render Slim 232px Focus Rail (Virtualized for > 150 rows) =====
  const RAIL_VSCROLL_THRESHOLD = 150;
  const RAIL_ROW_H = 24;
  const RAIL_OVERSCAN = 20;

  const railVirtual = {
    active: false,
    model: null,
    flatRows: [],
    selectableIndices: [],
    posByFlatIdx: new Map(),
    firstIndexByNodeId: new Map(),
    selectedFlatIdx: -1,
    lastStart: -1,
    lastEnd: -1,
    rafId: 0,
    scrollBound: false,
    listEl: null,
    spacerEl: null,
    sliceEl: null,
  };

  function isRailRowPathLooked(r, model) {
    const isTestRow = Boolean(r.isTestRow);
    const inheritsGlobal = isTestRow ? Boolean(r.node.is_test) : true;
    return (
      state.lookedPaths.has(r.pathKey) ||
      (inheritsGlobal && isNodeLooked(r.nodeId))
    );
  }

  function renderDagRowHtml(r, model, explore, flatIdx) {
    const flatAttr =
      typeof flatIdx === "number" ? ` data-flat-idx="${flatIdx}"` : "";
    if (r.kind === "bridge-pill") {
      const arrow = r.expanded ? "▾" : "▸";
      const label = `${r.hops.length} unchanged ${arrow}`;
      let ind = "";
      if (r.depth > 0) {
        ind = `<span class="rail-indent" aria-hidden="true">${'<span class="rail-indent-step"></span>'.repeat(Math.min(r.depth, 10))}</span>`;
      }
      return `<div class="rail-row is-bridge-pill" data-toggle-rail-bridge="${escapeHtml(r.bridgeKey)}" title="Click to ${r.expanded ? "collapse" : "expand"} intermediate unchanged hops">
        ${ind}<span class="rail-chevron-spacer"></span><span class="status-glyph glyph-bridge">↳</span><span class="rail-name">[${escapeHtml(label)}]</span>
      </div>`;
    }

    if (r.kind === "bridge-hop") {
      const sel = state.selectedNodeId[state.lens] === r.nodeId;
      const { owner, shortName } = ownerSplit(
        r.node.qualified_name || "",
        r.node.name || "",
      );
      let ind = "";
      if (r.depth > 0) {
        ind = `<span class="rail-indent" aria-hidden="true">${'<span class="rail-indent-step"></span>'.repeat(Math.min(r.depth, 10))}</span>`;
      }
      return `<div class="rail-row is-bridge-hop ${sel ? "is-selected" : ""}" role="option" aria-selected="${sel}" data-select-node="${escapeHtml(r.nodeId)}"${flatAttr}>
        ${ind}<span class="rail-chevron-spacer"></span><span class="status-glyph glyph-bridge">↳</span><span class="rail-name" title="${escapeHtml(displayQualName(r.node))}">${owner ? `<span class="owner-prefix">${escapeHtml(owner)}</span>` : ""}${escapeHtml(shortName)}</span>
      </div>`;
    }

    // Regular node row
    const isTestRow = Boolean(r.isTestRow);
    const bucketMap = isTestRow
      ? model.testOccurrences
      : model.sourceOccurrences;
    const paths = (bucketMap && bucketMap.get(r.nodeId)) || [r.pathKey];
    const totalPaths = paths.length;
    const inheritsGlobal = isTestRow ? Boolean(r.node.is_test) : true;
    const isPkLooked = (pk) =>
      state.lookedPaths.has(pk) || (inheritsGlobal && isNodeLooked(r.nodeId));
    const donePaths = paths.filter(isPkLooked).length;
    const pathLooked = !explore && isPkLooked(r.pathKey);
    const looked = !explore && donePaths === totalPaths;
    if (!explore && state.hideViewed && pathLooked) return "";
    const sel = state.selectedNodeId[state.lens] === r.nodeId;
    const isRemovedNode = r.node.status === "removed";
    const isMovedNode = !explore && r.node.status === "moved";
    const isUnchangedNode =
      !explore &&
      !isMovedNode &&
      (r.node.status === "unchanged" || !r.node.changed);
    const isPossible = !!(r.viaEdge && r.viaEdge.confidence === "possible");
    const isFnRef = !!(r.viaEdge && r.viaEdge.dispatch === "function_ref");
    const g = statusGlyphInfo(r.node, r.viaEdge);
    const { owner, shortName } = ownerSplit(
      r.node.qualified_name || "",
      r.node.name || "",
    );
    const overloadLine =
      String(r.node.id || "").includes("#") && r.node.start_line > 0
        ? ` :${r.node.start_line}`
        : "";
    const collapsed = state.collapsedBranches.has(r.key);

    let ind = "";
    if (r.depth > 0) {
      ind = `<span class="rail-indent" aria-hidden="true">${'<span class="rail-indent-step"></span>'.repeat(Math.min(r.depth, 10))}</span>`;
    }
    const chev = r.hasKids
      ? `<button type="button" class="rail-chevron" data-toggle-branch="${escapeHtml(r.key)}" aria-expanded="${!collapsed}">${chevronSvg(collapsed)}</button>`
      : `<span class="rail-chevron-spacer"></span>`;

    const rowCls = [
      "rail-row",
      sel ? "is-selected" : "",
      pathLooked ? "is-looked" : "",
      isTestRow ? "is-test-row" : "",
      isRemovedNode ? "is-removed" : "",
      isMovedNode ? "is-moved" : "",
      isUnchangedNode ? "is-bridge-hop" : "",
      isPossible ? "is-possible" : "",
    ]
      .filter(Boolean)
      .join(" ");

    const pathCountHtml =
      !explore && !isMovedNode && totalPaths > 1
        ? `<span class="rail-path-count ${isTestRow ? "is-test" : ""} ${looked ? "is-done" : donePaths > 0 ? "is-partial" : ""}" title="${donePaths} of ${totalPaths} ${isTestRow ? "test" : "source"} paths to ${escapeHtml(shortName)} reviewed">${donePaths}/${totalPaths}</span>`
        : "";
    const checkDot =
      explore || isMovedNode
        ? ""
        : `<button type="button" class="rail-check-dot ${isTestRow ? "is-test" : ""} ${pathLooked ? "is-looked" : ""}" data-toggle-node-looked="${escapeHtml(r.nodeId)}" data-toggle-path-key="${escapeHtml(r.pathKey)}" data-toggle-bucket="${isTestRow ? "test" : "source"}" aria-label="Mark path looked" title="${totalPaths > 1 ? `Mark this ${isTestRow ? "test" : "source"} path looked (${donePaths}/${totalPaths})` : "Mark looked"}">${pathLooked ? "✓" : ""}</button>`;
    const refBadgeHtml = isFnRef
      ? `<span class="rail-ref-badge" title="Referenced as function value, callback, or vtable entry">ref</span>`
      : "";
    const rowTitle = isMovedNode
      ? `${displayQualName(r.node)} (${formatMoveLocation(r.node)})`
      : `${displayQualName(r.node)}${isFnRef ? " (function ref)" : ""}${isUnchangedNode ? " (unchanged)" : ""}`;

    return `<div class="${rowCls}" role="option" aria-selected="${sel}" data-select-node="${escapeHtml(r.nodeId)}"${flatAttr} title="${escapeHtml(rowTitle)}">
      ${ind}${chev}<span class="status-glyph ${g.cls}">${g.glyph}</span>
      <span class="rail-name">${owner ? `<span class="owner-prefix">${escapeHtml(owner)}</span>` : ""}${escapeHtml(shortName)}${overloadLine ? `<span class="owner-prefix">${overloadLine}</span>` : ""}</span>
      ${refBadgeHtml}${pathCountHtml}${checkDot}
    </div>`;
  }

  function renderFlatRailItemHtml(item, model, explore, flatIdx) {
    if (item.type === "section") {
      return `<button type="button" class="rail-group-btn" data-toggle-section="${item.section}" aria-expanded="${item.open}"><span>${item.open ? "▾" : "▸"}</span><span>${item.label}</span><span class="rail-group-count">${item.count}</span></button>`;
    }
    return renderDagRowHtml(item.row, model, explore, flatIdx);
  }

  function ensureRailScrollBound(listEl) {
    if (railVirtual.scrollBound || !listEl) return;
    railVirtual.scrollBound = true;
    listEl.addEventListener(
      "scroll",
      () => {
        if (!railVirtual.active) return;
        if (railVirtual.rafId) return;
        railVirtual.rafId = requestAnimationFrame(() => {
          railVirtual.rafId = 0;
          paintVirtualRailSlice(false);
        });
      },
      { passive: true },
    );
  }

  function paintVirtualRailSlice(force) {
    if (!railVirtual.active || !railVirtual.model) return;
    const listEl = railVirtual.listEl || document.getElementById("rail-list");
    if (!listEl) return;
    const sliceEl =
      railVirtual.sliceEl || listEl.querySelector(".rail-vscroll-slice");
    if (!sliceEl) return;

    const total = railVirtual.flatRows.length;
    const scrollTop = listEl.scrollTop;
    const viewH = listEl.clientHeight || 600;
    const startIdx = Math.max(
      0,
      Math.floor(scrollTop / RAIL_ROW_H) - RAIL_OVERSCAN,
    );
    const endIdx = Math.min(
      total,
      Math.ceil((scrollTop + viewH) / RAIL_ROW_H) + RAIL_OVERSCAN,
    );

    if (
      !force &&
      startIdx === railVirtual.lastStart &&
      endIdx === railVirtual.lastEnd
    ) {
      return;
    }
    railVirtual.lastStart = startIdx;
    railVirtual.lastEnd = endIdx;

    const explore = isExploreMode();
    const parts = [];
    for (let i = startIdx; i < endIdx; i++) {
      parts.push(
        renderFlatRailItemHtml(
          railVirtual.flatRows[i],
          railVirtual.model,
          explore,
          i,
        ),
      );
    }
    sliceEl.style.transform = `translate3d(0, ${startIdx * RAIL_ROW_H}px, 0)`;
    sliceEl.innerHTML = parts.join("");
  }

  function scrollSelectedRailRowIntoView(nodeId, flatIdx) {
    const listEl = document.getElementById("rail-list");
    if (!listEl || !nodeId) return;
    if (railVirtual.active) {
      const idx =
        typeof flatIdx === "number" && flatIdx >= 0
          ? flatIdx
          : railVirtual.firstIndexByNodeId.get(nodeId);
      if (idx === undefined) return;
      const itemTop = idx * RAIL_ROW_H;
      const itemBottom = itemTop + RAIL_ROW_H;
      const viewTop = listEl.scrollTop;
      const viewH = listEl.clientHeight || 600;
      const viewBottom = viewTop + viewH;
      let nextScroll = viewTop;
      if (itemTop < viewTop) {
        nextScroll = Math.max(0, itemTop - RAIL_ROW_H);
      } else if (itemBottom > viewBottom) {
        nextScroll = Math.max(0, itemBottom - viewH + RAIL_ROW_H);
      }
      if (nextScroll !== viewTop) {
        listEl.scrollTop = nextScroll;
        paintVirtualRailSlice(true);
      }
      return;
    }
    const selEl = listEl.querySelector(
      `[data-select-node="${cssEscapeAttr(nodeId)}"]`,
    );
    if (selEl && typeof selEl.scrollIntoView === "function") {
      selEl.scrollIntoView({ block: "nearest" });
    }
  }

  function updateRailSelectionInPlace(nodeId) {
    const scopeEl =
      (railVirtual.active && railVirtual.sliceEl) ||
      document.getElementById("rail-list");
    if (!scopeEl) return;
    const prevSelected = scopeEl.querySelectorAll(".rail-row.is-selected");
    for (let i = 0; i < prevSelected.length; i++) {
      prevSelected[i].classList.remove("is-selected");
      prevSelected[i].setAttribute("aria-selected", "false");
    }
    if (nodeId) {
      const nextSelected = scopeEl.querySelectorAll(
        `[data-select-node="${cssEscapeAttr(nodeId)}"]`,
      );
      for (let i = 0; i < nextSelected.length; i++) {
        nextSelected[i].classList.add("is-selected");
        nextSelected[i].setAttribute("aria-selected", "true");
      }
    }
  }

  function updateFileRailSelectionInPlace(filePath, symbolId) {
    const listEl = document.getElementById("rail-list");
    if (!listEl) return;
    const prevSelected = listEl.querySelectorAll(".rail-row.is-selected");
    for (let i = 0; i < prevSelected.length; i++) {
      prevSelected[i].classList.remove("is-selected");
      prevSelected[i].setAttribute("aria-selected", "false");
    }
    if (!filePath) return;
    const sel = symbolId
      ? `[data-select-file-symbol="${cssEscapeAttr(`${filePath}|${symbolId}`)}"]`
      : `[data-select-file="${cssEscapeAttr(filePath)}"]`;
    const nextEl = listEl.querySelector(sel);
    if (nextEl) {
      nextEl.classList.add("is-selected");
      nextEl.setAttribute("aria-selected", "true");
    }
  }

  function captureScrollAnchor(el, selector) {
    if (!el || !selector || typeof el.getBoundingClientRect !== "function")
      return null;
    const scroller =
      state.displayMode === "graph"
        ? document.getElementById("graph-inspector-drawer") &&
          document
            .getElementById("graph-inspector-drawer")
            .querySelector(".diff-viewport")
        : document.getElementById("reader-pane");
    if (!scroller || typeof scroller.getBoundingClientRect !== "function")
      return null;
    return {
      selector,
      beforeOffset:
        el.getBoundingClientRect().top - scroller.getBoundingClientRect().top,
    };
  }

  function scrollElementIntoReader(targetEl) {
    if (!targetEl) return;
    const reader = document.getElementById("reader-pane");
    if (
      reader &&
      typeof reader.getBoundingClientRect === "function" &&
      typeof targetEl.getBoundingClientRect === "function" &&
      reader.clientHeight > 0
    ) {
      const fgPanel = document.getElementById("file-graph-panel");
      const fgHeight =
        fgPanel && !fgPanel.classList.contains("is-hidden")
          ? fgPanel.clientHeight || 224
          : 0;
      const topChrome = 30 + fgHeight;
      const availH = Math.max(120, reader.clientHeight - topChrome);
      const desiredOffset =
        state.scrollAlign === "top"
          ? topChrome + Math.max(14, Math.round(availH * 0.12))
          : topChrome + Math.round(availH * 0.42);
      const delta =
        targetEl.getBoundingClientRect().top -
        reader.getBoundingClientRect().top -
        desiredOffset;
      reader.scrollTop = Math.max(0, reader.scrollTop + delta);
      return;
    }
    if (typeof targetEl.scrollIntoView === "function") {
      targetEl.scrollIntoView({
        block: state.scrollAlign === "top" ? "start" : "center",
      });
    }
  }

  function alignFirstChangedHunkInReader() {
    if (
      isExploreMode() ||
      state.displayMode === "graph" ||
      state.lens === "files"
    )
      return;
    const reader = document.getElementById("reader-pane");
    const diffVp = document.getElementById("diff-viewport");
    if (!reader || !diffVp || typeof diffVp.querySelector !== "function")
      return;
    const firstChanged = diffVp.querySelector(
      ".diff-line.kind-add, .diff-line.kind-del",
    );
    if (
      !firstChanged ||
      typeof firstChanged.getBoundingClientRect !== "function" ||
      typeof reader.getBoundingClientRect !== "function"
    ) {
      return;
    }
    const relTop =
      firstChanged.getBoundingClientRect().top -
      reader.getBoundingClientRect().top;
    const viewH = reader.clientHeight || 600;
    if (relTop < 38 || relTop > viewH * 0.68) {
      scrollElementIntoReader(firstChanged);
    }
  }

  function renderReaderOnly(preserveScroll = false, anchorOpts = null) {
    if (state.displayMode === "simple") {
      simpleRefreshMain();
      return;
    }
    const activeModel = buildLensModel(
      state.lens === "structure" ? "structure" : "flow",
    );
    window.__UHDIFF_ACTIVE_MODEL = activeModel;

    const reader = document.getElementById("reader-pane");
    const classicEl = document.getElementById("classic-stage");
    const vp = document.getElementById("diff-viewport");
    const drawer = document.getElementById("graph-inspector-drawer");
    const drawerVpBefore =
      drawer && typeof drawer.querySelector === "function"
        ? drawer.querySelector(".diff-viewport")
        : null;
    const readerTop = preserveScroll && reader ? reader.scrollTop : 0;
    const classicTop = preserveScroll && classicEl ? classicEl.scrollTop : 0;
    const vpLeft = preserveScroll && vp ? vp.scrollLeft : 0;
    const drawerTop =
      preserveScroll && drawerVpBefore
        ? drawerVpBefore.scrollTop
        : preserveScroll && drawer
          ? drawer.scrollTop
          : 0;
    const drawerLeft =
      preserveScroll && drawerVpBefore ? drawerVpBefore.scrollLeft : 0;

    if (state.displayMode === "graph") {
      const gLens = activeGraphLens();
      const gModel = buildLensModel(gLens);
      renderGraphDrawer(gLens, gModel);
    } else if (state.displayMode === "classic") {
      renderClassicStage();
    } else {
      renderReaderPane(activeModel);
    }

    if (preserveScroll) {
      if (state.displayMode === "graph") {
        const drawerVpAfter =
          drawer && typeof drawer.querySelector === "function"
            ? drawer.querySelector(".diff-viewport")
            : null;
        if (drawerVpAfter) {
          drawerVpAfter.scrollTop = drawerTop;
          drawerVpAfter.scrollLeft = drawerLeft;
        } else if (drawer) {
          drawer.scrollTop = drawerTop;
        }
      } else if (state.displayMode === "classic") {
        if (classicEl) classicEl.scrollTop = classicTop;
      } else {
        if (reader) reader.scrollTop = readerTop;
        if (vp) vp.scrollLeft = vpLeft;
      }
      if (anchorOpts && anchorOpts.selector) {
        const scroller =
          state.displayMode === "graph"
            ? drawer && typeof drawer.querySelector === "function"
              ? drawer.querySelector(".diff-viewport")
              : null
            : state.displayMode === "classic"
              ? classicEl
              : reader;
        const anchorEl =
          scroller && typeof scroller.querySelector === "function"
            ? scroller.querySelector(anchorOpts.selector)
            : null;
        if (
          scroller &&
          anchorEl &&
          typeof anchorEl.getBoundingClientRect === "function" &&
          typeof scroller.getBoundingClientRect === "function"
        ) {
          const afterOffset =
            anchorEl.getBoundingClientRect().top -
            scroller.getBoundingClientRect().top;
          const delta = afterOffset - anchorOpts.beforeOffset;
          if (Math.abs(delta) > 1) {
            scroller.scrollTop += delta;
          }
        }
      }
    } else if (reader && state.displayMode !== "graph") {
      reader.scrollTop = 0;
      setTopBarCollapsed(false);
    }

    if (state.pendingScrollLine) {
      const ln = state.pendingScrollLine;
      state.pendingScrollLine = null;
      const diffVp = document.getElementById("diff-viewport");
      const targetEl =
        diffVp &&
        (diffVp.querySelector(`[data-new-line="${ln}"]`) ||
          diffVp.querySelector(`[data-old-line="${ln}"]`));
      if (targetEl) {
        scrollElementIntoReader(targetEl);
        targetEl.classList.add("is-jump-flash");
      }
    } else if (!preserveScroll) {
      alignFirstChangedHunkInReader();
    }
  }

  function selectNodeFast(nodeId, opts = {}) {
    if (!nodeId) return;
    const lens = state.lens === "structure" ? "structure" : "flow";
    state.selectedNodeId[lens] = nodeId;
    state.selectedMemberId = null;
    state.openPeeks.clear();
    if (typeof opts.flatIdx === "number" && opts.flatIdx >= 0) {
      railVirtual.selectedFlatIdx = opts.flatIdx;
    } else if (railVirtual.active) {
      const mapped = railVirtual.firstIndexByNodeId.get(nodeId);
      if (mapped !== undefined) railVirtual.selectedFlatIdx = mapped;
    }

    if (opts.scrollIntoView) {
      scrollSelectedRailRowIntoView(nodeId, opts.flatIdx);
    }
    updateRailSelectionInPlace(nodeId);

    if (state.displayMode === "graph") {
      selectGraphNodeFast(nodeId);
      return;
    }

    if (state.symbolFullFile && !isExploreMode()) {
      const m = buildLensModel(lens);
      const n = m.nodeById.get(nodeId);
      if (n)
        state.pendingScrollLine =
          n.status === "removed"
            ? n.old_start_line || n.start_line
            : n.start_line;
    }

    renderReaderOnly(false);
  }

  function updateLookedUiInPlace(nodeId, bucket) {
    if (!nodeId || isExploreMode()) return;
    const activeModel = buildLensModel(
      state.lens === "structure" ? "structure" : "flow",
    );
    window.__UHDIFF_ACTIVE_MODEL = activeModel;

    const buckets = bucket ? [bucket] : ["source", "test"];
    const escapedId = cssEscapeAttr(nodeId);
    const node = activeModel.nodeById && activeModel.nodeById.get(nodeId);
    const shortName = node
      ? ownerSplit(node.qualified_name || "", node.name || "").shortName
      : "";

    for (const b of buckets) {
      const isTestBucket = b === "test";
      const occMap = isTestBucket
        ? activeModel.testOccurrences
        : activeModel.sourceOccurrences;
      const paths = (occMap && occMap.get(nodeId)) || [];
      const inheritsGlobal = isTestBucket
        ? Boolean(node && node.is_test)
        : true;
      const isPkLooked = (pk) =>
        state.lookedPaths.has(pk) || (inheritsGlobal && isNodeLooked(nodeId));
      const totalPaths = paths.length;
      const donePaths =
        totalPaths > 0
          ? paths.filter(isPkLooked).length
          : isNodeLooked(nodeId)
            ? 1
            : 0;
      const allLooked =
        totalPaths > 0 ? donePaths === totalPaths : isNodeLooked(nodeId);

      const btns = document.querySelectorAll(
        `[data-toggle-node-looked="${escapedId}"][data-toggle-bucket="${b}"]`,
      );
      for (let i = 0; i < btns.length; i++) {
        const btn = btns[i];
        const pk = btn.dataset.togglePathKey || "";
        const itemLooked = pk ? isPkLooked(pk) : isNodeLooked(nodeId);

        if (btn.classList.contains("rail-check-dot")) {
          btn.classList.toggle("is-looked", itemLooked);
          btn.textContent = itemLooked ? "✓" : "";
          btn.title =
            totalPaths > 1
              ? `Mark this ${isTestBucket ? "test" : "source"} path looked (${donePaths}/${totalPaths})`
              : "Mark looked";
          const row = btn.closest(".rail-row");
          if (row) {
            row.classList.toggle("is-looked", itemLooked);
            const countEl = row.querySelector(".rail-path-count");
            if (countEl && totalPaths > 1) {
              countEl.textContent = `${donePaths}/${totalPaths}`;
              countEl.classList.toggle("is-done", allLooked);
              countEl.classList.toggle(
                "is-partial",
                !allLooked && donePaths > 0,
              );
              countEl.title = `${donePaths} of ${totalPaths} ${isTestBucket ? "test" : "source"} paths to ${shortName} reviewed`;
            }
          }
        } else if (btn.classList.contains("peek-look-btn")) {
          const countSuffix =
            totalPaths > 1 ? ` (${donePaths}/${totalPaths})` : "";
          btn.classList.toggle("is-looked", itemLooked);
          btn.textContent = itemLooked
            ? `✓ Looked${countSuffix}`
            : `Mark looked${countSuffix}`;
          btn.title = itemLooked
            ? "Unmark looked"
            : "Mark this nested path looked";
        }
      }
    }

    if (state.lens !== "files" && state.selectedNodeId[state.lens] === nodeId) {
      const readerBtn = document.getElementById("reader-mark-looked-btn");
      if (readerBtn) {
        const looked = isNodeLooked(nodeId);
        readerBtn.classList.toggle("is-looked", looked);
        const span = readerBtn.querySelector("span");
        if (span) span.textContent = looked ? "✓ Looked" : "Mark looked";
      }
    }

    if (state.displayMode === "graph") updateGraphLookedInPlace(nodeId);
    updateTopBarProgress(activeModel);
  }

  const _fileInternalGraphCache = new Map();
  function buildFileInternalGraph(filePath, explore) {
    if (!filePath)
      return {
        nodes: [],
        edges: [],
        treeRows: [],
        nodeById: new Map(),
        outMap: new Map(),
        inMap: new Map(),
      };
    const cacheKey = `${filePath}|${explore ? 1 : 0}`;
    const cached = _fileInternalGraphCache.get(cacheKey);
    if (cached) return cached;

    const flowDag = dagForLens("flow");
    const structDag = dagForLens("structure");
    const allInFile = new Map();
    const changedIds = new Set();

    const collectNodes = (dag, lens) => {
      for (const n of (dag && dag.nodes) || []) {
        if (n.file !== filePath) continue;
        if (!allInFile.has(n.id)) {
          allInFile.set(n.id, Object.assign({}, n, { _lens: lens }));
        }
        if (explore || n.changed) changedIds.add(n.id);
      }
    };
    collectNodes(structDag, "structure");
    collectNodes(flowDag, "flow");

    const rawEdges = [];
    const seenEdge = new Set();
    const keepIds = new Set(changedIds);
    const collectEdges = (dag) => {
      for (const e of (dag && dag.edges) || []) {
        if (e.from === e.to) continue;
        if (!allInFile.has(e.from) || !allInFile.has(e.to)) continue;
        if (!explore && !changedIds.has(e.from) && !changedIds.has(e.to))
          continue;
        const ek = `${e.from}->${e.to}`;
        if (seenEdge.has(ek)) continue;
        seenEdge.add(ek);
        keepIds.add(e.from);
        keepIds.add(e.to);
        rawEdges.push(e);
      }
    };
    collectEdges(flowDag);
    collectEdges(structDag);

    // If no changed symbols in this file, still show any nodes in the file (e.g. unchanged neighbors)
    if (keepIds.size === 0 && allInFile.size > 0) {
      for (const id of allInFile.keys()) keepIds.add(id);
    }

    const nodes = [];
    const nodeById = new Map();
    const outMap = new Map();
    const inMap = new Map();
    for (const id of keepIds) {
      const n = allInFile.get(id);
      if (!n) continue;
      nodes.push(n);
      nodeById.set(id, n);
      outMap.set(id, []);
      inMap.set(id, []);
    }
    nodes.sort((a, b) => {
      const la = a.topo_layer || 0;
      const lb = b.topo_layer || 0;
      if (lb !== la) return lb - la;
      return (
        (a.start_line || a.old_start_line || 0) -
        (b.start_line || b.old_start_line || 0)
      );
    });

    const edges = [];
    for (let i = 0; i < rawEdges.length; i++) {
      const e = rawEdges[i];
      if (!nodeById.has(e.from) || !nodeById.has(e.to)) continue;
      edges.push(e);
      outMap.get(e.from).push(e.to);
      inMap.get(e.to).push(e.from);
    }

    // Build cycle-safe topological DFS tree for the Files rail expansion
    const treeRows = [];
    const placed = new Set();
    const expandedOnce = new Set();
    const activeStack = new Set();
    const emit = (id, depth) => {
      const n = nodeById.get(id);
      if (!n || activeStack.has(id)) return;
      const alreadyExp = expandedOnce.has(id);
      placed.add(id);
      expandedOnce.add(id);
      treeRows.push({ node: n, depth });
      if (alreadyExp) return;
      activeStack.add(id);
      const kids = outMap.get(id) || [];
      for (let ki = 0; ki < kids.length; ki++) {
        emit(kids[ki], depth + 1);
      }
      activeStack.delete(id);
    };

    for (let i = 0; i < nodes.length; i++) {
      const n = nodes[i];
      if ((inMap.get(n.id) || []).length === 0) emit(n.id, 0);
    }
    // Remaining cycle-connected or disconnected symbols in source line order
    const byLine = nodes
      .slice()
      .sort(
        (a, b) =>
          (a.start_line || a.old_start_line || 0) -
          (b.start_line || b.old_start_line || 0),
      );
    for (let i = 0; i < byLine.length; i++) {
      if (!placed.has(byLine[i].id)) emit(byLine[i].id, 0);
    }

    const res = { nodes, edges, treeRows, nodeById, outMap, inMap };
    _fileInternalGraphCache.set(cacheKey, res);
    return res;
  }

  let _symsByFileCache = null;
  function getSymsByFile(explore) {
    if (_symsByFileCache) return _symsByFileCache;
    const fnNodes = dagForLens("flow").nodes || [];
    const tyNodes = dagForLens("structure").nodes || [];
    const map = new Map();
    const add = (list) => {
      for (let i = 0; i < list.length; i++) {
        const n = list[i];
        if (!explore && !n.changed) continue;
        let arr = map.get(n.file);
        if (!arr) {
          arr = [];
          map.set(n.file, arr);
        }
        arr.push(n);
      }
    };
    add(tyNodes);
    add(fnNodes);
    for (const list of map.values()) {
      if (list.length > 1) {
        list.sort(
          (a, b) =>
            (a.start_line || a.old_start_line || 0) -
            (b.start_line || b.old_start_line || 0),
        );
      }
    }
    _symsByFileCache = map;
    return map;
  }

  function renderFocusRail(model) {
    const railEl = document.getElementById("left-rail");
    const splitterEl = document.getElementById("rail-splitter");
    const backdropEl = document.getElementById("mobile-rail-backdrop");
    const headerEl = document.getElementById("rail-header");
    const listEl = document.getElementById("rail-list");
    const explore = isExploreMode();

    railEl.classList.toggle("is-hidden", !state.showLeftRail);
    splitterEl.classList.toggle("is-hidden", !state.showLeftRail);
    if (backdropEl) {
      backdropEl.classList.toggle(
        "is-hidden",
        !(state.showLeftRail && isMobileViewport()),
      );
    }
    railEl.style.width = state.leftRailWidth ? `${state.leftRailWidth}px` : "";

    if (state.lens === "files" || state.displayMode === "classic") {
      railVirtual.active = false;
      railVirtual.flatRows = [];
      const files = filterFiles();
      const visibleFiles =
        !explore && state.hideViewed
          ? files.filter((f) => !isFileLooked(f.path))
          : files;
      headerEl.innerHTML = `<span>Files (${visibleFiles.length})</span><button type="button" class="icon-btn mobile-rail-close-btn" data-mobile-nav="close-drawer" aria-label="Close navigation drawer">✕</button>`;

      if (visibleFiles.length === 0) {
        listEl.innerHTML = `<div class="empty-state"><div>No files match</div></div>`;
        return;
      }
      if (
        !state.selectedFile ||
        !visibleFiles.some((f) => f.path === state.selectedFile)
      ) {
        state.selectedFile = visibleFiles[0].path;
        state.selectedFileSymbolId = null;
      }

      // Map file -> changed/relevant symbols for inline file expansion (cached lazily)
      const symsByFile = getSymsByFile(explore);

      const renderFileItem = (f) => {
        const sel =
          state.selectedFile === f.path && !state.selectedFileSymbolId;
        const looked = !explore && isFileLooked(f.path);
        const { name } = splitPath(f.path);
        const g = fileStatusGlyph(f.change);
        const syms = symsByFile.get(f.path) || [];
        const expanded = state.expandedFiles.has(f.path);
        let row = `<div class="rail-row ${sel ? "is-selected" : ""} ${looked ? "is-looked" : ""} ${f.change === "removed" ? "is-removed" : ""}" role="option" aria-selected="${sel}" data-select-file="${escapeHtml(f.path)}">`;
        if (syms.length > 0) {
          row += `<button type="button" class="rail-chevron" data-toggle-file-expand="${escapeHtml(f.path)}" aria-expanded="${expanded}" title="${expanded ? "Collapse symbols" : "Expand symbols"}">${expanded ? "▾" : "▸"}</button>`;
        } else {
          row += `<span class="rail-chevron-spacer"></span>`;
        }
        row += `<span class="status-glyph ${g.cls}">${g.glyph}</span>`;
        row += `<span class="rail-name" title="${escapeHtml(f.path)}">${escapeHtml(name)}</span>`;
        if (!explore) {
          row += `<button type="button" class="rail-check-dot ${looked ? "is-looked" : ""}" data-toggle-file-looked="${escapeHtml(f.path)}" aria-label="Mark file looked" title="Mark file looked">${looked ? "✓" : ""}</button>`;
        }
        row += `</div>`;

        if (expanded && syms.length > 0) {
          const fg = buildFileInternalGraph(f.path, explore);
          const rows =
            fg.treeRows.length > 0
              ? fg.treeRows
              : syms.map((s) => ({ node: s, depth: 0 }));
          row += `<div class="file-inline-symbols">`;
          for (let ri = 0; ri < rows.length; ri++) {
            const s = rows[ri].node;
            const depth = Math.min(rows[ri].depth, 6);
            const symSel =
              state.selectedFile === f.path &&
              state.selectedFileSymbolId === s.id;
            const sg = statusGlyphInfo(s, null);
            const { owner, shortName } = ownerSplit(
              s.qualified_name || "",
              s.name || "",
            );
            const indentStyle =
              depth > 0 ? ` style="padding-left:${6 + depth * 12}px"` : "";
            const branchGlyph =
              depth > 0
                ? `<span class="file-sym-branch" aria-hidden="true">↳</span>`
                : "";
            const symMoved = !explore && s.status === "moved";
            const symTitle = symMoved
              ? `${displayQualName(s)} (${formatMoveLocation(s)})`
              : displayQualName(s);
            row += `<div class="rail-row ${symSel ? "is-selected" : ""} ${s.status === "removed" ? "is-removed" : ""} ${symMoved ? "is-moved" : !explore && !s.changed ? "is-bridge-hop" : ""}"${indentStyle} data-select-file-symbol="${escapeHtml(f.path)}|${escapeHtml(s.id)}">
              ${branchGlyph}<span class="status-glyph ${sg.cls}">${sg.glyph}</span>
              <span class="rail-name" title="${escapeHtml(symTitle)}">${owner ? `<span class="owner-prefix">${escapeHtml(owner)}</span>` : ""}${escapeHtml(shortName)}</span>
            </div>`;
          }
          row += `</div>`;
        }
        return row;
      };

      const folderGroups = new Map();
      const rootFiles = [];
      for (const f of visibleFiles) {
        const { dir } = splitPath(f.path);
        if (!dir) rootFiles.push(f);
        else {
          if (!folderGroups.has(dir)) folderGroups.set(dir, []);
          folderGroups.get(dir).push(f);
        }
      }

      const parts = [];
      for (let i = 0; i < rootFiles.length; i++)
        parts.push(renderFileItem(rootFiles[i]));
      for (const dir of Array.from(folderGroups.keys()).sort(fastStrCmp)) {
        const groupFiles = folderGroups.get(dir);
        const collapsed = state.collapsedFolders.has(dir);
        parts.push(
          `<button type="button" class="file-folder-row" data-toggle-folder="${escapeHtml(dir)}" aria-expanded="${!collapsed}"><span>${collapsed ? "▸" : "▾"}</span><span>${escapeHtml(dir.replace(/\/$/, ""))}</span><span class="rail-group-count">${groupFiles.length}</span></button>`,
        );
        if (!collapsed) {
          parts.push(`<div class="file-tree-children">`);
          for (let i = 0; i < groupFiles.length; i++)
            parts.push(renderFileItem(groupFiles[i]));
          parts.push(`</div>`);
        }
      }
      listEl.innerHTML = parts.join("");
      return;
    }

    // Control Flow or Structure lens
    const lensTitle = state.lens === "structure" ? "Structure" : "Control Flow";
    headerEl.innerHTML = `<span>${lensTitle} (${model.reviewableIds.length})</span><button type="button" class="icon-btn mobile-rail-close-btn" data-mobile-nav="close-drawer" aria-label="Close navigation drawer">✕</button>`;

    let firstCandidateNodeId = null;
    const findFirstCandidate = (rows) => {
      for (let i = 0; i < rows.length; i++) {
        if (rows[i].kind === "node") return rows[i].nodeId;
      }
      return null;
    };
    firstCandidateNodeId =
      findFirstCandidate(model.mainRows) ||
      findFirstCandidate(model.sharedRows) ||
      findFirstCandidate(model.orphanRemovedRows) ||
      findFirstCandidate(model.testRows) ||
      findFirstCandidate(model.movedRows || []);

    if (!firstCandidateNodeId) {
      railVirtual.active = false;
      railVirtual.flatRows = [];
      listEl.innerHTML = `<div class="empty-state"><div>No symbols match</div></div>`;
      return;
    }

    // Ensure valid selection
    const curSel = state.selectedNodeId[state.lens];
    if (!curSel || !model.nodeById.has(curSel)) {
      state.selectedNodeId[state.lens] = firstCandidateNodeId;
    }

    // Flatten visible rail rows into a single array
    const flatRows = [];
    const hideViewedActive = !explore && state.hideViewed;
    const pushDagRows = (rows) => {
      for (let i = 0; i < rows.length; i++) {
        const r = rows[i];
        if (
          hideViewedActive &&
          r.kind === "node" &&
          isRailRowPathLooked(r, model)
        )
          continue;
        flatRows.push({ type: "dag", row: r });
      }
    };

    pushDagRows(model.mainRows);

    if (model.sharedRows.length > 0) {
      let cnt = 0;
      for (let i = 0; i < model.sharedRows.length; i++)
        if (model.sharedRows[i].kind === "node") cnt++;
      flatRows.push({
        type: "section",
        section: "shared",
        label: "Shared",
        open: state.sharedSectionOpen,
        count: cnt,
      });
      if (state.sharedSectionOpen) pushDagRows(model.sharedRows);
    }

    if (model.orphanRemovedRows.length > 0) {
      let cnt = 0;
      for (let i = 0; i < model.orphanRemovedRows.length; i++)
        if (model.orphanRemovedRows[i].kind === "node") cnt++;
      flatRows.push({
        type: "section",
        section: "removed",
        label: "Removed",
        open: state.removedSectionOpen,
        count: cnt,
      });
      if (state.removedSectionOpen) pushDagRows(model.orphanRemovedRows);
    }

    if (model.testRows.length > 0) {
      let cnt = 0;
      for (let i = 0; i < model.testRows.length; i++)
        if (model.testRows[i].kind === "node") cnt++;
      flatRows.push({
        type: "section",
        section: "tests",
        label: "Tests",
        open: state.testsSectionOpen,
        count: cnt,
      });
      if (state.testsSectionOpen) pushDagRows(model.testRows);
    }

    if ((model.movedRows || []).length > 0) {
      const cnt = model.movedRows.length;
      flatRows.push({
        type: "section",
        section: "moved",
        label: "Moved",
        open: state.movedSectionOpen,
        count: cnt,
      });
      if (state.movedSectionOpen) pushDagRows(model.movedRows);
    }

    if (flatRows.length === 0) {
      railVirtual.active = false;
      railVirtual.flatRows = [];
      listEl.innerHTML = `<div class="empty-state"><div>All items viewed</div></div>`;
      return;
    }

    // Small lists (<= 150 rows): render directly as before (zero DOM structure change!)
    if (flatRows.length <= RAIL_VSCROLL_THRESHOLD) {
      railVirtual.active = false;
      railVirtual.flatRows = [];
      railVirtual.spacerEl = null;
      railVirtual.sliceEl = null;
      const parts = [];
      for (let i = 0; i < flatRows.length; i++) {
        parts.push(renderFlatRailItemHtml(flatRows[i], model, explore, i));
      }
      listEl.innerHTML =
        parts.join("") ||
        `<div class="empty-state"><div>All items viewed</div></div>`;
      return;
    }

    // Large lists (> 150 rows): virtualized Focus Rail
    ensureRailScrollBound(listEl);
    const selectableIndices = [];
    const posByFlatIdx = new Map();
    const firstIndexByNodeId = new Map();
    for (let i = 0; i < flatRows.length; i++) {
      const it = flatRows[i];
      if (
        it.type === "dag" &&
        (it.row.kind === "node" || it.row.kind === "bridge-hop")
      ) {
        posByFlatIdx.set(i, selectableIndices.length);
        selectableIndices.push(i);
        if (!firstIndexByNodeId.has(it.row.nodeId)) {
          firstIndexByNodeId.set(it.row.nodeId, i);
        }
      }
    }

    railVirtual.active = true;
    railVirtual.model = model;
    railVirtual.flatRows = flatRows;
    railVirtual.selectableIndices = selectableIndices;
    railVirtual.posByFlatIdx = posByFlatIdx;
    railVirtual.firstIndexByNodeId = firstIndexByNodeId;
    railVirtual.lastStart = -1;
    railVirtual.lastEnd = -1;
    railVirtual.listEl = listEl;

    const totalHeight = flatRows.length * RAIL_ROW_H;
    let spacer = listEl.querySelector(".rail-vscroll-spacer");
    if (!spacer) {
      listEl.innerHTML = `<div class="rail-vscroll-spacer" style="height:${totalHeight}px"><div class="rail-vscroll-slice"></div></div>`;
      spacer = listEl.querySelector(".rail-vscroll-spacer");
    } else {
      spacer.style.height = `${totalHeight}px`;
    }
    railVirtual.spacerEl = spacer;
    railVirtual.sliceEl = listEl.querySelector(".rail-vscroll-slice");
    paintVirtualRailSlice(true);
  }

  // ===== Inline Interactive File Graph (Files Diff View) =====
  function buildFileGraphLayout(fg) {
    const nodes = fg.nodes;
    const edges = fg.edges;
    if (nodes.length === 0) {
      return {
        nodes: [],
        edges: [],
        pos: new Map(),
        bounds: { w: 300, h: 140 },
        outMap: fg.outMap,
        inMap: fg.inMap,
      };
    }
    const rank = new Map();
    for (let i = 0; i < nodes.length; i++) rank.set(nodes[i].id, 0);
    const maxIter = Math.min(nodes.length, 16);
    for (let iter = 0; iter < maxIter; iter++) {
      let changed = false;
      for (let i = 0; i < edges.length; i++) {
        const e = edges[i];
        const want = (rank.get(e.from) || 0) + 1;
        if (want > (rank.get(e.to) || 0) && want <= maxIter) {
          rank.set(e.to, want);
          changed = true;
        }
      }
      if (!changed) break;
    }

    const usedRanks = Array.from(new Set(rank.values())).sort((a, b) => a - b);
    const rankToCol = new Map();
    for (let i = 0; i < usedRanks.length; i++) rankToCol.set(usedRanks[i], i);
    const cols = usedRanks.map(() => []);
    for (let i = 0; i < nodes.length; i++) {
      const c = rankToCol.get(rank.get(nodes[i].id)) || 0;
      cols[c].push(nodes[i]);
    }
    for (let c = 0; c < cols.length; c++) {
      cols[c].sort(
        (a, b) =>
          (a.start_line || a.old_start_line || 0) -
          (b.start_line || b.old_start_line || 0),
      );
    }

    const NODE_W = 176;
    const NODE_H = 38;
    const COL_GAP = 54;
    const ROW_GAP = 14;
    const PAD = 18;
    const pos = new Map();
    let maxH = 0;
    let curX = PAD;
    for (let c = 0; c < cols.length; c++) {
      const col = cols[c];
      const totalH =
        col.length * NODE_H + Math.max(0, col.length - 1) * ROW_GAP;
      let curY = PAD;
      for (let r = 0; r < col.length; r++) {
        pos.set(col[r].id, {
          x: curX,
          y: curY,
          w: NODE_W,
          h: NODE_H,
          node: col[r],
        });
        curY += NODE_H + ROW_GAP;
      }
      if (totalH + PAD * 2 > maxH) maxH = totalH + PAD * 2;
      curX += NODE_W + COL_GAP;
    }
    const maxW = Math.max(320, curX - COL_GAP + PAD);
    for (let c = 0; c < cols.length; c++) {
      const col = cols[c];
      if (col.length === 0) continue;
      const first = pos.get(col[0].id);
      const last = pos.get(col[col.length - 1].id);
      const span = last.y + last.h - first.y;
      const shift = Math.max(0, (maxH - PAD * 2 - span) / 2);
      if (shift > 0) {
        for (let r = 0; r < col.length; r++) pos.get(col[r].id).y += shift;
      }
    }
    return {
      nodes,
      edges,
      pos,
      bounds: { w: maxW, h: Math.max(140, maxH) },
      outMap: fg.outMap,
      inMap: fg.inMap,
    };
  }

  function applyFileGraphTransform() {
    const g = document.getElementById("file-graph-viewport-g");
    if (!g) return;
    const { tx, ty, scale } = state.fileGraphView;
    g.style.transform = `translate3d(${tx.toFixed(1)}px, ${ty.toFixed(1)}px, 0) scale(${scale.toFixed(3)})`;
  }

  function fitFileGraphToPanel(bounds) {
    const wrap = document.getElementById("file-graph-canvas");
    if (!wrap || !bounds) return;
    const rect = wrap.getBoundingClientRect();
    const cw = Math.max(300, rect.width || 720);
    const ch = Math.max(140, rect.height || 196);
    const scale = Math.max(
      0.3,
      Math.min(1.05, Math.min((cw - 24) / bounds.w, (ch - 24) / bounds.h)),
    );
    state.fileGraphView.scale = scale;
    state.fileGraphView.tx = Math.max(12, (cw - bounds.w * scale) / 2);
    state.fileGraphView.ty = Math.max(10, (ch - bounds.h * scale) / 2);
    applyFileGraphTransform();
  }

  function updateFileGraphSelectionInPlace(nodeId) {
    const layout = window.__UHDIFF_FILE_GRAPH_LAYOUT;
    if (!layout || !layout._domCache) return;
    const selectedId = nodeId && layout.pos.has(nodeId) ? nodeId : null;
    const connected = selectedId
      ? computeConnectedSubgraph(selectedId, layout)
      : null;
    const { nodeEls, edgeEls } = layout._domCache;
    for (let i = 0; i < nodeEls.length; i++) {
      const entry = nodeEls[i];
      entry.el.classList.toggle("is-selected", entry.id === selectedId);
      entry.el.classList.toggle(
        "is-dimmed",
        Boolean(connected && !connected.has(entry.id)),
      );
    }
    for (let i = 0; i < edgeEls.length; i++) {
      const entry = edgeEls[i];
      const dimmed = Boolean(
        connected && (!connected.has(entry.from) || !connected.has(entry.to)),
      );
      entry.el.classList.toggle("is-dimmed", dimmed);
    }
    const focusBtn = document.getElementById("fg-focus-symbol-btn");
    if (focusBtn) {
      const selNode =
        selectedId && layout.pos.get(selectedId)
          ? layout.pos.get(selectedId).node
          : null;
      if (selNode) {
        focusBtn.classList.remove("is-hidden");
        focusBtn.dataset.fgFocusSymbol = `${selNode._lens}|${selNode.id}`;
      } else {
        focusBtn.classList.add("is-hidden");
      }
    }
  }

  function renderFileGraphPanel(filePath, explore) {
    const panel = document.getElementById("file-graph-panel");
    if (!panel) return;
    const fg = filePath ? buildFileInternalGraph(filePath, explore) : null;
    if (!state.fileGraphOpen || !fg || fg.nodes.length === 0) {
      panel.classList.add("is-hidden");
      panel.innerHTML = "";
      window.__UHDIFF_FILE_GRAPH_LAYOUT = null;
      return;
    }

    panel.classList.remove("is-hidden");
    panel.classList.toggle("is-tall", state.fileGraphTall);
    const layout = buildFileGraphLayout(fg);
    window.__UHDIFF_FILE_GRAPH_LAYOUT = layout;

    const selectedId =
      state.selectedFileSymbolId && layout.pos.has(state.selectedFileSymbolId)
        ? state.selectedFileSymbolId
        : null;
    const selNode = selectedId ? layout.pos.get(selectedId).node : null;
    const connected = selectedId
      ? computeConnectedSubgraph(selectedId, layout)
      : null;

    const edgeParts = [];
    for (let i = 0; i < layout.edges.length; i++) {
      const e = layout.edges[i];
      const a = layout.pos.get(e.from);
      const b = layout.pos.get(e.to);
      if (!a || !b) continue;
      const x1 = a.x + a.w;
      const y1 = a.y + a.h / 2;
      const x2 = b.x;
      const y2 = b.y + b.h / 2;
      const dx = Math.max(24, Math.abs(x2 - x1) * 0.45);
      const d =
        x2 >= x1 - 8
          ? `M ${x1} ${y1} C ${x1 + dx} ${y1}, ${x2 - dx} ${y2}, ${x2} ${y2}`
          : `M ${a.x + a.w / 2} ${a.y} C ${a.x + a.w / 2} ${Math.min(a.y, b.y) - 32}, ${b.x + b.w / 2} ${Math.min(a.y, b.y) - 32}, ${b.x + b.w / 2} ${b.y}`;
      const isPos = e.confidence === "possible";
      const st = edgeStatus(e);
      let stroke = "var(--control-border)";
      let dash = "";
      let marker = "url(#fg-arr-pres)";
      if (isPos) {
        stroke = "var(--orange)";
        dash = 'stroke-dasharray="3 3"';
        marker = "url(#fg-arr-pos)";
      } else if (!explore && st === "added") {
        stroke = "var(--green)";
        marker = "url(#fg-arr-add)";
      } else if (!explore && st === "removed") {
        stroke = "var(--red)";
        dash = 'stroke-dasharray="4 3"';
        marker = "url(#fg-arr-rem)";
      }
      const dimmed =
        connected && (!connected.has(e.from) || !connected.has(e.to));
      edgeParts.push(
        `<path class="file-graph-edge${dimmed ? " is-dimmed" : ""}" data-fg-from="${escapeHtml(e.from)}" data-fg-to="${escapeHtml(e.to)}" d="${d}" fill="none" stroke="${stroke}" stroke-width="${dimmed ? 1.1 : 1.5}" ${dash} marker-end="${marker}"/>`,
      );
    }

    const nodeParts = [];
    for (let i = 0; i < layout.nodes.length; i++) {
      const n = layout.nodes[i];
      const p = layout.pos.get(n.id);
      if (!p) continue;
      const isSel = selectedId === n.id;
      const dimmed = connected && !connected.has(n.id);
      const st = explore
        ? "unchanged"
        : n.status || (n.changed ? "modified" : "unchanged");
      const accentColor = explore
        ? "var(--accent)"
        : st === "added"
          ? "var(--green)"
          : st === "removed"
            ? "var(--red)"
            : st === "modified"
              ? "var(--yellow)"
              : st === "moved"
                ? "var(--moved)"
                : "var(--control-border)";
      const g = statusGlyphInfo(n, null);
      const fullLabel = displayQualName(n);
      const shortLabel =
        fullLabel.length > 20 ? `${fullLabel.slice(0, 19)}…` : fullLabel;
      const lineSub = `L${st === "removed" ? n.old_start_line || n.start_line || 1 : n.start_line || 1} · ${n._lens === "structure" ? n.type_kind || "type" : "fn"}`;
      const cls = `file-graph-node${isSel ? " is-selected" : ""}${dimmed ? " is-dimmed" : ""}`;
      nodeParts.push(`<g class="${cls}" data-file-graph-node="${escapeHtml(n.id)}" data-fg-lens="${escapeHtml(n._lens)}">
        <title>${escapeHtml(n.qualified_name || n.id)} (${escapeHtml(lineSub)}) · Click to scroll, double-click to focus</title>
        <rect class="fg-node-rect" x="${p.x}" y="${p.y}" width="${p.w}" height="${p.h}" rx="6"/>
        <rect x="${p.x}" y="${p.y}" width="3.5" height="${p.h}" rx="1.5" fill="${accentColor}"/>
        <text x="${p.x + 10}" y="${p.y + 16}" font-size="11" font-weight="600" font-family="var(--font-mono)" fill="${st === "removed" ? "var(--red)" : "var(--text)"}"${st === "removed" ? ' text-decoration="line-through"' : ""}>${escapeHtml(g.glyph)} ${escapeHtml(shortLabel)}</text>
        <text x="${p.x + 10}" y="${p.y + 30}" font-size="9.5" fill="var(--text-tertiary)">${escapeHtml(lineSub)}</text>
      </g>`);
    }

    const focusBtnHtml = selNode
      ? `<button type="button" class="pill-btn is-on" id="fg-focus-symbol-btn" data-fg-focus-symbol="${escapeHtml(selNode._lens)}|${escapeHtml(selNode.id)}" title="Open selected symbol in ${selNode._lens === "structure" ? "Structure" : "Control Flow"}">Focus symbol ↗</button>`
      : `<button type="button" class="pill-btn is-on is-hidden" id="fg-focus-symbol-btn" data-fg-focus-symbol="">Focus symbol ↗</button>`;

    panel.innerHTML = `
      <div class="file-graph-toolbar">
        <div class="file-graph-toolbar-left">
          <strong>Internal Graph</strong>
          <span>${layout.nodes.length} ${layout.nodes.length === 1 ? "symbol" : "symbols"} · ${layout.edges.length} ${layout.edges.length === 1 ? "edge" : "edges"}</span>
        </div>
        <div class="file-graph-toolbar-right">
          ${focusBtnHtml}
          <button type="button" class="pill-btn" id="fg-zoom-in" title="Zoom in">+</button>
          <button type="button" class="pill-btn" id="fg-zoom-out" title="Zoom out">−</button>
          <button type="button" class="pill-btn" id="fg-fit-btn" title="Fit to panel">Fit</button>
          <button type="button" class="pill-btn" id="fg-tall-btn" title="${state.fileGraphTall ? "Compact height" : "Taller graph"}">${state.fileGraphTall ? "Compact" : "Tall"}</button>
          <button type="button" class="icon-btn" id="fg-close-btn" aria-label="Close file graph">✕</button>
        </div>
      </div>
      <div class="file-graph-canvas" id="file-graph-canvas">
        <svg id="file-graph-svg" class="file-graph-svg" role="img" aria-label="Internal file dependency graph">
          <defs>
            <marker id="fg-arr-add" markerWidth="6" markerHeight="6" refX="5.5" refY="3" orient="auto"><path d="M0,0 L6,3 L0,6 Z" fill="var(--green)"/></marker>
            <marker id="fg-arr-rem" markerWidth="6" markerHeight="6" refX="5.5" refY="3" orient="auto"><path d="M0,0 L6,3 L0,6 Z" fill="var(--red)"/></marker>
            <marker id="fg-arr-pres" markerWidth="6" markerHeight="6" refX="5.5" refY="3" orient="auto"><path d="M0,0 L6,3 L0,6 Z" fill="var(--control-border)"/></marker>
            <marker id="fg-arr-pos" markerWidth="6" markerHeight="6" refX="5.5" refY="3" orient="auto"><path d="M0,0 L6,3 L0,6 Z" fill="var(--orange)"/></marker>
          </defs>
          <g id="file-graph-viewport-g">${edgeParts.join("")}${nodeParts.join("")}</g>
        </svg>
        <div class="file-graph-hint">Click node to jump · Double-click to focus · Drag to pan</div>
      </div>
    `;

    const svg = document.getElementById("file-graph-svg");
    if (svg) {
      const domNodes = svg.querySelectorAll(".file-graph-node");
      const nodeEls = [];
      for (let i = 0; i < domNodes.length; i++) {
        nodeEls.push({
          el: domNodes[i],
          id: domNodes[i].getAttribute("data-file-graph-node"),
        });
      }
      const domEdges = svg.querySelectorAll(".file-graph-edge");
      const edgeEls = [];
      for (let i = 0; i < domEdges.length; i++) {
        edgeEls.push({
          el: domEdges[i],
          from: domEdges[i].getAttribute("data-fg-from"),
          to: domEdges[i].getAttribute("data-fg-to"),
        });
      }
      layout._domCache = { nodeEls, edgeEls };
    }

    if (state.fileGraphView.lastFile !== filePath) {
      state.fileGraphView.lastFile = filePath;
      fitFileGraphToPanel(layout.bounds);
    } else {
      applyFileGraphTransform();
    }
  }

  // ===== Diff Hunk Jump Stepper & Scrollbar Overview Ruler =====
  const _diffNav = {
    hunks: [],
    totalRows: 0,
    currentIndex: -1,
    isFullFile: false,
    flashTimer: null,
    scrollRaf: 0,
  };

  function scanDiffHunks(viewportEl) {
    if (!viewportEl || isExploreMode()) {
      return { hunks: [], totalRows: 0 };
    }
    const blocks = viewportEl.querySelectorAll(".hunk-block");
    if (!blocks.length) return { hunks: [], totalRows: 0 };
    const checkPeeks = state.openPeeks.size > 0;
    const hunks = [];
    let rowIdx = 0;

    for (let bi = 0; bi < blocks.length; bi++) {
      const rows = blocks[bi].querySelectorAll(
        ".split-row, .diff-line, .diff-run-collapsed, .fold-bar-row",
      );
      let active = null;
      for (let ri = 0; ri < rows.length; ri++) {
        const row = rows[ri];
        if (checkPeeks && row.closest(".inline-peek-card")) continue;
        const cl = row.classList;
        let hasAdd = false;
        let hasDel = false;
        if (cl.contains("split-row")) {
          const left = row.firstElementChild;
          const right = row.lastElementChild;
          if (left && left.classList.contains("kind-del")) hasDel = true;
          if (right && right.classList.contains("kind-add")) hasAdd = true;
        } else if (
          cl.contains("diff-line") ||
          cl.contains("diff-run-collapsed")
        ) {
          hasAdd = cl.contains("kind-add");
          hasDel = cl.contains("kind-del");
        }

        if (hasAdd || hasDel) {
          if (!active) {
            active = {
              index: hunks.length,
              startIdx: rowIdx,
              endIdx: rowIdx,
              hasAdd,
              hasDel,
              el: row,
              memberEls: [row],
            };
            hunks.push(active);
          } else {
            active.endIdx = rowIdx;
            if (hasAdd) active.hasAdd = true;
            if (hasDel) active.hasDel = true;
            if (active.memberEls.length < 12) active.memberEls.push(row);
          }
        } else {
          active = null;
        }
        rowIdx++;
      }
    }

    for (let i = 0; i < hunks.length; i++) {
      const h = hunks[i];
      h.kind = h.hasAdd && h.hasDel ? "mod" : h.hasAdd ? "add" : "del";
    }
    return { hunks, totalRows: rowIdx };
  }

  function updateHunkStepperUi() {
    const stepperEl = document.getElementById("diff-hunk-stepper");
    const counterEl = document.getElementById("hunk-step-counter");
    const total = _diffNav.hunks.length;
    if (stepperEl) {
      stepperEl.classList.toggle("is-hidden", total === 0 || isExploreMode());
    }
    if (counterEl && total > 0) {
      const idx =
        _diffNav.currentIndex >= 0 && _diffNav.currentIndex < total
          ? _diffNav.currentIndex
          : 0;
      counterEl.textContent = `${idx + 1}/${total}`;
    }
    const trackEl = document.getElementById("diff-overview-track");
    if (trackEl) {
      const markers = trackEl.querySelectorAll(".diff-overview-marker");
      for (let i = 0; i < markers.length; i++) {
        markers[i].classList.toggle("is-active", i === _diffNav.currentIndex);
      }
    }
  }

  function updateOverviewRulerThumb() {
    const rulerEl = document.getElementById("diff-overview-ruler");
    const thumbEl = document.getElementById("diff-overview-thumb");
    const reader = document.getElementById("reader-pane");
    if (
      !rulerEl ||
      !thumbEl ||
      !reader ||
      rulerEl.classList.contains("is-hidden")
    ) {
      return;
    }
    const scrollH = reader.scrollHeight || 1;
    const clientH = reader.clientHeight || 1;
    const scrollTop = reader.scrollTop || 0;
    const heightPct = Math.min(100, Math.max(0, (clientH / scrollH) * 100));
    const maxTopPct = Math.max(0, 100 - heightPct);
    const topPct = Math.min(
      maxTopPct,
      Math.max(0, (scrollTop / scrollH) * 100),
    );
    thumbEl.style.top = `${topPct.toFixed(3)}%`;
    thumbEl.style.height = `${heightPct.toFixed(3)}%`;
  }

  function renderOverviewRuler() {
    const rulerEl = document.getElementById("diff-overview-ruler");
    const trackEl = document.getElementById("diff-overview-track");
    if (!rulerEl || !trackEl) return;
    const show =
      state.displayMode === "reader" &&
      !isExploreMode() &&
      _diffNav.isFullFile &&
      _diffNav.hunks.length > 0 &&
      _diffNav.totalRows > 0;
    rulerEl.classList.toggle("is-hidden", !show);
    if (!show) return;

    const totalRows = _diffNav.totalRows;
    const totalHunks = _diffNav.hunks.length;
    const parts = [
      `<div class="diff-overview-thumb" id="diff-overview-thumb"></div>`,
    ];
    for (let i = 0; i < totalHunks; i++) {
      const h = _diffNav.hunks[i];
      const topPct = (h.startIdx / totalRows) * 100;
      const heightPct = ((h.endIdx - h.startIdx + 1) / totalRows) * 100;
      const kindLabel =
        h.kind === "add"
          ? "addition"
          : h.kind === "del"
            ? "deletion"
            : "modification";
      const activeCls = i === _diffNav.currentIndex ? " is-active" : "";
      parts.push(
        `<button type="button" class="diff-overview-marker kind-${h.kind}${activeCls}" data-ruler-hunk="${i}" style="top:${topPct.toFixed(3)}%;height:${heightPct.toFixed(3)}%;" title="Diff hunk ${i + 1}/${totalHunks} (${kindLabel})" aria-label="Jump to diff hunk ${i + 1} of ${totalHunks}"></button>`,
      );
    }
    trackEl.innerHTML = parts.join("");
    updateOverviewRulerThumb();
  }

  function syncDiffNavOnScroll() {
    updateOverviewRulerThumb();
    const hunks = _diffNav.hunks;
    if (!hunks.length || state.displayMode !== "reader") return;
    const reader = document.getElementById("reader-pane");
    if (!reader || typeof reader.getBoundingClientRect !== "function") return;
    const readerRect = reader.getBoundingClientRect();
    const anchorY =
      readerRect.top + 34 + Math.max(0, reader.clientHeight - 34) * 0.35;

    let bestIdx = 0;
    let foundAbove = false;
    for (let i = 0; i < hunks.length; i++) {
      const el = hunks[i].el;
      if (!el || typeof el.getBoundingClientRect !== "function") continue;
      const top = el.getBoundingClientRect().top;
      if (top <= anchorY) {
        bestIdx = i;
        foundAbove = true;
      } else {
        if (!foundAbove) bestIdx = i;
        break;
      }
    }
    if (bestIdx !== _diffNav.currentIndex) {
      _diffNav.currentIndex = bestIdx;
      updateHunkStepperUi();
    }
  }

  function scheduleDiffNavScrollSync() {
    if (_diffNav.scrollRaf) return;
    _diffNav.scrollRaf = requestAnimationFrame(() => {
      _diffNav.scrollRaf = 0;
      syncDiffNavOnScroll();
    });
  }

  function flashDiffHunk(hunk) {
    if (!hunk || !hunk.el) return;
    if (_diffNav.flashTimer) {
      clearTimeout(_diffNav.flashTimer);
      _diffNav.flashTimer = null;
    }
    const vp = document.getElementById("diff-viewport");
    if (vp) {
      vp.querySelectorAll(".is-hunk-flash, .is-hunk-flash-member").forEach(
        (el) => {
          el.classList.remove("is-hunk-flash", "is-hunk-flash-member");
        },
      );
    }
    // Force reflow so consecutive jumps to the same hunk replay the animation.
    void hunk.el.offsetWidth;
    hunk.el.classList.add("is-hunk-flash");
    const members = hunk.memberEls || [];
    for (let i = 1; i < members.length; i++) {
      members[i].classList.add("is-hunk-flash-member");
    }
    _diffNav.flashTimer = setTimeout(() => {
      _diffNav.flashTimer = null;
      if (hunk.el) hunk.el.classList.remove("is-hunk-flash");
      for (let i = 1; i < members.length; i++) {
        if (members[i]) members[i].classList.remove("is-hunk-flash-member");
      }
    }, 1200);
  }

  function jumpToDiffHunk(targetIdx) {
    const hunks = _diffNav.hunks;
    if (!hunks.length) return;
    const total = hunks.length;
    const idx = ((targetIdx % total) + total) % total;
    const hunk = hunks[idx];
    if (!hunk || !hunk.el) return;
    _diffNav.currentIndex = idx;
    updateHunkStepperUi();

    const reader = document.getElementById("reader-pane");
    if (
      reader &&
      typeof reader.getBoundingClientRect === "function" &&
      typeof hunk.el.getBoundingClientRect === "function" &&
      reader.clientHeight > 0
    ) {
      const fgPanel = document.getElementById("file-graph-panel");
      const fgHeight =
        fgPanel && !fgPanel.classList.contains("is-hidden")
          ? fgPanel.clientHeight || 224
          : 0;
      const topChrome = 34 + fgHeight;
      const availH = Math.max(120, reader.clientHeight - topChrome);
      const desiredOffset = topChrome + Math.round(availH * 0.42);
      const delta =
        hunk.el.getBoundingClientRect().top -
        reader.getBoundingClientRect().top -
        desiredOffset;
      const targetTop = Math.max(0, reader.scrollTop + delta);
      if (typeof reader.scrollTo === "function") {
        reader.scrollTo({ top: targetTop, behavior: "smooth" });
      } else {
        reader.scrollTop = targetTop;
      }
    } else if (typeof hunk.el.scrollIntoView === "function") {
      hunk.el.scrollIntoView({ behavior: "smooth", block: "center" });
    }
    flashDiffHunk(hunk);
  }

  function stepDiffHunk(delta) {
    const hunks = _diffNav.hunks;
    if (!hunks.length) return;
    const total = hunks.length;
    const cur = _diffNav.currentIndex;
    const reader = document.getElementById("reader-pane");
    const readerRect =
      reader && typeof reader.getBoundingClientRect === "function"
        ? reader.getBoundingClientRect()
        : null;

    let nextIdx;
    if (cur < 0) {
      nextIdx = delta > 0 ? 0 : total - 1;
    } else if (
      delta > 0 &&
      cur === 0 &&
      readerRect &&
      hunks[0].el &&
      typeof hunks[0].el.getBoundingClientRect === "function" &&
      hunks[0].el.getBoundingClientRect().top > readerRect.bottom - 24
    ) {
      nextIdx = 0;
    } else if (
      delta < 0 &&
      cur === total - 1 &&
      readerRect &&
      hunks[total - 1].el &&
      typeof hunks[total - 1].el.getBoundingClientRect === "function" &&
      hunks[total - 1].el.getBoundingClientRect().bottom < readerRect.top + 34
    ) {
      nextIdx = total - 1;
    } else {
      nextIdx = (cur + delta + total) % total;
    }
    jumpToDiffHunk(nextIdx);
  }

  function refreshDiffNavigation(isFullFile) {
    const viewportEl = document.getElementById("diff-viewport");
    const { hunks, totalRows } = scanDiffHunks(viewportEl);
    _diffNav.hunks = hunks;
    _diffNav.totalRows = totalRows;
    _diffNav.isFullFile = Boolean(isFullFile);
    _diffNav.currentIndex = hunks.length > 0 ? 0 : -1;
    updateHunkStepperUi();
    renderOverviewRuler();
    scheduleDiffNavScrollSync();
  }

  // ===== Render Reader Mode =====
  function renderReaderPane(model) {
    const codeHeaderEl = document.getElementById("code-header");
    const placeEl = document.getElementById("place-strip");
    const internalsEl = document.getElementById("internals-panel");
    const fileGraphEl = document.getElementById("file-graph-panel");
    const viewportEl = document.getElementById("diff-viewport");
    const explore = isExploreMode();

    viewportEl.classList.toggle("is-wrap", state.wrapLines);

    const trailBackBtn =
      state.trail.length > 0
        ? `<button type="button" class="pill-btn" id="trail-back-btn" title="Go back (Alt+←)">← Back</button>`
        : "";

    const renderCommonControls = (opts) => {
      const showAstCtrl = !explore && !opts.isFullFile;
      const diffCtrl = explore
        ? ""
        : `<div class="segmented-control" role="group" aria-label="Diff layout">
            <button type="button" class="seg-btn ${state.diffMode === "unified" ? "is-active" : ""}" data-diff-mode="unified">Unified</button>
            <button type="button" class="seg-btn ${state.diffMode === "split" ? "is-active" : ""}" data-diff-mode="split">Split</button>
          </div>${
            showAstCtrl
              ? `<button type="button" class="pill-btn ast-diff-btn${state.astDiff ? " is-on" : ""}" id="toggle-ast-diff-btn" aria-pressed="${state.astDiff}" title="Toggle opt-in structural AST token diff">AST Diff</button>${opts.astFallback ? `<span class="ast-fallback-badge" title="Structural AST diff fell back to line diff (${escapeHtml(opts.astFallback)})">Line fallback</span>` : ""}`
              : ""
          }${
            !explore
              ? `<button type="button" class="pill-btn inlay-diff-btn${state.inlayDiffs ? " is-on" : ""}" id="toggle-inlay-diffs-btn" aria-pressed="${state.inlayDiffs}" title="Toggle opt-in inline LSP-style type & call-target diff inlays">Inlays</button>`
              : ""
          }`;
      const wrapCtrl = `<div class="segmented-control" role="group" aria-label="Line wrapping">
          <button type="button" class="seg-btn ${state.wrapLines ? "is-active" : ""}" data-wrap="true">Wrap</button>
          <button type="button" class="seg-btn ${!state.wrapLines ? "is-active" : ""}" data-wrap="false">Scroll</button>
        </div>`;
      let scopeCtrl = "";
      if (opts.canFilesFull) {
        scopeCtrl = `<div class="segmented-control" role="group" aria-label="File context">
          <button type="button" class="seg-btn ${state.filesFullView ? "is-active" : ""}" data-files-full="true">Full file</button>
          <button type="button" class="seg-btn ${!state.filesFullView ? "is-active" : ""}" data-files-full="false">Changes only</button>
        </div>`;
      } else if (opts.canWhole || opts.canSymbolFullFile) {
        const isFullFile = Boolean(
          opts.canSymbolFullFile && state.symbolFullFile,
        );
        const isSymbol = !isFullFile && (state.wholeBody || !opts.canWhole);
        const isChanges = !isFullFile && opts.canWhole && !state.wholeBody;
        scopeCtrl = `<div class="segmented-control" role="group" aria-label="Symbol context">
          <button type="button" class="seg-btn ${isSymbol ? "is-active" : ""}" data-symbol-view="symbol">Symbol</button>
          ${opts.canWhole ? `<button type="button" class="seg-btn ${isChanges ? "is-active" : ""}" data-symbol-view="changes">Changes only</button>` : ""}
          ${opts.canSymbolFullFile ? `<button type="button" class="seg-btn ${isFullFile ? "is-active" : ""}" data-symbol-view="full_file">Full file</button>` : ""}
        </div>`;
      } else if (opts.canExploreFull) {
        scopeCtrl = `<button type="button" class="pill-btn" id="explore-full-toggle">${state.exploreFullFile ? "Symbol only" : "Full file"}</button>`;
      }
      const hunkStepper = explore
        ? ""
        : `<div class="diff-hunk-stepper is-hidden" id="diff-hunk-stepper" role="group" aria-label="Diff hunk navigation">
            <button type="button" class="hunk-step-btn" id="hunk-prev-btn" data-hunk-step="-1" title="Previous diff hunk ([)" aria-label="Previous diff hunk">↑</button>
            <span class="hunk-step-counter" id="hunk-step-counter" title="Current diff hunk">1/1</span>
            <button type="button" class="hunk-step-btn" id="hunk-next-btn" data-hunk-step="1" title="Next diff hunk (])" aria-label="Next diff hunk">↓</button>
          </div>`;
      const lookBtn =
        explore || !opts.lookTarget
          ? ""
          : `<button type="button" class="mark-looked-btn ${opts.looked ? "is-looked" : ""}" id="reader-mark-looked-btn"><span>${opts.looked ? "✓ Looked" : "Mark looked"}</span><kbd class="kbd-hint">L</kbd></button>`;
      return `<div class="code-header-controls">${diffCtrl}${wrapCtrl}${scopeCtrl}${hunkStepper}${lookBtn}</div>`;
    };

    if (state.lens === "files") {
      const file = state.selectedFile ? _fileMap.get(state.selectedFile) : null;
      if (!file) {
        codeHeaderEl.innerHTML = "";
        placeEl.classList.add("is-hidden");
        internalsEl.classList.add("is-hidden");
        viewportEl.innerHTML = `<div class="empty-state"><div class="empty-state-title">No file selected</div></div>`;
        refreshDiffNavigation(false);
        return;
      }

      const { dir, name } = splitPath(file.path);
      const looked = isFileLooked(file.path);
      const canFilesFull =
        !explore &&
        !!(
          file.new_lines &&
          file.new_lines.length > 0 &&
          (file.hunks || []).length > 0
        );
      const isFilesFullFile = Boolean(canFilesFull && state.filesFullView);
      const stTag = explore
        ? ""
        : `<span class="status-tag st-${escapeHtml(file.change || "modified")}">${escapeHtml(file.change || "modified")}</span>`;
      const fg = buildFileInternalGraph(file.path, explore);
      const fgBtnHtml =
        fg.nodes.length > 0
          ? `<button type="button" class="pill-btn ${state.fileGraphOpen ? "is-on" : ""}" id="toggle-file-graph-btn" title="Toggle interactive internal call & type graph for this file">File Graph (${fg.nodes.length}) ${state.fileGraphOpen ? "▾" : "▸"}</button>`
          : "";

      codeHeaderEl.innerHTML = `
        <div class="code-header-left">
          ${trailBackBtn}
          <span class="code-header-file"><span class="code-header-dir">${escapeHtml(dir)}</span><strong>${escapeHtml(name)}</strong></span>
          ${stTag}
          ${fgBtnHtml}
        </div>
        ${renderCommonControls({ canFilesFull, isFullFile: isFilesFullFile, lookTarget: true, looked })}
      `;

      renderFileGraphPanel(file.path, explore);

      // If an inline symbol is selected in Files lens, show its Place strip
      let focusNode = null;
      let focusLens = "flow";
      if (state.selectedFileSymbolId) {
        const fnN = buildNodeMap(dagForLens("flow")).get(
          state.selectedFileSymbolId,
        );
        const tyN = buildNodeMap(dagForLens("structure")).get(
          state.selectedFileSymbolId,
        );
        focusNode = fnN || tyN || null;
        focusLens = fnN ? "flow" : "structure";
      }

      if (focusNode && (state.showPlaceStrip || state.showInternalsBar)) {
        const m = buildLensModel(focusLens);
        if (state.showPlaceStrip) {
          placeEl.classList.remove("is-hidden");
          placeEl.innerHTML = renderPlaceStripHtml(focusNode, focusLens, m);
        } else {
          placeEl.classList.add("is-hidden");
          placeEl.innerHTML = "";
        }
        if (state.showInternalsBar) {
          internalsEl.classList.remove("is-hidden");
          internalsEl.innerHTML = renderInternalsPanelHtml(
            focusNode,
            focusLens,
            m,
            state.internalsOpen,
            'id="toggle-internals-btn"',
          );
        } else {
          internalsEl.classList.add("is-hidden");
          internalsEl.innerHTML = "";
        }
      } else {
        placeEl.classList.add("is-hidden");
        placeEl.innerHTML = "";
        internalsEl.classList.add("is-hidden");
        internalsEl.innerHTML = "";
      }

      const linkMaps = buildJumpLinksForFile(file.path);
      const hlStart = focusNode
        ? focusNode.status === "removed"
          ? focusNode.old_start_line
          : focusNode.start_line
        : 0;
      const hlEnd = focusNode
        ? focusNode.status === "removed"
          ? focusNode.old_end_line
          : focusNode.end_line
        : 0;
      const lineHl = (newLn, oldLn, kind) => {
        if (!focusNode || !hlStart || hlEnd < hlStart) return false;
        if (focusNode.status === "removed")
          return kind === "del" && oldLn >= hlStart && oldLn <= hlEnd;
        return !!(newLn && newLn >= hlStart && newLn <= hlEnd);
      };

      if (explore) {
        const { segments } = sliceLinesForExploreFile(
          file,
          hlStart,
          hlEnd,
          false,
        );
        viewportEl.innerHTML = renderDiffSegments(
          file.path,
          segments,
          linkMaps,
          true,
        );
        refreshDiffNavigation(false);
        return;
      }

      if (canFilesFull && state.filesFullView) {
        const fullSegs = buildFullFileDiffSegments(file, lineHl);
        viewportEl.innerHTML = renderDiffSegments(
          file.path,
          fullSegs,
          linkMaps,
          true,
        );
        refreshDiffNavigation(true);
        return;
      }

      const segs = (file.hunks || []).map((h, idx) => ({
        hunkKey: `${file.path}#hunk-${idx}`,
        header: h.header,
        lines: (h.lines || []).map((l) =>
          lineHl(l.new_line, l.old_line, l.kind)
            ? Object.assign({}, l, { highlight: true })
            : l,
        ),
      }));
      viewportEl.innerHTML = renderDiffSegments(
        file.path,
        segs,
        linkMaps,
        true,
      );
      refreshDiffNavigation(false);
      return;
    }

    // Control Flow or Structure Reader
    if (fileGraphEl) {
      fileGraphEl.classList.add("is-hidden");
      fileGraphEl.innerHTML = "";
    }
    const nodeId = state.selectedNodeId[state.lens];
    const node = nodeId ? model.nodeById.get(nodeId) : null;
    if (!node) {
      codeHeaderEl.innerHTML = "";
      placeEl.classList.add("is-hidden");
      internalsEl.classList.add("is-hidden");
      viewportEl.innerHTML = `<div class="empty-state"><div class="empty-state-title">Select a symbol</div><div>Pick an item from the Focus Rail or press ⌘K.</div></div>`;
      refreshDiffNavigation(false);
      return;
    }

    const file = getSourceFileForNode(node);
    const member =
      (state.selectedMemberId &&
        (node.members || []).find((m) => m.id === state.selectedMemberId)) ||
      null;
    let segments = [];
    let canWhole = false;
    let canExploreFull = false;
    const canSymbolFullFile =
      !explore && !!(file && file.new_lines && file.new_lines.length > 0);
    const showSymbolFullFile = canSymbolFullFile && state.symbolFullFile;

    if (explore) {
      const sStart = member ? member.start_line : node.start_line;
      const sEnd = member ? member.end_line : node.end_line;
      const sliced = sliceLinesForExploreFile(
        file,
        sStart,
        sEnd,
        !state.exploreFullFile,
      );
      segments = sliced.segments;
      canExploreFull = sliced.canToggleFull;
    } else {
      const sliced = sliceLinesForNode(file, node, member, state.wholeBody);
      canWhole = sliced.canToggleWhole;
      if (showSymbolFullFile) {
        const hlStart =
          node.status === "removed"
            ? node.old_start_line || node.start_line
            : member
              ? member.start_line
              : node.start_line;
        const hlEnd =
          node.status === "removed"
            ? node.old_end_line || node.end_line
            : member
              ? member.end_line
              : node.end_line;
        const lineHl = (newLn, oldLn, kind) => {
          if (!hlStart || hlEnd < hlStart) return false;
          if (node.status === "removed")
            return kind === "del" && oldLn >= hlStart && oldLn <= hlEnd;
          return !!(newLn && newLn >= hlStart && newLn <= hlEnd);
        };
        segments = buildFullFileDiffSegments(file, lineHl);
      } else {
        segments = sliced.segments;
      }
    }

    const { dir, name } = splitPath(node.file || "");
    const looked = isNodeLooked(node.id);
    const stTag = renderNodeStatusTags(node, explore);
    const astContext =
      !explore && !showSymbolFullFile ? ensureAstDiffForNode(node) : null;
    const astFallback =
      astContext && astContext.fallback
        ? astContext.fallbackReason || "fallback"
        : null;

    const mainRefsKey = `main:${node.id}`;
    const isMainRefsOpen = state.openRefsPanels.has(mainRefsKey);
    const mainRefsBtnHtml =
      node.status === "removed"
        ? ""
        : `<button type="button" class="pill-btn refs-toggle-btn${isMainRefsOpen ? " is-on" : ""}" data-toggle-refs="${escapeHtml(mainRefsKey)}" data-refs-symbol="${escapeHtml(node.id)}" title="Peek all references to ${escapeHtml(displayQualName(node))} across the repo">${escapeHtml(formatRefsButtonLabel(node.id))}</button>`;

    codeHeaderEl.innerHTML = `
      <div class="code-header-left">
        ${trailBackBtn}
        <span class="code-header-file"><span class="code-header-dir">${escapeHtml(dir)}</span><strong>${escapeHtml(name || node.file)}</strong></span>
        ${stTag}
        ${mainRefsBtnHtml}
      </div>
      ${renderCommonControls({ canWhole, canSymbolFullFile, canExploreFull, isFullFile: Boolean(showSymbolFullFile), lookTarget: node.changed, looked, astFallback })}
    `;

    if (state.showPlaceStrip) {
      placeEl.classList.remove("is-hidden");
      placeEl.innerHTML = renderPlaceStripHtml(node, state.lens, model);
    } else {
      placeEl.classList.add("is-hidden");
      placeEl.innerHTML = "";
    }

    if (state.showInternalsBar) {
      internalsEl.classList.remove("is-hidden");
      internalsEl.innerHTML = renderInternalsPanelHtml(
        node,
        state.lens,
        model,
        state.internalsOpen,
        'id="toggle-internals-btn"',
      );
    } else {
      internalsEl.classList.add("is-hidden");
      internalsEl.innerHTML = "";
    }

    const linkMaps = buildJumpLinksForFile(node.file);
    const displaySegments =
      !showSymbolFullFile && (!explore || !state.exploreFullFile)
        ? dedentSegments(segments)
        : segments;
    const mainRefsPanelHtml = isMainRefsOpen
      ? renderReferencesPanelHtml(
          mainRefsKey,
          node.id,
          displayQualName(node),
          0,
        )
      : "";
    viewportEl.innerHTML =
      mainRefsPanelHtml +
      renderDiffSegments(
        node.file,
        displaySegments,
        linkMaps,
        true,
        astContext,
      );
    refreshDiffNavigation(Boolean(showSymbolFullFile));
  }

  // ===== REAL Interactive Pan/Zoom Graph Canvas =====
  const GRAPH_AUTO_FOCUS_THRESHOLD = 180;
  const GRAPH_FOCUS_CAP = 150;
  // Long-edge routing is skipped above these sizes to bound layout cost.
  const GRAPH_WAYPOINT_NODE_CAP = 600;
  const GRAPH_WAYPOINT_CAP = 1500;

  function selectFocusedGraphNodeIds(lens, model) {
    const totalVisible = model.visibleIds.size;
    if (totalVisible <= GRAPH_AUTO_FOCUS_THRESHOLD || state.graphShowAll) {
      return { ids: new Set(model.visibleIds), isFocused: false, totalVisible };
    }

    const picked = new Set();
    const anchor =
      (state.graphSelectedNodeId &&
        model.visibleIds.has(state.graphSelectedNodeId) &&
        state.graphSelectedNodeId) ||
      (state.selectedNodeId[lens] &&
        model.visibleIds.has(state.selectedNodeId[lens]) &&
        state.selectedNodeId[lens]) ||
      null;

    const addNeighborhood = (startId, maxHops) => {
      if (!startId || !model.visibleIds.has(startId)) return;
      const visited = new Set([startId]);
      const queue = [{ id: startId, depth: 0 }];
      picked.add(startId);
      let head = 0;
      while (head < queue.length && picked.size < GRAPH_FOCUS_CAP) {
        const cur = queue[head++];
        if (cur.depth >= maxHops) continue;
        const out = model.adjOut.get(cur.id) || [];
        for (let i = 0; i < out.length && picked.size < GRAPH_FOCUS_CAP; i++) {
          const nxt = out[i].to;
          if (!visited.has(nxt) && model.visibleIds.has(nxt)) {
            visited.add(nxt);
            picked.add(nxt);
            queue.push({ id: nxt, depth: cur.depth + 1 });
          }
        }
        const inc = model.incomingVisible.get(cur.id) || [];
        for (let i = 0; i < inc.length && picked.size < GRAPH_FOCUS_CAP; i++) {
          const prv = inc[i].from;
          if (!visited.has(prv) && model.visibleIds.has(prv)) {
            visited.add(prv);
            picked.add(prv);
            queue.push({ id: prv, depth: cur.depth + 1 });
          }
        }
      }
    };

    if (anchor) {
      addNeighborhood(anchor, 2);
    }

    // If anchor had a tiny neighborhood or no anchor, fill with top changed entrypoints + immediate callees
    if (picked.size < 24) {
      const seedIds = [];
      for (
        let i = 0;
        i < model.mainRows.length && seedIds.length < GRAPH_FOCUS_CAP;
        i++
      ) {
        const r = model.mainRows[i];
        if (r.kind === "node" && r.depth === 0) seedIds.push(r.nodeId);
      }
      if (seedIds.length === 0) {
        for (
          let i = 0;
          i < model.reviewableIds.length && seedIds.length < GRAPH_FOCUS_CAP;
          i++
        ) {
          seedIds.push(model.reviewableIds[i]);
        }
      }
      for (
        let i = 0;
        i < seedIds.length && picked.size < GRAPH_FOCUS_CAP;
        i++
      ) {
        const sid = seedIds[i];
        if (!model.visibleIds.has(sid)) continue;
        picked.add(sid);
        const out = model.adjOut.get(sid) || [];
        for (let j = 0; j < out.length && picked.size < GRAPH_FOCUS_CAP; j++) {
          if (model.visibleIds.has(out[j].to)) picked.add(out[j].to);
        }
      }
    }

    return { ids: picked, isFocused: true, totalVisible };
  }

  function buildGraphLayout(lens, model) {
    const nodeById = model.nodeById;
    const explore = isExploreMode();

    // Base visible nodes on canvas (auto-focused subgraph for > 180 nodes unless Show All is active)
    const focusInfo = selectFocusedGraphNodeIds(lens, model);
    const canvasNodeIds = focusInfo.ids;
    const canvasNodes = [];
    const canvasEdges = [];
    const bridgePills = [];

    for (const id of canvasNodeIds) {
      const n = nodeById.get(id);
      if (n) canvasNodes.push(n);
    }

    // Collect edges between visible nodes (including bridge edges & expandable bridge pills!)
    const seenEdgeKey = new Set();
    const edgeSources =
      canvasNodeIds.size < model.adjOut.size
        ? canvasNodeIds
        : model.adjOut.keys();
    for (const fromId of edgeSources) {
      if (!canvasNodeIds.has(fromId)) continue;
      const list = model.adjOut.get(fromId);
      if (!list || list.length === 0) continue;
      for (const e of list) {
        if (!canvasNodeIds.has(e.to)) continue;
        const hops = e.bridge_hops || [];
        const bKey = `${lens}:${fromId}->${e.to}:${hops.join(",")}`;
        if (hops.length > 0) {
          const expanded =
            !state.collapseBridges || state.expandedCanvasBridges.has(bKey);
          if (!expanded) {
            const pillId = `pill::${bKey}`;
            bridgePills.push({
              id: pillId,
              bridgeKey: bKey,
              from: fromId,
              to: e.to,
              hops,
              edge: e,
            });
            canvasEdges.push({
              from: fromId,
              to: pillId,
              status: edgeStatus(e),
              confidence: e.confidence,
              isBridgeSegment: true,
              bridgeKey: bKey,
            });
            canvasEdges.push({
              from: pillId,
              to: e.to,
              status: edgeStatus(e),
              confidence: e.confidence,
              isBridgeSegment: true,
              bridgeKey: bKey,
            });
          } else {
            // Insert actual intermediate unchanged nodes B -> C -> D onto canvas!
            let prev = fromId;
            for (const hopId of hops) {
              if (!canvasNodeIds.has(hopId)) {
                canvasNodeIds.add(hopId);
                const hn = nodeById.get(hopId) || {
                  id: hopId,
                  name: hopId.split("::").pop() || hopId,
                  qualified_name: hopId,
                  file: "",
                  start_line: 0,
                  end_line: 0,
                  status: "unchanged",
                  changed: false,
                  topo_layer: 0,
                };
                canvasNodes.push(
                  Object.assign({}, hn, { _expandedBridgeKey: bKey }),
                );
              }
              const ek = `${prev}->${hopId}`;
              if (!seenEdgeKey.has(ek)) {
                seenEdgeKey.add(ek);
                canvasEdges.push({
                  from: prev,
                  to: hopId,
                  status: "preserved",
                  confidence: e.confidence,
                  isBridgeHopEdge: true,
                  bridgeKey: bKey,
                });
              }
              prev = hopId;
            }
            const ekLast = `${prev}->${e.to}`;
            if (!seenEdgeKey.has(ekLast)) {
              seenEdgeKey.add(ekLast);
              canvasEdges.push({
                from: prev,
                to: e.to,
                status: edgeStatus(e),
                confidence: e.confidence,
                isBridgeHopEdge: true,
                bridgeKey: bKey,
              });
            }
          }
        } else {
          const ek = `${fromId}->${e.to}:${edgeStatus(e)}`;
          if (!seenEdgeKey.has(ek)) {
            seenEdgeKey.add(ek);
            canvasEdges.push({
              from: fromId,
              to: e.to,
              status: edgeStatus(e),
              confidence: e.confidence,
              dispatch: e.dispatch,
              reason: e.reason,
            });
          }
        }
      }
    }

    const allItems = [
      ...canvasNodes.map((n) => ({ id: n.id, kind: "node", node: n })),
      ...bridgePills.map((p) => ({ id: p.id, kind: "pill", pill: p })),
    ];
    if (allItems.length === 0) {
      return {
        items: [],
        edges: [],
        pos: new Map(),
        bounds: { w: 400, h: 300 },
        adjMap: new Map(),
      };
    }

    // Connectivity between the real items (nodes + bridge pills).
    const outMap = new Map();
    const inMap = new Map();
    for (const it of allItems) {
      outMap.set(it.id, []);
      inMap.set(it.id, []);
    }
    for (const e of canvasEdges) {
      if (outMap.has(e.from) && inMap.has(e.to) && e.from !== e.to) {
        outMap.get(e.from).push(e.to);
        inMap.get(e.to).push(e.from);
      }
    }

    // A symbol with no edge to anything else on the canvas is not part of the
    // flow. Ranked into the caller/callee columns it reads as a callee, so
    // these get their own labelled block under the graph instead.
    const flowItems = [];
    const looseItems = [];
    for (const it of allItems) {
      if (outMap.get(it.id).length === 0 && inMap.get(it.id).length === 0) {
        looseItems.push(it);
      } else {
        flowItems.push(it);
      }
    }

    // Rank = longest path over the edges that are actually drawn (callers
    // left, callees right). A DFS finds the back edges of any cycle and keeps
    // them out of the ranking, so a cycle cannot stretch the graph.
    const rank = new Map();
    const backEdges = new Set();
    const topo = [];
    const visit = new Map(); // 1 = on the DFS stack, 2 = finished
    for (const root of flowItems) {
      if (visit.has(root.id)) continue;
      const stack = [{ id: root.id, i: 0 }];
      visit.set(root.id, 1);
      while (stack.length > 0) {
        const top = stack[stack.length - 1];
        const outs = outMap.get(top.id);
        if (top.i < outs.length) {
          const nxt = outs[top.i++];
          const seen = visit.get(nxt);
          if (seen === 1) {
            backEdges.add(`${top.id}\u0000${nxt}`);
          } else if (!seen) {
            visit.set(nxt, 1);
            stack.push({ id: nxt, i: 0 });
          }
        } else {
          visit.set(top.id, 2);
          topo.push(top.id);
          stack.pop();
        }
      }
    }
    topo.reverse();
    const isBackEdge = (from, to) => backEdges.has(`${from}\u0000${to}`);
    for (const id of topo) rank.set(id, 0);
    for (const id of topo) {
      const r = rank.get(id) + 1;
      for (const to of outMap.get(id)) {
        if (!isBackEdge(id, to) && rank.get(to) < r) rank.set(to, r);
      }
    }
    // Pull each root right, next to its nearest callee, so a caller is never
    // parked several columns away from the only thing it calls.
    for (const id of topo) {
      if (inMap.get(id).some((from) => !isBackEdge(from, id))) continue;
      let nearest = Infinity;
      for (const to of outMap.get(id)) {
        if (!isBackEdge(id, to)) nearest = Math.min(nearest, rank.get(to));
      }
      if (nearest !== Infinity) rank.set(id, nearest - 1);
    }

    const usedRanks = Array.from(new Set(rank.values())).sort((a, b) => a - b);
    const rankToCol = new Map();
    usedRanks.forEach((r, idx) => rankToCol.set(r, idx));
    const colOf = (id) => rankToCol.get(rank.get(id));
    const columns = usedRanks.map(() => []);
    for (const it of flowItems) columns[colOf(it.id)].push(it);

    // Layer-to-layer links used for ordering and placement. An edge that
    // crosses several columns gets an invisible waypoint in each one, which
    // reserves it a lane so it no longer runs behind unrelated nodes.
    const linkIn = new Map();
    const linkOut = new Map();
    for (const it of flowItems) {
      linkIn.set(it.id, []);
      linkOut.set(it.id, []);
    }
    const link = (a, b) => {
      linkOut.get(a).push(b);
      linkIn.get(b).push(a);
    };
    const routeLongEdges = flowItems.length <= GRAPH_WAYPOINT_NODE_CAP;
    let waypointCount = 0;
    for (const e of canvasEdges) {
      if (!rank.has(e.from) || !rank.has(e.to) || e.from === e.to) continue;
      const cf = colOf(e.from);
      const ct = colOf(e.to);
      if (ct <= cf) continue; // back edge: drawn as a loop over the top
      if (
        ct - cf === 1 ||
        !routeLongEdges ||
        waypointCount > GRAPH_WAYPOINT_CAP
      ) {
        link(e.from, e.to);
        continue;
      }
      const route = [];
      let prev = e.from;
      for (let c = cf + 1; c < ct; c++) {
        const id = `wp::${waypointCount++}`;
        columns[c].push({ id, kind: "wp" });
        linkIn.set(id, []);
        linkOut.set(id, []);
        link(prev, id);
        route.push(id);
        prev = id;
      }
      link(prev, e.to);
      e.route = route;
    }

    const sourceOrderKey = (it) =>
      it.kind === "node" ? it.node.file + ":" + it.node.start_line : it.id;
    const bySourceOrder = (a, b) =>
      fastStrCmp(sourceOrderKey(a), sourceOrderKey(b));
    for (const col of columns) col.sort(bySourceOrder);

    // Barycenter ordering sweeps to reduce edge crossings — O(V + E + V log V)
    const rowIdx = new Map();
    const setColRowIdx = (col) => {
      for (let idx = 0; idx < col.length; idx++) rowIdx.set(col[idx].id, idx);
    };
    for (let c = 0; c < columns.length; c++) setColRowIdx(columns[c]);
    const orderColumn = (col, neighbours) => {
      const score = new Map();
      for (let i = 0; i < col.length; i++) {
        const ns = neighbours.get(col[i].id);
        if (!ns || ns.length === 0) {
          score.set(col[i].id, i);
        } else {
          let sum = 0;
          for (let j = 0; j < ns.length; j++) sum += rowIdx.get(ns[j]) || 0;
          score.set(col[i].id, sum / ns.length);
        }
      }
      col.sort((a, b) => score.get(a.id) - score.get(b.id));
      setColRowIdx(col);
    };
    const baryPasses = flowItems.length > 400 ? 1 : 4;
    for (let pass = 0; pass < baryPasses; pass++) {
      for (let c = 1; c < columns.length; c++) orderColumn(columns[c], linkIn);
      for (let c = columns.length - 2; c >= 0; c--) {
        orderColumn(columns[c], linkOut);
      }
    }

    // Sizes. A node is as wide as the longest label in its column, so names
    // are only elided past NODE_MAX_W.
    const NODE_MIN_W = 150;
    const NODE_MAX_W = 360;
    const NODE_H = 46;
    const PILL_W = 122;
    const PILL_H = 26;
    const WAYPOINT_H = 8;
    const COL_GAP = 64;
    const ROW_GAP = 16;
    const PAD = 20;
    const LABEL_CHAR_W = 6.95; // advance of the 11.5px mono label
    const SUB_CHAR_W = 5.8; // average advance of the 10px file line
    const LABEL_INSET = explore ? 24 : 38; // left pad + room for the ✓ mark
    const maxLabelChars =
      Math.floor((NODE_MAX_W - LABEL_INSET) / LABEL_CHAR_W) - 2;

    for (const it of allItems) {
      if (it.kind !== "node") continue;
      it.label = graphNodeLabel(it.node, maxLabelChars);
      const labelW =
        (it.label.owner.length + it.label.name.length + 2) * LABEL_CHAR_W +
        LABEL_INSET;
      const subW = it.label.sub.length * SUB_CHAR_W + 24;
      it.width = Math.ceil(
        Math.max(NODE_MIN_W, Math.min(NODE_MAX_W, Math.max(labelW, subW))),
      );
    }
    const heightOf = (it) =>
      it.kind === "node" ? NODE_H : it.kind === "pill" ? PILL_H : WAYPOINT_H;

    const pos = new Map();
    let curX = PAD;
    let tallest = 0;
    for (const col of columns) {
      let colW = 0;
      for (const it of col) {
        if (it.kind === "node") colW = Math.max(colW, it.width);
        else if (it.kind === "pill") colW = Math.max(colW, PILL_W);
      }
      if (colW === 0) colW = 28;
      let y = 0;
      for (const it of col) {
        const h = heightOf(it);
        const w = it.kind === "pill" ? PILL_W : colW;
        pos.set(it.id, { x: curX + (colW - w) / 2, y, w, h, item: it });
        y += h + ROW_GAP;
      }
      tallest = Math.max(tallest, y - ROW_GAP);
      curX += colW + COL_GAP;
    }
    const flowW = flowItems.length > 0 ? curX - COL_GAP + PAD : 0;
    for (const col of columns) {
      if (col.length === 0) continue;
      const last = pos.get(col[col.length - 1].id);
      const shift = (tallest - (last.y + last.h)) / 2;
      for (const it of col) pos.get(it.id).y += shift;
    }

    // Vertical placement: move every item toward the mean of its neighbours
    // while keeping the column order and spacing. Solved per column as an
    // isotonic regression (pool adjacent violators), so it is exact and O(n).
    const relaxColumn = (col) => {
      const offsets = new Array(col.length);
      const blocks = [];
      let off = 0;
      for (let i = 0; i < col.length; i++) {
        const id = col[i].id;
        const p = pos.get(id);
        offsets[i] = off;
        off += p.h + ROW_GAP;
        let sum = 0;
        let count = 0;
        for (const nid of linkIn.get(id)) {
          const q = pos.get(nid);
          sum += q.y + q.h / 2;
          count++;
        }
        for (const nid of linkOut.get(id)) {
          const q = pos.get(nid);
          sum += q.y + q.h / 2;
          count++;
        }
        const want = count > 0 ? sum / count - p.h / 2 : p.y;
        // Waypoints weigh more so long edges stay straight.
        const weight = count === 0 ? 0.05 : col[i].kind === "wp" ? 3 : 1;
        blocks.push({
          sum: weight * (want - offsets[i]),
          weight,
          count: 1,
        });
        while (blocks.length > 1) {
          const b = blocks[blocks.length - 1];
          const a = blocks[blocks.length - 2];
          if (a.sum / a.weight <= b.sum / b.weight) break;
          a.sum += b.sum;
          a.weight += b.weight;
          a.count += b.count;
          blocks.pop();
        }
      }
      let i = 0;
      for (const b of blocks) {
        const base = b.sum / b.weight;
        for (let k = 0; k < b.count; k++, i++) {
          pos.get(col[i].id).y = base + offsets[i];
        }
      }
    };
    const relaxSweeps = flowItems.length > 400 ? 2 : 8;
    for (let sweep = 0; sweep < relaxSweeps; sweep++) {
      if (sweep % 2 === 0) {
        for (let c = 0; c < columns.length; c++) relaxColumn(columns[c]);
      } else {
        for (let c = columns.length - 1; c >= 0; c--) relaxColumn(columns[c]);
      }
    }

    let minY = Infinity;
    let flowBottom = PAD;
    for (const col of columns) {
      for (const it of col) minY = Math.min(minY, pos.get(it.id).y);
    }
    for (const col of columns) {
      for (const it of col) {
        const p = pos.get(it.id);
        p.y = Math.round(p.y - minY + PAD);
        p.x = Math.round(p.x);
        flowBottom = Math.max(flowBottom, p.y + p.h);
      }
    }

    // Unconnected symbols: a grid under the flow, in source order.
    let looseGroup = null;
    let boundsW = flowW;
    let boundsH = flowBottom + PAD;
    if (looseItems.length > 0) {
      looseItems.sort(bySourceOrder);
      let cellW = NODE_MIN_W;
      for (const it of looseItems) cellW = Math.max(cellW, it.width);
      const GRID_GAP_X = 16;
      const GRID_GAP_Y = 12;
      const wantCols =
        flowItems.length > 0
          ? Math.min(looseItems.length, 4)
          : Math.ceil(Math.sqrt(looseItems.length * 1.8));
      const availW = Math.max(
        flowW - PAD * 2,
        wantCols * (cellW + GRID_GAP_X) - GRID_GAP_X,
      );
      const gridCols = Math.max(
        1,
        Math.min(
          looseItems.length,
          Math.floor((availW + GRID_GAP_X) / (cellW + GRID_GAP_X)),
        ),
      );
      const top = flowItems.length > 0 ? flowBottom + 40 : PAD;
      const gridTop = top + 24;
      looseItems.forEach((it, i) => {
        pos.set(it.id, {
          x: PAD + (i % gridCols) * (cellW + GRID_GAP_X),
          y: gridTop + Math.floor(i / gridCols) * (NODE_H + GRID_GAP_Y),
          w: cellW,
          h: NODE_H,
          item: it,
        });
      });
      const gridRows = Math.ceil(looseItems.length / gridCols);
      looseGroup = { x: PAD, y: top + 10, count: looseItems.length };
      boundsW = Math.max(
        boundsW,
        PAD * 2 + gridCols * (cellW + GRID_GAP_X) - GRID_GAP_X,
      );
      boundsH = gridTop + gridRows * (NODE_H + GRID_GAP_Y) - GRID_GAP_Y + PAD;
    }

    return {
      items: allItems,
      edges: canvasEdges,
      pos,
      bounds: { w: Math.max(400, boundsW), h: Math.max(300, boundsH) },
      outMap,
      inMap,
      explore,
      looseGroup,
      isFocused: focusInfo.isFocused,
      shownCount: canvasNodes.length,
      totalVisible: focusInfo.totalVisible,
    };
  }

  // Label parts for a canvas node: the owner/qualifier is drawn quieter than
  // the symbol name, like the rail. Only names longer than `maxChars` are
  // elided, from the front, so the symbol name itself survives.
  function graphNodeLabel(n, maxChars) {
    const full = displayQualName(n);
    let owner = "";
    let name = full;
    if (n.kind !== "recursive_group") {
      const dot = full.lastIndexOf(".");
      const colons = full.lastIndexOf("::");
      const cut = Math.max(
        dot >= 0 ? dot + 1 : -1,
        colons >= 0 ? colons + 2 : -1,
      );
      if (cut > 0 && cut < full.length) {
        owner = full.slice(0, cut);
        name = full.slice(cut);
      }
    }
    if (owner.length + name.length > maxChars) {
      if (n.kind === "recursive_group") {
        // A cycle lists its members; keep the leading ones.
        name = `${name.slice(0, maxChars - 1)}…`;
      } else if (name.length >= maxChars - 1) {
        // Keep both ends: the start names the thing, the end tells siblings apart.
        const keep = maxChars - 1;
        const headLen = Math.ceil(keep * 0.45);
        owner = "";
        name = `${name.slice(0, headLen)}…${name.slice(name.length - (keep - headLen))}`;
      } else {
        owner = `…${owner.slice(owner.length - (maxChars - name.length - 1))}`;
      }
    }
    const line =
      n.status === "removed"
        ? n.old_start_line || n.start_line || 1
        : n.start_line || 1;
    const sub = n.file ? `${splitPath(n.file).name}:${line}` : n.kind || "";
    return { owner, name, sub, full };
  }

  function graphEdgePath(e, layout) {
    const a = layout.pos.get(e.from);
    const b = layout.pos.get(e.to);
    const r = (v) => Math.round(v * 10) / 10;
    if (b.x < a.x + a.w - 10) {
      // Back edge (or self loop): arc over the top of both nodes.
      const lift = Math.min(a.y, b.y) - 42;
      const ax = a.x + a.w / 2;
      const bx = b.x + b.w / 2;
      return `M ${r(ax)} ${r(a.y)} C ${r(ax)} ${r(lift)}, ${r(bx)} ${r(lift)}, ${r(bx)} ${r(b.y)}`;
    }
    let x = a.x + a.w;
    let y = a.y + a.h / 2;
    let d = `M ${r(x)} ${r(y)}`;
    const stops = [];
    for (const id of e.route || []) stops.push(layout.pos.get(id));
    stops.push(b);
    for (const s of stops) {
      const sx = s.x;
      const sy = s.y + s.h / 2;
      const dx = Math.max(24, (sx - x) * 0.5);
      d += ` C ${r(x + dx)} ${r(y)}, ${r(sx - dx)} ${r(sy)}, ${r(sx)} ${r(sy)}`;
      x = sx;
      y = sy;
      if (s.item.kind === "wp") {
        x = s.x + s.w;
        d += ` L ${r(x)} ${r(y)}`;
      }
    }
    return d;
  }

  function computeConnectedSubgraph(selectedId, layout) {
    if (!selectedId || !layout.pos.has(selectedId)) return null;
    const connected = new Set([selectedId]);
    // Upstream BFS
    const upQ = [selectedId];
    let head = 0;
    while (head < upQ.length) {
      const cur = upQ[head++];
      for (const p of layout.inMap.get(cur) || []) {
        if (!connected.has(p)) {
          connected.add(p);
          upQ.push(p);
        }
      }
    }
    // Downstream BFS
    const dnQ = [selectedId];
    head = 0;
    while (head < dnQ.length) {
      const cur = dnQ[head++];
      for (const k of layout.outMap.get(cur) || []) {
        if (!connected.has(k)) {
          connected.add(k);
          dnQ.push(k);
        }
      }
    }
    return connected;
  }

  let _graphTransformRaf = 0;
  let _graphGlideTimer = 0;
  // `glide` animates programmatic moves (reveal, zoom buttons). Direct
  // manipulation (drag, wheel) and Fit apply instantly.
  function applyGraphTransform(glide) {
    const vp = document.getElementById("graph-viewport-g");
    if (!vp) return;
    const { tx, ty, scale } = state.graphView;
    if (_graphGlideTimer) {
      clearTimeout(_graphGlideTimer);
      _graphGlideTimer = 0;
    }
    vp.classList.toggle("is-gliding", Boolean(glide));
    if (glide) {
      _graphGlideTimer = setTimeout(() => {
        _graphGlideTimer = 0;
        vp.classList.remove("is-gliding");
      }, 220);
    }
    vp.style.transform = `translate3d(${tx.toFixed(1)}px, ${ty.toFixed(1)}px, 0) scale(${scale.toFixed(3)})`;
    const zoomEl = document.getElementById("graph-reset-btn");
    if (zoomEl) zoomEl.textContent = `${Math.round(scale * 100)}%`;
  }

  function scheduleGraphTransform() {
    if (_graphTransformRaf) return;
    _graphTransformRaf = requestAnimationFrame(() => {
      _graphTransformRaf = 0;
      applyGraphTransform();
    });
  }

  // Zoom about a point of the canvas (its centre unless given), so the thing
  // under the cursor or in the middle of the view stays put.
  function zoomGraphBy(factor, cx, cy) {
    const wrap = document.getElementById("graph-canvas-wrap");
    if (!wrap) return;
    const rect = wrap.getBoundingClientRect();
    const px = typeof cx === "number" ? cx : rect.width / 2;
    const py = typeof cy === "number" ? cy : rect.height / 2;
    const view = state.graphView;
    const next = Math.max(0.2, Math.min(3.0, view.scale * factor));
    view.tx = px - (px - view.tx) * (next / view.scale);
    view.ty = py - (py - view.ty) * (next / view.scale);
    view.scale = next;
  }

  // Pan just far enough to bring a node inside the canvas (it can end up
  // under the drawer or off-screen when selected from the rail or keyboard).
  function revealGraphNode(nodeId) {
    const layout = window.__UHDIFF_GRAPH_LAYOUT;
    const wrap = document.getElementById("graph-canvas-wrap");
    const p = layout && nodeId ? layout.pos.get(nodeId) : null;
    if (!p || !wrap) return;
    const rect = wrap.getBoundingClientRect();
    if (rect.width === 0 || rect.height === 0) return;
    const view = state.graphView;
    const left = view.tx + p.x * view.scale;
    const top = view.ty + p.y * view.scale;
    const right = left + p.w * view.scale;
    const bottom = top + p.h * view.scale;
    const MARGIN = 24;
    const MARGIN_BOTTOM = 60; // clear of the floating controls
    let dx = 0;
    let dy = 0;
    if (left < MARGIN) dx = MARGIN - left;
    else if (right > rect.width - MARGIN) dx = rect.width - MARGIN - right;
    if (top < MARGIN) dy = MARGIN - top;
    else if (bottom > rect.height - MARGIN_BOTTOM) {
      dy = rect.height - MARGIN_BOTTOM - bottom;
    }
    if (dx === 0 && dy === 0) return;
    view.tx += dx;
    view.ty += dy;
    applyGraphTransform(true);
  }

  // Callers (dir < 0) or callees (dir > 0) of a canvas node, looking through
  // collapsed bridge pills to the node on their far side.
  function graphNeighbourNodes(layout, nodeId, dir) {
    const map = dir > 0 ? layout.outMap : layout.inMap;
    const found = [];
    const seen = new Set([nodeId]);
    const stack = (map.get(nodeId) || []).slice();
    while (stack.length > 0) {
      const cur = stack.pop();
      if (seen.has(cur)) continue;
      seen.add(cur);
      const p = layout.pos.get(cur);
      if (!p) continue;
      if (p.item.kind === "pill") stack.push(...(map.get(cur) || []));
      else found.push(cur);
    }
    return found;
  }

  // ←/→ in the graph: step to the nearest caller / callee of the selection.
  function stepGraphSelection(dir) {
    const layout = window.__UHDIFF_GRAPH_LAYOUT;
    const curId = state.graphSelectedNodeId;
    const cur = layout && curId ? layout.pos.get(curId) : null;
    if (!cur) return false;
    const curY = cur.y + cur.h / 2;
    let best = null;
    let bestDist = Infinity;
    for (const id of graphNeighbourNodes(layout, curId, dir)) {
      const p = layout.pos.get(id);
      const dist = Math.abs(p.y + p.h / 2 - curY) + Math.abs(p.x - cur.x) / 100;
      if (dist < bestDist) {
        bestDist = dist;
        best = id;
      }
    }
    if (!best) return false;
    selectNodeFast(best, { scrollIntoView: true });
    return true;
  }

  function setGraphHoverNode(nodeId) {
    const layout = window.__UHDIFF_GRAPH_LAYOUT;
    const cache = layout && layout._domCache;
    if (!cache || cache.hoverId === nodeId) return;
    cache.hoverId = nodeId;
    if (cache.edgeEls.length > 4000) return;
    for (let i = 0; i < cache.edgeEls.length; i++) {
      const entry = cache.edgeEls[i];
      entry.el.classList.toggle(
        "is-hover",
        Boolean(nodeId) && (entry.from === nodeId || entry.to === nodeId),
      );
    }
  }

  function updateGraphLookedInPlace(nodeId) {
    const layout = window.__UHDIFF_GRAPH_LAYOUT;
    const cache = layout && layout._domCache;
    if (!cache || isExploreMode()) return;
    const el = cache.nodeElById.get(nodeId);
    if (el) el.classList.toggle("is-looked", isNodeLooked(nodeId));
  }

  function updateGraphFocusControl(layout) {
    const controls = document.getElementById("graph-controls");
    if (!controls) return;
    let btn = document.getElementById("graph-focus-toggle-btn");
    if (!layout || layout.totalVisible <= GRAPH_AUTO_FOCUS_THRESHOLD) {
      if (btn) btn.remove();
      return;
    }
    if (!btn) {
      btn = document.createElement("button");
      btn.type = "button";
      btn.id = "graph-focus-toggle-btn";
      btn.className = "graph-ctrl-btn";
      controls.appendChild(btn);
    }
    if (layout.isFocused) {
      btn.classList.add("is-on");
      btn.textContent = `Showing ${layout.shownCount} of ${layout.totalVisible} · Show all`;
      btn.title =
        "Focused neighborhood subgraph for fast rendering. Click to show all nodes.";
    } else {
      btn.classList.remove("is-on");
      btn.textContent = `All ${layout.totalVisible} · Focus`;
      btn.title =
        "Showing all nodes. Click to switch back to focused neighborhood.";
    }
  }

  // Selection state on the already-rendered canvas: the selected node, the
  // lit caller/callee chain through it, and everything else dimmed.
  function applyGraphSelection(layout, selectedId) {
    const cache = layout._domCache;
    if (!cache) return;
    const connected = computeConnectedSubgraph(selectedId, layout);
    const fitSelBtn = document.getElementById("graph-fit-sel-btn");
    if (fitSelBtn) fitSelBtn.classList.toggle("is-hidden", !connected);
    for (let i = 0; i < cache.nodeEls.length; i++) {
      const entry = cache.nodeEls[i];
      entry.el.classList.toggle("is-selected", entry.id === selectedId);
      entry.el.classList.toggle(
        "is-dimmed",
        Boolean(connected && !connected.has(entry.id)),
      );
    }
    for (let i = 0; i < cache.pillEls.length; i++) {
      const entry = cache.pillEls[i];
      entry.el.classList.toggle(
        "is-dimmed",
        Boolean(connected && !connected.has(entry.pillId)),
      );
    }
    for (let i = 0; i < cache.edgeEls.length; i++) {
      const entry = cache.edgeEls[i];
      const dimmed = Boolean(
        connected && (!connected.has(entry.from) || !connected.has(entry.to)),
      );
      const lit = Boolean(connected) && !dimmed;
      entry.el.classList.toggle("is-dimmed", dimmed);
      entry.el.classList.toggle("is-lit", lit);
      if (entry.neutralMarker) {
        entry.el.setAttribute(
          "marker-end",
          lit ? "url(#g-arr-lit)" : "url(#g-arr-pres)",
        );
      }
    }
  }

  function selectGraphNodeFast(nodeId) {
    const lens = activeGraphLens();
    const model = buildLensModel(lens);
    state.graphSelectedNodeId = nodeId;
    if (nodeId) state.selectedNodeId[lens] = nodeId;
    updateRailSelectionInPlace(nodeId);

    const layout = window.__UHDIFF_GRAPH_LAYOUT;
    const svg = document.getElementById("graph-svg");
    // Re-render when there is no canvas yet, or when a focused subgraph is
    // active and the newly selected node is not on it.
    if (
      !svg ||
      !layout ||
      !layout._domCache ||
      (nodeId && layout.isFocused && !layout.pos.has(nodeId))
    ) {
      renderGraphCanvas(model);
      return;
    }

    const selectedId = nodeId && layout.pos.has(nodeId) ? nodeId : null;
    applyGraphSelection(layout, selectedId);
    // The drawer changes the canvas width, so reveal after it is laid out.
    renderGraphDrawer(lens, model);
    if (selectedId) revealGraphNode(selectedId);
  }

  // Fit a layout-space box (the whole graph by default) into the canvas,
  // clear of the floating controls and legend along the bottom.
  function fitGraphToCanvas(bounds, glide) {
    const wrap = document.getElementById("graph-canvas-wrap");
    if (!wrap || !bounds) return;
    const rect = wrap.getBoundingClientRect();
    const cw = Math.max(300, rect.width || 900);
    const ch = Math.max(240, rect.height || 600);
    const PAD_X = 12;
    const PAD_TOP = 8;
    let padBottom = 52;
    const legend = document.getElementById("graph-legend");
    if (legend && rect.height > 0) {
      // The legend stacks above the controls on a narrow canvas.
      padBottom = Math.max(
        padBottom,
        rect.bottom - legend.getBoundingClientRect().top + 8,
      );
    }
    const availW = cw - PAD_X * 2;
    const availH = ch - PAD_TOP - padBottom;
    const scale = Math.max(
      0.25,
      Math.min(1.15, Math.min(availW / bounds.w, availH / bounds.h)),
    );
    const ox = bounds.x || 0;
    const oy = bounds.y || 0;
    state.graphView.tx =
      Math.max(PAD_X, (cw - bounds.w * scale) / 2) - ox * scale;
    state.graphView.ty =
      Math.max(PAD_TOP, PAD_TOP + (availH - bounds.h * scale) / 2) - oy * scale;
    state.graphView.scale = scale;
    state.graphView.initialized = true;
    applyGraphTransform(glide);
  }

  // Zoom to the selected symbol. Its whole caller/callee chain is fitted when
  // that stays readable; otherwise the symbol is centred at a readable scale
  // and the rest of the chain is a pan away.
  const GRAPH_READABLE_SCALE = 0.8;
  function fitGraphToSelection() {
    const layout = window.__UHDIFF_GRAPH_LAYOUT;
    const wrap = document.getElementById("graph-canvas-wrap");
    const selectedId = state.graphSelectedNodeId;
    const connected = layout
      ? computeConnectedSubgraph(selectedId, layout)
      : null;
    if (!connected || !wrap) return;
    let x0 = Infinity;
    let y0 = Infinity;
    let x1 = -Infinity;
    let y1 = -Infinity;
    for (const id of connected) {
      const p = layout.pos.get(id);
      if (!p) continue;
      x0 = Math.min(x0, p.x);
      y0 = Math.min(y0, p.y);
      x1 = Math.max(x1, p.x + p.w);
      y1 = Math.max(y1, p.y + p.h);
    }
    const MARGIN = 24;
    fitGraphToCanvas(
      {
        x: x0 - MARGIN,
        y: y0 - MARGIN,
        w: x1 - x0 + MARGIN * 2,
        h: y1 - y0 + MARGIN * 2,
      },
      true,
    );
    const view = state.graphView;
    if (view.scale >= GRAPH_READABLE_SCALE) return;
    const rect = wrap.getBoundingClientRect();
    const p = layout.pos.get(selectedId);
    view.scale = GRAPH_READABLE_SCALE;
    view.tx = rect.width / 2 - (p.x + p.w / 2) * view.scale;
    view.ty = (rect.height - 52) / 2 - (p.y + p.h / 2) * view.scale;
    applyGraphTransform(true);
  }

  function renderGraphCanvas(model) {
    const svg = document.getElementById("graph-svg");
    const emptyEl = document.getElementById("graph-empty");
    const bridgesBtn = document.getElementById("graph-bridges-btn");
    const lens = activeGraphLens();
    const explore = isExploreMode();

    bridgesBtn.classList.toggle("is-hidden", explore);
    const legendEl = document.getElementById("graph-legend");
    if (legendEl) {
      legendEl.classList.toggle("is-explore", explore);
      legendEl.classList.toggle("is-flow", lens === "flow");
    }
    bridgesBtn.classList.toggle("is-on", state.collapseBridges);
    bridgesBtn.setAttribute("aria-pressed", String(state.collapseBridges));

    const layout = buildGraphLayout(lens, model);
    window.__UHDIFF_GRAPH_LAYOUT = layout;
    updateGraphFocusControl(layout);

    if (layout.items.length === 0) {
      svg.innerHTML = "";
      emptyEl.classList.remove("is-hidden");
      emptyEl.innerHTML = `<div class="empty-state-title">No graph nodes to display</div><div>Adjust filters or switch lens.</div>`;
      renderGraphDrawer(lens, model);
      return;
    }
    emptyEl.classList.add("is-hidden");

    const selectedId =
      state.graphSelectedNodeId && layout.pos.has(state.graphSelectedNodeId)
        ? state.graphSelectedNodeId
        : null;

    let edgesSvg = "";
    for (const e of layout.edges) {
      const a = layout.pos.get(e.from);
      const b = layout.pos.get(e.to);
      if (!a || !b) continue;

      const isPos = e.confidence === "possible";
      const st = e.status || "preserved";
      let kind = "neutral";
      let marker = "url(#g-arr-pres)";
      if (isPos) {
        kind = "pos";
        marker = "url(#g-arr-pos)";
      } else if (!explore && st === "added") {
        kind = "add";
        marker = "url(#g-arr-add)";
      } else if (!explore && st === "removed") {
        kind = "rem";
        marker = "url(#g-arr-rem)";
      }
      const showMarker = !(e.isBridgeSegment && b.item.kind === "pill");
      edgesSvg += `<path class="graph-edge ge-${kind}" data-edge-from="${escapeHtml(e.from)}" data-edge-to="${escapeHtml(e.to)}" d="${graphEdgePath(e, layout)}" fill="none" ${showMarker ? `marker-end="${marker}"` : ""}><title>${escapeHtml(isPos ? `possible · ${e.reason || ""}` : st)}</title></path>`;
    }

    let nodesSvg = "";
    if (layout.looseGroup) {
      const lg = layout.looseGroup;
      const why =
        lens === "structure"
          ? "no references to or from the other types shown"
          : "no calls to or from the other symbols shown";
      nodesSvg += `<text class="graph-group-label" x="${lg.x}" y="${lg.y}">UNCONNECTED (${lg.count})<tspan class="graph-group-sub" dx="8">${escapeHtml(why)}</tspan></text>`;
    }
    for (const it of layout.items) {
      const p = layout.pos.get(it.id);

      if (it.kind === "pill") {
        const pill = it.pill;
        const label = `${pill.hops.length} unchanged ▸`;
        nodesSvg += `<g class="graph-bridge-pill" data-canvas-bridge="${escapeHtml(pill.bridgeKey)}">
          <title>Click to expand ${pill.hops.length} unchanged intermediate hop(s)</title>
          <rect x="${p.x}" y="${p.y}" width="${p.w}" height="${p.h}" rx="13" />
          <text x="${p.x + p.w / 2}" y="${p.y + 16.5}" text-anchor="middle" font-size="10.5" font-weight="600" fill="var(--text-secondary)">${escapeHtml(label)}</text>
        </g>`;
        continue;
      }

      const n = it.node;
      const st = explore ? "unchanged" : n.status || "modified";
      // Blue is reserved for selection; a modified node uses the same amber
      // as the "~" glyph everywhere else, and Explore (no diff) is neutral.
      const accentColor = explore
        ? "var(--control-border)"
        : st === "added"
          ? "var(--green)"
          : st === "removed"
            ? "var(--red)"
            : st === "moved"
              ? "var(--moved)"
              : st === "unchanged"
                ? "var(--control-border)"
                : "var(--yellow)";
      const glyphColor =
        explore || st === "unchanged" ? "var(--text-tertiary)" : accentColor;
      const g = statusGlyphInfo(n, null);
      const cls = [
        "graph-node",
        `st-${st}`,
        !explore && isNodeLooked(n.id) ? "is-looked" : "",
      ]
        .filter(Boolean)
        .join(" ");

      nodesSvg += `<g class="${cls}" data-canvas-node="${escapeHtml(n.id)}">
        <title>${escapeHtml(n.qualified_name || n.id)}${n.file ? `\n${n.file}` : ""}</title>
        <rect class="graph-node-rect" x="${p.x}" y="${p.y}" width="${p.w}" height="${p.h}" rx="6" />
        <rect x="${p.x}" y="${p.y}" width="4" height="${p.h}" rx="2" fill="${accentColor}" />
        <text class="graph-node-label" x="${p.x + 12}" y="${p.y + 19}"><tspan fill="${glyphColor}">${escapeHtml(g.glyph)} </tspan><tspan class="gn-owner">${escapeHtml(it.label.owner)}</tspan><tspan class="gn-name">${escapeHtml(it.label.name)}</tspan></text>
        <text class="graph-node-sub" x="${p.x + 12}" y="${p.y + 35}">${escapeHtml(it.label.sub)}</text>`;
      if (!explore) {
        nodesSvg += `<text class="graph-node-check" x="${p.x + p.w - 9}" y="${p.y + 19}" text-anchor="end">✓</text>`;
      }

      // If this unchanged node was expanded from a bridge pill, offer a tiny collapse button `▾`
      if (n._expandedBridgeKey) {
        nodesSvg += `<g data-canvas-bridge="${escapeHtml(n._expandedBridgeKey)}" style="cursor:pointer">
          <title>Collapse bridge chain</title>
          <rect x="${p.x + p.w - 22}" y="${p.y + p.h - 20}" width="18" height="16" rx="4" fill="var(--bg-fill)" />
          <text x="${p.x + p.w - 13}" y="${p.y + p.h - 9}" text-anchor="middle" font-size="10" fill="var(--text-secondary)">▾</text>
        </g>`;
      }
      nodesSvg += `</g>`;
    }

    const arrow = (id, color) =>
      `<marker id="${id}" markerWidth="7" markerHeight="7" refX="6" refY="3.5" orient="auto"><path d="M0,0 L7,3.5 L0,7 Z" fill="${color}"/></marker>`;
    svg.innerHTML = `
      <defs>
        ${arrow("g-arr-add", "var(--green)")}
        ${arrow("g-arr-rem", "var(--red)")}
        ${arrow("g-arr-pres", "var(--control-border)")}
        ${arrow("g-arr-lit", "var(--text-secondary)")}
        ${arrow("g-arr-pos", "var(--orange)")}
      </defs>
      <g id="graph-viewport-g">${edgesSvg}${nodesSvg}</g>
    `;

    // Cache SVG node/pill/edge DOM refs on layout for O(1)-query in-place selection updates
    const domNodes = svg.querySelectorAll(".graph-node");
    const nodeEls = [];
    const nodeElById = new Map();
    for (let i = 0; i < domNodes.length; i++) {
      const el = domNodes[i];
      const id = el.getAttribute("data-canvas-node");
      nodeEls.push({ el, id });
      nodeElById.set(id, el);
    }
    const domPills = svg.querySelectorAll(".graph-bridge-pill");
    const pillEls = [];
    for (let i = 0; i < domPills.length; i++) {
      const el = domPills[i];
      pillEls.push({
        el,
        pillId: `pill::${el.getAttribute("data-canvas-bridge")}`,
      });
    }
    const domEdges = svg.querySelectorAll(".graph-edge");
    const edgeEls = [];
    for (let i = 0; i < domEdges.length; i++) {
      const el = domEdges[i];
      edgeEls.push({
        el,
        from: el.getAttribute("data-edge-from"),
        to: el.getAttribute("data-edge-to"),
        neutralMarker:
          el.classList.contains("ge-neutral") && el.hasAttribute("marker-end"),
      });
    }
    layout._domCache = { nodeEls, nodeElById, pillEls, edgeEls, hoverId: null };
    applyGraphSelection(layout, selectedId);

    // Drawer first: it changes the canvas width that Fit and reveal measure.
    renderGraphDrawer(lens, model);

    const layoutKey = `${lens}:${layout.items.length}:${layout.isFocused}:${state.graphShowAll}:${state.collapseBridges}:${state.expandedCanvasBridges.size}`;
    if (!state.graphView.initialized || state.graphView.lastKey !== layoutKey) {
      state.graphView.lastKey = layoutKey;
      fitGraphToCanvas(layout.bounds);
    } else {
      applyGraphTransform();
    }
    if (selectedId) revealGraphNode(selectedId);
  }

  function renderGraphDrawer(lens, model) {
    const drawer = document.getElementById("graph-inspector-drawer");
    const splitter = document.getElementById("drawer-splitter");
    const node = state.graphSelectedNodeId
      ? model.nodeById.get(state.graphSelectedNodeId)
      : null;

    if (!node) {
      drawer.classList.add("is-hidden");
      splitter.classList.add("is-hidden");
      drawer.innerHTML = "";
      return;
    }

    drawer.classList.remove("is-hidden");
    splitter.classList.remove("is-hidden");
    drawer.style.width = state.drawerWidth ? `${state.drawerWidth}px` : "";

    const explore = isExploreMode();
    const g = statusGlyphInfo(node, null);
    const file = getSourceFileForNode(node);
    const segments = dedentSegments(
      explore
        ? sliceLinesForExploreFile(file, node.start_line, node.end_line, true)
            .segments
        : sliceLinesForNode(file, node, null, true).segments,
    );
    const linkMaps = buildJumpLinksForFile(node.file);
    const stTag = renderNodeStatusTags(node, explore);
    const placeHtml = state.showPlaceStrip
      ? `<div class="place-strip">${renderPlaceStripHtml(node, lens, model)}</div>`
      : "";
    const internalsHtml = state.showInternalsBar
      ? `<div class="internals-panel">${renderInternalsPanelHtml(node, lens, model, state.drawerInternalsOpen, 'id="toggle-drawer-internals-btn"')}</div>`
      : "";

    drawer.innerHTML = `
      <div class="drawer-header">
        <div class="drawer-title-wrap">
          <div class="drawer-title-row">
            <span class="status-glyph ${g.cls}">${g.glyph}</span>
            <span class="drawer-title" title="${escapeHtml(displayQualName(node))}">${escapeHtml(displayQualName(node))}</span>
          </div>
          <div class="drawer-meta-row">
            ${stTag}
            ${node.file ? `<span class="drawer-file" title="${escapeHtml(node.file)}">${escapeHtml(node.file)}</span>` : ""}
          </div>
        </div>
        <div class="drawer-actions">
          <button type="button" class="pill-btn ${state.wrapLines ? "is-on" : ""}" data-wrap="${!state.wrapLines}" aria-pressed="${state.wrapLines}" title="${state.wrapLines ? "Switch to horizontal scroll" : "Wrap long lines"}">Wrap</button>
          <button type="button" class="pill-btn drawer-open-btn" id="drawer-open-reader-btn" data-open-reader="${escapeHtml(lens)}|${escapeHtml(node.id)}" title="Open this symbol in the full Reader (Enter, or double-click the node)">Open in Reader <kbd class="kbd-hint">↵</kbd></button>
          <button type="button" class="icon-btn" id="drawer-close-btn" aria-label="Close inspector">✕</button>
        </div>
      </div>
      ${placeHtml}
      ${internalsHtml}
      <div class="diff-viewport ${state.wrapLines ? "is-wrap" : ""}">${renderDiffSegments(node.file, segments, linkMaps, false)}</div>
    `;
  }

  // ===== ⌘K Quick Jump Palette =====
  let _cmdkIndex = null;
  function getCmdkIndex() {
    if (_cmdkIndex) return _cmdkIndex;
    const items = [];
    const explore = isExploreMode();
    const addNodes = (dag, lens, kindLabel) => {
      for (const n of (dag && dag.nodes) || []) {
        if (!explore && !n.changed) continue;
        const name = displayQualName(n);
        items.push({
          kind: kindLabel,
          lens,
          nodeId: n.id,
          label: name,
          sub: n.file
            ? `${splitPath(n.file).name}:${n.start_line || n.old_start_line || 1}`
            : "",
          glyph: statusGlyphInfo(n, null),
          hay: `${name} ${n.file || ""}`.toLowerCase(),
        });
      }
    };
    addNodes(dagForLens("flow"), "flow", "fn");
    addNodes(dagForLens("structure"), "structure", "type");
    for (const f of DATA.files || []) {
      items.push({
        kind: "file",
        lens: "files",
        file: f.path,
        label: splitPath(f.path).name,
        sub: f.path,
        glyph: fileStatusGlyph(f.change),
        hay: f.path.toLowerCase(),
      });
    }
    _cmdkIndex = items;
    return _cmdkIndex;
  }

  const CMDK_MAX_RESULTS = 40;
  function buildCmdkEntries() {
    const q = state.cmdkQuery.trim().toLowerCase();
    const index = getCmdkIndex();
    if (!q) return index.slice(0, CMDK_MAX_RESULTS);
    const results = [];
    for (let i = 0; i < index.length; i++) {
      const item = index[i];
      if (item.hay.indexOf(q) !== -1) {
        results.push(item);
        if (results.length >= CMDK_MAX_RESULTS) break;
      }
    }
    return results;
  }

  function renderCmdkModal() {
    const backdrop = document.getElementById("cmdk-backdrop");
    backdrop.classList.toggle("is-hidden", !state.cmdkOpen);
    if (!state.cmdkOpen) return;
    setTopBarCollapsed(false);

    const entries = buildCmdkEntries();
    window.__UHDIFF_CMDK_ENTRIES = entries;
    if (state.cmdkIndex >= entries.length) state.cmdkIndex = 0;

    const listEl = document.getElementById("cmdk-results");
    const countEl = document.getElementById("cmdk-count");
    if (countEl) {
      countEl.textContent =
        entries.length === 0
          ? ""
          : `${entries.length}${entries.length >= CMDK_MAX_RESULTS ? "+" : ""} ${entries.length === 1 ? "result" : "results"}`;
    }
    if (entries.length === 0) {
      listEl.innerHTML = `<div style="padding:16px;text-align:center;color:var(--text-tertiary)">No matches for "${escapeHtml(state.cmdkQuery)}"</div>`;
      return;
    }

    listEl.innerHTML = entries
      .map(
        (e, idx) => `
      <button type="button" class="cmdk-item ${idx === state.cmdkIndex ? "is-active" : ""}" data-cmdk-idx="${idx}" role="option" aria-selected="${idx === state.cmdkIndex}">
        <span class="cmdk-kind">${escapeHtml(e.kind)}</span>
        <span class="status-glyph ${e.glyph.cls}">${e.glyph.glyph}</span>
        <span class="cmdk-label">${escapeHtml(e.label)}</span>
        <span class="cmdk-sub">${escapeHtml(e.sub)}</span>
      </button>
    `,
      )
      .join("");
  }

  function activateCmdkEntry(idx) {
    const entries = window.__UHDIFF_CMDK_ENTRIES || [];
    const e = entries[idx];
    if (!e) return;
    state.cmdkOpen = false;
    state.cmdkQuery = "";
    pushTrail();
    if (e.lens === "files") {
      state.lens = "files";
      state.displayMode = "reader";
      state.selectedFile = e.file;
      state.selectedFileSymbolId = null;
    } else {
      state.lens = e.lens;
      state.selectedNodeId[e.lens] = e.nodeId;
      if (state.displayMode === "graph") state.graphSelectedNodeId = e.nodeId;
    }
    renderAll();
  }

  // ===== Settings Modal =====
  function renderSettingsModal() {
    const backdrop = document.getElementById("settings-backdrop");
    backdrop.classList.toggle("is-hidden", !state.settingsOpen);
    if (!state.settingsOpen) return;
    setTopBarCollapsed(false);

    const gh = DATA.gh_auth || {};
    const accounts = gh.accounts || [];
    const bodyEl = document.getElementById("settings-body");

    const titleEl = document.getElementById("settings-title");
    if (titleEl) {
      titleEl.textContent =
        accounts.length > 0 ? "Settings & Accounts" : "Settings";
    }

    let html = `<div class="settings-group">
      <div class="settings-row"><span>Appearance</span>
        <div class="segmented-control" role="group" aria-label="Appearance">
          <button type="button" class="seg-btn ${state.theme === "light" ? "is-active" : ""}" data-set-theme="light">Light</button>
          <button type="button" class="seg-btn ${state.theme === "dark" ? "is-active" : ""}" data-set-theme="dark">Dark</button>
        </div>
      </div>
      <div class="settings-row"><span>Jumping to a symbol scrolls it to</span>
        <div class="segmented-control" role="group" aria-label="Scroll target">
          <button type="button" class="seg-btn ${state.scrollAlign === "center" ? "is-active" : ""}" data-set-scroll-align="center">Center</button>
          <button type="button" class="seg-btn ${state.scrollAlign === "top" ? "is-active" : ""}" data-set-scroll-align="top">Top</button>
        </div>
      </div>
    </div>`;

    html += `<div class="settings-group"><div class="filter-section-title">Reader</div>
      <label class="filter-check-row"><input type="checkbox" id="set-auto-hide-topbar" ${state.autoHideTopBar ? "checked" : ""} /><span>Auto-hide top bar on scroll</span></label>
      <label class="filter-check-row"><input type="checkbox" id="set-dedent-symbols" ${state.dedentSymbols ? "checked" : ""} /><span>Dedent nested symbol indentation</span></label>
      <label class="filter-check-row"><input type="checkbox" id="set-show-place-strip" ${state.showPlaceStrip ? "checked" : ""} /><span>Show caller / callee breadcrumb bar</span></label>
      <label class="filter-check-row"><input type="checkbox" id="set-show-internals-bar" ${state.showInternalsBar ? "checked" : ""} /><span>Show Internals summary bar</span></label>
    </div>`;

    if (accounts.length > 0) {
      html += `<div><div class="filter-section-title">CLI Accounts</div><div style="display:flex;flex-direction:column;gap:6px">`;
      for (const acc of accounts) {
        const isDef = gh.default_account === acc.login;
        html += `<div class="account-row">
          <div><div class="account-login">@${escapeHtml(acc.login)}</div><div class="account-host">${escapeHtml(acc.host || "")}</div></div>
          <button type="button" class="pill-btn" data-set-default-gh="${escapeHtml(acc.login)}" ${isDef ? "disabled" : ""}>${isDef ? "Default" : "Set Default"}</button>
        </div>`;
      }
      html += `</div></div>`;
    }

    const shortcuts = [
      ["Move through the rail", ["j", "k"]],
      ["Next unreviewed", ["n"]],
      ["Mark looked", ["L"]],
      ["Quick jump", ["⌘K"]],
      ["Switch lens", ["1", "2", "3"]],
      ["Reader / graph", ["g"]],
      ["Graph: caller / callee", ["←", "→"]],
      ["Graph: open in Reader", ["↵"]],
      ["Toggle rail", ["["]],
      ["Internals", ["i"]],
      ["Go back", ["Alt", "←"]],
    ];
    html += `<div class="settings-group"><div class="filter-section-title">Keyboard</div>
      <div class="shortcut-grid">${shortcuts
        .map(
          ([label, keys]) =>
            `<div class="shortcut-row"><span>${escapeHtml(label)}</span><span class="shortcut-keys">${keys.map((k) => `<kbd class="kbd-hint">${escapeHtml(k)}</kbd>`).join("")}</span></div>`,
        )
        .join("")}</div>
    </div>`;
    bodyEl.innerHTML = html;
  }

  // ===== Link Disambiguation Popover =====
  function closeLinkPopover() {
    document.getElementById("link-popover").classList.add("is-hidden");
  }

  function openLinkPopover(anchorEl, targets, lineKey) {
    const pop = document.getElementById("link-popover");
    let html = `<div class="popover-title">${targets.length} targets — click to peek</div>`;
    for (const t of targets) {
      html += `<button type="button" class="popover-item" data-popover-peek="${escapeHtml(t.lens)}|${escapeHtml(t.nodeId)}|${escapeHtml(lineKey)}">
        <span><strong>${escapeHtml(t.label)}</strong></span>
        <span style="color:var(--text-tertiary);font-size:10.5px">${escapeHtml(splitPath(t.file).name)}${t.possible ? " · possible" : ""}</span>
      </button>`;
    }
    pop.innerHTML = html;
    const rect = anchorEl.getBoundingClientRect();
    pop.style.left = `${Math.min(window.innerWidth - 340, Math.max(8, rect.left))}px`;
    pop.style.top = `${Math.min(window.innerHeight - 200, rect.bottom + 4)}px`;
    pop.classList.remove("is-hidden");
  }

  // ===== Auto-Hide Top Bar on Scroll (GitHub-style compact reader) =====
  let _topBarToggleLockUntil = 0;
  function setTopBarCollapsed(collapsed) {
    const canCollapse =
      collapsed &&
      state.autoHideTopBar &&
      state.displayMode !== "graph" &&
      !state.settingsOpen &&
      !state.cmdkOpen &&
      !state.filtersOpen;
    const next = Boolean(canCollapse);
    if (state.topBarCollapsed === next) return;
    state.topBarCollapsed = next;
    _topBarToggleLockUntil = Date.now() + 220;
    const appEl = document.getElementById("app");
    if (appEl) appEl.classList.toggle("is-topbar-collapsed", next);
  }

  // ===== Safe Client-Side Markdown Renderer (Strictly HTML-Escaped) =====
  function renderInlineMarkdown(raw) {
    let s = escapeHtml(raw);
    const codeTokens = [];
    s = s.replace(/`([^`]+)`/g, (_m, code) => {
      const idx = codeTokens.length;
      codeTokens.push(`<code>${code}</code>`);
      return `\u0000CODE${idx}\u0000`;
    });
    // Links: only allow http:// or https://
    s = s.replace(/\[([^\]]+)\]\((https?:\/\/[^\s)]+)\)/g, (_m, label, url) => {
      return `<a href="${url}" target="_blank" rel="noopener noreferrer">${label}</a>`;
    });
    s = s.replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>");
    s = s.replace(/__([^_]+)__/g, "<strong>$1</strong>");
    s = s.replace(/(^|[^*])\*([^*]+)\*(?!\*)/g, "$1<em>$2</em>");
    s = s.replace(
      /\u0000CODE(\d+)\u0000/g,
      (_m, idx) => codeTokens[Number(idx)] || "",
    );
    return s;
  }

  function renderSafeMarkdown(md) {
    if (!md || !String(md).trim()) {
      return `<p class="md-empty">No description provided.</p>`;
    }
    const lines = String(md).replace(/\r\n?/g, "\n").split("\n");
    const out = [];
    let i = 0;
    while (i < lines.length) {
      const line = lines[i];
      // Fenced code block
      const fence = line.match(/^```(\S*)\s*$/);
      if (fence) {
        const lang = escapeHtml(fence[1] || "");
        const buf = [];
        i++;
        while (i < lines.length && !/^```\s*$/.test(lines[i])) {
          buf.push(escapeHtml(lines[i]));
          i++;
        }
        if (i < lines.length) i++;
        out.push(
          `<pre><code${lang ? ` data-lang="${lang}"` : ""}>${buf.join("\n")}</code></pre>`,
        );
        continue;
      }
      if (!line.trim()) {
        i++;
        continue;
      }
      // Headings
      const heading = line.match(/^(#{1,4})\s+(.+)$/);
      if (heading) {
        const lvl = heading[1].length;
        out.push(
          `<h${lvl}>${renderInlineMarkdown(heading[2].trim())}</h${lvl}>`,
        );
        i++;
        continue;
      }
      // Markdown table
      if (
        line.includes("|") &&
        i + 1 < lines.length &&
        /^\s*\|?[\s:-]+\|[\s|:-]*$/.test(lines[i + 1])
      ) {
        const parseRow = (r) =>
          r
            .trim()
            .replace(/^\|/, "")
            .replace(/\|$/, "")
            .split("|")
            .map((c) => c.trim());
        const headers = parseRow(line);
        i += 2;
        const rows = [];
        while (i < lines.length && lines[i].includes("|") && lines[i].trim()) {
          rows.push(parseRow(lines[i]));
          i++;
        }
        out.push(
          `<table><thead><tr>${headers.map((h) => `<th>${renderInlineMarkdown(h)}</th>`).join("")}</tr></thead><tbody>${rows
            .map(
              (r) =>
                `<tr>${r.map((c) => `<td>${renderInlineMarkdown(c)}</td>`).join("")}</tr>`,
            )
            .join("")}</tbody></table>`,
        );
        continue;
      }
      // Unordered / task list
      if (/^\s*[-*+]\s+/.test(line)) {
        const items = [];
        while (i < lines.length && /^\s*[-*+]\s+/.test(lines[i])) {
          const itemText = lines[i].replace(/^\s*[-*+]\s+/, "");
          const task = itemText.match(/^\[([ xX])\]\s+(.*)$/);
          if (task) {
            const checked = task[1].toLowerCase() === "x";
            items.push(
              `<li class="md-task"><input type="checkbox" disabled ${checked ? "checked" : ""} /> ${renderInlineMarkdown(task[2])}</li>`,
            );
          } else {
            items.push(`<li>${renderInlineMarkdown(itemText)}</li>`);
          }
          i++;
        }
        out.push(`<ul>${items.join("")}</ul>`);
        continue;
      }
      // Ordered list
      if (/^\s*\d+\.\s+/.test(line)) {
        const items = [];
        while (i < lines.length && /^\s*\d+\.\s+/.test(lines[i])) {
          const itemText = lines[i].replace(/^\s*\d+\.\s+/, "");
          items.push(`<li>${renderInlineMarkdown(itemText)}</li>`);
          i++;
        }
        out.push(`<ol>${items.join("")}</ol>`);
        continue;
      }
      // Paragraph
      const para = [];
      while (
        i < lines.length &&
        lines[i].trim() &&
        !/^```/.test(lines[i]) &&
        !/^#{1,4}\s+/.test(lines[i]) &&
        !/^\s*[-*+]\s+/.test(lines[i]) &&
        !/^\s*\d+\.\s+/.test(lines[i])
      ) {
        para.push(renderInlineMarkdown(lines[i]));
        i++;
      }
      out.push(`<p>${para.join("<br/>")}</p>`);
    }
    return out.join("\n");
  }

  // ===== Multi-Review Queue & Overview Actions =====
  function resetPayloadCachesAndState(newPayload, targetDisplayMode) {
    DATA = newPayload || {};
    _anonBaseMap = null;
    _fileMap.clear();
    for (const f of DATA.files || []) _fileMap.set(f.path, f);

    const nodes = (DATA.functions_dag && DATA.functions_dag.nodes) || [];
    const flowHasChanged =
      DATA.mode === "explore" ? nodes.length > 0 : nodes.some((n) => n.changed);
    state.lens = flowHasChanged ? "flow" : "files";
    state.displayMode = targetDisplayMode || defaultDisplayModeFor(DATA);
    state.selectedFile = null;
    state.selectedFileSymbolId = null;
    state.selectedNodeId = { flow: null, structure: null };
    state.selectedMemberId = null;
    state.graphSelectedNodeId = null;
    state.openPeeks.clear();
    state.collapsedPeeks.clear();
    state.remoteLinksByFile.clear();
    state.remotePeeksById.clear();
    state.astDiffByKey.clear();
    state.trail = [];
    state.graphView = {
      tx: 24,
      ty: 24,
      scale: 1,
      initialized: false,
      lastKey: "",
    };
    state.lookedFiles = new Set();
    state.lookedNodes = new Set();
    state.lookedPaths = new Set();
    state.draftComments = [];
    state.activeCommentAnchor = null;
    state.commentsOpen = false;
    state.postReviewConfirm = false;
    state.postReviewStatus = null;
    state.reviewedHeadSha = (DATA.source && DATA.source.head_sha) || "";
    state.staleInfo = null;
    state.modelRevision++;
    STORAGE_KEY = computeStorageKey();
    loadPersisted();
  }

  async function refreshQueueFromServer() {
    if (!canFetchRemoteApi()) return;
    try {
      const res = await fetch("/api/queue");
      if (!res.ok) return;
      const q = await res.json();
      if (q && typeof q === "object") {
        state.queue = q;
        if (state.displayMode === "home") renderAll();
      }
    } catch (_) {}
  }

  async function checkActiveQueueEntry() {
    const qid = DATA.source && DATA.source.queue_id;
    if (!qid || !canFetchRemoteApi()) return;
    try {
      const res = await fetch(`/api/queue/check?id=${encodeURIComponent(qid)}`);
      if (!res.ok) return;
      const info = await res.json();
      if ((DATA.source && DATA.source.queue_id) === qid) {
        state.staleInfo = info;
        if (state.displayMode === "overview") renderOverviewStage();
      }
    } catch (_) {}
  }

  async function openQueuedReview(entryId, targetDisplayMode) {
    if (!entryId || !canFetchRemoteApi()) return;
    state.homeBusy = true;
    state.homeStatus = { text: "Loading semantic diff…", isError: false };
    renderHomeStage();
    try {
      const res = await fetch(`/api/review?id=${encodeURIComponent(entryId)}`);
      const data = await res.json();
      if (!res.ok) {
        state.homeBusy = false;
        state.homeStatus = {
          text: (data && data.error) || "Failed to load review",
          isError: true,
        };
        renderHomeStage();
        return;
      }
      state.homeBusy = false;
      state.homeStatus = null;
      resetPayloadCachesAndState(data, targetDisplayMode);
      renderAll();
      // Single cheap on-demand staleness check (no background polling)
      checkActiveQueueEntry();
    } catch (err) {
      state.homeBusy = false;
      state.homeStatus = {
        text: `Error: ${err && err.message ? err.message : String(err)}`,
        isError: true,
      };
      renderHomeStage();
    }
  }

  async function refreshActiveQueueEntry() {
    const qid = DATA.source && DATA.source.queue_id;
    if (!qid || !canFetchRemoteApi() || state.refreshingReview) return;
    state.refreshingReview = true;
    if (state.displayMode === "overview") renderOverviewStage();
    try {
      const res = await fetch(
        `/api/queue/refresh?id=${encodeURIComponent(qid)}`,
        {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ id: qid }),
        },
      );
      const data = await res.json();
      state.refreshingReview = false;
      if (res.ok && data) {
        const curMode = state.displayMode;
        resetPayloadCachesAndState(data, curMode);
        renderAll();
      }
    } catch (_) {
      state.refreshingReview = false;
      if (state.displayMode === "overview") renderOverviewStage();
    }
  }

  async function submitQueueAdd(body) {
    if (!canFetchRemoteApi() || state.homeBusy) return;
    state.homeBusy = true;
    state.homeStatus = { text: "Adding to review queue…", isError: false };
    renderHomeStage();
    try {
      const res = await fetch("/api/queue/add", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify(body),
      });
      const data = await res.json();
      state.homeBusy = false;
      if (!res.ok) {
        state.homeStatus = {
          text: (data && data.error) || "Failed to add entry",
          isError: true,
        };
        renderHomeStage();
        return;
      }
      if (data && data.queue) state.queue = data.queue;
      state.homeStatus = { text: "Added to queue.", isError: false };
      renderHomeStage();
    } catch (err) {
      state.homeBusy = false;
      state.homeStatus = {
        text: `Error: ${err && err.message ? err.message : String(err)}`,
        isError: true,
      };
      renderHomeStage();
    }
  }

  async function removeQueueEntry(entryId) {
    if (!entryId || !canFetchRemoteApi()) return;
    try {
      const res = await fetch("/api/queue/remove", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ id: entryId }),
      });
      const data = await res.json();
      if (res.ok && data && data.queue) {
        state.queue = data.queue;
        renderHomeStage();
      }
    } catch (_) {}
  }

  // ===== Render Home Page (2 Lists) =====
  function renderHomeStage() {
    const el = document.getElementById("home-stage");
    if (!el) return;
    const q = state.queue || { pull_requests: [], local_diffs: [] };
    const prs = Array.isArray(q.pull_requests) ? q.pull_requests : [];
    const locals = Array.isArray(q.local_diffs) ? q.local_diffs : [];

    const renderStats = (st) => {
      const s = st || {};
      const parts = [];
      if (s.lines_added || s.lines_removed) {
        parts.push(
          `<span><span class="queue-stat-add">+${s.lines_added || 0}</span> <span class="queue-stat-del">−${s.lines_removed || 0}</span></span>`,
        );
      }
      if (s.symbols_changed) {
        parts.push(
          `<span class="queue-stat-sym">${s.symbols_changed} changed</span>`,
        );
      }
      if (s.symbols_moved) {
        parts.push(
          `<span class="queue-stat-moved">⇄ ${s.symbols_moved} moved</span>`,
        );
      }
      return parts.join(" ");
    };

    const prRows =
      prs.length === 0
        ? `<div class="home-empty">No pull requests queued.<br />Paste a PR or commit URL above, or run <code>uh queue add &lt;pr-url&gt;</code></div>`
        : prs
            .map((pr) => {
              const conflictCount = (pr.conflicts || []).length;
              const conflictBadge = pr.has_conflict
                ? `<span class="conflict-badge">Merge conflict${conflictCount > 0 ? ` (${conflictCount} files)` : ""}</span>`
                : "";
              return `<div class="queue-row" data-queue-id="${escapeHtml(pr.id)}">
            <div class="queue-row-main">
              <div class="queue-row-top">
                <span class="queue-pr-num">#${escapeHtml(pr.pr_number)}</span>
                <span class="queue-row-title" data-open-queue="${escapeHtml(pr.id)}" data-open-mode="overview">${escapeHtml(pr.title || pr.url)}</span>
                ${conflictBadge}
              </div>
              <div class="queue-row-meta">
                <span>${escapeHtml(pr.repo)}</span>
                ${pr.author ? `<span>by ${escapeHtml(pr.author)}</span>` : ""}
                <span class="queue-branch-pill">${escapeHtml(pr.base_ref || "base")} ← ${escapeHtml(pr.head_ref || "head")}</span>
                ${renderStats(pr.stats)}
              </div>
            </div>
            <div class="queue-row-actions">
              <button type="button" class="danger-icon-btn" data-remove-queue="${escapeHtml(pr.id)}" title="Remove from queue" aria-label="Remove">×</button>
              <button type="button" class="ghost-btn" data-open-queue="${escapeHtml(pr.id)}" data-open-mode="overview">Overview</button>
              <button type="button" class="primary-btn" data-open-queue="${escapeHtml(pr.id)}" data-open-mode="reader">Review →</button>
            </div>
          </div>`;
            })
            .join("");

    const localRows =
      locals.length === 0
        ? `<div class="home-empty">No local diffs or draft branches queued.<br />Add a repo above, or run <code>uh queue add . --target main</code></div>`
        : locals
            .map((item) => {
              const conflictCount = (item.conflicts || []).length;
              const conflictBadge =
                item.has_conflict || conflictCount > 0
                  ? `<span class="conflict-badge">Merge conflict${conflictCount > 0 ? ` (${conflictCount} ${conflictCount === 1 ? "file" : "files"})` : ""}</span>`
                  : "";
              const headLabel = item.head_ref || "working-tree";
              const shortRef = (val) =>
                /^[0-9a-f]{40}$/i.test(String(val || ""))
                  ? String(val).slice(0, 7)
                  : String(val || "");
              const ephBadge = item.ephemeral
                ? `<span class="ephemeral-pill">ephemeral</span>`
                : "";
              const defaultMode =
                item.description_md || item.url ? "overview" : "reader";
              return `<div class="queue-row" data-queue-id="${escapeHtml(item.id)}">
            <div class="queue-row-main">
              <div class="queue-row-top">
                <span class="queue-row-title" data-open-queue="${escapeHtml(item.id)}" data-open-mode="${defaultMode}">${escapeHtml(item.title)}</span>
                ${ephBadge}
                ${conflictBadge}
              </div>
              <div class="queue-row-meta">
                <span title="${escapeHtml(item.url || item.repo_path)}">${escapeHtml(item.repo_name)}</span>
                ${item.author ? `<span>by ${escapeHtml(item.author)}</span>` : ""}
                <span class="queue-branch-pill">${escapeHtml(shortRef(item.target_ref))}…${escapeHtml(shortRef(headLabel))}</span>
                ${renderStats(item.stats)}
              </div>
            </div>
            <div class="queue-row-actions">
              <button type="button" class="danger-icon-btn" data-remove-queue="${escapeHtml(item.id)}" title="Remove from queue" aria-label="Remove">×</button>
              <button type="button" class="ghost-btn" data-open-queue="${escapeHtml(item.id)}" data-open-mode="overview">Overview</button>
              <button type="button" class="primary-btn" data-open-queue="${escapeHtml(item.id)}" data-open-mode="reader">Review →</button>
            </div>
          </div>`;
            })
            .join("");

    const statusHtml = state.homeStatus
      ? `<div class="home-status${state.homeStatus.isError ? " is-error" : ""}">${escapeHtml(state.homeStatus.text)}</div>`
      : "";

    el.innerHTML = `<div class="home-container">
      <header class="home-head">
        <h1 class="home-hero-title">Review Queue</h1>
        <span class="home-hero-sub">Diffed against the merge-base · refreshes only when you ask</span>
      </header>
      ${statusHtml}

      <div class="home-columns">
        <section class="home-section">
          <div class="home-section-head">
            <h2 class="home-section-title">Pull Requests <span class="home-count-pill">${prs.length}</span></h2>
          </div>
          <form class="home-intake" id="home-add-pr-form">
            <div class="home-add-row">
              <input type="url" id="home-pr-url-input" class="home-input" placeholder="Paste a GitHub PR or commit URL (…/pull/123 or …/commit/&lt;sha&gt;)" title="e.g. …/pull/123 or …/commit/&lt;sha&gt;" aria-label="GitHub PR or commit URL" autocomplete="off" />
              <button type="submit" class="secondary-btn" ${state.homeBusy ? "disabled" : ""}>Add PR</button>
            </div>
          </form>
          <div class="home-list" id="home-pr-list">${prRows}</div>
        </section>

        <section class="home-section">
          <div class="home-section-head">
            <h2 class="home-section-title">Local Diffs &amp; Draft Branches <span class="home-count-pill">${locals.length}</span></h2>
          </div>
          <form class="home-intake" id="home-add-local-form">
            <div class="home-add-row">
              <input type="text" id="home-local-repo-input" class="home-input home-input-mono" placeholder="Local repo path (/path/to/repo)" aria-label="Local repo path" autocomplete="off" />
              <input type="text" id="home-local-target-input" class="home-input home-input-mono home-input-sm" placeholder="target (main)" title="Target ref (default: main)" aria-label="Target ref" autocomplete="off" />
              <input type="text" id="home-local-head-input" class="home-input home-input-mono home-input-sm" placeholder="head (optional)" title="Head ref (blank = working tree)" aria-label="Head ref" autocomplete="off" />
              <button type="submit" class="secondary-btn" ${state.homeBusy ? "disabled" : ""}>Add local</button>
            </div>
            <details class="home-optional-details">
              <summary>Title, description &amp; ephemeral</summary>
              <div class="home-optional-body">
                <div class="home-add-row">
                  <input type="text" id="home-local-title-input" class="home-input" placeholder="Optional title (shown in Overview)" autocomplete="off" />
                  <label class="home-check-label"><input type="checkbox" id="home-local-ephemeral-input" /> Ephemeral</label>
                </div>
                <textarea id="home-local-body-input" class="home-textarea" placeholder="Optional Markdown description (rendered in the Overview tab)…"></textarea>
              </div>
            </details>
          </form>
          <div class="home-list" id="home-local-list">${localRows}</div>
        </section>
      </div>
    </div>`;
  }

  // ===== Render PR / Diff Overview Pre-Code View =====
  function renderOverviewStage() {
    const el = document.getElementById("overview-stage");
    if (!el) return;
    const src = DATA.source || {};
    const files = DATA.files || [];
    const fnNodes = (DATA.functions_dag && DATA.functions_dag.nodes) || [];
    const typeNodes = (DATA.types_dag && DATA.types_dag.nodes) || [];

    let linesAdded = 0;
    let linesRemoved = 0;
    for (const f of files) {
      linesAdded += f.added || 0;
      linesRemoved += f.removed || 0;
    }
    const changedFns = fnNodes.filter((n) => n.changed && n.status !== "moved");
    const movedNodes = fnNodes
      .concat(typeNodes)
      .filter((n) => n.status === "moved");
    const changedTypes = typeNodes.filter(
      (n) => n.changed && n.status !== "moved",
    );

    // Top-level changed entrypoints (highest topo_layer first)
    const entrypoints = changedFns
      .slice()
      .sort((a, b) => (b.topo_layer || 0) - (a.topo_layer || 0))
      .slice(0, 6); // keep in step with IMPACT_LIST_MAX below

    const conflicts =
      state.staleInfo &&
      Array.isArray(state.staleInfo.conflicts) &&
      state.staleInfo.conflicts.length > 0
        ? state.staleInfo.conflicts
        : src.conflicts || [];
    const hasConflict = Boolean(
      src.has_conflict ||
        conflicts.length > 0 ||
        (state.staleInfo && state.staleInfo.has_conflict),
    );

    const staleBanner =
      state.staleInfo && state.staleInfo.stale
        ? `<div class="overview-banner overview-banner-stale" id="stale-banner">
          <span><strong>Out of date</strong> — new commits detected on <code>${escapeHtml(src.head_ref || "head")}</code>.</span>
          <button type="button" class="primary-btn" id="refresh-review-btn" ${state.refreshingReview ? "disabled" : ""}>${state.refreshingReview ? "Refreshing…" : "Refresh"}</button>
        </div>`
        : "";

    const conflictBanner = hasConflict
      ? `<div class="overview-banner overview-banner-conflict" id="conflict-banner">
          <div><strong>Merge conflict with <code>${escapeHtml(src.base_ref || "target")}</code>${conflicts.length > 0 ? ` (${conflicts.length} ${conflicts.length === 1 ? "file" : "files"})` : ""}</strong></div>
          ${
            conflicts.length > 0
              ? `<div class="conflict-file-list">${conflicts.map((p) => `<span class="conflict-file-chip">${escapeHtml(p)}</span>`).join("")}</div>`
              : ""
          }
        </div>`
      : "";

    const labelsHtml =
      (src.labels || []).length > 0
        ? `<div class="overview-labels">${src.labels.map((lbl) => `<span class="overview-label-chip">${escapeHtml(lbl)}</span>`).join("")}</div>`
        : "";

    const mdHtml = renderSafeMarkdown(src.description_md || "");

    const impactRow = (n, lens) => {
      const g = statusGlyphInfo(n, null);
      const status = n.status || "modified";
      return `<button type="button" class="impact-list-item" data-overview-jump-lens="${lens}" data-overview-jump-id="${escapeHtml(n.id)}" title="${escapeHtml(`${displayQualName(n)} · ${status}`)}">
              <span class="status-glyph ${g.cls}" aria-hidden="true">${g.glyph}</span>
              <span class="impact-name">${escapeHtml(displayQualName(n))}</span>
              <span class="impact-status">${escapeHtml(status)}</span>
            </button>`;
    };
    const IMPACT_LIST_MAX = 6;
    const impactMore = (total) =>
      total > IMPACT_LIST_MAX
        ? `<div class="impact-more">+ ${total - IMPACT_LIST_MAX} more in the reader</div>`
        : "";

    const entrypointsHtml =
      entrypoints.length > 0
        ? `<div class="overview-side-section">
          <h3 class="overview-side-title">Key changed entry points <span class="overview-side-count">${entrypoints.length} of ${changedFns.length}</span></h3>
          <div class="impact-list">
            ${entrypoints.map((n) => impactRow(n, "flow")).join("")}
          </div>
          ${impactMore(changedFns.length)}
        </div>`
        : "";

    const typesHtml =
      changedTypes.length > 0
        ? `<div class="overview-side-section">
          <h3 class="overview-side-title">Changed types <span class="overview-side-count">${changedTypes.length}</span></h3>
          <div class="impact-list">
            ${changedTypes
              .slice(0, IMPACT_LIST_MAX)
              .map((n) => impactRow(n, "structure"))
              .join("")}
          </div>
          ${impactMore(changedTypes.length)}
        </div>`
        : "";

    el.innerHTML = `<div class="overview-container">
      ${staleBanner}
      ${conflictBanner}
      <div class="overview-grid">
        <div class="overview-main-card">
          <div class="overview-header">
            <div class="overview-title-row">
              ${src.pr_number ? `<span class="overview-pr-badge">#${escapeHtml(src.pr_number)}</span>` : ""}
              <h1 class="overview-title">${escapeHtml(src.title || src.repo || "Review Overview")}</h1>
              ${src.pr_state ? `<span class="overview-state-pill">${escapeHtml(src.pr_state)}</span>` : ""}
            </div>
            <div class="overview-meta-row">
              <span>${escapeHtml(src.repo || "")}</span>
              ${src.author ? `<span>by <strong>${escapeHtml(src.author)}</strong></span>` : ""}
              ${src.base_ref || src.head_ref ? `<span class="queue-branch-pill">${escapeHtml(src.base_ref || "base")} ← ${escapeHtml(src.head_ref || "head")}</span>` : ""}
              ${src.merge_base_sha ? `<span class="queue-branch-pill" title="Merge-base commit">base ${escapeHtml(src.merge_base_sha.slice(0, 7))}</span>` : ""}
              ${src.pr_url ? `<a href="${escapeHtml(src.pr_url)}" target="_blank" rel="noopener noreferrer">Open on forge ↗</a>` : ""}
            </div>
            ${labelsHtml}
          </div>
          <div class="md-body">${mdHtml}</div>
        </div>

        <aside class="overview-side-card">
          <button type="button" class="primary-btn overview-cta" id="start-code-review-btn">Start Code Review →</button>
          <div class="overview-side-section">
            <h2 class="overview-side-title">Semantic impact</h2>
            <div class="impact-metrics-grid">
              <div class="impact-metric">
                <div class="impact-metric-val">${files.length}</div>
                <div class="impact-metric-label">Files changed</div>
              </div>
              <div class="impact-metric">
                <div class="impact-metric-val"><span class="queue-stat-add">+${linesAdded}</span> <span class="queue-stat-del">−${linesRemoved}</span></div>
                <div class="impact-metric-label">Lines</div>
              </div>
              <div class="impact-metric">
                <div class="impact-metric-val">${changedFns.length + changedTypes.length}</div>
                <div class="impact-metric-label">Changed symbols</div>
              </div>
              <div class="impact-metric">
                <div class="impact-metric-val"${movedNodes.length > 0 ? ' style="color:var(--moved)"' : ""}>${movedNodes.length}</div>
                <div class="impact-metric-label">Moved symbols</div>
              </div>
            </div>
          </div>
          ${entrypointsHtml}
          ${typesHtml}
          ${src.queue_id ? `<button type="button" class="danger-link-btn" id="discard-queue-btn" data-discard-queue="${escapeHtml(src.queue_id)}">Remove from queue</button>` : ""}
        </aside>
      </div>
    </div>`;
  }

  // ===== Draft Review Comments (Inline + Drawer + Markdown Export + Forge Post) =====
  function currentActiveSymbolLabel() {
    if (state.lens === "flow" || state.lens === "structure") {
      const nid = state.selectedNodeId[state.lens];
      if (nid) {
        const dag = dagForLens(state.lens);
        const node = buildNodeMap(dag).get(nid);
        if (node) return displayQualName(node);
      }
    }
    return "";
  }

  function renderInlineCommentsForLine(filePath, lineNum, side) {
    const num = Number(lineNum);
    const matching = state.draftComments.filter(
      (c) =>
        c.file === filePath &&
        Number(c.line) === num &&
        (c.side || "RIGHT") === side,
    );
    const anc = state.activeCommentAnchor;
    const isComposerHere =
      anc &&
      anc.file === filePath &&
      Number(anc.line) === num &&
      (anc.side || "RIGHT") === side;
    if (matching.length === 0 && !isComposerHere) return "";

    const parts = [];
    for (const c of matching) {
      parts.push(`<div class="inline-comment-card" data-comment-id="${escapeHtml(c.id)}">
        <div class="inline-comment-head">
          <span><strong>Draft</strong> · L${escapeHtml(c.line)}${c.symbol ? ` · ${escapeHtml(c.symbol)}` : ""}${c.commit_sha ? ` · <code>${escapeHtml(c.commit_sha.slice(0, 7))}</code>` : ""}</span>
          <button type="button" class="danger-icon-btn" data-comment-delete="${escapeHtml(c.id)}" title="Delete comment" aria-label="Delete comment">×</button>
        </div>
        <div class="inline-comment-body">${escapeHtml(c.body)}</div>
      </div>`);
    }
    if (isComposerHere) {
      parts.push(`<form class="inline-comment-composer" id="inline-comment-form">
        <div class="inline-comment-head">
          <span><strong>New draft</strong> · <code>${escapeHtml(filePath)}:L${num}</code>${anc.symbol ? ` · ${escapeHtml(anc.symbol)}` : ""}</span>
        </div>
        <textarea class="comment-textarea" id="inline-comment-textarea" placeholder="Write a review comment…" autofocus></textarea>
        <div class="inline-comment-actions">
          <button type="button" class="secondary-btn" id="inline-comment-cancel">Cancel</button>
          <button type="submit" class="primary-btn">Save comment</button>
        </div>
      </form>`);
    }
    return parts.join("");
  }

  function formatDraftCommentsMarkdown() {
    const lines = [];
    if (state.reviewedHeadSha) {
      lines.push(
        `_Anchored to commit \`${state.reviewedHeadSha.slice(0, 7)}\`_`,
        "",
      );
    }
    for (let i = 0; i < state.draftComments.length; i++) {
      const c = state.draftComments[i];
      if (i > 0) lines.push("");
      const sym = c.symbol ? ` (${c.symbol})` : "";
      lines.push(`### ${c.file}:L${c.line}${sym}`);
      if (c.code_line && String(c.code_line).trim()) {
        lines.push(`> \`${String(c.code_line).trim()}\``, "");
      }
      lines.push(String(c.body || "").trim());
    }
    return lines.join("\n") + (lines.length > 0 ? "\n" : "");
  }

  function renderCommentsModal() {
    const backdrop = document.getElementById("comments-backdrop");
    if (!backdrop) return;
    backdrop.classList.toggle("is-hidden", !state.commentsOpen);
    if (!state.commentsOpen) return;

    const bodyEl = document.getElementById("comments-body");
    if (!bodyEl) return;
    const src = DATA.source || {};
    const isForgePr = src.kind === "github_pr" && Boolean(src.pr_url);
    const shortSha = state.reviewedHeadSha
      ? state.reviewedHeadSha.slice(0, 7)
      : "";
    const staleWarn =
      state.staleInfo && state.staleInfo.stale && shortSha
        ? `<div class="overview-banner overview-banner-stale" style="margin-bottom:12px">
          <span><strong>PR moved since review started</strong> — anchored to <code>${escapeHtml(shortSha)}</code>.</span>
        </div>`
        : "";

    const listHtml =
      state.draftComments.length === 0
        ? `<div class="home-empty">No draft comments yet. Hover any diff line and click <strong>+</strong> to add a comment.</div>`
        : `<div class="comments-drawer-list">${state.draftComments
            .map((c) => {
              return `<div class="comments-drawer-item">
            <div class="inline-comment-head">
              <span><strong><code>${escapeHtml(c.file)}:L${escapeHtml(c.line)}</code></strong>${c.symbol ? ` (${escapeHtml(c.symbol)})` : ""}</span>
              <button type="button" class="danger-icon-btn" data-comment-delete="${escapeHtml(c.id)}" title="Delete comment" aria-label="Delete comment">×</button>
            </div>
            ${c.code_line && String(c.code_line).trim() ? `<div class="comments-drawer-quote">${escapeHtml(String(c.code_line).trim())}</div>` : ""}
            <div class="inline-comment-body">${escapeHtml(c.body)}</div>
          </div>`;
            })
            .join("")}</div>`;

    const postStatusHtml = state.postReviewStatus
      ? `<div class="home-status${state.postReviewStatus.isError ? " is-error" : ""}">${escapeHtml(state.postReviewStatus.text)}</div>`
      : "";

    const forgeBoxHtml = isForgePr
      ? `<div class="forge-post-box">
          <h3 class="overview-side-title">Post Review to GitHub</h3>
          <div class="forge-post-row">
            <label style="font-size:12px">Event:
              <select id="forge-event-select" class="home-input" style="height:28px;margin-left:6px">
                <option value="COMMENT"${state.postReviewEvent === "COMMENT" ? " selected" : ""}>COMMENT</option>
                <option value="APPROVE"${state.postReviewEvent === "APPROVE" ? " selected" : ""}>APPROVE</option>
                <option value="REQUEST_CHANGES"${state.postReviewEvent === "REQUEST_CHANGES" ? " selected" : ""}>REQUEST_CHANGES</option>
              </select>
            </label>
            ${shortSha ? `<span class="queue-branch-pill">commit_id: ${escapeHtml(shortSha)}</span>` : ""}
          </div>
          <textarea id="forge-summary-input" class="comment-textarea" placeholder="Optional overall review summary…">${escapeHtml(state.postReviewBody)}</textarea>
          <label class="home-check-label">
            <input type="checkbox" id="forge-confirm-checkbox" ${state.postReviewConfirm ? "checked" : ""} />
            Confirm posting ${state.draftComments.length} inline comment(s) to ${escapeHtml(src.repo || "GitHub")} #${escapeHtml(src.pr_number || "")}
          </label>
          <div class="inline-comment-actions">
            <button type="button" class="primary-btn" id="post-to-github-btn" ${!state.postReviewConfirm || state.postReviewBusy ? "disabled" : ""}>${state.postReviewBusy ? "Posting…" : "Post to GitHub"}</button>
          </div>
          ${postStatusHtml}
        </div>`
      : "";

    bodyEl.innerHTML = `${staleWarn}
      <div class="comments-toolbar">
        <span style="font-size:12px;color:var(--text-secondary)">${state.draftComments.length} draft comment(s)${shortSha ? ` · anchored to <code>${escapeHtml(shortSha)}</code>` : ""}</span>
        <button type="button" class="secondary-btn" id="copy-comments-md-btn" ${state.draftComments.length === 0 ? "disabled" : ""}>${state.copiedCommentsNotice ? "✓ Copied Markdown" : "Copy as Markdown"}</button>
      </div>
      ${listHtml}
      ${forgeBoxHtml}`;
  }

  async function submitForgeReview() {
    const src = DATA.source || {};
    if (
      !src.pr_url ||
      !canFetchRemoteApi() ||
      state.postReviewBusy ||
      !state.postReviewConfirm
    )
      return;
    state.postReviewBusy = true;
    state.postReviewStatus = {
      text: "Posting review to GitHub…",
      isError: false,
    };
    renderCommentsModal();
    try {
      const res = await fetch("/api/forge/post-review", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          pr_url: src.pr_url,
          commit_id: state.reviewedHeadSha || src.head_sha || "",
          event: state.postReviewEvent || "COMMENT",
          body: state.postReviewBody || "",
          comments: state.draftComments.map((c) => ({
            file: c.file,
            line: Number(c.line),
            side: c.side || "RIGHT",
            symbol: c.symbol || null,
            code_line: c.code_line || null,
            body: c.body,
          })),
        }),
      });
      const data = await res.json();
      state.postReviewBusy = false;
      if (!res.ok) {
        state.postReviewStatus = {
          text: (data && data.error) || "Failed to post review",
          isError: true,
        };
        renderCommentsModal();
        return;
      }
      state.postReviewConfirm = false;
      state.postReviewStatus = {
        text: `Posted review (${data.posted_comments || 0} inline comments) anchored to ${(data.commit_id || "").slice(0, 7)}.`,
        isError: false,
      };
      renderCommentsModal();
    } catch (err) {
      state.postReviewBusy = false;
      state.postReviewStatus = {
        text: `Error: ${err && err.message ? err.message : String(err)}`,
        isError: true,
      };
      renderCommentsModal();
    }
  }

  // ===== Master Render =====
  function renderClassicDiffstatMeter(added, removed) {
    const total = (added || 0) + (removed || 0);
    if (total === 0) return "";
    const blocks = 5;
    const addBlocks = Math.round(((added || 0) / total) * blocks);
    const delBlocks = Math.min(
      blocks - addBlocks,
      removed > 0 ? Math.max(1, Math.round((removed / total) * blocks)) : 0,
    );
    const neutral = Math.max(0, blocks - addBlocks - delBlocks);
    return (
      `<span class="classic-stat-meter" aria-hidden="true">` +
      `<span class="csm-add"></span>`.repeat(addBlocks) +
      `<span class="csm-del"></span>`.repeat(delBlocks) +
      `<span class="csm-neu"></span>`.repeat(neutral) +
      `</span>`
    );
  }

  function renderClassicStage() {
    const stageEl = document.getElementById("classic-stage");
    if (!stageEl) return;

    const allFiles = filterFiles();
    const q = (state.classicFilter || "").trim().toLowerCase();
    const visibleFiles = allFiles.filter((f) => {
      if (state.hideViewed && isFileLooked(f.path)) return false;
      if (q && !f.path.toLowerCase().includes(q)) return false;
      return true;
    });

    let totalAdd = 0;
    let totalDel = 0;
    let viewedCount = 0;
    for (const f of allFiles) {
      totalAdd += f.added || 0;
      totalDel += f.removed || 0;
      if (isFileLooked(f.path)) viewedCount++;
    }
    const pct =
      allFiles.length > 0
        ? Math.round((viewedCount / allFiles.length) * 100)
        : 0;

    let html = `
      <div class="classic-toolbar">
        <div class="classic-toolbar-left">
          <span class="classic-summary">
            <strong>${allFiles.length}</strong> ${allFiles.length === 1 ? "file" : "files"} changed
            <span class="classic-stat-add">+${totalAdd}</span>
            <span class="classic-stat-del">−${totalDel}</span>
          </span>
          <span class="classic-viewed-progress" title="${viewedCount} of ${allFiles.length} files viewed">
            <span class="classic-progress-track"><span class="classic-progress-fill" style="width:${pct}%"></span></span>
            <span>${viewedCount}/${allFiles.length} viewed</span>
          </span>
        </div>
        <div class="classic-toolbar-right">
          <input type="search" class="classic-filter-input" id="classic-filter-input" placeholder="Filter files…" value="${escapeHtml(state.classicFilter || "")}" aria-label="Filter changed files" />
          <div class="segmented-control" role="group" aria-label="Diff layout">
            <button type="button" class="seg-btn ${state.diffMode === "unified" ? "is-active" : ""}" data-diff-mode="unified">Unified</button>
            <button type="button" class="seg-btn ${state.diffMode === "split" ? "is-active" : ""}" data-diff-mode="split">Split</button>
          </div>
          <button type="button" class="pill-btn inlay-diff-btn${state.inlayDiffs ? " is-on" : ""}" id="toggle-inlay-diffs-btn" aria-pressed="${state.inlayDiffs}" title="Toggle opt-in inline LSP-style type & call-target diff inlays">Inlays</button>
          <button type="button" class="pill-btn" data-classic-expand-all="1">Expand all</button>
          <button type="button" class="pill-btn" data-classic-collapse-all="1">Collapse all</button>
        </div>
      </div>
      <div class="classic-peek-banner">
        <span class="classic-peek-dot" aria-hidden="true"></span>
        <span>Classic file-order diff — click any underlined call or type reference to <strong>peek its definition inline</strong>.</span>
      </div>
    `;

    if (visibleFiles.length === 0) {
      html += `<div class="empty-state"><div class="empty-state-title">No files match</div><div>Adjust your file filter or uncheck Hide Viewed.</div></div>`;
      stageEl.innerHTML = html;
      return;
    }

    html += `<div class="classic-files-list ${state.wrapLines ? "is-wrap" : ""}">`;
    for (const file of visibleFiles) {
      const looked = isFileLooked(file.path);
      const collapsed = state.classicCollapsed.has(file.path);
      const { dir, name } = splitPath(file.path);
      const changeLabel = file.change || "modified";
      const renamedNote =
        file.old_path && file.old_path !== file.path
          ? `<span class="classic-rename-note" title="Renamed from ${escapeHtml(file.old_path)}">${escapeHtml(file.old_path)} →</span>`
          : "";

      html += `
        <article class="classic-file-card ${collapsed ? "is-collapsed" : ""} ${looked ? "is-viewed" : ""}" data-classic-file="${escapeHtml(file.path)}">
          <header class="classic-file-head">
            <div class="classic-file-head-left">
              <button type="button" class="classic-collapse-btn" data-classic-toggle-file="${escapeHtml(file.path)}" aria-expanded="${!collapsed}" title="${collapsed ? "Expand diff" : "Collapse diff"}">${collapsed ? "▸" : "▾"}</button>
              <span class="classic-file-stats">
                <span class="classic-stat-add">+${file.added || 0}</span>
                <span class="classic-stat-del">−${file.removed || 0}</span>
                ${renderClassicDiffstatMeter(file.added || 0, file.removed || 0)}
              </span>
              <span class="classic-file-path" title="${escapeHtml(file.path)}">
                ${renamedNote}<span class="code-header-dir">${escapeHtml(dir)}</span><strong>${escapeHtml(name)}</strong>
              </span>
              <span class="status-tag st-${escapeHtml(changeLabel)}">${escapeHtml(changeLabel)}</span>
            </div>
            <div class="classic-file-head-right">
              <label class="classic-viewed-label">
                <input type="checkbox" class="classic-viewed-cb" data-classic-viewed="${escapeHtml(file.path)}" ${looked ? "checked" : ""} />
                <span>Viewed</span>
              </label>
            </div>
          </header>
      `;

      if (!collapsed) {
        html += `<div class="classic-file-body diff-viewport ${state.wrapLines ? "is-wrap" : ""}">`;
        if (file.binary) {
          html += `<div class="classic-file-notice">Binary file changed (${escapeHtml(changeLabel)}).</div>`;
        } else if (!file.hunks || file.hunks.length === 0) {
          html += `<div class="classic-file-notice">File ${escapeHtml(changeLabel)} with no text hunks.</div>`;
        } else {
          const linkMaps = buildJumpLinksForFile(file.path);
          const segs = file.hunks.map((h, idx) => ({
            hunkKey: `classic:${file.path}#hunk-${idx}`,
            header: h.header,
            lines: h.lines || [],
          }));
          html += renderDiffSegments(file.path, segs, linkMaps, true);
        }
        html += `</div>`;
      }
      html += `</article>`;
    }
    html += `</div>`;
    stageEl.innerHTML = html;
  }

  function renderMobileBottomNav(activeModel) {
    const navEl = document.getElementById("mobile-bottom-nav");
    if (!navEl) return;
    const isReader = state.displayMode === "reader";
    const isHome = state.displayMode === "home";
    const isOverview = state.displayMode === "overview";
    if (!isReader || isHome || isOverview) {
      navEl.classList.add("is-hidden");
      navEl.innerHTML = "";
      return;
    }
    navEl.classList.remove("is-hidden");
    const explore = isExploreMode();
    const lensLabel =
      state.lens === "structure"
        ? "Structure"
        : state.lens === "files"
          ? "Files"
          : "Flow";

    let curIdx = -1;
    let total = 0;
    let looked = false;
    if (state.lens === "files") {
      const files = filterFiles();
      total = files.length;
      curIdx = files.findIndex((f) => f.path === state.selectedFile);
      looked =
        !explore && state.selectedFile && isFileLooked(state.selectedFile);
    } else if (activeModel && Array.isArray(activeModel.reviewableIds)) {
      const ids = activeModel.reviewableIds;
      total = ids.length;
      const selId = state.selectedNodeId[state.lens];
      curIdx = ids.indexOf(selId);
      looked = !explore && selId && isNodeLooked(selId);
    }

    const posLabel =
      total > 0 && curIdx >= 0 ? `${curIdx + 1}/${total}` : `0/${total}`;
    const prevDisabled = curIdx <= 0 ? "disabled" : "";
    const nextDisabled = curIdx < 0 || curIdx >= total - 1 ? "disabled" : "";

    navEl.innerHTML = `
      <button type="button" class="mbn-btn mbn-drawer-btn ${state.showLeftRail ? "is-on" : ""}" data-mobile-nav="drawer" aria-pressed="${state.showLeftRail}">
        <span>☰</span><span>${lensLabel} (${total})</span>
      </button>
      <div class="mbn-stepper">
        <button type="button" class="mbn-btn" data-mobile-nav="prev" ${prevDisabled} aria-label="Previous in call-graph order">← Prev</button>
        <span class="mbn-pos">${posLabel}</span>
        <button type="button" class="mbn-btn" data-mobile-nav="next" ${nextDisabled} aria-label="Next in call-graph order">Next →</button>
      </div>
      ${
        explore
          ? ""
          : `<button type="button" class="mbn-btn mbn-looked-btn ${looked ? "is-looked" : ""}" data-mobile-nav="looked" aria-pressed="${looked}">${looked ? "✓ Looked" : "✓"}</button>`
      }
    `;
  }

  function renderAll() {
    const flowModel = buildLensModel("flow");
    const structModel = buildLensModel("structure");
    const activeModel = state.lens === "structure" ? structModel : flowModel;
    window.__UHDIFF_ACTIVE_MODEL = activeModel;
    window.__UHDIFF_MODELS = { flow: flowModel, structure: structModel };

    renderTopBar(flowModel, structModel, activeModel);

    const homeStage = document.getElementById("home-stage");
    const overviewStage = document.getElementById("overview-stage");
    const workspaceEl = document.getElementById("workspace");
    const simpleStage = document.getElementById("simple-stage");
    const isHome = state.displayMode === "home";
    const isOverview = state.displayMode === "overview";
    const isSimple = state.displayMode === "simple";

    if (homeStage) homeStage.classList.toggle("is-hidden", !isHome);
    if (overviewStage) overviewStage.classList.toggle("is-hidden", !isOverview);
    if (workspaceEl)
      workspaceEl.classList.toggle(
        "is-hidden",
        isHome || isOverview || isSimple,
      );
    if (simpleStage) simpleStage.classList.toggle("is-hidden", !isSimple);
    document.body.classList.toggle("is-simple", isSimple);

    if (isSimple) {
      renderSimpleStage();
      renderCmdkModal();
      renderCommentsModal();
      renderSettingsModal();
      return;
    }

    if (isHome) {
      setTopBarCollapsed(false);
      renderHomeStage();
      renderCmdkModal();
      renderCommentsModal();
      renderSettingsModal();
      return;
    }

    if (isOverview) {
      setTopBarCollapsed(false);
      renderOverviewStage();
      renderCmdkModal();
      renderCommentsModal();
      renderSettingsModal();
      return;
    }

    renderFocusRail(activeModel);

    const readerPane = document.getElementById("reader-pane");
    const graphStage = document.getElementById("graph-stage");
    const classicStage = document.getElementById("classic-stage");
    const rulerEl = document.getElementById("diff-overview-ruler");
    const isGraph = state.displayMode === "graph";
    const isClassic = state.displayMode === "classic";
    readerPane.classList.toggle("is-hidden", isGraph || isClassic);
    graphStage.classList.toggle("is-hidden", !isGraph);
    if (classicStage) classicStage.classList.toggle("is-hidden", !isClassic);
    if ((isGraph || isClassic) && rulerEl) rulerEl.classList.add("is-hidden");
    if (
      isGraph ||
      isClassic ||
      !state.autoHideTopBar ||
      (readerPane && readerPane.scrollTop <= 16)
    ) {
      setTopBarCollapsed(false);
    }

    if (isGraph) {
      const gModel =
        activeGraphLens() === "structure" ? structModel : flowModel;
      renderGraphCanvas(gModel);
    } else if (isClassic) {
      renderClassicStage();
    } else {
      renderReaderPane(activeModel);
    }

    renderCmdkModal();
    renderCommentsModal();
    renderSettingsModal();
    renderMobileBottomNav(activeModel);

    window.__UHDIFF_ACTIVE_MODEL = activeModel;
    window.__UHDIFF_MODELS = { flow: flowModel, structure: structModel };

    if (state.pendingScrollLine) {
      const ln = state.pendingScrollLine;
      state.pendingScrollLine = null;
      const vp = document.getElementById("diff-viewport");
      const targetEl =
        vp &&
        (vp.querySelector(`[data-new-line="${ln}"]`) ||
          vp.querySelector(`[data-old-line="${ln}"]`));
      if (targetEl) {
        scrollElementIntoReader(targetEl);
        targetEl.classList.add("is-jump-flash");
      }
    } else if (!isGraph) {
      alignFirstChangedHunkInReader();
    }
  }

  // ===== Jump Next Unreviewed (`n`) =====
  function jumpNextUnreviewed() {
    if (isExploreMode()) return;
    if (state.lens === "files") {
      const files = filterFiles();
      const idx = files.findIndex((f) => f.path === state.selectedFile);
      for (let step = 1; step <= files.length; step++) {
        const cand = files[(idx + step + files.length) % files.length];
        if (!isFileLooked(cand.path)) {
          state.selectedFile = cand.path;
          state.selectedFileSymbolId = null;
          renderAll();
          return;
        }
      }
      return;
    }
    const model = buildLensModel(state.lens);
    const ids = model.reviewableIds;
    if (ids.length === 0) return;
    const idx = ids.indexOf(state.selectedNodeId[state.lens]);
    for (let step = 1; step <= ids.length; step++) {
      const candId = ids[(idx + step + ids.length) % ids.length];
      if (!isNodeLooked(candId)) {
        selectNodeFast(candId, { scrollIntoView: true });
        return;
      }
    }
  }

  async function saveUiSettingsRemote(patch) {
    if (!DATA.ui_settings) DATA.ui_settings = {};
    Object.assign(DATA.ui_settings, patch);
    if (!canFetchRemoteApi()) return;
    try {
      await fetch("/api/settings", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ ui_settings: patch }),
      });
    } catch (_) {}
  }

  async function saveThemePreference(theme) {
    if (!DATA.gh_auth) DATA.gh_auth = {};
    DATA.gh_auth.theme = theme;
    if (!canFetchRemoteApi()) return;
    try {
      await fetch("/api/settings", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ theme }),
      });
    } catch (_) {}
  }

  async function saveDefaultGhAccount(login) {
    if (!DATA.gh_auth) DATA.gh_auth = {};
    DATA.gh_auth.default_account = login;
    renderAll();
    if (!canFetchRemoteApi()) return;
    try {
      await fetch("/api/settings", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ default_gh_account: login, theme: state.theme }),
      });
    } catch (_) {}
  }

  // ===== Click & Change Event Delegation =====
  document.addEventListener("submit", (ev) => {
    const form = ev.target;
    if (!(form instanceof HTMLFormElement)) return;
    if (form.id === "home-add-pr-form") {
      ev.preventDefault();
      const inp = document.getElementById("home-pr-url-input");
      const url = inp ? inp.value.trim() : "";
      if (!url) return;
      submitQueueAdd({ url });
      return;
    }
    if (form.id === "home-add-local-form") {
      ev.preventDefault();
      const repoInp = document.getElementById("home-local-repo-input");
      const targetInp = document.getElementById("home-local-target-input");
      const headInp = document.getElementById("home-local-head-input");
      const titleInp = document.getElementById("home-local-title-input");
      const bodyInp = document.getElementById("home-local-body-input");
      const ephInp = document.getElementById("home-local-ephemeral-input");
      const repo = repoInp ? repoInp.value.trim() : "";
      if (!repo) return;
      const target = targetInp ? targetInp.value.trim() : "";
      const head = headInp ? headInp.value.trim() : "";
      const title = titleInp ? titleInp.value.trim() : "";
      const body = bodyInp ? bodyInp.value.trim() : "";
      const ephemeral = Boolean(ephInp && ephInp.checked);
      submitQueueAdd({
        repo,
        target: target || undefined,
        head: head || undefined,
        title: title || undefined,
        body: body || undefined,
        ephemeral,
      });
      return;
    }
    if (form.id === "inline-comment-form") {
      ev.preventDefault();
      const ta = document.getElementById("inline-comment-textarea");
      const text = ta ? ta.value.trim() : "";
      if (!text || !state.activeCommentAnchor) return;
      const anc = state.activeCommentAnchor;
      state.draftComments.push({
        id: `c_${Date.now()}_${Math.random().toString(36).slice(2, 7)}`,
        file: anc.file,
        line: Number(anc.line),
        side: anc.side || "RIGHT",
        symbol: anc.symbol || "",
        code_line: anc.code_line || "",
        body: text,
        commit_sha:
          state.reviewedHeadSha || (DATA.source && DATA.source.head_sha) || "",
      });
      state.activeCommentAnchor = null;
      savePersisted();
      renderAllPreservingScroll();
    }
  });

  document.addEventListener("change", (ev) => {
    const target = ev.target;
    if (!(target instanceof Element)) return;
    if (target.id === "forge-event-select") {
      state.postReviewEvent = target.value;
    } else if (target.id === "forge-confirm-checkbox") {
      state.postReviewConfirm = Boolean(target.checked);
      renderCommentsModal();
    }
  });

  document.addEventListener("input", (ev) => {
    const target = ev.target;
    if (
      target instanceof HTMLTextAreaElement &&
      target.id === "forge-summary-input"
    ) {
      state.postReviewBody = target.value;
    }
  });

  document.addEventListener("click", (ev) => {
    const target = ev.target;
    if (!(target instanceof Element)) return;

    if (target.closest("#comments-btn")) {
      state.commentsOpen = !state.commentsOpen;
      state.copiedCommentsNotice = false;
      renderCommentsModal();
      return;
    }

    if (
      target.closest("#comments-close-btn") ||
      target.id === "comments-backdrop"
    ) {
      state.commentsOpen = false;
      renderCommentsModal();
      return;
    }

    if (target.closest("#copy-comments-md-btn")) {
      const md = formatDraftCommentsMarkdown();
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(md).catch(() => {});
      }
      state.copiedCommentsNotice = true;
      renderCommentsModal();
      return;
    }

    if (target.closest("#post-to-github-btn")) {
      submitForgeReview();
      return;
    }

    const commentAddBtn = target.closest("[data-comment-add]");
    if (commentAddBtn) {
      ev.preventDefault();
      state.activeCommentAnchor = {
        file: commentAddBtn.dataset.cFile || "",
        line: Number(commentAddBtn.dataset.cLine || 0),
        side: commentAddBtn.dataset.cSide || "RIGHT",
        symbol: currentActiveSymbolLabel(),
        code_line: commentAddBtn.dataset.cCode || "",
      };
      renderAllPreservingScroll();
      const ta = document.getElementById("inline-comment-textarea");
      if (ta) ta.focus();
      return;
    }

    if (target.closest("#inline-comment-cancel")) {
      state.activeCommentAnchor = null;
      renderAllPreservingScroll();
      return;
    }

    const commentDelBtn = target.closest("[data-comment-delete]");
    if (commentDelBtn) {
      const cid = commentDelBtn.dataset.commentDelete;
      state.draftComments = state.draftComments.filter((c) => c.id !== cid);
      savePersisted();
      renderAllPreservingScroll();
      return;
    }

    const discardBtn = target.closest("[data-discard-queue]");
    if (discardBtn) {
      const qid = discardBtn.dataset.discardQueue;
      if (qid) {
        removeQueueEntry(qid).then(() => {
          state.displayMode = "home";
          renderAll();
        });
      }
      return;
    }

    if (target.closest("#home-btn")) {
      state.displayMode = "home";
      renderAll();
      refreshQueueFromServer();
      return;
    }

    if (target.closest("#start-code-review-btn")) {
      state.displayMode = "reader";
      renderAll();
      return;
    }

    if (target.closest("#refresh-review-btn")) {
      refreshActiveQueueEntry();
      return;
    }

    const overviewJump = target.closest("[data-overview-jump-id]");
    if (overviewJump) {
      const symId = overviewJump.dataset.overviewJumpId;
      const jLens = overviewJump.dataset.overviewJumpLens || "flow";
      if (symId) {
        navigateToNode(jLens, symId, { displayMode: "reader" });
      }
      return;
    }

    const openQueueBtn = target.closest("[data-open-queue]");
    if (openQueueBtn) {
      const qid = openQueueBtn.dataset.openQueue;
      const mode = openQueueBtn.dataset.openMode || "reader";
      if (qid) openQueuedReview(qid, mode);
      return;
    }

    const removeQueueBtn = target.closest("[data-remove-queue]");
    if (removeQueueBtn) {
      const qid = removeQueueBtn.dataset.removeQueue;
      if (qid) removeQueueEntry(qid);
      return;
    }

    if (!target.closest("#link-popover") && !target.closest(".jump-link")) {
      closeLinkPopover();
    }
    if (state.filtersOpen && !target.closest("#filters-wrap")) {
      state.filtersOpen = false;
      renderFiltersPopover();
      document
        .getElementById("filters-btn")
        .setAttribute("aria-expanded", "false");
    }

    if (target.closest("#rail-toggle-btn")) {
      state.showLeftRail = !state.showLeftRail;
      savePersisted();
      const railEl = document.getElementById("left-rail");
      const splitterEl = document.getElementById("rail-splitter");
      const railBtn = document.getElementById("rail-toggle-btn");
      if (railEl) railEl.classList.toggle("is-hidden", !state.showLeftRail);
      if (splitterEl)
        splitterEl.classList.toggle("is-hidden", !state.showLeftRail);
      if (railBtn) {
        railBtn.classList.toggle("is-on", state.showLeftRail);
        railBtn.setAttribute("aria-pressed", String(state.showLeftRail));
      }
      return;
    }

    const lensBtn = target.closest("[data-lens]");
    if (lensBtn) {
      state.lens = lensBtn.dataset.lens;
      if (state.lens === "files" && state.displayMode === "graph") {
        state.displayMode = "reader";
      }
      state.openPeeks.clear();
      renderAll();
      return;
    }

    const dispBtn = target.closest("[data-display]");
    if (dispBtn) {
      state.displayMode = dispBtn.dataset.display;
      if (state.displayMode === "graph" && state.lens === "files") {
        state.lens = "flow";
      }
      renderAll();
      return;
    }

    if (target.closest("#cmdk-btn")) {
      state.cmdkOpen = true;
      state.cmdkQuery = "";
      state.cmdkIndex = 0;
      renderCmdkModal();
      const inp = document.getElementById("cmdk-input");
      if (inp) {
        inp.value = "";
        inp.focus();
      }
      return;
    }

    if (target.id === "cmdk-backdrop") {
      state.cmdkOpen = false;
      renderCmdkModal();
      return;
    }

    const cmdkItem = target.closest("[data-cmdk-idx]");
    if (cmdkItem) {
      activateCmdkEntry(Number(cmdkItem.dataset.cmdkIdx));
      return;
    }

    if (target.closest("#filters-btn")) {
      state.filtersOpen = !state.filtersOpen;
      const fBtn = document.getElementById("filters-btn");
      const activeFilters =
        (state.scope !== "both" ? 1 : 0) +
        (state.certainOnly ? 1 : 0) +
        (state.hideViewed ? 1 : 0) +
        (!state.collapseBridges ? 1 : 0) +
        (state.selectedLangs.size > 0 ? 1 : 0);
      if (fBtn) {
        fBtn.classList.toggle("is-on", activeFilters > 0 || state.filtersOpen);
        fBtn.setAttribute("aria-expanded", String(state.filtersOpen));
      }
      renderFiltersPopover();
      return;
    }

    const scopeBtn = target.closest("[data-scope]");
    if (scopeBtn) {
      state.scope = scopeBtn.dataset.scope;
      renderAll();
      return;
    }

    if (target.closest("#reset-filters-btn")) {
      state.scope = "both";
      state.selectedLangs.clear();
      state.certainOnly = false;
      state.hideViewed = false;
      state.collapseBridges = true;
      renderAll();
      return;
    }

    if (target.closest("#next-unreviewed-btn")) {
      jumpNextUnreviewed();
      return;
    }

    if (target.closest("#looks-good-btn")) {
      if (state.lens === "files") {
        const files = filterFiles();
        const allDone =
          files.length > 0 && files.every((f) => isFileLooked(f.path));
        for (const f of files) {
          if (allDone) state.lookedFiles.delete(f.path);
          else state.lookedFiles.add(f.path);
        }
      } else {
        const model = buildLensModel(state.lens);
        const allDone =
          model.reviewableIds.length > 0 &&
          model.reviewableIds.every((id) => isNodeLooked(id));
        for (const id of model.reviewableIds) {
          if (allDone) state.lookedNodes.delete(id);
          else state.lookedNodes.add(id);
        }
      }
      savePersisted();
      renderAll();
      return;
    }

    if (target.closest("#settings-btn")) {
      state.settingsOpen = true;
      renderSettingsModal();
      return;
    }

    if (
      target.closest("#settings-close-btn") ||
      target.id === "settings-backdrop"
    ) {
      state.settingsOpen = false;
      renderSettingsModal();
      return;
    }

    if (target.closest("#theme-toggle-btn")) {
      state.theme = state.theme === "dark" ? "light" : "dark";
      document.documentElement.setAttribute("data-theme", state.theme);
      const icon = document.getElementById("theme-icon");
      if (icon) icon.textContent = state.theme === "dark" ? "☀" : "☾";
      if (state.settingsOpen) renderSettingsModal();
      saveThemePreference(state.theme);
      return;
    }

    const setThemeBtn = target.closest("[data-set-theme]");
    if (setThemeBtn) {
      state.theme = setThemeBtn.dataset.setTheme;
      document.documentElement.setAttribute("data-theme", state.theme);
      const icon = document.getElementById("theme-icon");
      if (icon) icon.textContent = state.theme === "dark" ? "☀" : "☾";
      if (state.settingsOpen) renderSettingsModal();
      saveThemePreference(state.theme);
      return;
    }

    const setScrollAlignBtn = target.closest("[data-set-scroll-align]");
    if (setScrollAlignBtn) {
      const nextAlign =
        setScrollAlignBtn.dataset.setScrollAlign === "top" ? "top" : "center";
      state.scrollAlign = nextAlign;
      savePersisted();
      saveUiSettingsRemote({ scroll_align: nextAlign });
      if (state.settingsOpen) renderSettingsModal();
      alignFirstChangedHunkInReader();
      return;
    }

    const setDefGh = target.closest("[data-set-default-gh]");
    if (setDefGh) {
      saveDefaultGhAccount(setDefGh.dataset.setDefaultGh);
      return;
    }

    // Rail interactions
    const branchBtn = target.closest("[data-toggle-branch]");
    if (branchBtn) {
      ev.stopPropagation();
      const k = branchBtn.dataset.toggleBranch;
      if (state.collapsedBranches.has(k)) state.collapsedBranches.delete(k);
      else state.collapsedBranches.add(k);
      const m = buildLensModel(state.lens);
      window.__UHDIFF_ACTIVE_MODEL = m;
      if (window.__UHDIFF_MODELS) window.__UHDIFF_MODELS[m.lens] = m;
      renderFocusRail(m);
      return;
    }

    const railBridge = target.closest("[data-toggle-rail-bridge]");
    if (railBridge) {
      ev.stopPropagation();
      const k = railBridge.dataset.toggleRailBridge;
      if (state.expandedRailBridges.has(k)) state.expandedRailBridges.delete(k);
      else state.expandedRailBridges.add(k);
      const m = buildLensModel(state.lens);
      window.__UHDIFF_ACTIVE_MODEL = m;
      if (window.__UHDIFF_MODELS) window.__UHDIFF_MODELS[m.lens] = m;
      renderFocusRail(m);
      return;
    }

    const secBtn = target.closest("[data-toggle-section]");
    if (secBtn) {
      const s = secBtn.dataset.toggleSection;
      if (s === "tests") state.testsSectionOpen = !state.testsSectionOpen;
      else if (s === "shared")
        state.sharedSectionOpen = !state.sharedSectionOpen;
      else if (s === "removed")
        state.removedSectionOpen = !state.removedSectionOpen;
      else if (s === "moved") state.movedSectionOpen = !state.movedSectionOpen;
      const m = buildLensModel(state.lens);
      window.__UHDIFF_ACTIVE_MODEL = m;
      renderFocusRail(m);
      return;
    }

    const nodeLookBtn = target.closest("[data-toggle-node-looked]");
    if (nodeLookBtn) {
      ev.stopPropagation();
      const nodeId = nodeLookBtn.dataset.toggleNodeLooked;
      const pathKey = nodeLookBtn.dataset.togglePathKey;
      const bucket = nodeLookBtn.dataset.toggleBucket || "source";
      const model = window.__UHDIFF_ACTIVE_MODEL;
      const occMap =
        bucket === "test"
          ? model && model.testOccurrences
          : model && model.sourceOccurrences;
      const paths =
        (occMap && occMap.get(nodeId)) || (pathKey ? [pathKey] : []);
      const node = model && model.nodeById && model.nodeById.get(nodeId);
      const syncGlobal =
        bucket === "test" ? Boolean(node && node.is_test) : true;
      if (pathKey) {
        const currentlyLooked =
          state.lookedPaths.has(pathKey) ||
          (syncGlobal && state.lookedNodes.has(nodeId));
        if (currentlyLooked) {
          if (syncGlobal && state.lookedNodes.has(nodeId)) {
            for (const pk of paths) state.lookedPaths.add(pk);
            state.lookedNodes.delete(nodeId);
          }
          state.lookedPaths.delete(pathKey);
        } else {
          state.lookedPaths.add(pathKey);
          if (
            syncGlobal &&
            paths.length > 0 &&
            paths.every((pk) => state.lookedPaths.has(pk))
          ) {
            state.lookedNodes.add(nodeId);
          }
        }
        savePersisted();
      } else if (syncGlobal) {
        toggleNodeLooked(nodeId);
      }
      if (state.hideViewed) {
        renderAll();
      } else {
        updateLookedUiInPlace(nodeId, syncGlobal ? null : bucket);
      }
      return;
    }

    if (target.id === "mobile-rail-backdrop") {
      state.showLeftRail = false;
      renderFocusRail(window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"));
      renderMobileBottomNav(
        window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"),
      );
      const railBtn = document.getElementById("rail-toggle-btn");
      if (railBtn) {
        railBtn.classList.remove("is-on");
        railBtn.setAttribute("aria-pressed", "false");
      }
      return;
    }

    const mobileNavBtn = target.closest("[data-mobile-nav]");
    if (mobileNavBtn) {
      const act = mobileNavBtn.dataset.mobileNav;
      const activeModel =
        window.__UHDIFF_ACTIVE_MODEL ||
        buildLensModel(state.lens === "structure" ? "structure" : "flow");
      if (act === "drawer" || act === "close-drawer") {
        state.showLeftRail =
          act === "close-drawer" ? false : !state.showLeftRail;
        renderFocusRail(activeModel);
        renderMobileBottomNav(activeModel);
        const railBtn = document.getElementById("rail-toggle-btn");
        if (railBtn) {
          railBtn.classList.toggle("is-on", state.showLeftRail);
          railBtn.setAttribute("aria-pressed", String(state.showLeftRail));
        }
        return;
      }
      if (act === "prev" || act === "next") {
        const delta = act === "next" ? 1 : -1;
        if (state.lens === "files") {
          const files = filterFiles();
          const idx = files.findIndex((f) => f.path === state.selectedFile);
          const next = files[idx + delta];
          if (next) {
            state.selectedFile = next.path;
            state.selectedFileSymbolId = null;
            state.openPeeks.clear();
            renderAll();
          }
        } else {
          const ids = (activeModel && activeModel.reviewableIds) || [];
          const selId = state.selectedNodeId[state.lens];
          const idx = ids.indexOf(selId);
          const nextId = ids[idx + delta];
          if (nextId) {
            selectNodeFast(nextId);
            renderMobileBottomNav(activeModel);
          }
        }
        return;
      }
      if (act === "looked") {
        if (state.lens === "files" && state.selectedFile) {
          toggleFileLooked(state.selectedFile);
        } else {
          const selId = state.selectedNodeId[state.lens];
          if (selId) toggleNodeLooked(selId);
        }
        renderAll();
        return;
      }
    }

    const classicToggle = target.closest("[data-classic-toggle-file]");
    if (classicToggle) {
      const fp = classicToggle.dataset.classicToggleFile;
      if (state.classicCollapsed.has(fp)) state.classicCollapsed.delete(fp);
      else state.classicCollapsed.add(fp);
      renderReaderOnly(true);
      return;
    }

    if (target.closest("[data-classic-expand-all]")) {
      state.classicCollapsed.clear();
      renderReaderOnly(true);
      return;
    }

    if (target.closest("[data-classic-collapse-all]")) {
      for (const f of filterFiles()) state.classicCollapsed.add(f.path);
      renderReaderOnly(true);
      return;
    }

    const selNode = target.closest("[data-select-node]");
    if (selNode) {
      const nid = selNode.dataset.selectNode;
      const flatIdxAttr = selNode.dataset.flatIdx;
      if (isMobileViewport()) state.showLeftRail = false;
      selectNodeFast(nid, {
        flatIdx: flatIdxAttr !== undefined ? Number(flatIdxAttr) : undefined,
      });
      if (isMobileViewport()) {
        renderFocusRail(window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"));
      }
      return;
    }

    const folderBtn = target.closest("[data-toggle-folder]");
    if (folderBtn) {
      const dir = folderBtn.dataset.toggleFolder;
      if (state.collapsedFolders.has(dir)) state.collapsedFolders.delete(dir);
      else state.collapsedFolders.add(dir);
      renderFocusRail(window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"));
      return;
    }

    const fileExpBtn = target.closest("[data-toggle-file-expand]");
    if (fileExpBtn) {
      ev.stopPropagation();
      const fp = fileExpBtn.dataset.toggleFileExpand;
      if (state.expandedFiles.has(fp)) state.expandedFiles.delete(fp);
      else state.expandedFiles.add(fp);
      renderFocusRail(window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"));
      return;
    }

    const fileLookBtn = target.closest("[data-toggle-file-looked]");
    if (fileLookBtn) {
      ev.stopPropagation();
      const fp = fileLookBtn.dataset.toggleFileLooked;
      toggleFileLooked(fp);
      if (state.hideViewed) {
        renderAll();
      } else {
        const looked = isFileLooked(fp);
        fileLookBtn.classList.toggle("is-looked", looked);
        fileLookBtn.textContent = looked ? "✓" : "";
        const row = fileLookBtn.closest(".rail-row");
        if (row) row.classList.toggle("is-looked", looked);
        if (state.selectedFile === fp) {
          const readerBtn = document.getElementById("reader-mark-looked-btn");
          if (readerBtn) {
            readerBtn.classList.toggle("is-looked", looked);
            const span = readerBtn.querySelector("span");
            if (span) span.textContent = looked ? "✓ Looked" : "Mark looked";
          }
        }
        updateTopBarProgress(
          window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"),
        );
      }
      return;
    }

    const selFileSym = target.closest("[data-select-file-symbol]");
    if (selFileSym) {
      const [fp, symId] = selFileSym.dataset.selectFileSymbol.split("|");
      state.selectedFile = fp;
      state.selectedFileSymbolId = symId;
      state.openPeeks.clear();
      const n =
        buildNodeMap(dagForLens("flow")).get(symId) ||
        buildNodeMap(dagForLens("structure")).get(symId);
      if (n)
        state.pendingScrollLine =
          n.status === "removed" ? n.old_start_line : n.start_line;
      updateFileRailSelectionInPlace(fp, symId);
      renderReaderOnly(false);
      return;
    }

    const selFile = target.closest("[data-select-file]");
    if (selFile) {
      const fp = selFile.dataset.selectFile;
      state.selectedFile = fp;
      state.selectedFileSymbolId = null;
      if (isMobileViewport()) {
        state.showLeftRail = false;
        renderFocusRail(window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"));
      }
      if (state.displayMode === "classic") {
        state.classicCollapsed.delete(fp);
        updateFileRailSelectionInPlace(fp, null);
        renderClassicStage();
        const card = document.querySelector(
          `#classic-stage [data-classic-file="${CSS.escape(fp)}"]`,
        );
        if (card) card.scrollIntoView({ block: "start", behavior: "smooth" });
        return;
      }
      state.openPeeks.clear();
      updateFileRailSelectionInPlace(fp, null);
      renderReaderOnly(false);
      return;
    }

    // Inline File Graph interactions (Files Diff View)
    if (target.closest("#toggle-file-graph-btn")) {
      state.fileGraphOpen = !state.fileGraphOpen;
      renderReaderOnly(true);
      return;
    }
    if (target.closest("#fg-close-btn")) {
      state.fileGraphOpen = false;
      renderReaderOnly(true);
      return;
    }
    if (target.closest("#fg-tall-btn")) {
      state.fileGraphTall = !state.fileGraphTall;
      const panel = document.getElementById("file-graph-panel");
      if (panel) panel.classList.toggle("is-tall", state.fileGraphTall);
      const btn = document.getElementById("fg-tall-btn");
      if (btn) btn.textContent = state.fileGraphTall ? "Compact" : "Tall";
      if (window.__UHDIFF_FILE_GRAPH_LAYOUT)
        fitFileGraphToPanel(window.__UHDIFF_FILE_GRAPH_LAYOUT.bounds);
      return;
    }
    if (target.closest("#fg-zoom-in")) {
      state.fileGraphView.scale = Math.min(
        2.5,
        state.fileGraphView.scale * 1.2,
      );
      applyFileGraphTransform();
      return;
    }
    if (target.closest("#fg-zoom-out")) {
      state.fileGraphView.scale = Math.max(
        0.25,
        state.fileGraphView.scale / 1.2,
      );
      applyFileGraphTransform();
      return;
    }
    if (target.closest("#fg-fit-btn")) {
      if (window.__UHDIFF_FILE_GRAPH_LAYOUT)
        fitFileGraphToPanel(window.__UHDIFF_FILE_GRAPH_LAYOUT.bounds);
      return;
    }
    const fgFocusBtn = target.closest("[data-fg-focus-symbol]");
    if (fgFocusBtn && fgFocusBtn.dataset.fgFocusSymbol) {
      const [flens, fid] = fgFocusBtn.dataset.fgFocusSymbol.split("|");
      if (fid) navigateToNode(flens, fid, { displayMode: "reader" });
      return;
    }
    const fgNodeEl = target.closest("[data-file-graph-node]");
    if (fgNodeEl) {
      ev.stopPropagation();
      const symId = fgNodeEl.dataset.fileGraphNode;
      state.selectedFileSymbolId = symId;
      updateFileGraphSelectionInPlace(symId);
      updateFileRailSelectionInPlace(state.selectedFile, symId);
      const layout = window.__UHDIFF_FILE_GRAPH_LAYOUT;
      const n =
        layout && layout.pos.get(symId) ? layout.pos.get(symId).node : null;
      if (n) {
        const ln =
          n.status === "removed"
            ? n.old_start_line || n.start_line
            : n.start_line;
        const vp = document.getElementById("diff-viewport");
        const lineEl =
          vp && ln
            ? vp.querySelector(`[data-new-line="${ln}"]`) ||
              vp.querySelector(`[data-old-line="${ln}"]`)
            : null;
        if (lineEl) {
          vp.querySelectorAll(".is-jump-flash").forEach((x) =>
            x.classList.remove("is-jump-flash"),
          );
          scrollElementIntoReader(lineEl);
          lineEl.classList.add("is-jump-flash");
        } else if (ln) {
          state.pendingScrollLine = ln;
          renderReaderOnly(false);
        }
      }
      return;
    }

    // Reader controls
    if (target.closest("#trail-back-btn")) {
      popTrail();
      return;
    }

    if (target.closest("#reader-mark-looked-btn")) {
      if (state.lens === "files" && state.selectedFile) {
        toggleFileLooked(state.selectedFile);
        renderAll();
      } else if (state.selectedNodeId[state.lens]) {
        const nid = state.selectedNodeId[state.lens];
        toggleNodeLooked(nid);
        if (state.hideViewed) renderAll();
        else updateLookedUiInPlace(nid, null);
      }
      return;
    }

    const hunkStepBtn = target.closest("[data-hunk-step]");
    if (hunkStepBtn) {
      stepDiffHunk(Number(hunkStepBtn.dataset.hunkStep) || 1);
      return;
    }

    const rulerMarker = target.closest("[data-ruler-hunk]");
    if (rulerMarker) {
      jumpToDiffHunk(Number(rulerMarker.dataset.rulerHunk) || 0);
      return;
    }

    const rulerTrack = target.closest("#diff-overview-track");
    if (rulerTrack) {
      const reader = document.getElementById("reader-pane");
      if (reader && typeof rulerTrack.getBoundingClientRect === "function") {
        const rect = rulerTrack.getBoundingClientRect();
        if (rect.height > 0) {
          const ratio = Math.min(
            1,
            Math.max(0, (ev.clientY - rect.top) / rect.height),
          );
          const targetTop = Math.max(
            0,
            ratio * reader.scrollHeight - reader.clientHeight * 0.42,
          );
          if (typeof reader.scrollTo === "function") {
            reader.scrollTo({ top: targetTop, behavior: "smooth" });
          } else {
            reader.scrollTop = targetTop;
          }
        }
      }
      return;
    }

    const diffModeBtn = target.closest("[data-diff-mode]");
    if (diffModeBtn) {
      state.diffMode = diffModeBtn.dataset.diffMode;
      renderReaderOnly(true);
      return;
    }

    if (target.closest("#toggle-ast-diff-btn")) {
      state.astDiff = !state.astDiff;
      savePersisted();
      saveUiSettingsRemote({ ast_diff: state.astDiff });
      renderReaderOnly(true);
      return;
    }

    if (target.closest("#toggle-inlay-diffs-btn")) {
      state.inlayDiffs = !state.inlayDiffs;
      savePersisted();
      saveUiSettingsRemote({ inlay_diffs: state.inlayDiffs });
      renderReaderOnly(true);
      return;
    }

    const inlayBtn = target.closest("[data-inlay-target]");
    if (inlayBtn) {
      ev.stopPropagation();
      const tid = inlayBtn.dataset.inlayTarget;
      const tlens = inlayBtn.dataset.inlayLens || "flow";
      if (tid) navigateToNode(tlens, tid, { displayMode: "reader" });
      return;
    }

    const wrapBtn = target.closest("[data-wrap]");
    if (wrapBtn) {
      state.wrapLines = wrapBtn.dataset.wrap === "true";
      renderReaderOnly(true);
      return;
    }

    const filesFullBtn = target.closest("[data-files-full]");
    if (filesFullBtn) {
      state.filesFullView = filesFullBtn.dataset.filesFull === "true";
      renderReaderOnly(true);
      return;
    }

    const symbolViewBtn = target.closest("[data-symbol-view]");
    if (symbolViewBtn) {
      const mode = symbolViewBtn.dataset.symbolView;
      if (mode === "full_file") {
        state.symbolFullFile = true;
        const m = buildLensModel(
          state.lens === "structure" ? "structure" : "flow",
        );
        const nid = state.selectedNodeId[state.lens];
        const n = nid ? m.nodeById.get(nid) : null;
        if (n)
          state.pendingScrollLine =
            n.status === "removed"
              ? n.old_start_line || n.start_line
              : n.start_line;
        renderReaderOnly(false);
      } else {
        state.symbolFullFile = false;
        state.wholeBody = mode !== "changes";
        renderReaderOnly(true);
      }
      return;
    }

    const wholeBodyBtn = target.closest("[data-whole-body]");
    if (wholeBodyBtn) {
      state.symbolFullFile = false;
      state.wholeBody = wholeBodyBtn.dataset.wholeBody === "true";
      renderReaderOnly(true);
      return;
    }

    if (target.closest("#explore-full-toggle")) {
      state.exploreFullFile = !state.exploreFullFile;
      renderReaderOnly(true);
      return;
    }

    if (target.closest("#toggle-internals-btn")) {
      state.internalsOpen = !state.internalsOpen;
      renderReaderOnly(true);
      return;
    }

    if (target.closest("#toggle-drawer-internals-btn")) {
      state.drawerInternalsOpen = !state.drawerInternalsOpen;
      renderReaderOnly(true);
      return;
    }

    const placeBridgeBtn = target.closest("[data-toggle-place-bridge]");
    if (placeBridgeBtn) {
      const k = placeBridgeBtn.dataset.togglePlaceBridge;
      if (state.expandedPlaceBridges.has(k))
        state.expandedPlaceBridges.delete(k);
      else state.expandedPlaceBridges.add(k);
      renderReaderOnly(true);
      return;
    }

    const navNodeBtn = target.closest("[data-nav-node]");
    if (navNodeBtn) {
      const [nlens, nid] = navNodeBtn.dataset.navNode.split("|");
      navigateToNode(nlens, nid);
      return;
    }

    const internalRow = target.closest(
      "[data-scroll-line], [data-internal-target]",
    );
    if (internalRow) {
      const ln = Number(internalRow.dataset.scrollLine || 0);
      if (ln > 0) {
        const vp = document.getElementById("diff-viewport");
        const el =
          vp &&
          (vp.querySelector(`[data-new-line="${ln}"]`) ||
            vp.querySelector(`[data-old-line="${ln}"]`));
        if (el) {
          el.scrollIntoView({ block: "center" });
          vp.querySelectorAll(".is-jump-flash").forEach((x) =>
            x.classList.remove("is-jump-flash"),
          );
          el.classList.add("is-jump-flash");
        }
      }
      if (ev.metaKey || ev.ctrlKey) {
        const t = internalRow.dataset.internalTarget;
        if (t) {
          const [tlens, tid] = t.split("|");
          navigateToNode(tlens, tid);
        }
      }
      return;
    }

    // Hunk, diff run & fold controls
    const diffRunBtn = target.closest("[data-toggle-diff-run]");
    if (diffRunBtn) {
      const k = diffRunBtn.dataset.toggleDiffRun;
      if (state.collapsedDiffRuns.has(k)) state.collapsedDiffRuns.delete(k);
      else state.collapsedDiffRuns.add(k);
      renderReaderOnly(true);
      return;
    }

    const hunkBtn = target.closest("[data-toggle-hunk]");
    if (hunkBtn) {
      const k = hunkBtn.dataset.toggleHunk;
      if (state.collapsedHunks.has(k)) state.collapsedHunks.delete(k);
      else state.collapsedHunks.add(k);
      renderReaderOnly(true);
      return;
    }

    const expGap = target.closest("[data-expand-gap]");
    if (expGap) {
      const k = expGap.dataset.expandGap;
      const dir = expGap.dataset.expandDir;
      const cur = state.gapExpands.get(k) || { top: 0, bottom: 0, all: false };
      if (dir === "down") cur.top += 20;
      else if (dir === "up") cur.bottom += 20;
      else cur.all = true;
      state.gapExpands.set(k, cur);
      renderReaderOnly(true);
      return;
    }

    // Inline code peeks
    const togglePeek = target.closest("[data-toggle-peek-collapse]");
    if (togglePeek) {
      const pk = togglePeek.dataset.togglePeekCollapse;
      const cardEl = togglePeek.closest("[data-peek-card]");
      const anchor = captureScrollAnchor(
        cardEl || togglePeek,
        `[data-peek-card="${cssEscapeAttr(pk)}"]`,
      );
      if (state.collapsedPeeks.has(pk)) state.collapsedPeeks.delete(pk);
      else state.collapsedPeeks.add(pk);
      renderReaderOnly(true, anchor);
      return;
    }

    const closePeek = target.closest("[data-close-peek]");
    if (closePeek) {
      const pk = closePeek.dataset.closePeek;
      const peekEntry = state.openPeeks.get(pk);
      const cardEl = closePeek.closest("[data-peek-card]");
      const anchor =
        peekEntry && peekEntry.lineKey
          ? captureScrollAnchor(
              cardEl || closePeek,
              `[data-peek-line-key="${cssEscapeAttr(peekEntry.lineKey)}"]`,
            )
          : null;
      state.openPeeks.delete(pk);
      state.collapsedPeeks.delete(pk);
      for (const key of Array.from(state.openPeeks.keys())) {
        if (key.startsWith(`${pk}>>`)) {
          state.openPeeks.delete(key);
          state.collapsedPeeks.delete(key);
        }
      }
      renderReaderOnly(true, anchor);
      return;
    }

    const toggleRefsBtn = target.closest("[data-toggle-refs]");
    if (toggleRefsBtn) {
      const panelKey = toggleRefsBtn.dataset.toggleRefs;
      const symId = toggleRefsBtn.dataset.refsSymbol || "";
      if (state.openRefsPanels.has(panelKey)) {
        state.openRefsPanels.delete(panelKey);
        for (const rk of Array.from(state.openRefPeeks.keys())) {
          if (rk.startsWith(`${panelKey}::`)) state.openRefPeeks.delete(rk);
        }
      } else {
        state.openRefsPanels.add(panelKey);
        if (symId) ensureRemoteRefs(symId);
      }
      renderReaderOnly(true);
      return;
    }

    const closeRefsBtn = target.closest("[data-close-refs]");
    if (closeRefsBtn) {
      const panelKey = closeRefsBtn.dataset.closeRefs;
      state.openRefsPanels.delete(panelKey);
      for (const rk of Array.from(state.openRefPeeks.keys())) {
        if (rk.startsWith(`${panelKey}::`)) state.openRefPeeks.delete(rk);
      }
      renderReaderOnly(true);
      return;
    }

    const toggleRefPeek = target.closest("[data-toggle-ref-peek]");
    if (toggleRefPeek && !target.closest("[data-follow-peek]")) {
      const rk = toggleRefPeek.dataset.toggleRefPeek;
      const tid = toggleRefPeek.dataset.refTarget || "";
      const tlens = toggleRefPeek.dataset.refLens || "flow";
      if (state.openRefPeeks.has(rk)) {
        state.openRefPeeks.delete(rk);
      } else {
        state.openRefPeeks.set(rk, { targetId: tid, targetLens: tlens });
      }
      renderReaderOnly(true);
      return;
    }

    const followPeek = target.closest("[data-follow-peek]");
    if (followPeek) {
      const [plens, pid] = followPeek.dataset.followPeek.split("|");
      navigateToNode(plens, pid, { displayMode: "reader" });
      return;
    }

    const popPeek = target.closest("[data-popover-peek]");
    if (popPeek) {
      const [plens, pid, lineKey] = popPeek.dataset.popoverPeek.split("|");
      const pk = `${lineKey}::${pid}`;
      const lineAnchorEl = lineKey
        ? document.querySelector(
            `[data-peek-line-key="${cssEscapeAttr(lineKey)}"]`,
          )
        : null;
      const anchor = lineAnchorEl
        ? captureScrollAnchor(
            lineAnchorEl,
            `[data-peek-line-key="${cssEscapeAttr(lineKey)}"]`,
          )
        : null;
      state.openPeeks.delete(pk);
      state.openPeeks.set(pk, { lineKey, targetId: pid, targetLens: plens });
      closeLinkPopover();
      renderReaderOnly(true, anchor);
      return;
    }

    const jumpLink = target.closest(".jump-link, .decl-refs-link");
    if (jumpLink) {
      try {
        const idx =
          jumpLink.dataset.jumpIdx !== undefined
            ? Number(jumpLink.dataset.jumpIdx)
            : -1;
        const targets =
          idx >= 0 && idx < _jumpTargetTable.length
            ? _jumpTargetTable[idx]
            : JSON.parse(jumpLink.dataset.jumpTargets || "[]");
        const lineKey = jumpLink.dataset.peekLineKey || "";
        if (targets.length === 1) {
          const t = targets[0];
          if (t.isDeclRefs) {
            const pk = `${lineKey}::refs::${t.nodeId}`;
            const anchor = lineKey
              ? captureScrollAnchor(
                  jumpLink,
                  `[data-peek-line-key="${cssEscapeAttr(lineKey)}"]`,
                )
              : null;
            if (state.openPeeks.has(pk)) {
              state.openPeeks.delete(pk);
              for (const rk of Array.from(state.openRefPeeks.keys())) {
                if (rk.startsWith(`${pk}::`)) state.openRefPeeks.delete(rk);
              }
            } else {
              state.openPeeks.set(pk, {
                lineKey,
                targetId: t.nodeId,
                targetLens: t.lens,
                mode: "refs",
                label: t.label,
              });
              ensureRemoteRefs(t.nodeId);
            }
            renderReaderOnly(true, anchor);
          } else if ((ev.metaKey || ev.ctrlKey) && !t.isRemote) {
            navigateToNode(t.lens, t.nodeId);
          } else {
            const pk = `${lineKey}::${t.nodeId}`;
            const anchor = lineKey
              ? captureScrollAnchor(
                  jumpLink,
                  `[data-peek-line-key="${cssEscapeAttr(lineKey)}"]`,
                )
              : null;
            if (state.openPeeks.has(pk)) state.openPeeks.delete(pk);
            else
              state.openPeeks.set(pk, {
                lineKey,
                targetId: t.nodeId,
                targetLens: t.lens,
              });
            renderReaderOnly(true, anchor);
          }
        } else if (targets.length > 1) {
          openLinkPopover(jumpLink, targets, lineKey);
        }
      } catch (_) {}
      return;
    }

    // Graph Canvas interactions
    if (target.closest("#graph-focus-toggle-btn")) {
      state.graphShowAll = !state.graphShowAll;
      const gModel = buildLensModel(activeGraphLens());
      renderGraphCanvas(gModel);
      return;
    }

    const canvasBridge = target.closest("[data-canvas-bridge]");
    if (canvasBridge) {
      ev.stopPropagation();
      const bKey = canvasBridge.dataset.canvasBridge;
      if (state.expandedCanvasBridges.has(bKey))
        state.expandedCanvasBridges.delete(bKey);
      else state.expandedCanvasBridges.add(bKey);
      const gModel = buildLensModel(activeGraphLens());
      renderGraphCanvas(gModel);
      return;
    }

    const canvasNode = target.closest("[data-canvas-node]");
    if (canvasNode) {
      ev.stopPropagation();
      const nid = canvasNode.dataset.canvasNode;
      selectGraphNodeFast(nid);
      return;
    }

    const openReaderBtn = target.closest("[data-open-reader]");
    if (openReaderBtn) {
      const [rlens, rid] = openReaderBtn.dataset.openReader.split("|");
      navigateToNode(rlens, rid, { displayMode: "reader" });
      return;
    }

    if (target.closest("#drawer-close-btn")) {
      selectGraphNodeFast(null);
      return;
    }

    if (target.closest("#graph-zoom-in")) {
      zoomGraphBy(1.2);
      applyGraphTransform(true);
      return;
    }
    if (target.closest("#graph-zoom-out")) {
      zoomGraphBy(1 / 1.2);
      applyGraphTransform(true);
      return;
    }
    if (target.closest("#graph-fit-sel-btn")) {
      fitGraphToSelection();
      return;
    }
    if (target.closest("#graph-fit-btn")) {
      if (window.__UHDIFF_GRAPH_LAYOUT)
        fitGraphToCanvas(window.__UHDIFF_GRAPH_LAYOUT.bounds);
      return;
    }
    if (target.closest("#graph-reset-btn")) {
      state.graphView.scale = 1;
      state.graphView.tx = 24;
      state.graphView.ty = 24;
      applyGraphTransform(true);
      return;
    }
    if (target.closest("#graph-bridges-btn")) {
      state.collapseBridges = !state.collapseBridges;
      savePersisted();
      renderAll();
      return;
    }
  });

  document.addEventListener("change", (ev) => {
    const t = ev.target;
    if (!(t instanceof HTMLInputElement)) return;
    if (t.id === "flt-certain") {
      state.certainOnly = t.checked;
      renderAll();
      return;
    }
    if (t.id === "flt-hide-viewed") {
      state.hideViewed = t.checked;
      renderAll();
      return;
    }
    if (t.id === "flt-collapse-bridges") {
      state.collapseBridges = t.checked;
      savePersisted();
      renderAll();
      return;
    }
    if (t.id === "flt-expand-peeks") {
      state.expandPeeksInline = t.checked;
      savePersisted();
      renderReaderOnly(true);
      return;
    }
    if (t.id === "set-auto-hide-topbar") {
      state.autoHideTopBar = t.checked;
      savePersisted();
      saveUiSettingsRemote({ auto_hide_topbar: t.checked });
      if (!state.autoHideTopBar) setTopBarCollapsed(false);
      return;
    }
    if (t.id === "set-dedent-symbols") {
      state.dedentSymbols = t.checked;
      savePersisted();
      saveUiSettingsRemote({ dedent_symbols: t.checked });
      renderReaderOnly(true);
      return;
    }
    if (t.id === "set-show-place-strip") {
      state.showPlaceStrip = t.checked;
      savePersisted();
      saveUiSettingsRemote({ show_place_strip: t.checked });
      renderReaderOnly(true);
      return;
    }
    if (t.id === "set-show-internals-bar") {
      state.showInternalsBar = t.checked;
      savePersisted();
      saveUiSettingsRemote({ show_internals_bar: t.checked });
      renderReaderOnly(true);
      return;
    }
    if (t.dataset.langCheck) {
      const lang = t.dataset.langCheck;
      if (t.checked) state.selectedLangs.add(lang);
      else state.selectedLangs.delete(lang);
      renderAll();
    }
  });

  // ===== ⌘K Input Events =====
  const cmdkInput = document.getElementById("cmdk-input");
  if (cmdkInput) {
    cmdkInput.addEventListener("input", (ev) => {
      state.cmdkQuery = ev.target.value || "";
      state.cmdkIndex = 0;
      renderCmdkModal();
    });
    cmdkInput.addEventListener("keydown", (ev) => {
      const entries = window.__UHDIFF_CMDK_ENTRIES || [];
      if (ev.key === "ArrowDown") {
        ev.preventDefault();
        state.cmdkIndex = entries.length
          ? (state.cmdkIndex + 1) % entries.length
          : 0;
        renderCmdkModal();
      } else if (ev.key === "ArrowUp") {
        ev.preventDefault();
        state.cmdkIndex = entries.length
          ? (state.cmdkIndex - 1 + entries.length) % entries.length
          : 0;
        renderCmdkModal();
      } else if (ev.key === "Enter") {
        ev.preventDefault();
        activateCmdkEntry(state.cmdkIndex);
      } else if (ev.key === "Escape") {
        ev.preventDefault();
        state.cmdkOpen = false;
        renderCmdkModal();
      }
    });
  }

  // ===== Keyboard Shortcuts =====
  document.addEventListener("keydown", (ev) => {
    if ((ev.metaKey || ev.ctrlKey) && ev.key.toLowerCase() === "k") {
      ev.preventDefault();
      state.cmdkOpen = !state.cmdkOpen;
      state.cmdkQuery = "";
      state.cmdkIndex = 0;
      renderCmdkModal();
      if (state.cmdkOpen && cmdkInput) {
        cmdkInput.value = "";
        cmdkInput.focus();
      }
      return;
    }
    if (ev.altKey && ev.key === "ArrowLeft") {
      ev.preventDefault();
      popTrail();
      return;
    }
    if (
      ev.target instanceof HTMLInputElement ||
      ev.target instanceof HTMLTextAreaElement ||
      (ev.target instanceof HTMLElement && ev.target.isContentEditable)
    )
      return;

    if (state.displayMode === "simple") {
      if (simpleHandleKey(ev)) {
        ev.preventDefault();
        return;
      }
      if (ev.key !== "Escape") return;
    }

    if (ev.key === "Escape") {
      closeLinkPopover();
      if (state.cmdkOpen) {
        state.cmdkOpen = false;
        renderCmdkModal();
        return;
      }
      if (state.filtersOpen) {
        state.filtersOpen = false;
        renderFiltersPopover();
        const fBtn = document.getElementById("filters-btn");
        if (fBtn) fBtn.setAttribute("aria-expanded", "false");
        return;
      }
      if (state.settingsOpen) {
        state.settingsOpen = false;
        renderSettingsModal();
        return;
      }
      if (state.displayMode === "graph" && state.graphSelectedNodeId) {
        selectGraphNodeFast(null);
        return;
      }
      return;
    }
    if (
      state.displayMode === "graph" &&
      state.graphSelectedNodeId &&
      !ev.metaKey &&
      !ev.ctrlKey &&
      !ev.altKey
    ) {
      if (ev.key === "ArrowLeft" || ev.key === "ArrowRight") {
        ev.preventDefault();
        stepGraphSelection(ev.key === "ArrowRight" ? 1 : -1);
        return;
      }
      const onControl =
        ev.target instanceof Element &&
        ev.target.closest("button, a, select, summary, [role='button']");
      if (ev.key === "Enter" && !onControl) {
        ev.preventDefault();
        navigateToNode(activeGraphLens(), state.graphSelectedNodeId, {
          displayMode: "reader",
        });
        return;
      }
    }
    if (
      state.displayMode === "reader" &&
      !ev.metaKey &&
      !ev.ctrlKey &&
      !ev.altKey &&
      !state.cmdkOpen &&
      !state.settingsOpen &&
      !state.commentsOpen &&
      _diffNav.hunks.length > 0
    ) {
      if (ev.key === "]") {
        ev.preventDefault();
        stepDiffHunk(1);
        return;
      }
      if (ev.key === "[") {
        ev.preventDefault();
        stepDiffHunk(-1);
        return;
      }
    }
    if (ev.key === "[") {
      state.showLeftRail = !state.showLeftRail;
      savePersisted();
      const railEl = document.getElementById("left-rail");
      const splitterEl = document.getElementById("rail-splitter");
      const railBtn = document.getElementById("rail-toggle-btn");
      if (railEl) railEl.classList.toggle("is-hidden", !state.showLeftRail);
      if (splitterEl)
        splitterEl.classList.toggle("is-hidden", !state.showLeftRail);
      if (railBtn) {
        railBtn.classList.toggle("is-on", state.showLeftRail);
        railBtn.setAttribute("aria-pressed", String(state.showLeftRail));
      }
      return;
    }
    if (ev.key === "1") {
      state.lens = "flow";
      renderAll();
      return;
    }
    if (ev.key === "2") {
      state.lens = "structure";
      renderAll();
      return;
    }
    if (ev.key === "3") {
      state.lens = "files";
      state.displayMode = "reader";
      renderAll();
      return;
    }
    if (ev.key === "g") {
      state.displayMode = state.displayMode === "graph" ? "reader" : "graph";
      if (state.displayMode === "graph" && state.lens === "files")
        state.lens = "flow";
      renderAll();
      return;
    }
    if (ev.key === "i") {
      if (state.displayMode === "graph")
        state.drawerInternalsOpen = !state.drawerInternalsOpen;
      else state.internalsOpen = !state.internalsOpen;
      renderReaderOnly(true);
      return;
    }
    if (ev.key === "n") {
      jumpNextUnreviewed();
      return;
    }
    if ((ev.key === "l" || ev.key === "L") && !isExploreMode()) {
      if (state.lens === "files" && state.selectedFile) {
        toggleFileLooked(state.selectedFile);
        renderAll();
      } else if (state.selectedNodeId[state.lens]) {
        const nid = state.selectedNodeId[state.lens];
        toggleNodeLooked(nid);
        if (state.hideViewed) renderAll();
        else updateLookedUiInPlace(nid, null);
      }
      return;
    }
    if (
      ev.key === "j" ||
      ev.key === "k" ||
      ev.key === "ArrowDown" ||
      ev.key === "ArrowUp"
    ) {
      const forward = ev.key === "j" || ev.key === "ArrowDown";
      if (state.lens !== "files" && railVirtual.active) {
        const indices = railVirtual.selectableIndices;
        if (indices.length === 0) return;
        let curPos = -1;
        if (railVirtual.selectedFlatIdx >= 0) {
          const mappedPos = railVirtual.posByFlatIdx.get(
            railVirtual.selectedFlatIdx,
          );
          if (mappedPos !== undefined) curPos = mappedPos;
        }
        if (curPos === -1) {
          const curNodeId = state.selectedNodeId[state.lens];
          const firstIdx = curNodeId
            ? railVirtual.firstIndexByNodeId.get(curNodeId)
            : undefined;
          if (firstIdx !== undefined) {
            const mappedPos = railVirtual.posByFlatIdx.get(firstIdx);
            if (mappedPos !== undefined) curPos = mappedPos;
          }
        }
        const nextPos =
          curPos === -1
            ? 0
            : Math.max(
                0,
                Math.min(indices.length - 1, curPos + (forward ? 1 : -1)),
              );
        const targetFlatIdx = indices[nextPos];
        const targetItem = railVirtual.flatRows[targetFlatIdx];
        if (targetItem && targetItem.row && targetItem.row.nodeId) {
          selectNodeFast(targetItem.row.nodeId, {
            scrollIntoView: true,
            flatIdx: targetFlatIdx,
          });
        }
        return;
      }
      const selector =
        state.lens === "files" ? "[data-select-file]" : "[data-select-node]";
      const els = Array.from(document.querySelectorAll(selector));
      if (els.length === 0) return;
      const curIdx = els.findIndex((el) =>
        el.classList.contains("is-selected"),
      );
      const nextIdx =
        curIdx === -1
          ? 0
          : Math.max(0, Math.min(els.length - 1, curIdx + (forward ? 1 : -1)));
      els[nextIdx].click();
      if (typeof els[nextIdx].scrollIntoView === "function") {
        els[nextIdx].scrollIntoView({ block: "nearest" });
      }
    }
  });

  // ===== Graph Canvas Pan & Zoom =====
  (function initGraphPanZoom() {
    const wrap = document.getElementById("graph-canvas-wrap");
    if (!wrap) return;
    let pan = null;

    wrap.addEventListener("mousedown", (ev) => {
      if (ev.button !== 0) return;
      if (
        ev.target instanceof Element &&
        (ev.target.closest("[data-canvas-node]") ||
          ev.target.closest("[data-canvas-bridge]") ||
          ev.target.closest("#graph-controls") ||
          ev.target.closest("#graph-legend"))
      ) {
        return;
      }
      pan = {
        startX: ev.clientX,
        startY: ev.clientY,
        origTx: state.graphView.tx,
        origTy: state.graphView.ty,
        moved: false,
      };
      wrap.classList.add("is-panning");
    });

    window.addEventListener(
      "mousemove",
      (ev) => {
        if (!pan) return;
        const dx = ev.clientX - pan.startX;
        const dy = ev.clientY - pan.startY;
        if (!pan.moved && Math.abs(dx) + Math.abs(dy) < 4) return;
        pan.moved = true;
        state.graphView.tx = pan.origTx + dx;
        state.graphView.ty = pan.origTy + dy;
        scheduleGraphTransform();
      },
      { passive: true },
    );

    window.addEventListener("mouseup", () => {
      if (!pan) return;
      const wasClick = !pan.moved;
      pan = null;
      wrap.classList.remove("is-panning");
      // A click on empty canvas (not a drag) clears the selection, like Esc.
      if (wasClick && state.graphSelectedNodeId) selectGraphNodeFast(null);
    });

    // Hovering a node lights the edges that touch it.
    wrap.addEventListener("mouseover", (ev) => {
      const el =
        ev.target instanceof Element
          ? ev.target.closest("[data-canvas-node]")
          : null;
      setGraphHoverNode(el ? el.getAttribute("data-canvas-node") : null);
    });
    wrap.addEventListener("mouseleave", () => setGraphHoverNode(null));

    // Double-click a node to open it in the full Reader.
    wrap.addEventListener("dblclick", (ev) => {
      if (!(ev.target instanceof Element)) return;
      if (ev.target.closest("[data-canvas-bridge]")) return;
      const el = ev.target.closest("[data-canvas-node]");
      if (!el) return;
      ev.preventDefault();
      navigateToNode(activeGraphLens(), el.getAttribute("data-canvas-node"), {
        displayMode: "reader",
      });
    });

    wrap.addEventListener(
      "wheel",
      (ev) => {
        if (state.displayMode !== "graph") return;
        ev.preventDefault();
        const rect = wrap.getBoundingClientRect();
        // Proportional to the delta: a trackpad sends many small events and
        // a mouse wheel a few large ones; both should feel the same speed.
        const delta =
          Math.max(-60, Math.min(60, ev.deltaY)) *
          (ev.deltaMode === 1 ? 16 : 1);
        zoomGraphBy(
          Math.exp(-Math.max(-60, Math.min(60, delta)) * 0.0022),
          ev.clientX - rect.left,
          ev.clientY - rect.top,
        );
        scheduleGraphTransform();
      },
      { passive: false },
    );
  })();

  // ===== Splitters (Left Focus Rail & Graph Inspector Drawer) =====
  (function initSplitters() {
    const railSplitter = document.getElementById("rail-splitter");
    const rail = document.getElementById("left-rail");
    const drawerSplitter = document.getElementById("drawer-splitter");
    const drawer = document.getElementById("graph-inspector-drawer");
    let drag = null;

    if (railSplitter && rail) {
      railSplitter.addEventListener("mousedown", (ev) => {
        ev.preventDefault();
        drag = { kind: "rail", moved: false };
      });
    }
    if (drawerSplitter && drawer) {
      drawerSplitter.addEventListener("mousedown", (ev) => {
        ev.preventDefault();
        drag = { kind: "drawer", moved: false };
      });
    }

    window.addEventListener("mousemove", (ev) => {
      if (!drag) return;
      if (drag.kind === "rail") {
        const w = Math.round(
          Math.max(170, Math.min(window.innerWidth * 0.45, ev.clientX)),
        );
        rail.style.width = `${w}px`;
        state.leftRailWidth = w;
        drag.moved = true;
      } else if (drag.kind === "drawer") {
        const w = Math.round(
          Math.max(
            320,
            Math.min(window.innerWidth * 0.68, window.innerWidth - ev.clientX),
          ),
        );
        drawer.style.width = `${w}px`;
        state.drawerWidth = w;
        drag.moved = true;
      }
    });

    window.addEventListener("mouseup", () => {
      if (drag && drag.moved) savePersisted();
      drag = null;
    });
  })();

  // ===== Inline File Graph Pan, Zoom & Double-Click =====
  (function initFileGraphInteractions() {
    let fgPan = null;
    document.addEventListener("dblclick", (ev) => {
      const target = ev.target;
      if (!(target instanceof Element)) return;
      const fgNode = target.closest("[data-file-graph-node]");
      if (!fgNode) return;
      ev.preventDefault();
      const symId = fgNode.dataset.fileGraphNode;
      const flens = fgNode.dataset.fgLens || "flow";
      if (symId) navigateToNode(flens, symId, { displayMode: "reader" });
    });
    document.addEventListener("mousedown", (ev) => {
      if (ev.button !== 0 || !(ev.target instanceof Element)) return;
      const wrap = ev.target.closest("#file-graph-canvas");
      if (!wrap || ev.target.closest("[data-file-graph-node]")) return;
      fgPan = {
        wrap,
        startX: ev.clientX,
        startY: ev.clientY,
        origTx: state.fileGraphView.tx,
        origTy: state.fileGraphView.ty,
      };
      wrap.classList.add("is-panning");
    });
    window.addEventListener(
      "mousemove",
      (ev) => {
        if (!fgPan) return;
        state.fileGraphView.tx = fgPan.origTx + (ev.clientX - fgPan.startX);
        state.fileGraphView.ty = fgPan.origTy + (ev.clientY - fgPan.startY);
        applyFileGraphTransform();
      },
      { passive: true },
    );
    window.addEventListener("mouseup", () => {
      if (!fgPan) return;
      fgPan.wrap.classList.remove("is-panning");
      fgPan = null;
    });
    document.addEventListener(
      "wheel",
      (ev) => {
        if (
          !state.fileGraphOpen ||
          state.lens !== "files" ||
          !(ev.target instanceof Element)
        )
          return;
        const wrap = ev.target.closest("#file-graph-canvas");
        if (!wrap) return;
        ev.preventDefault();
        const rect = wrap.getBoundingClientRect();
        const cx = ev.clientX - rect.left;
        const cy = ev.clientY - rect.top;
        const oldScale = state.fileGraphView.scale;
        const factor = ev.deltaY < 0 ? 1.12 : 0.89;
        const newScale = Math.max(0.25, Math.min(2.5, oldScale * factor));
        state.fileGraphView.tx =
          cx - (cx - state.fileGraphView.tx) * (newScale / oldScale);
        state.fileGraphView.ty =
          cy - (cy - state.fileGraphView.ty) * (newScale / oldScale);
        state.fileGraphView.scale = newScale;
        applyFileGraphTransform();
      },
      { passive: false },
    );
  })();

  // ===== Auto-Hide Top Bar Scroll & Reveal Listeners =====
  (function initAutoHideTopBar() {
    const reader = document.getElementById("reader-pane");
    const classic = document.getElementById("classic-stage");
    const revealZone = document.getElementById("topbar-reveal-zone");
    const attachAutoHideScroll = (scroller, syncDiffNav) => {
      if (!scroller) return;
      let lastTop = scroller.scrollTop || 0;
      let downAccum = 0;
      let upAccum = 0;
      let rafId = 0;

      scroller.addEventListener(
        "scroll",
        () => {
          if (syncDiffNav) scheduleDiffNavScrollSync();
          if (rafId) return;
          rafId = requestAnimationFrame(() => {
            rafId = 0;
            const curTop = scroller.scrollTop || 0;
            if (Date.now() < _topBarToggleLockUntil) {
              lastTop = curTop;
              return;
            }
            if (!state.autoHideTopBar || state.displayMode === "graph") {
              setTopBarCollapsed(false);
              lastTop = curTop;
              downAccum = 0;
              upAccum = 0;
              return;
            }
            if (curTop <= 16) {
              setTopBarCollapsed(false);
              downAccum = 0;
              upAccum = 0;
              lastTop = curTop;
              return;
            }
            const delta = curTop - lastTop;
            lastTop = curTop;
            const maxScroll = Math.max(
              0,
              (scroller.scrollHeight || 0) - (scroller.clientHeight || 0),
            );
            const nearBottom = maxScroll > 0 && curTop >= maxScroll - 24;
            if (delta > 0) {
              upAccum = 0;
              downAccum += delta;
              if (curTop > 56 && downAccum >= 48) {
                setTopBarCollapsed(true);
                downAccum = 0;
              }
            } else if (delta < 0 && !nearBottom) {
              downAccum = 0;
              upAccum += -delta;
              if (upAccum >= 72) {
                setTopBarCollapsed(false);
                upAccum = 0;
              }
            }
          });
        },
        { passive: true },
      );
    };
    attachAutoHideScroll(reader, true);
    attachAutoHideScroll(classic, false);
    const railEl = document.getElementById("left-rail");
    if (railEl) {
      let touchStartX = 0;
      let touchStartY = 0;
      railEl.addEventListener(
        "touchstart",
        (ev) => {
          if (ev.touches && ev.touches.length === 1) {
            touchStartX = ev.touches[0].clientX;
            touchStartY = ev.touches[0].clientY;
          }
        },
        { passive: true },
      );
      railEl.addEventListener(
        "touchend",
        (ev) => {
          if (!isMobileViewport() || !state.showLeftRail) return;
          if (!ev.changedTouches || ev.changedTouches.length !== 1) return;
          const dx = ev.changedTouches[0].clientX - touchStartX;
          const dy = Math.abs(ev.changedTouches[0].clientY - touchStartY);
          if (dx < -48 && dy < 60) {
            state.showLeftRail = false;
            const m = window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow");
            renderFocusRail(m);
            renderMobileBottomNav(m);
            const railBtn = document.getElementById("rail-toggle-btn");
            if (railBtn) {
              railBtn.classList.remove("is-on");
              railBtn.setAttribute("aria-pressed", "false");
            }
          }
        },
        { passive: true },
      );
    }
    if (revealZone) {
      revealZone.addEventListener("mouseenter", () =>
        setTopBarCollapsed(false),
      );
      revealZone.addEventListener("click", () => setTopBarCollapsed(false));
    }
    window.addEventListener("resize", () => scheduleDiffNavScrollSync(), {
      passive: true,
    });
  })();

  document.addEventListener("change", (ev) => {
    const target = ev.target;
    if (!target || typeof target.matches !== "function") return;
    if (target.matches("[data-classic-viewed]")) {
      const fp = target.dataset.classicViewed;
      const wantViewed = Boolean(target.checked);
      if (isFileLooked(fp) !== wantViewed) {
        toggleFileLooked(fp);
      }
      if (wantViewed) state.classicCollapsed.add(fp);
      else state.classicCollapsed.delete(fp);
      renderFocusRail(window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"));
      renderReaderOnly(true);
      updateTopBarProgress(
        window.__UHDIFF_ACTIVE_MODEL || buildLensModel("flow"),
      );
    }
  });

  document.addEventListener("input", (ev) => {
    const target = ev.target;
    if (!target || target.id !== "classic-filter-input") return;
    const caret = target.selectionStart;
    state.classicFilter = target.value || "";
    renderClassicStage();
    const nextInp = document.getElementById("classic-filter-input");
    if (nextInp) {
      nextInp.focus();
      if (typeof caret === "number") {
        nextInp.setSelectionRange(caret, caret);
      }
    }
  });

  // ===== Simple review screen (the default) =====
  // A Files / Symbols picker on the left, the stacked diff on the right, and a per-file
  // graph on demand. Everything else stays behind "Advanced".
  const SIMPLE_LARGE_FILE_LINES = 4000;
  const SIMPLE_SMALL_GRAPH = 28;
  const SIMPLE_NO_LINKS = { byLine: new Map(), byOldLine: new Map() };
  const simple = {
    tab: "files", // "files" | "symbols"
    filter: "",
    current: null, // path of the file at the top of the diff pane
    symbol: null, // id of the selected symbol
    graphs: new Set(), // paths whose file graph is open
    graphAll: new Set(), // paths whose graph shows every symbol
    stubs: new Map(), // path -> { id, dir } of the expanded outside list
    collapsed: new Set(),
    loadedLarge: new Set(),
    observer: null,
    built: null, // payload the per-review state above belongs to
    symbols: null,
    graphCache: new Map(),
    graphExpanded: new Map(), // path -> keys of the sibling groups shown unfolded
    rangeCache: new Map(),
    jumpedAt: 0,
    scrollRaf: 0,
    open: null, // Open dialog state, when the dialog is showing
  };
  try {
    if (window.localStorage.getItem("uhdiff.simple.tab") === "symbols") {
      simple.tab = "symbols";
    }
  } catch (_) {}

  function simpleIsChanged(node) {
    return Boolean(
      node && (node.changed || (node.status && node.status !== "unchanged")),
    );
  }

  function simpleStatusLetter(change) {
    if (change === "added") return "A";
    if (change === "removed") return "D";
    if (change === "renamed") return "R";
    return "M";
  }

  function simpleSymbolLabel(node) {
    if (node.name === "module-init") return "top-level code";
    const qn = String(node.qualified_name || node.name || "");
    const tail = qn.includes("::") ? qn.slice(qn.lastIndexOf("::") + 2) : qn;
    return tail || String(node.name || "");
  }

  function simpleFileLineCount(file) {
    let count = 0;
    for (const h of file.hunks || []) count += (h.lines || []).length;
    return count;
  }

  function simpleResetForPayload() {
    if (simple.built === DATA) return;
    simple.built = DATA;
    simple.filter = "";
    simple.symbol = null;
    simple.graphs.clear();
    simple.graphAll.clear();
    simple.stubs.clear();
    simple.collapsed.clear();
    simple.loadedLarge.clear();
    simple.graphCache.clear();
    simple.graphExpanded.clear();
    simple.rangeCache.clear();
    simple.symbols = null;
    const files = DATA.files || [];
    simple.current = files.length > 0 ? files[0].path : null;
    for (const f of files) {
      if (isFileLooked(f.path)) simple.collapsed.add(f.path);
    }
  }

  // Changed functions, methods and types, in file order then line order.
  function simpleSymbols() {
    if (simple.symbols) return simple.symbols;
    const order = new Map();
    (DATA.files || []).forEach((f, i) => {
      order.set(f.path, i);
    });
    const out = [];
    const push = (node, kind, status) => {
      if (!node.file || !order.has(node.file)) return;
      out.push({
        id: node.id,
        label: simpleSymbolLabel(node),
        kind,
        file: node.file,
        status: status || node.status || "modified",
        line: node.start_line || 0,
        end: node.end_line || node.start_line || 0,
        oldLine: node.old_start_line || 0,
        oldEnd: node.old_end_line || node.old_start_line || 0,
      });
    };
    for (const n of (DATA.functions_dag && DATA.functions_dag.nodes) || []) {
      if (n.kind === "recursive_group") {
        if (!simpleIsChanged(n)) continue;
        const status = n.status === "added" ? "added" : "modified";
        // Each member of a recursive group is listed on its own when its own lines
        // changed. Without per-member line ranges the group is listed once.
        const own = (n.members || []).filter((m) => {
          const hit = simpleSymbolTarget(simpleNodeAsSymbol(m));
          return hit !== null && hit.changed;
        });
        const sameRange = (n.members || []).every(
          (m) => m.start_line === n.start_line && m.end_line === n.end_line,
        );
        if (own.length > 0 && !sameRange) {
          for (const m of own) push(m, "fn", status);
        } else {
          push({ ...n, qualified_name: simpleGraphNodeLabel(n) }, "fn", status);
        }
      } else if (simpleIsTopLevel(n)) {
        // Top-level statements count only when one of them changed.
        const hit = simpleTopLevelTarget(n.file);
        if (hit && order.has(n.file)) {
          out.push({
            id: n.id,
            label: simpleSymbolLabel(n),
            kind: "",
            file: n.file,
            status: "modified",
            line: hit.attr === "data-new-line" ? hit.line : 0,
            end: 0,
            oldLine: hit.attr === "data-old-line" ? hit.line : 0,
            oldEnd: 0,
            topLevel: true,
          });
        }
      } else if (simpleIsChanged(n)) {
        push(n, "fn");
      }
    }
    for (const n of (DATA.types_dag && DATA.types_dag.nodes) || []) {
      if (simpleIsChanged(n)) push(n, "type");
    }
    out.sort(
      (a, b) =>
        order.get(a.file) - order.get(b.file) ||
        (a.line || a.oldLine) - (b.line || b.oldLine),
    );
    simple.symbols = out;
    return out;
  }

  // The synthetic callable that stands for a file's top-level statements.
  function simpleIsTopLevel(node) {
    return Boolean(
      node &&
        node.kind === "callable" &&
        (node.is_initializer || node.name === "module-init"),
    );
  }

  // A node counts as changed when its own lines did: top-level code spans the whole
  // file, so it is checked against the lines outside every named symbol.
  function simpleNodeChanged(node) {
    if (simpleIsTopLevel(node)) return simpleTopLevelTarget(node.file) !== null;
    return simpleIsChanged(node);
  }

  // Line ranges of every named symbol in a file: [start, end, oldStart, oldEnd].
  function simpleSymbolRanges(path) {
    if (simple.rangeCache.has(path)) return simple.rangeCache.get(path);
    const ranges = [];
    ranges.oldUnknown = false;
    const add = (n) => {
      if (n.file !== path || simpleIsTopLevel(n)) return;
      ranges.push([
        n.start_line || 0,
        n.end_line || n.start_line || 0,
        n.old_start_line || 0,
        n.old_end_line || n.old_start_line || 0,
      ]);
    };
    for (const n of (DATA.functions_dag && DATA.functions_dag.nodes) || []) {
      if (n.kind === "recursive_group") {
        for (const m of n.members || []) {
          add(m);
          if (m.file === path) ranges.oldUnknown = true;
        }
      } else {
        add(n);
      }
    }
    for (const n of (DATA.types_dag && DATA.types_dag.nodes) || []) add(n);
    simple.rangeCache.set(path, ranges);
    return ranges;
  }

  // The first changed line of a file that lies outside every named symbol.
  function simpleTopLevelTarget(path) {
    const file = _fileMap.get(path);
    if (!file) return null;
    const ranges = simpleSymbolRanges(path);
    for (const h of file.hunks || []) {
      for (const l of h.lines || []) {
        if (l.kind === "add" && l.new_line) {
          const line = l.new_line;
          if (!ranges.some((r) => line >= r[0] && line <= r[1])) {
            return { attr: "data-new-line", line, changed: true };
          }
        } else if (l.kind === "del" && l.old_line && !ranges.oldUnknown) {
          const line = l.old_line;
          if (!ranges.some((r) => r[2] && line >= r[2] && line <= r[3])) {
            return { attr: "data-old-line", line, changed: true };
          }
        }
      }
    }
    return null;
  }

  // Where in the diff a symbol's change starts: its first changed line, else its first
  // line that the diff shows at all. Null when the diff does not touch it.
  function simpleSymbolTarget(sym) {
    if (sym.topLevel) return simpleTopLevelTarget(sym.file);
    const file = _fileMap.get(sym.file);
    if (!file) return null;
    let first = null;
    for (const h of file.hunks || []) {
      for (const l of h.lines || []) {
        const inNew =
          l.new_line && l.new_line >= sym.line && l.new_line <= sym.end;
        const inOld =
          !l.new_line &&
          l.old_line &&
          sym.oldLine &&
          l.old_line >= sym.oldLine &&
          l.old_line <= sym.oldEnd;
        if (!inNew && !inOld) continue;
        const hit = inNew
          ? { attr: "data-new-line", line: l.new_line, changed: false }
          : { attr: "data-old-line", line: l.old_line, changed: false };
        if (l.kind !== "context") {
          hit.changed = true;
          return hit;
        }
        if (!first) first = hit;
      }
    }
    return first;
  }

  function simpleCard(path) {
    const main = document.getElementById("sr-main");
    if (!main) return null;
    for (const card of main.querySelectorAll(".sr-file")) {
      if (card.dataset.srFile === path) return card;
    }
    return null;
  }

  // ----- file graph -----

  // The symbols of one file and the edges among them; callers and callees outside the
  // file are only counted. Falls back to type references for files without callables.
  function simpleFileGraph(path) {
    if (simple.graphCache.has(path)) return simple.graphCache.get(path);
    let dag = DATA.functions_dag || {};
    let relation = "calls";
    let nodes = (dag.nodes || []).filter((n) => n.file === path);
    if (nodes.length === 0) {
      dag = DATA.types_dag || {};
      relation = "uses";
      nodes = (dag.nodes || []).filter((n) => n.file === path);
    }
    let graph = null;
    if (nodes.length > 0) {
      const byId = new Map(nodes.map((n) => [n.id, n]));
      const everyId = new Map((dag.nodes || []).map((n) => [n.id, n]));
      const edges = [];
      const extIn = new Map();
      const extOut = new Map();
      const add = (map, key, id) => {
        if (!everyId.has(id)) return;
        if (!map.has(key)) map.set(key, new Set());
        map.get(key).add(id);
      };
      for (const e of dag.edges || []) {
        const fromIn = byId.has(e.from);
        const toIn = byId.has(e.to);
        if (fromIn && toIn) {
          if (e.from !== e.to) edges.push(e);
        } else if (toIn) {
          add(extIn, e.to, e.from);
        } else if (fromIn) {
          add(extOut, e.from, e.to);
        }
      }
      graph = { relation, nodes, byId, everyId, edges, extIn, extOut };
    }
    simple.graphCache.set(path, graph);
    return graph;
  }

  function simpleGraphNodeLabel(node, cap = 34) {
    let label = simpleSymbolLabel(node);
    if (node.kind === "recursive_group") {
      const members = node.members || [];
      const first = members.length > 0 ? members[0].name : node.name;
      label =
        members.length > 1
          ? `${first} +${members.length - 1} recursive`
          : first;
    }
    if (node.group) {
      const rest = ` +${node.members.length - 1}`;
      const first = simpleGraphNodeLabel(
        node.members[0],
        Math.max(6, cap - rest.length),
      );
      return `${first}${rest}`;
    }
    return label.length > cap ? `${label.slice(0, cap - 1)}…` : label;
  }

  // Folds a run of unchanged siblings (four or more nodes with the same callers, or
  // roots with the same callees) into one node that expands on click.
  function simpleGraphCollapse(shown, edges, changedIds, expanded) {
    const predsOf = new Map();
    const succsOf = new Map();
    const link = (map, key, id) => {
      if (!map.has(key)) map.set(key, new Set());
      map.get(key).add(id);
    };
    for (const e of edges) {
      link(predsOf, e.to, e.from);
      link(succsOf, e.from, e.to);
    }
    const keyOf = (n) => {
      const ps = Array.from(predsOf.get(n.id) || []).sort();
      if (ps.length > 0) return `p:${ps.join("|")}`;
      const ss = Array.from(succsOf.get(n.id) || []).sort();
      return ss.length > 0 ? `s:${ss.join("|")}` : "";
    };
    const buckets = new Map();
    for (const n of shown) {
      if (changedIds.has(n.id)) continue;
      const key = keyOf(n);
      if (!key) continue;
      if (!buckets.has(key)) buckets.set(key, []);
      buckets.get(key).push(n);
    }
    const alias = new Map();
    const groups = [];
    for (const [key, members] of buckets) {
      if (members.length < 4 || expanded.has(key)) continue;
      members.sort((a, b) => (a.start_line || 0) - (b.start_line || 0));
      const id = `group:${key}`;
      groups.push({
        id,
        key,
        group: true,
        members,
        start_line: members[0].start_line || 0,
      });
      for (const m of members) alias.set(m.id, id);
    }
    const merged = new Map();
    for (const e of edges) {
      const from = alias.get(e.from) || e.from;
      const to = alias.get(e.to) || e.to;
      if (from === to) continue;
      const key = `${from}>${to}`;
      const status = edgeStatus(e);
      const prev = merged.get(key);
      if (!prev) merged.set(key, { from, to, status });
      else if (status !== "preserved") prev.status = status;
    }
    return {
      nodes: shown.filter((n) => !alias.has(n.id)).concat(groups),
      edges: Array.from(merged.values()),
    };
  }

  // Left-to-right layers: callers left of callees, each column ordered to sit near what
  // calls it.
  function simpleGraphLayout(graph, path, cfg) {
    const showAll = simple.graphAll.has(path);
    const changedIds = new Set(
      graph.nodes.filter(simpleNodeChanged).map((n) => n.id),
    );
    const linked = new Set();
    const near = new Set(changedIds);
    for (const e of graph.edges) {
      linked.add(e.from);
      linked.add(e.to);
      if (changedIds.has(e.from)) near.add(e.to);
      if (changedIds.has(e.to)) near.add(e.from);
    }
    const focusable =
      graph.nodes.length > SIMPLE_SMALL_GRAPH && changedIds.size > 0;
    const focused = focusable && !showAll;
    const visible = graph.nodes.filter((n) =>
      focused ? near.has(n.id) : linked.has(n.id) || changedIds.has(n.id),
    );
    const visibleIds = new Set(visible.map((n) => n.id));
    const folded = simpleGraphCollapse(
      visible,
      graph.edges.filter((e) => visibleIds.has(e.from) && visibleIds.has(e.to)),
      changedIds,
      simple.graphExpanded.get(path) || new Set(),
    );
    const shown = folded.nodes;
    const edges = folded.edges;

    const preds = new Map();
    for (const e of edges) {
      if (!preds.has(e.to)) preds.set(e.to, []);
      preds.get(e.to).push(e.from);
    }
    const layer = new Map();
    const visiting = new Set();
    const depthOf = (id) => {
      if (layer.has(id)) return layer.get(id);
      if (visiting.has(id)) return 0;
      visiting.add(id);
      let depth = 0;
      for (const p of preds.get(id) || []) {
        depth = Math.max(depth, depthOf(p) + 1);
      }
      visiting.delete(id);
      layer.set(id, depth);
      return depth;
    };
    const columns = [];
    for (const n of shown) {
      const d = depthOf(n.id);
      if (!columns[d]) columns[d] = [];
      columns[d].push(n);
    }

    const NODE_H = 26;
    const ROW_GAP = 8;
    const COL_GAP = cfg.gap;
    const row = new Map();
    const placed = new Map();
    let x = 0;
    let height = 0;
    const cols = columns.filter(Boolean);
    for (const col of cols) {
      const bary = (n) => {
        const ps = (preds.get(n.id) || []).filter((p) => row.has(p));
        if (ps.length === 0) return Number.POSITIVE_INFINITY;
        return ps.reduce((sum, p) => sum + row.get(p), 0) / ps.length;
      };
      col.sort(
        (a, b) =>
          bary(a) - bary(b) || (a.start_line || 0) - (b.start_line || 0),
      );
      let width = 0;
      const items = col.map((n, i) => {
        row.set(n.id, i);
        const label = simpleGraphNodeLabel(n, cfg.cap);
        const ins = (graph.extIn.get(n.id) || new Set()).size;
        const outs = (graph.extOut.get(n.id) || new Set()).size;
        const w =
          Math.ceil(label.length * 6.7) + 22 + (ins ? 30 : 0) + (outs ? 30 : 0);
        width = Math.max(width, w);
        return { node: n, label, ins, outs, w };
      });
      items.forEach((item, i) => {
        item.x = x;
        item.y = i * (NODE_H + ROW_GAP);
        item.h = NODE_H;
        placed.set(item.node.id, item);
      });
      height = Math.max(height, col.length * (NODE_H + ROW_GAP) - ROW_GAP);
      x += width + COL_GAP;
    }
    for (const col of cols) {
      const colH = col.length * (NODE_H + ROW_GAP) - ROW_GAP;
      const shift = Math.round((height - colH) / 2);
      for (const n of col) placed.get(n.id).y += shift;
    }
    return {
      items: Array.from(placed.values()),
      placed,
      edges,
      width: Math.max(0, x - COL_GAP),
      height,
      focusable,
      focused,
      changedIds,
      count: visible.length,
      total: graph.nodes.length,
    };
  }

  function simpleGraphHtml(path) {
    const graph = simpleFileGraph(path);
    if (!graph) return "";
    const escPath = escapeHtml(path);
    // Fit the pane: try roomier settings first, then shorter labels and tighter columns.
    const mainEl = document.getElementById("sr-main");
    const room = (mainEl ? mainEl.clientWidth : 1000) - 30;
    let lay = null;
    for (const cfg of [
      { cap: 34, gap: 44 },
      { cap: 24, gap: 32 },
      { cap: 16, gap: 24 },
    ]) {
      lay = simpleGraphLayout(graph, path, cfg);
      if ((lay.width + 8) * 0.8 <= room) break;
    }
    const noun = graph.relation === "calls" ? "functions" : "types";
    const title =
      graph.relation === "calls" ? "Calls inside" : "Type references inside";
    const expanded = simple.graphExpanded.get(path);
    const toggle =
      (lay.focusable
        ? `<button type="button" class="sr-link-btn" data-sr-graph-all="${escPath}">${lay.focused ? `Show all ${lay.total}` : "Only changed and their neighbours"}</button>`
        : "") +
      (expanded && expanded.size > 0
        ? `<button type="button" class="sr-link-btn" data-sr-graph-regroup="${escPath}">Fold groups</button>`
        : "");
    let html = `<div class="sr-graph" data-sr-graph-of="${escPath}">
      <div class="sr-graph-head">
        <span>${title} <strong>${escapeHtml(splitPath(path).name)}</strong></span>
        <span class="sr-graph-meta">${lay.count} of ${lay.total} ${noun}</span>
        ${toggle}
        <span class="sr-graph-legend"><i class="sr-g-added"></i>added <i class="sr-g-modified"></i>changed <i class="sr-g-removed"></i>removed <i class="sr-g-unchanged"></i>unchanged</span>
      </div>`;
    if (lay.items.length === 0) {
      html += `<div class="sr-note">Nothing in this file calls anything else in it.</div></div>`;
      return html;
    }
    const paths = lay.edges
      .map((e) => {
        const a = lay.placed.get(e.from);
        const b = lay.placed.get(e.to);
        const x1 = a.x + a.w;
        const y1 = a.y + a.h / 2;
        const x2 = b.x - 5;
        const y2 = b.y + b.h / 2;
        const bend = Math.max(24, Math.abs(x2 - x1) / 2);
        const st = edgeStatus(e);
        return `<path class="sr-gedge sr-ge-${st}" d="M${x1},${y1} C${x1 + bend},${y1} ${x2 - bend},${y2} ${x2},${y2}" marker-end="url(#sr-arrow-${st})"/>`;
      })
      .join("");
    const markers = ["preserved", "added", "removed"]
      .map(
        (st) =>
          `<marker id="sr-arrow-${st}" viewBox="0 0 8 8" refX="6" refY="4" markerWidth="7" markerHeight="7" orient="auto"><path class="sr-garrow sr-ga-${st}" d="M0,0.5 L7,4 L0,7.5 z"/></marker>`,
      )
      .join("");
    const buttons = lay.items
      .map((item) => {
        const n = item.node;
        if (n.group) {
          const names = n.members.map((m) => simpleSymbolLabel(m)).join(", ");
          return `<button type="button" class="sr-gnode sr-g-group" style="left:${item.x}px;top:${item.y}px;width:${item.w}px" data-sr-ggroup="${escapeHtml(n.key)}" aria-expanded="false" title="${escapeHtml(`${n.members.length} unchanged functions with the same callers. Click to show them: ${names}`)}"><span class="sr-gname">${escapeHtml(item.label)}</span></button>`;
        }
        const status = lay.changedIds.has(n.id)
          ? n.status || "modified"
          : "unchanged";
        const inDiff = simpleSymbolTarget(simpleNodeAsSymbol(n)) !== null;
        const tip = `${simpleSymbolLabel(n)} · ${status}${inDiff ? "" : " · not part of this diff"}`;
        const stubIn = item.ins
          ? `<span class="sr-gstub" data-sr-stub="in" title="${item.ins} outside this file ${graph.relation === "calls" ? "call" : "use"} it">${item.ins}›</span>`
          : "";
        const stubOut = item.outs
          ? `<span class="sr-gstub" data-sr-stub="out" title="It ${graph.relation === "calls" ? "calls" : "uses"} ${item.outs} outside this file">›${item.outs}</span>`
          : "";
        return `<button type="button" class="sr-gnode sr-g-${escapeHtml(status)}${inDiff ? "" : " is-off"}" style="left:${item.x}px;top:${item.y}px;width:${item.w}px" data-sr-gnode="${escapeHtml(n.id)}" title="${escapeHtml(tip)}">${stubIn}<span class="sr-gname">${escapeHtml(item.label)}</span>${stubOut}</button>`;
      })
      .join("");
    // Shrink what is still too wide; only past that does the graph scroll sideways.
    const fullW = lay.width + 8;
    const fullH = lay.height + 8;
    const scale = Math.min(1, Math.max(0.62, room / fullW));
    html += `<div class="sr-graph-scroll"><div class="sr-graph-fit" style="width:${Math.ceil(fullW * scale)}px;height:${Math.ceil(fullH * scale)}px"><div class="sr-graph-canvas" style="width:${fullW}px;height:${fullH}px;transform:scale(${scale.toFixed(3)})">
        <svg width="${fullW}" height="${fullH}" aria-hidden="true"><defs>${markers}</defs>${paths}</svg>${buttons}
      </div></div></div>`;

    const stub = simple.stubs.get(path);
    const stubNode = stub ? graph.byId.get(stub.id) : null;
    if (stubNode) {
      const ids = Array.from(
        (stub.dir === "in" ? graph.extIn : graph.extOut).get(stub.id) || [],
      );
      const verb =
        stub.dir === "in"
          ? graph.relation === "calls"
            ? "Called from outside this file by"
            : "Used outside this file by"
          : graph.relation === "calls"
            ? "Calls outside this file"
            : "Uses outside this file";
      const names = ids
        .map((id) => {
          const other = graph.everyId.get(id);
          const label = escapeHtml(simpleSymbolLabel(other));
          const where = escapeHtml(splitPath(other.file || "").name);
          const reachable =
            other.file &&
            simpleSymbolTarget(simpleNodeAsSymbol(other)) !== null;
          return reachable
            ? `<button type="button" class="sr-link-btn" data-sr-goto="${escapeHtml(id)}" title="Jump to its diff">${label}</button> <span class="sr-dim">${where}</span>`
            : `<span>${label}</span> <span class="sr-dim">${where}</span>`;
        })
        .join(", ");
      html += `<div class="sr-stub-list"><strong>${escapeHtml(simpleSymbolLabel(stubNode))}</strong> · ${verb}: ${names}</div>`;
    }
    html += `</div>`;
    return html;
  }

  function simpleNodeAsSymbol(node) {
    return {
      id: node.id,
      topLevel: simpleIsTopLevel(node),
      file: node.file,
      line: node.start_line || 0,
      end: node.end_line || node.start_line || 0,
      oldLine: node.old_start_line || 0,
      oldEnd: node.old_end_line || node.old_start_line || 0,
    };
  }

  function simpleFindNode(id) {
    for (const dag of [DATA.functions_dag, DATA.types_dag]) {
      for (const n of (dag && dag.nodes) || []) {
        if (n.id === id) return n;
      }
    }
    return null;
  }

  // ----- markup -----

  function simpleBarHtml() {
    const src = DATA.source || {};
    const files = DATA.files || [];
    let added = 0;
    let removed = 0;
    for (const f of files) {
      added += f.added || 0;
      removed += f.removed || 0;
    }
    const base = src.base_ref || "base";
    const head = src.head_ref || "head";
    const title = String(src.title || "");
    const summary =
      src.compare && src.compare.summary ? src.compare.summary : "";
    let what;
    if (src.pr_number) {
      const stateChip = src.pr_state
        ? `<span class="sr-chip sr-pr-${escapeHtml(String(src.pr_state).toLowerCase())}">${escapeHtml(String(src.pr_state).toLowerCase())}</span>`
        : "";
      const num = src.pr_url
        ? `<a class="sr-pr-num" href="${escapeHtml(src.pr_url)}" target="_blank" rel="noopener noreferrer" title="Open the pull request">#${src.pr_number}</a>`
        : `<span class="sr-pr-num">#${src.pr_number}</span>`;
      what = `${num}<span class="sr-title" title="${escapeHtml(title)}">${escapeHtml(title)}</span>${stateChip}
        <span class="sr-refs" title="${escapeHtml(summary)}"><code>${escapeHtml(head)}</code> into <code>${escapeHtml(base)}</code></span>`;
    } else {
      const plainRange =
        title === `${base}..${head}` ||
        title === `${base}...${head}` ||
        title === `${head} compared with ${base}`;
      const shaOf = (sha) => (sha ? String(sha).slice(0, 7) : "");
      const baseSha = shaOf(src.merge_base_sha || src.base_sha);
      const headSha = shaOf(src.head_sha);
      const shas =
        baseSha && headSha && baseSha !== base && headSha !== head
          ? `<span class="sr-shas">${baseSha} → ${headSha}</span>`
          : "";
      what = `<span class="sr-repo">${escapeHtml(src.repo || "")}</span>
        <span class="sr-refs" title="${escapeHtml(summary)}"><code>${escapeHtml(base)}</code> → <code>${escapeHtml(head)}</code></span>${shas}
        ${title && !plainRange ? `<span class="sr-title" title="${escapeHtml(title)}">${escapeHtml(title)}</span>` : ""}`;
    }
    const canOpen = canFetchRemoteApi();
    const home =
      state.queueEnabled || src.queue_id
        ? `<button type="button" class="sr-btn" id="home-btn-simple" data-sr-home="1" title="Back to the review queue">← Queue</button>`
        : "";
    const untracked = (src.compare && src.compare.untracked) || 0;
    const untrackedNote = untracked
      ? `<span class="sr-dim" title="New files that git does not track yet are not part of this diff. Run git add on them to include them.">${untracked} untracked not shown</span>`
      : "";
    return `
      <div class="sr-what">${home}${what}</div>
      <div class="sr-stats">${untrackedNote}<span>${files.length} ${files.length === 1 ? "file" : "files"}</span><span class="sr-add">+${added}</span><span class="sr-del">−${removed}</span></div>
      <div class="sr-actions">
        ${canOpen ? `<button type="button" class="sr-btn sr-btn-primary" data-sr-open="1" title="Review something else (o)">Open…</button>` : ""}
        <div class="segmented-control" role="group" aria-label="Diff layout">
          <button type="button" class="seg-btn ${state.diffMode === "unified" ? "is-active" : ""}" data-diff-mode="unified" aria-pressed="${state.diffMode === "unified"}">Unified</button>
          <button type="button" class="seg-btn ${state.diffMode === "split" ? "is-active" : ""}" data-diff-mode="split" aria-pressed="${state.diffMode === "split"}">Split</button>
        </div>
        <button type="button" class="sr-btn" data-sr-theme="1" title="Switch between light and dark" aria-label="Switch between light and dark">${state.theme === "dark" ? "Light" : "Dark"}</button>
        <button type="button" class="sr-btn" data-sr-advanced="1" title="Flow reader, graph canvas, lenses and the rest">Advanced</button>
      </div>`;
  }

  function simpleListHtml() {
    const q = simple.filter.trim().toLowerCase();
    if (simple.tab === "symbols") {
      const syms = simpleSymbols().filter(
        (s) =>
          !q ||
          s.label.toLowerCase().includes(q) ||
          s.file.toLowerCase().includes(q),
      );
      if (syms.length === 0) {
        return `<div class="sr-empty">${q ? "No changed symbol matches." : "No changed functions or types were found. The Files tab has every change."}</div>`;
      }
      let html = "";
      let lastFile = null;
      for (const s of syms) {
        if (s.file !== lastFile) {
          lastFile = s.file;
          const { dir, name } = splitPath(s.file);
          html += `<button type="button" class="sr-group${s.file === simple.current ? " is-current" : ""}" data-sr-pick-file="${escapeHtml(s.file)}" title="${escapeHtml(s.file)}"><strong>${escapeHtml(name)}</strong><span class="sr-dim">${escapeHtml(dir)}</span></button>`;
        }
        html += `<button type="button" class="sr-row${s.id === simple.symbol ? " is-current" : ""}" data-sr-symbol="${escapeHtml(s.id)}" title="${escapeHtml(`${s.label} · ${s.status} · ${s.file}:${s.line || s.oldLine}`)}">
          <span class="sr-status sr-st-${escapeHtml(s.status)}">${simpleStatusLetter(s.status)}</span>
          <span class="sr-kind">${s.kind}</span>
          <span class="sr-name">${escapeHtml(s.label)}</span>
          <span class="sr-line">${s.line || s.oldLine}</span>
        </button>`;
      }
      return html;
    }
    const files = (DATA.files || []).filter(
      (f) => !q || f.path.toLowerCase().includes(q),
    );
    if (files.length === 0) {
      return `<div class="sr-empty">${q ? "No changed file matches." : "No files changed."}</div>`;
    }
    let html = "";
    let lastDir = null;
    for (const f of files) {
      const { dir, name } = splitPath(f.path);
      if (dir !== lastDir) {
        lastDir = dir;
        html += `<div class="sr-group" title="${escapeHtml(dir)}"><span class="sr-dim">${escapeHtml(dir || "./")}</span></div>`;
      }
      const change = f.change || "modified";
      const looked = isFileLooked(f.path);
      html += `<button type="button" class="sr-row${f.path === simple.current ? " is-current" : ""}${looked ? " is-viewed" : ""}" data-sr-pick-file="${escapeHtml(f.path)}" title="${escapeHtml(`${f.path} · ${change}`)}">
        <span class="sr-status sr-st-${escapeHtml(change)}">${simpleStatusLetter(change)}</span>
        <span class="sr-name">${escapeHtml(name)}</span>
        <span class="sr-counts"><span class="sr-add">+${f.added || 0}</span><span class="sr-del">−${f.removed || 0}</span></span>
        <span class="sr-check" aria-label="${looked ? "Viewed" : "Not viewed"}">${looked ? "✓" : ""}</span>
      </button>`;
    }
    return html;
  }

  function simpleSideHtml() {
    const files = DATA.files || [];
    const viewed = files.filter((f) => isFileLooked(f.path)).length;
    const tab = (id, label, count, key) =>
      `<button type="button" role="tab" class="sr-tab${simple.tab === id ? " is-active" : ""}" data-sr-tab="${id}" aria-selected="${simple.tab === id}" title="${label} (${key})">${label}<span class="sr-count">${count}</span></button>`;
    return `<aside class="sr-side" aria-label="Changed files and symbols">
      <div class="sr-tabs" role="tablist">${tab("files", "Files", files.length, "f")}${tab("symbols", "Symbols", simpleSymbols().length, "s")}</div>
      <input type="search" class="sr-filter" id="sr-filter" placeholder="${simple.tab === "symbols" ? "Filter symbols" : "Filter files"}  ( / )" value="${escapeHtml(simple.filter)}" aria-label="${simple.tab === "symbols" ? "Filter changed symbols" : "Filter changed files"}" autocomplete="off" spellcheck="false" />
      <div class="sr-list" id="sr-list" role="tabpanel">${simpleListHtml()}</div>
      <div class="sr-side-foot" id="sr-side-foot">${viewed} of ${files.length} viewed</div>
    </aside>`;
  }

  function simpleBodyHtml(file) {
    const change = file.change || "modified";
    let html = "";
    if (file.old_mode && file.new_mode && file.old_mode !== file.new_mode) {
      html += `<div class="sr-note">File mode changed from ${escapeHtml(file.old_mode)} to ${escapeHtml(file.new_mode)}.</div>`;
    }
    const hasHunks = file.hunks && file.hunks.length > 0;
    if (file.binary) {
      html += `<div class="sr-note">Binary file ${escapeHtml(change)}. There is no text diff to show.</div>`;
    } else if (!hasHunks) {
      if (change === "renamed" && file.old_path) {
        html += `<div class="sr-note">Renamed from ${escapeHtml(file.old_path)}. The contents are the same.</div>`;
      } else if (!html) {
        html += `<div class="sr-note">No text changes (${escapeHtml(change)}).</div>`;
      }
    } else if (
      simpleFileLineCount(file) > SIMPLE_LARGE_FILE_LINES &&
      !simple.loadedLarge.has(file.path)
    ) {
      html += `<div class="sr-note">Large diff: ${simpleFileLineCount(file).toLocaleString()} lines. <button type="button" class="sr-btn" data-sr-load="${escapeHtml(file.path)}">Show it</button></div>`;
    } else {
      const segs = file.hunks.map((h, idx) => ({
        hunkKey: `simple:${file.path}#hunk-${idx}`,
        header: h.header,
        lines: h.lines || [],
      }));
      html += renderDiffSegments(file.path, segs, SIMPLE_NO_LINKS, false);
    }
    return html;
  }

  function simpleCardHtml(file) {
    const escPath = escapeHtml(file.path);
    const change = file.change || "modified";
    const collapsed = simple.collapsed.has(file.path);
    const looked = isFileLooked(file.path);
    const { dir, name } = splitPath(file.path);
    const graphOpen = simple.graphs.has(file.path);
    const hasGraph = simpleFileGraph(file.path) !== null;
    const estimate = Math.min(
      simpleFileLineCount(file) * 18 + (file.hunks || []).length * 27,
      SIMPLE_LARGE_FILE_LINES * 18,
    );
    const renamed =
      file.old_path && file.old_path !== file.path
        ? `<span class="sr-dim" title="Renamed from ${escapeHtml(file.old_path)}">${escapeHtml(file.old_path)} → </span>`
        : "";
    return `<section class="sr-file${collapsed ? " is-collapsed" : ""}${looked ? " is-viewed" : ""}" data-sr-file="${escPath}">
      <header class="sr-file-head">
        <button type="button" class="sr-chev" data-sr-collapse="${escPath}" aria-expanded="${!collapsed}" title="${collapsed ? "Expand this file" : "Collapse this file"}">${collapsed ? "▸" : "▾"}</button>
        <span class="sr-status sr-st-${escapeHtml(change)}" title="${escapeHtml(change)}">${simpleStatusLetter(change)}</span>
        <span class="sr-path" title="${escPath}">${renamed}<span class="sr-dim">${escapeHtml(dir)}</span><strong>${escapeHtml(name)}</strong></span>
        <span class="sr-counts"><span class="sr-add">+${file.added || 0}</span><span class="sr-del">−${file.removed || 0}</span></span>
        <span class="sr-spacer"></span>
        ${hasGraph ? `<button type="button" class="sr-btn sr-graph-btn${graphOpen ? " is-on" : ""}" data-sr-graph="${escPath}" aria-expanded="${graphOpen}" title="Show how the functions in this file call each other (g)">${graphOpen ? "Hide graph" : "Graph"}</button>` : ""}
        <label class="sr-viewed" title="Mark this file as viewed (v)"><input type="checkbox" data-sr-viewed="${escPath}" ${looked ? "checked" : ""} />Viewed</label>
      </header>
      <div class="sr-graph-slot">${graphOpen ? simpleGraphHtml(file.path) : ""}</div>
      ${collapsed ? "" : `<div class="sr-file-body diff-viewport${state.wrapLines ? " is-wrap" : ""}" data-sr-body="1" style="min-height:${estimate}px"></div>`}
    </section>`;
  }

  // ----- rendering -----

  function simpleFillBody(card) {
    const body = card ? card.querySelector("[data-sr-body]") : null;
    if (!body || body.dataset.srFilled) return;
    const file = _fileMap.get(card.dataset.srFile);
    if (!file) return;
    body.innerHTML = simpleBodyHtml(file);
    body.dataset.srFilled = "1";
    body.style.minHeight = "";
    if (simple.observer) simple.observer.unobserve(body);
  }

  function simpleObserveBodies() {
    const main = document.getElementById("sr-main");
    if (!main) return;
    if (simple.observer) simple.observer.disconnect();
    simple.observer = null;
    const bodies = main.querySelectorAll("[data-sr-body]");
    if (typeof IntersectionObserver !== "function") {
      for (const body of bodies) simpleFillBody(body.closest(".sr-file"));
      return;
    }
    simple.observer = new IntersectionObserver(
      (entries) => {
        for (const entry of entries) {
          if (entry.isIntersecting) {
            simpleFillBody(entry.target.closest(".sr-file"));
          }
        }
      },
      { root: main, rootMargin: "1200px 0px" },
    );
    for (const body of bodies) simple.observer.observe(body);
  }

  function renderSimpleMain() {
    const main = document.getElementById("sr-main");
    if (!main) return;
    const files = DATA.files || [];
    if (files.length === 0) {
      const src = DATA.source || {};
      const summary =
        src.compare && src.compare.summary ? `${src.compare.summary}: ` : "";
      main.innerHTML = `<div class="sr-blank"><h2>Nothing changed</h2><p>${escapeHtml(summary)}the two sides are identical.</p>${canFetchRemoteApi() ? `<button type="button" class="sr-btn sr-btn-primary" data-sr-open="1">Open something else</button>` : ""}</div>`;
      return;
    }
    main.innerHTML = `${files.map(simpleCardHtml).join("")}<div class="sr-end">End of changes</div>`;
    simpleObserveBodies();
  }

  // Re-renders one file card in place (collapse, viewed, graph).
  function simpleRefreshCard(path) {
    const card = simpleCard(path);
    const file = _fileMap.get(path);
    if (!card || !file) return;
    const holder = document.createElement("div");
    holder.innerHTML = simpleCardHtml(file);
    const fresh = holder.firstElementChild;
    card.replaceWith(fresh);
    const body = fresh.querySelector("[data-sr-body]");
    if (body) simpleFillBody(fresh);
  }

  // Re-renders every card (layout or wrap changed) and returns to the same file.
  function simpleRefreshMain() {
    const main = document.getElementById("sr-main");
    if (!main) return;
    const card = simple.current ? simpleCard(simple.current) : null;
    const offset = card ? main.scrollTop - card.offsetTop : 0;
    renderSimpleMain();
    const again = simple.current ? simpleCard(simple.current) : null;
    if (again) {
      simpleFillBody(again);
      main.scrollTop = again.offsetTop + Math.max(0, offset);
    }
    const bar = document.getElementById("sr-bar");
    if (bar) bar.innerHTML = simpleBarHtml();
  }

  function simpleRenderList() {
    const list = document.getElementById("sr-list");
    if (list) list.innerHTML = simpleListHtml();
    const foot = document.getElementById("sr-side-foot");
    if (foot) {
      const files = DATA.files || [];
      const viewed = files.filter((f) => isFileLooked(f.path)).length;
      foot.textContent = `${viewed} of ${files.length} viewed`;
    }
  }

  function simpleMarkCurrent() {
    const list = document.getElementById("sr-list");
    if (!list) return;
    let active = null;
    for (const el of list.querySelectorAll("[data-sr-pick-file]")) {
      const on = el.dataset.srPickFile === simple.current;
      el.classList.toggle("is-current", on);
      if (on) active = el;
    }
    for (const el of list.querySelectorAll("[data-sr-symbol]")) {
      const on = el.dataset.srSymbol === simple.symbol;
      el.classList.toggle("is-current", on);
      if (on) active = el;
    }
    if (active && typeof active.scrollIntoView === "function") {
      active.scrollIntoView({ block: "nearest" });
    }
  }

  function simpleSyncFromScroll() {
    const main = document.getElementById("sr-main");
    if (!main) return;
    const top = main.scrollTop + 40;
    let current = null;
    for (const card of main.querySelectorAll(".sr-file")) {
      if (card.offsetTop > top) break;
      current = card.dataset.srFile;
    }
    let changed = false;
    if (current && current !== simple.current) {
      simple.current = current;
      changed = true;
    }
    if (simple.jumpedAt && performance.now() - simple.jumpedAt < 250) {
      // An explicit jump chose the symbol; do not let the scroll it caused overrule it.
      if (changed) simpleMarkCurrent();
      return;
    }
    if (simple.tab === "symbols" && current) {
      const rect = main.getBoundingClientRect();
      const probe = document.elementFromPoint(rect.left + 90, rect.top + 70);
      const lineEl =
        probe && typeof probe.closest === "function"
          ? probe.closest("[data-new-line]")
          : null;
      const line = lineEl ? Number(lineEl.dataset.newLine) : 0;
      if (line) {
        let found = null;
        for (const s of simpleSymbols()) {
          if (s.file === current && s.line <= line && line <= s.end) found = s;
        }
        if (found && found.id !== simple.symbol) {
          simple.symbol = found.id;
          changed = true;
        }
      }
    }
    if (changed) simpleMarkCurrent();
  }

  function simpleJump(path, target) {
    const main = document.getElementById("sr-main");
    if (!main || !_fileMap.has(path)) return;
    if (simple.collapsed.has(path)) {
      simple.collapsed.delete(path);
      simpleRefreshCard(path);
    }
    const card = simpleCard(path);
    if (!card) return;
    simpleFillBody(card);
    simple.current = path;
    simple.jumpedAt = performance.now();
    const lineEl = target
      ? card.querySelector(`[${target.attr}="${target.line}"]`)
      : null;
    if (lineEl) {
      const head = card.querySelector(".sr-file-head");
      const headH = head ? head.offsetHeight : 0;
      const lineTop =
        lineEl.getBoundingClientRect().top -
        main.getBoundingClientRect().top +
        main.scrollTop;
      main.scrollTop = Math.max(0, lineTop - headH - main.clientHeight / 4);
      lineEl.classList.add("is-jump-flash");
      setTimeout(() => lineEl.classList.remove("is-jump-flash"), 1600);
    } else {
      main.scrollTop = card.offsetTop;
    }
    simpleMarkCurrent();
  }

  function simpleJumpToSymbol(sym) {
    if (!sym) return;
    simple.symbol = sym.id;
    simpleJump(sym.file, simpleSymbolTarget(sym));
  }

  function simpleToggleGraph(path) {
    if (!path || simpleFileGraph(path) === null) return;
    if (simple.graphs.has(path)) simple.graphs.delete(path);
    else simple.graphs.add(path);
    simpleRefreshCard(path);
  }

  function simpleSetViewed(path, viewed) {
    if (!path) return;
    if (isFileLooked(path) !== viewed) toggleFileLooked(path);
    if (viewed) simple.collapsed.add(path);
    else simple.collapsed.delete(path);
    simpleRefreshCard(path);
    simpleRenderList();
  }

  function simpleStep(delta) {
    const q = simple.filter.trim().toLowerCase();
    if (simple.tab === "symbols") {
      const syms = simpleSymbols().filter(
        (s) =>
          !q ||
          s.label.toLowerCase().includes(q) ||
          s.file.toLowerCase().includes(q),
      );
      if (syms.length === 0) return;
      let idx = syms.findIndex((s) => s.id === simple.symbol);
      if (idx === -1) {
        idx = syms.findIndex((s) => s.file === simple.current);
        if (idx !== -1 && delta > 0) idx -= 1;
      }
      const next = Math.min(syms.length - 1, Math.max(0, idx + delta));
      simpleJumpToSymbol(syms[next]);
      return;
    }
    const files = (DATA.files || []).filter(
      (f) => !q || f.path.toLowerCase().includes(q),
    );
    if (files.length === 0) return;
    const idx = files.findIndex((f) => f.path === simple.current);
    const next = Math.min(files.length - 1, Math.max(0, idx + delta));
    simpleJump(files[next].path, null);
  }

  function simpleSetTab(tab) {
    if (simple.tab === tab) return;
    simple.tab = tab;
    simple.filter = "";
    try {
      window.localStorage.setItem("uhdiff.simple.tab", tab);
    } catch (_) {}
    const side = document.querySelector("#simple-stage .sr-side");
    if (side) side.outerHTML = simpleSideHtml();
    simpleMarkCurrent();
  }

  function simpleAdvancedMode() {
    const kind = DATA.source && DATA.source.kind;
    return kind === "github_pr" || kind === "github_commit"
      ? "overview"
      : "reader";
  }

  function renderSimpleStage() {
    const stage = document.getElementById("simple-stage");
    if (!stage) return;
    simpleResetForPayload();
    const before = document.getElementById("sr-main");
    const card = before && simple.current ? simpleCard(simple.current) : null;
    const offset = card ? before.scrollTop - card.offsetTop : 0;
    stage.innerHTML = `<header class="sr-bar" id="sr-bar">${simpleBarHtml()}</header>
      <div class="sr-body">${simpleSideHtml()}<main class="sr-main" id="sr-main" tabindex="-1" aria-label="Diff"></main></div>
      <div class="sr-dialog-slot" id="sr-dialog-slot"></div>`;
    renderSimpleMain();
    const main = document.getElementById("sr-main");
    main.addEventListener(
      "scroll",
      () => {
        if (simple.scrollRaf) return;
        simple.scrollRaf = requestAnimationFrame(() => {
          simple.scrollRaf = 0;
          simpleSyncFromScroll();
        });
      },
      { passive: true },
    );
    const again = card && simple.current ? simpleCard(simple.current) : null;
    if (again) {
      simpleFillBody(again);
      main.scrollTop = again.offsetTop + Math.max(0, offset);
    }
    renderSimpleOpenDialog();
  }

  // ----- events -----

  function simpleHandleKey(ev) {
    if (ev.metaKey || ev.ctrlKey || ev.altKey) return false;
    if (simple.open) {
      if (ev.key === "Escape") {
        simpleCloseOpenDialog();
        return true;
      }
      return false;
    }
    if (state.settingsOpen || state.cmdkOpen) return false;
    switch (ev.key) {
      case "f":
        simpleSetTab("files");
        return true;
      case "s":
        simpleSetTab("symbols");
        return true;
      case "j":
      case "ArrowDown":
        if (ev.key === "ArrowDown" && !ev.shiftKey) return false;
        simpleStep(1);
        return true;
      case "k":
      case "ArrowUp":
        if (ev.key === "ArrowUp" && !ev.shiftKey) return false;
        simpleStep(-1);
        return true;
      case "g":
        simpleToggleGraph(simple.current);
        return true;
      case "v":
        simpleSetViewed(simple.current, !isFileLooked(simple.current));
        return true;
      case "u":
        state.diffMode = state.diffMode === "split" ? "unified" : "split";
        simpleRefreshMain();
        return true;
      case "o":
        if (canFetchRemoteApi()) simpleShowOpenDialog();
        return true;
      case "/": {
        const input = document.getElementById("sr-filter");
        if (input) {
          input.focus();
          input.select();
        }
        return true;
      }
      default:
        return false;
    }
  }

  document.addEventListener("click", (ev) => {
    if (state.displayMode !== "simple") return;
    const target = ev.target;
    if (!target || typeof target.closest !== "function") return;
    if (!target.closest("#simple-stage")) return;

    if (simpleHandleOpenDialogClick(target)) return;

    const tabBtn = target.closest("[data-sr-tab]");
    if (tabBtn) {
      simpleSetTab(tabBtn.dataset.srTab);
      return;
    }
    const symBtn = target.closest("[data-sr-symbol]");
    if (symBtn) {
      const sym = simpleSymbols().find((s) => s.id === symBtn.dataset.srSymbol);
      simpleJumpToSymbol(sym);
      return;
    }
    const pickBtn = target.closest("[data-sr-pick-file]");
    if (pickBtn) {
      simple.symbol = null;
      simpleJump(pickBtn.dataset.srPickFile, null);
      return;
    }
    const stubEl = target.closest("[data-sr-stub]");
    const nodeBtn = target.closest("[data-sr-gnode]");
    const graphEl = target.closest("[data-sr-graph-of]");
    if (stubEl && nodeBtn && graphEl) {
      const path = graphEl.dataset.srGraphOf;
      const cur = simple.stubs.get(path);
      const same =
        cur &&
        cur.id === nodeBtn.dataset.srGnode &&
        cur.dir === stubEl.dataset.srStub;
      if (same) simple.stubs.delete(path);
      else {
        simple.stubs.set(path, {
          id: nodeBtn.dataset.srGnode,
          dir: stubEl.dataset.srStub,
        });
      }
      simpleRefreshCard(path);
      return;
    }
    const groupBtn = target.closest("[data-sr-ggroup]");
    if (groupBtn && graphEl) {
      const path = graphEl.dataset.srGraphOf;
      if (!simple.graphExpanded.has(path)) {
        simple.graphExpanded.set(path, new Set());
      }
      simple.graphExpanded.get(path).add(groupBtn.dataset.srGgroup);
      simpleRefreshCard(path);
      return;
    }
    const regroupBtn = target.closest("[data-sr-graph-regroup]");
    if (regroupBtn) {
      simple.graphExpanded.delete(regroupBtn.dataset.srGraphRegroup);
      simpleRefreshCard(regroupBtn.dataset.srGraphRegroup);
      return;
    }
    const gotoBtn = target.closest("[data-sr-goto]");
    const jumpId = gotoBtn
      ? gotoBtn.dataset.srGoto
      : nodeBtn
        ? nodeBtn.dataset.srGnode
        : null;
    if (jumpId) {
      const node = simpleFindNode(jumpId);
      if (node) {
        const sym = simpleNodeAsSymbol(node);
        if (simpleSymbolTarget(sym) !== null) simpleJumpToSymbol(sym);
      }
      return;
    }
    const allBtn = target.closest("[data-sr-graph-all]");
    if (allBtn) {
      const path = allBtn.dataset.srGraphAll;
      if (simple.graphAll.has(path)) simple.graphAll.delete(path);
      else simple.graphAll.add(path);
      simpleRefreshCard(path);
      return;
    }
    const graphBtn = target.closest("[data-sr-graph]");
    if (graphBtn) {
      simpleToggleGraph(graphBtn.dataset.srGraph);
      return;
    }
    const collapseBtn = target.closest("[data-sr-collapse]");
    if (collapseBtn) {
      const path = collapseBtn.dataset.srCollapse;
      if (simple.collapsed.has(path)) simple.collapsed.delete(path);
      else simple.collapsed.add(path);
      simpleRefreshCard(path);
      return;
    }
    const loadBtn = target.closest("[data-sr-load]");
    if (loadBtn) {
      simple.loadedLarge.add(loadBtn.dataset.srLoad);
      simpleRefreshCard(loadBtn.dataset.srLoad);
      return;
    }
    if (target.closest("[data-sr-theme]")) {
      state.theme = state.theme === "dark" ? "light" : "dark";
      document.documentElement.setAttribute("data-theme", state.theme);
      saveThemePreference(state.theme);
      const bar = document.getElementById("sr-bar");
      if (bar) bar.innerHTML = simpleBarHtml();
      return;
    }
    if (target.closest("[data-sr-advanced]")) {
      state.displayMode = simpleAdvancedMode();
      renderAll();
      return;
    }
    if (target.closest("[data-sr-home]")) {
      state.displayMode = "home";
      renderAll();
      refreshQueueFromServer();
      return;
    }
    if (target.closest("[data-sr-open]")) {
      simpleShowOpenDialog();
    }
  });

  document.addEventListener("change", (ev) => {
    const target = ev.target;
    if (!target || !target.dataset || !target.dataset.srViewed) return;
    simpleSetViewed(target.dataset.srViewed, Boolean(target.checked));
  });

  document.addEventListener("input", (ev) => {
    const target = ev.target;
    if (!target || target.id !== "sr-filter") return;
    simple.filter = target.value || "";
    simpleRenderList();
  });

  document.addEventListener("keydown", (ev) => {
    const target = ev.target;
    if (!target || target.id !== "sr-filter") return;
    if (ev.key === "Escape") {
      target.value = "";
      simple.filter = "";
      simpleRenderList();
      target.blur();
    } else if (ev.key === "Enter") {
      const first = document.querySelector(
        "#sr-list [data-sr-symbol], #sr-list button[data-sr-pick-file]",
      );
      if (first) first.click();
      target.blur();
    }
  });

  // ----- Open dialog: review something else without restarting -----

  function simpleShowOpenDialog() {
    if (!canFetchRemoteApi()) return;
    const src = DATA.source || {};
    simple.open = {
      refs: null,
      refsError: "",
      busy: false,
      status: "",
      error: "",
      text: "",
      base: "",
      head: "",
      direct: false,
      uncommitted: false,
      repo: src.repo_path || "",
    };
    renderSimpleOpenDialog();
    const input = document.getElementById("sr-open-text");
    if (input) input.focus();
    simpleLoadRefs();
  }

  function simpleCloseOpenDialog() {
    if (simple.open && simple.open.busy) return;
    simple.open = null;
    renderSimpleOpenDialog();
  }

  async function simpleLoadRefs() {
    const dlg = simple.open;
    if (!dlg) return;
    try {
      const query = dlg.repo ? `?repo=${encodeURIComponent(dlg.repo)}` : "";
      const res = await fetch(`/api/git/refs${query}`);
      const data = await res.json();
      if (simple.open !== dlg) return;
      if (!res.ok) {
        dlg.refsError = (data && data.error) || "Could not list branches.";
      } else {
        dlg.refs = data;
        dlg.repo = data.repo_path || dlg.repo;
        dlg.base = data.default_branch || "";
        dlg.head = data.current_branch || "HEAD";
      }
    } catch (err) {
      if (simple.open !== dlg) return;
      dlg.refsError = `Could not list branches: ${err && err.message ? err.message : err}`;
    }
    simpleSyncOpenFields();
    renderSimpleOpenDialog();
  }

  // Copies what is typed in the dialog into its state, so a re-render keeps it.
  function simpleSyncOpenFields() {
    const dlg = simple.open;
    if (!dlg) return;
    const read = (id, key) => {
      const el = document.getElementById(id);
      if (el && document.activeElement === el) dlg[key] = el.value;
      else if (el && el.value && !dlg[key]) dlg[key] = el.value;
    };
    read("sr-open-text", "text");
    read("sr-open-base", "base");
    read("sr-open-head", "head");
  }

  function renderSimpleOpenDialog() {
    const slot = document.getElementById("sr-dialog-slot");
    if (!slot) return;
    const dlg = simple.open;
    if (!dlg) {
      slot.innerHTML = "";
      return;
    }
    const focusedId = document.activeElement ? document.activeElement.id : "";
    const refs = dlg.refs;
    const disabled = dlg.busy ? "disabled" : "";
    let local;
    if (refs) {
      const options = []
        .concat(
          (refs.branches || []).map(
            (b) =>
              `<option value="${escapeHtml(b.name)}" label="${escapeHtml(`${b.kind === "remote" ? "remote" : "branch"} · ${b.relative}`)}"></option>`,
          ),
          (refs.tags || []).map(
            (t) =>
              `<option value="${escapeHtml(t.name)}" label="tag · ${escapeHtml(t.relative)}"></option>`,
          ),
          (refs.commits || []).map(
            (c) =>
              `<option value="${escapeHtml(c.short_sha)}" label="${escapeHtml(c.subject)}"></option>`,
          ),
        )
        .join("");
      const here = refs.current_branch || "this commit";
      const quick = [
        refs.dirty
          ? `<button type="button" class="sr-btn" data-sr-open-spec="--uncommitted" ${disabled}>Uncommitted changes</button>`
          : "",
        refs.default_branch && refs.default_branch !== refs.current_branch
          ? `<button type="button" class="sr-btn" data-sr-open-spec="${escapeHtml(`${refs.default_branch}...HEAD`)}" ${disabled}>${escapeHtml(here)} vs ${escapeHtml(refs.default_branch)}</button>`
          : "",
        `<button type="button" class="sr-btn" data-sr-open-spec="--commit" ${disabled}>Last commit</button>`,
      ].join("");
      local = `
        <div class="sr-dialog-section">Local changes in <strong>${escapeHtml(refs.repo_name || "")}</strong></div>
        <div class="sr-quick">${quick}</div>
        <div class="sr-compare-row">
          <label class="sr-field"><span>Base</span><input type="text" id="sr-open-base" list="sr-open-refs" value="${escapeHtml(dlg.base)}" placeholder="branch, tag or commit" autocomplete="off" spellcheck="false" ${disabled} /></label>
          <button type="button" class="sr-btn sr-swap" data-sr-open-swap="1" title="Swap base and head" aria-label="Swap base and head" ${disabled}>⇄</button>
          <label class="sr-field"><span>Head</span><input type="text" id="sr-open-head" list="sr-open-refs" value="${escapeHtml(dlg.head)}" placeholder="branch, tag or commit" autocomplete="off" spellcheck="false" ${disabled} /></label>
          <button type="button" class="sr-btn sr-btn-primary" data-sr-open-compare="1" ${disabled}>Compare</button>
        </div>
        <datalist id="sr-open-refs">${options}</datalist>
        <label class="sr-check-row"><input type="radio" name="sr-open-kind" data-sr-open-kind="merge" ${dlg.direct ? "" : "checked"} ${disabled} />Only what head added since it branched off base <span class="sr-dim">(like a pull request)</span></label>
        <label class="sr-check-row"><input type="radio" name="sr-open-kind" data-sr-open-kind="direct" ${dlg.direct ? "checked" : ""} ${disabled} />Everything that differs between the two</label>
        <label class="sr-check-row"><input type="checkbox" data-sr-open-uncommitted="1" ${dlg.uncommitted ? "checked" : ""} ${disabled} />Include uncommitted changes <span class="sr-dim">(head must be what is checked out)</span></label>`;
    } else if (dlg.refsError) {
      local = `<div class="sr-dialog-section">Local changes</div><div class="sr-dialog-note">${escapeHtml(dlg.refsError)}</div>`;
    } else {
      local = `<div class="sr-dialog-section">Local changes</div><div class="sr-dialog-note">Listing branches…</div>`;
    }
    const feedback = dlg.error
      ? `<div class="sr-dialog-error" role="alert">${escapeHtml(dlg.error)}</div>`
      : dlg.busy
        ? `<div class="sr-dialog-status" role="status"><span class="sr-spinner" aria-hidden="true"></span>${escapeHtml(dlg.status || "Working")}…</div>`
        : "";
    slot.innerHTML = `<div class="sr-dialog-backdrop" data-sr-open-close="1">
      <div class="sr-dialog" role="dialog" aria-modal="true" aria-label="Review something else">
        <div class="sr-dialog-head"><strong>Review something else</strong><button type="button" class="sr-chev" data-sr-open-close="1" aria-label="Close" title="Close (Esc)" ${disabled}>×</button></div>
        <div class="sr-dialog-section">Pull request</div>
        <div class="sr-compare-row">
          <label class="sr-field sr-field-wide"><span class="sr-visually-hidden">Pull request</span><input type="text" id="sr-open-text" value="${escapeHtml(dlg.text)}" placeholder="Paste a pull request URL, or type #123 or owner/repo#123" autocomplete="off" spellcheck="false" ${disabled} /></label>
          <button type="button" class="sr-btn sr-btn-primary" data-sr-open-pr="1" ${disabled}>Open</button>
        </div>
        ${local}
        ${feedback}
      </div>
    </div>`;
    const again = focusedId ? document.getElementById(focusedId) : null;
    if (again && typeof again.focus === "function") again.focus();
  }

  async function simpleOpenSpec(spec) {
    const dlg = simple.open;
    if (!dlg || dlg.busy) return;
    simpleSyncOpenFields();
    const trimmed = String(spec || "").trim();
    if (!trimmed) {
      dlg.error = "Say what to review first.";
      renderSimpleOpenDialog();
      return;
    }
    const repo = dlg.repo || "";
    dlg.busy = true;
    dlg.error = "";
    dlg.status = "Starting";
    renderSimpleOpenDialog();
    const poll = setInterval(async () => {
      try {
        const res = await fetch("/api/compare/status");
        const data = await res.json();
        if (simple.open === dlg && dlg.busy && data && data.status) {
          dlg.status = data.status;
          renderSimpleOpenDialog();
        }
      } catch (_) {}
    }, 400);
    try {
      const res = await fetch("/api/compare", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ spec: trimmed, repo }),
      });
      const data = await res.json();
      clearInterval(poll);
      dlg.busy = false;
      if (!res.ok) {
        dlg.error =
          (data && data.error) || `Could not open it (${res.status}).`;
        renderSimpleOpenDialog();
        return;
      }
      simple.open = null;
      resetPayloadCachesAndState(data, "simple");
      renderAll();
    } catch (err) {
      clearInterval(poll);
      dlg.busy = false;
      dlg.error = `Could not reach the server: ${err && err.message ? err.message : err}`;
      renderSimpleOpenDialog();
    }
  }

  function simpleHandleOpenDialogClick(target) {
    const dlg = simple.open;
    if (!dlg) return false;
    if (!target.closest("#sr-dialog-slot")) return false;
    const closeEl = target.closest("[data-sr-open-close]");
    if (closeEl && (closeEl === target || closeEl.tagName === "BUTTON")) {
      simpleCloseOpenDialog();
      return true;
    }
    if (dlg.busy) return true;
    const specBtn = target.closest("[data-sr-open-spec]");
    if (specBtn) {
      simpleOpenSpec(specBtn.dataset.srOpenSpec);
      return true;
    }
    if (target.closest("[data-sr-open-pr]")) {
      simpleSyncOpenFields();
      const input = document.getElementById("sr-open-text");
      simpleOpenSpec(input ? input.value : dlg.text);
      return true;
    }
    if (target.closest("[data-sr-open-compare]")) {
      simpleSubmitCompare();
      return true;
    }
    if (target.closest("[data-sr-open-swap]")) {
      const base = document.getElementById("sr-open-base");
      const head = document.getElementById("sr-open-head");
      if (base && head) {
        dlg.base = head.value;
        dlg.head = base.value;
        renderSimpleOpenDialog();
      }
      return true;
    }
    const kind = target.closest("[data-sr-open-kind]");
    if (kind) {
      dlg.direct = kind.dataset.srOpenKind === "direct";
      return true;
    }
    const unc = target.closest("[data-sr-open-uncommitted]");
    if (unc) {
      dlg.uncommitted = Boolean(unc.checked);
      return true;
    }
    return true;
  }

  function simpleSubmitCompare() {
    const dlg = simple.open;
    if (!dlg) return;
    const base = document.getElementById("sr-open-base");
    const head = document.getElementById("sr-open-head");
    dlg.base = base ? base.value.trim() : dlg.base;
    dlg.head = head ? head.value.trim() : dlg.head;
    if (!dlg.base || !dlg.head) {
      dlg.error = "Choose both a base and a head.";
      renderSimpleOpenDialog();
      return;
    }
    if (/\s/.test(dlg.base) || /\s/.test(dlg.head)) {
      dlg.error = "A branch, tag or commit cannot contain spaces.";
      renderSimpleOpenDialog();
      return;
    }
    const spec = `${dlg.base}${dlg.direct ? ".." : "..."}${dlg.head}${dlg.uncommitted ? " --include-uncommitted" : ""}`;
    simpleOpenSpec(spec);
  }

  document.addEventListener("keydown", (ev) => {
    if (!simple.open || ev.key !== "Enter") return;
    const target = ev.target;
    if (!target || !target.id) return;
    if (target.id === "sr-open-text") {
      ev.preventDefault();
      simpleOpenSpec(target.value);
    } else if (target.id === "sr-open-base" || target.id === "sr-open-head") {
      ev.preventDefault();
      simpleSubmitCompare();
    }
  });

  document.addEventListener("keydown", (ev) => {
    if (!simple.open || ev.key !== "Escape") return;
    const target = ev.target;
    if (target && target.closest && target.closest("#sr-dialog-slot")) {
      ev.preventDefault();
      simpleCloseOpenDialog();
    }
  });

  window.__UHDIFF_APP = {
    state,
    simple,
    STORAGE_KEY,
    renderAll,
    buildLensModel,
    buildGraphLayout,
    fitGraphToCanvas,
  };

  hydrateStaticExportData();
  renderAll();
})();
