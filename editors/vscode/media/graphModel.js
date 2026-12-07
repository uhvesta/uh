// Pure call-graph model shared by the extension host (CommonJS) and the
// webview (browser global `UhGraphModel`). No DOM, no `vscode` imports.
((root, factory) => {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    root.UhGraphModel = factory();
  }
})(typeof self !== "undefined" ? self : this, () => {
  const EXT_PREFIX = "ext::";

  function splitQualified(qualified) {
    // `<file>::<qualified name>` -> qualified name without the file, and
    // without package path segments (`com/acme/Foo.bar` -> `Foo.bar`).
    let qn = qualified;
    const sep = qn.lastIndexOf("::");
    if (sep >= 0) qn = qn.slice(sep + 2);
    const slash = qn.lastIndexOf("/");
    if (slash >= 0) qn = qn.slice(slash + 1);
    return qn;
  }

  function ownerAndName(display, name) {
    if (name && display.endsWith(name) && display.length > name.length) {
      const owner = display.slice(0, display.length - name.length);
      return { owner: owner.replace(/[.:]+$/, ""), name };
    }
    const dot = display.lastIndexOf(".");
    if (dot > 0) {
      return { owner: display.slice(0, dot), name: display.slice(dot + 1) };
    }
    return { owner: "", name: display };
  }

  function baseName(file) {
    const i = file.lastIndexOf("/");
    return i >= 0 ? file.slice(i + 1) : file;
  }

  function arr(v) {
    return Array.isArray(v) ? v : [];
  }

  function str(v) {
    return typeof v === "string"
      ? v
      : v === undefined || v === null
        ? ""
        : String(v);
  }

  function num(v) {
    return typeof v === "number" && Number.isFinite(v) ? v : 0;
  }

  function makeNode(raw) {
    const kind = str(raw.kind) || "callable";
    const file = str(raw.file);
    const members = arr(raw.members).map(str);
    let owner;
    let name;
    if (kind === "recursive_group") {
      let names = members.map((m) => ownerAndName(splitQualified(m), "").name);
      // `Balance ⇄ Balance` says nothing: keep the owner when names repeat.
      if (new Set(names).size < names.length) {
        names = members.map((m) =>
          splitQualified(m).split(".").slice(-2).join("."),
        );
      }
      owner = "";
      name = names.length ? names.join(" ⇄ ") : str(raw.name) || raw.id;
    } else {
      const display = splitQualified(str(raw.qualified_name) || raw.id);
      ({ owner, name } = ownerAndName(display, str(raw.name)));
    }
    // Only the flag says a node is initializer code (a function may be
    // called `module_init`); its synthetic name is replaced by plain words.
    const isInitializer = Boolean(raw.is_initializer);
    let label = owner ? `${owner}.${name}` : name;
    if (isInitializer) {
      const words = initializerWords(str(raw.name));
      if (words === TOP_LEVEL) {
        // Top-level code of a file: say which file.
        owner = file ? baseName(file) : owner;
        label = owner ? `${words} (${owner})` : words;
      } else {
        label = owner ? `${owner} ${words}` : words;
      }
      name = words;
    }
    const startLine = num(raw.start_line);
    return {
      id: raw.id,
      kind,
      name,
      owner,
      label,
      file,
      startLine,
      endLine: num(raw.end_line) || startLine,
      layer: num(raw.topo_layer),
      isTest: Boolean(raw.is_test),
      changed: Boolean(raw.changed),
      // Review payloads only: `added`, `modified`, `removed`, `moved` or
      // `unchanged`. Empty for `uh graph` output.
      status: str(raw.status),
      // Synthetic node for top-level or class initializer code.
      isInitializer,
      members,
      // Recursive groups: each member's own file and lines.
      memberSpans: arr(raw.member_spans)
        .filter((s) => s && typeof s === "object")
        .map((s) => {
          const start = num(s.start_line);
          return {
            id: str(s.id),
            kind: str(s.kind) || "callable",
            file: str(s.file),
            startLine: start,
            endLine: num(s.end_line) || start,
            isInitializer: Boolean(s.is_initializer),
          };
        }),
      // Recursive groups: calls between members (`intra_scc_edges`).
      memberCalls: [],
      external: false,
    };
  }

  const TOP_LEVEL = "top-level code";

  /** Plain words for an initializer node's synthetic name. */
  function initializerWords(name) {
    if (/^static/.test(name)) return "static initializer";
    if (/^instance/.test(name)) return "instance initializer";
    if (/^class/.test(name)) return "class initializer";
    return TOP_LEVEL;
  }

  function makeExternal(raw) {
    const target =
      str(raw.target) ||
      (raw.id.startsWith(EXT_PREFIX)
        ? raw.id.slice(EXT_PREFIX.length)
        : raw.id);
    const { owner, name } = ownerAndName(target, "");
    return {
      id: raw.id,
      kind: "external",
      extKind: str(raw.kind) || "dependency",
      origin: str(raw.origin),
      name,
      owner,
      label: target,
      file: "",
      startLine: 0,
      endLine: 0,
      layer: num(raw.topo_layer),
      isTest: false,
      changed: false,
      status: "",
      isInitializer: false,
      members: [],
      memberSpans: [],
      memberCalls: [],
      external: true,
    };
  }

  // Top-level keys this version understands. Any other array of call-site
  // records (`{file, line, expression?, reason?}`) is kept as an extra
  // unresolved bucket, so new CLI buckets show up without a code change.
  const KNOWN_KEYS = new Set([
    "nodes",
    "edges",
    "external_boundaries",
    "intra_scc_edges",
    "unresolved_internal",
    "unresolved",
    "stats",
    "companion_types_dag",
  ]);

  function callSite(u, bucket) {
    return {
      file: str(u.file),
      line: num(u.line),
      expression:
        str(u.expression || u.callee || u.name)
          .replace(/\s+/g, " ")
          .trim() || "(call)",
      // An opaque chain has no reason: say where the value came from.
      reason:
        str(u.reason) ||
        (str(u.head)
          ? `${str(u.kind) || "external"} value from ${str(u.head).replace(/^ext::/, "")}`
          : "unknown"),
      bucket,
    };
  }

  function isCallSiteList(v) {
    if (!Array.isArray(v) || !v.length) return false;
    const u = v[0];
    return (
      Boolean(u) &&
      typeof u === "object" &&
      typeof u.file === "string" &&
      typeof u.line === "number"
    );
  }

  // Buckets this version has words for; others are named after their key.
  const BUCKET_LABELS = {
    opaque_external_chains: "Calls on opaque external values",
  };

  function bucketLabel(key) {
    if (BUCKET_LABELS[key]) return BUCKET_LABELS[key];
    const words = key.replace(/_/g, " ").trim();
    return words.charAt(0).toUpperCase() + words.slice(1);
  }

  const okId = (r) => r && typeof r === "object" && typeof r.id === "string";

  /**
   * Turn `uh graph --json` output into an indexed model. Unknown fields,
   * dispatch kinds and reasons are carried through, never rejected.
   * @param {object} raw parsed JSON
   */
  function buildModel(raw) {
    raw = raw && typeof raw === "object" ? raw : {};
    const nodes = new Map();
    const out = new Map();
    const inc = new Map();
    let internalCount = 0;
    for (const r of arr(raw.nodes)) {
      if (!okId(r)) continue;
      if (!nodes.has(r.id)) internalCount++;
      nodes.set(r.id, makeNode(r));
    }
    for (const r of arr(raw.external_boundaries)) {
      if (!okId(r) || nodes.has(r.id)) continue;
      nodes.set(r.id, makeExternal(r));
    }
    const edges = [];
    const edgeKeys = new Map();
    for (const r of arr(raw.edges)) {
      if (!r || !nodes.has(r.from) || !nodes.has(r.to)) continue;
      const e = {
        key: `${r.from}→${r.to}`,
        from: r.from,
        to: r.to,
        dispatch: str(r.dispatch) || "direct",
        callLines: arr(r.call_lines).filter((l) => typeof l === "number"),
        possible: r.confidence === "possible",
        reason: str(r.reason || r.possible_reason),
        status: str(r.status),
        fromMember: str(r.from_member),
        toMember: str(r.to_member),
      };
      // Keys must be unique (DOM and layout use them).
      const seen = edgeKeys.get(e.key) || 0;
      edgeKeys.set(e.key, seen + 1);
      if (seen) e.key = `${e.key}#${seen}`;
      edges.push(e);
      if (!out.has(e.from)) out.set(e.from, []);
      if (!inc.has(e.to)) inc.set(e.to, []);
      out.get(e.from).push(e);
      inc.get(e.to).push(e);
    }
    // Recursive groups: member -> group, and the calls inside each group.
    const groupOf = new Map();
    for (const n of nodes.values()) {
      if (n.kind !== "recursive_group") continue;
      for (const m of n.members) groupOf.set(m, n);
    }
    for (const r of arr(raw.intra_scc_edges)) {
      if (!r) continue;
      const g = groupOf.get(r.from);
      if (!g) continue;
      g.memberCalls.push({
        from: str(r.from),
        to: str(r.to),
        dispatch: str(r.dispatch) || "direct",
        callLines: arr(r.call_lines).filter((l) => typeof l === "number"),
        possible: r.confidence === "possible",
        reason: str(r.reason || r.possible_reason),
      });
    }
    // Source spans per file. A recursive group owns each member's span, so
    // the cursor and CodeLens find the group from any member's body.
    const byFile = new Map();
    const addSpan = (file, span) => {
      if (!file) return;
      if (!byFile.has(file)) byFile.set(file, []);
      byFile.get(file).push(span);
    };
    for (const n of nodes.values()) {
      // A removed node's lines are the base file's, not this one's.
      if (n.external || n.status === "removed") continue;
      if (n.kind === "recursive_group" && n.memberSpans.length) {
        for (const s of n.memberSpans) {
          addSpan(s.file, {
            node: n,
            startLine: s.startLine,
            endLine: s.endLine,
            member: s.id,
          });
        }
      } else {
        addSpan(n.file, {
          node: n,
          startLine: n.startLine,
          endLine: n.endLine,
          member: "",
        });
      }
    }
    for (const list of byFile.values()) {
      list.sort((a, b) => a.startLine - b.startLine || b.endLine - a.endLine);
    }
    const unresolved = arr(raw.unresolved_internal)
      .concat(arr(raw.unresolved))
      .filter((u) => u && typeof u === "object")
      .map((u) => callSite(u, "internal"));
    const buckets = [];
    for (const key of Object.keys(raw)) {
      if (KNOWN_KEYS.has(key) || !isCallSiteList(raw[key])) continue;
      buckets.push({
        key,
        label: bucketLabel(key),
        items: raw[key]
          .filter((u) => u && typeof u === "object")
          .map((u) => callSite(u, key)),
      });
    }
    const st = raw.stats && typeof raw.stats === "object" ? raw.stats : {};
    return {
      nodes,
      edges,
      out,
      in: inc,
      byFile,
      unresolved,
      buckets,
      stats: {
        nodes: internalCount,
        externals: nodes.size - internalCount,
        edges: edges.length,
        unresolved: unresolved.length,
        otherUnresolved: buckets.reduce((s, b) => s + b.items.length, 0),
        files: num(st.files_indexed) || byFile.size,
        callables: num(st.callables) || internalCount,
      },
    };
  }

  /** Every source span of a node: its own, or each member's for a group. */
  function spans(n) {
    if (!n || n.external) return [];
    if (n.kind === "recursive_group" && n.memberSpans.length) {
      return n.memberSpans;
    }
    return [{ file: n.file, startLine: n.startLine, endLine: n.endLine }];
  }

  function callers(model, id) {
    return model.in.get(id) || [];
  }

  function callees(model, id) {
    return model.out.get(id) || [];
  }

  function degree(model, id) {
    return callers(model, id).length + callees(model, id).length;
  }

  function rankNeighbour(model, n) {
    if (n.external) return 2;
    if (n.isTest) return 1;
    return 0;
  }

  function visible(n, opts, focusId) {
    if (n.id === focusId) return true;
    if (n.external && !opts.showExternal) return false;
    if (n.isTest && !opts.showTests) return false;
    return true;
  }

  /**
   * Pick the N-hop neighbourhood of `focusId`: callers up to `up` hops,
   * callees up to `down` hops. Each node keeps at most `fanout` neighbours
   * per direction unless its key is in `expanded`; the rest collapse into a
   * `more` stub. The whole selection stops at `maxNodes`.
   */
  function neighbourhood(model, focusId, options) {
    const opts = Object.assign(
      {
        up: 2,
        down: 2,
        fanout: 10,
        maxNodes: 160,
        showExternal: true,
        showTests: true,
        allEdges: false,
        externalDepth: 1,
        expanded: new Set(),
      },
      options || {},
    );
    const focus = model.nodes.get(focusId);
    if (!focus) return { ids: [], edges: [], more: [], hop: new Map() };
    const hop = new Map([[focusId, 0]]);
    const more = [];
    let truncated = false;
    const walk = (dir, limit) => {
      let frontier = [focusId];
      for (let depth = 1; depth <= limit && frontier.length; depth++) {
        const next = [];
        for (const id of frontier) {
          const list = dir < 0 ? callers(model, id) : callees(model, id);
          const cand = [];
          const seen = new Set();
          for (const e of list) {
            const other = dir < 0 ? e.from : e.to;
            if (seen.has(other)) continue;
            seen.add(other);
            const n = model.nodes.get(other);
            if (!n || !visible(n, opts, focusId)) continue;
            // Library leaves two hops out are noise; keep them next to
            // the focus only (unless externalDepth says otherwise).
            if (n.external && depth > opts.externalDepth) continue;
            cand.push(n);
          }
          cand.sort(
            (a, b) =>
              rankNeighbour(model, a) - rankNeighbour(model, b) ||
              degree(model, b.id) - degree(model, a.id) ||
              a.label.localeCompare(b.label),
          );
          const key = `${dir < 0 ? "up" : "down"}:${id}`;
          // Hops past the first get half the fan-out: they are context.
          const base = depth === 1 ? opts.fanout : Math.ceil(opts.fanout / 2);
          const cap = opts.expanded.has(key) ? Infinity : base;
          let hidden = 0;
          for (let i = 0; i < cand.length; i++) {
            const n = cand[i];
            if (hop.has(n.id)) continue;
            if (i >= cap || hop.size >= opts.maxNodes) {
              hidden++;
              if (hop.size >= opts.maxNodes) truncated = true;
              continue;
            }
            hop.set(n.id, dir * depth);
            if (!n.external) next.push(n.id);
          }
          if (hidden > 0) {
            more.push({
              id: `more:${key}`,
              key,
              parent: id,
              dir,
              count: hidden,
            });
          }
        }
        frontier = next;
      }
    };
    walk(-1, opts.up);
    walk(1, opts.down);
    // Path edges step exactly one hop outward from the focus (caller ->
    // ... -> focus -> ... -> callee). The rest (shortcuts, siblings) are
    // only drawn with `allEdges`, since they turn big views into hairballs.
    const edges = [];
    let hiddenEdges = 0;
    for (const id of hop.keys()) {
      for (const e of callees(model, id)) {
        if (!hop.has(e.to)) continue;
        if (opts.allEdges || hop.get(e.to) - hop.get(id) === 1) edges.push(e);
        else hiddenEdges++;
      }
    }
    return {
      ids: Array.from(hop.keys()),
      edges,
      more,
      hop,
      truncated,
      hiddenEdges,
    };
  }

  /** Every visible node, or `tooLarge` with the best entry points. */
  function wholeGraph(model, options) {
    const opts = Object.assign(
      { maxNodes: 400, showExternal: false, showTests: true },
      options || {},
    );
    const ids = [];
    for (const n of model.nodes.values()) {
      if (visible(n, opts, null)) ids.push(n.id);
    }
    if (ids.length > opts.maxNodes) {
      return { tooLarge: true, count: ids.length, hubs: hubs(model, 30) };
    }
    const set = new Set(ids);
    const edges = model.edges.filter((e) => set.has(e.from) && set.has(e.to));
    return {
      tooLarge: false,
      ids,
      edges,
      more: [],
      hop: new Map(),
      truncated: false,
      hiddenEdges: 0,
    };
  }

  function isChanged(n) {
    return n.changed || (Boolean(n.status) && n.status !== "unchanged");
  }

  /**
   * One file's callables: every callable declared in `file`, the calls
   * among them, and for each one a stub per direction counting its callers
   * and callees outside the file (only for changed callables when the model
   * says which ones changed). A stub whose key is in `expanded` is replaced
   * by the nodes it stands for. Long runs of sibling leaves (same callers
   * in the file, no callees in it) collapse into one `+N more` stub, changed
   * ones last to go, so a file of fifty helpers still fits the panel.
   * `layerOf` gives each id a column: callers have higher values.
   */
  function fileScope(model, file, options) {
    const opts = Object.assign(
      {
        leafCap: 6,
        outsideCap: 12,
        showExternal: true,
        showTests: true,
        expanded: new Set(),
      },
      options || {},
    );
    const inFile = new Map();
    for (const s of model.byFile.get(file) || []) inFile.set(s.node.id, s.node);
    for (const n of model.nodes.values()) {
      if (!n.external && n.status === "removed" && n.file === file) {
        inFile.set(n.id, n);
      }
    }
    for (const [id, n] of inFile) {
      if (n.isTest && !opts.showTests) inFile.delete(id);
    }
    const total = inFile.size;
    const changedIds = [];
    for (const n of inFile.values()) if (isChanged(n)) changedIds.push(n.id);

    // Calls inside the file.
    const inner = [];
    const kids = new Map();
    const parents = new Map();
    for (const id of inFile.keys()) {
      for (const e of callees(model, id)) {
        if (e.to === id || !inFile.has(e.to)) continue;
        inner.push(e);
        if (!kids.has(id)) kids.set(id, new Set());
        if (!parents.has(e.to)) parents.set(e.to, new Set());
        kids.get(id).add(e.to);
        parents.get(e.to).add(id);
      }
    }
    // Column: the longest chain of in-file calls below a node.
    const height = new Map();
    const visiting = new Set();
    const h = (id) => {
      if (height.has(id)) return height.get(id);
      if (visiting.has(id)) return 0;
      visiting.add(id);
      let best = 0;
      for (const k of kids.get(id) || []) best = Math.max(best, h(k) + 1);
      visiting.delete(id);
      height.set(id, best);
      return best;
    };
    for (const id of inFile.keys()) h(id);

    const more = [];
    const layerOf = new Map();
    const shown = new Set(inFile.keys());
    // Sibling leaves beyond the cap.
    const runs = new Map();
    for (const [id] of inFile) {
      if (kids.has(id)) continue;
      const key = Array.from(parents.get(id) || [])
        .sort()
        .join("\n");
      if (!runs.has(key)) runs.set(key, []);
      runs.get(key).push(inFile.get(id));
    }
    // Callables that call nothing and are called by nothing in the file,
    // and did not change, are one chip while something else did change.
    const alone = (runs.get("") || []).filter((n) => !isChanged(n));
    if (
      changedIds.length &&
      alone.length >= 2 &&
      !opts.expanded.has("unchanged")
    ) {
      for (const n of alone) shown.delete(n.id);
      runs.set(
        "",
        runs.get("").filter((n) => isChanged(n)),
      );
      more.push({
        id: "more:unchanged",
        key: "unchanged",
        parent: null,
        parents: [],
        dir: 1,
        count: alone.length,
        label: `+${alone.length} unchanged`,
        layer: 0,
      });
    }
    for (const [key, list] of runs) {
      const stubKey = `leaves:${key}`;
      if (list.length <= opts.leafCap + 1 || opts.expanded.has(stubKey)) {
        continue;
      }
      list.sort(
        (a, b) =>
          Number(isChanged(b)) - Number(isChanged(a)) ||
          a.startLine - b.startLine ||
          a.label.localeCompare(b.label),
      );
      const keep = Math.max(opts.leafCap, list.filter(isChanged).length);
      const hidden = list.slice(keep);
      if (hidden.length < 2) continue;
      for (const n of hidden) shown.delete(n.id);
      const id = `more:${stubKey}`;
      more.push({
        id,
        key: stubKey,
        parent: null,
        parents: key ? key.split("\n") : [],
        dir: 1,
        count: hidden.length,
        label: `+${hidden.length} more`,
        layer: 0,
      });
    }
    for (const id of shown) layerOf.set(id, height.get(id));

    // Callers and callees outside the file.
    const edges = inner.filter((e) => shown.has(e.from) && shown.has(e.to));
    const stubFor = changedIds.length ? new Set(changedIds) : shown;
    const outside = new Map(); // id -> layer
    for (const id of shown) {
      if (!stubFor.has(id)) continue;
      for (const dir of [-1, 1]) {
        const list = dir < 0 ? callers(model, id) : callees(model, id);
        const seen = new Map();
        for (const e of list) {
          const other = dir < 0 ? e.from : e.to;
          if (other === id || inFile.has(other) || seen.has(other)) continue;
          const n = model.nodes.get(other);
          if (!n || !visible(n, opts, null)) continue;
          seen.set(other, e);
        }
        if (!seen.size) continue;
        const key = `${dir < 0 ? "up" : "down"}:${id}`;
        const layer = height.get(id) - dir;
        let rest = seen.size;
        if (opts.expanded.has(key)) {
          const ranked = Array.from(seen.keys())
            .map((o) => model.nodes.get(o))
            .sort(
              (a, b) =>
                rankNeighbour(model, a) - rankNeighbour(model, b) ||
                a.label.localeCompare(b.label),
            )
            .slice(0, opts.outsideCap);
          for (const n of ranked) {
            const cur = outside.get(n.id);
            outside.set(
              n.id,
              cur === undefined
                ? layer
                : dir < 0
                  ? Math.max(cur, layer)
                  : Math.min(cur, layer),
            );
            edges.push(seen.get(n.id));
          }
          rest -= ranked.length;
        }
        if (rest > 0) {
          const word = dir < 0 ? "caller" : "callee";
          more.push({
            id: `more:${key}`,
            key,
            parent: id,
            parents: [id],
            dir,
            count: rest,
            label: `+${rest} ${word}${rest === 1 ? "" : "s"}`,
            layer,
          });
        }
      }
    }
    for (const [id, layer] of outside) layerOf.set(id, layer);
    for (const mo of more) layerOf.set(mo.id, mo.layer);
    return {
      file,
      ids: Array.from(shown).concat(Array.from(outside.keys())),
      edges,
      more,
      hop: new Map(),
      layerOf,
      inFile: new Set(inFile.keys()),
      total,
      changed: changedIds.length,
      truncated: false,
      hiddenEdges: 0,
    };
  }

  /** Workspace callables ranked by how many calls pass through them. */
  function hubs(model, limit) {
    const list = [];
    for (const n of model.nodes.values()) {
      if (n.external || n.isTest) continue;
      const i = callers(model, n.id).length;
      const o = callees(model, n.id).filter(
        (e) => !model.nodes.get(e.to).external,
      ).length;
      list.push({ id: n.id, score: Math.min(i, 50) * (o + 1), i, o });
    }
    list.sort((a, b) => b.score - a.score || a.id.localeCompare(b.id));
    return list.slice(0, limit);
  }

  /** Innermost node whose line span contains `line` (1-based) in `file`. */
  function nodeAt(model, file, line) {
    const list = model.byFile.get(file);
    if (!list) return null;
    let best = null;
    for (const s of list) {
      if (s.startLine > line) break;
      if (line > s.endLine) continue;
      const span = s.endLine - s.startLine;
      const bestSpan = best ? best.endLine - best.startLine : Infinity;
      if (span < bestSpan) best = s;
    }
    return best ? best.node : null;
  }

  /** Ranked search over labels and files. */
  function search(model, query, limit) {
    const q = query.trim().toLowerCase();
    if (!q) return [];
    const scored = [];
    for (const n of model.nodes.values()) {
      const name = n.name.toLowerCase();
      const label = n.label.toLowerCase();
      let score = -1;
      if (name === q || label === q) score = 0;
      else if (name.startsWith(q)) score = 1;
      else if (label.startsWith(q)) score = 2;
      else if (label.includes(q)) score = 3;
      else if (n.file.toLowerCase().includes(q)) score = 4;
      if (score < 0) continue;
      if (n.external) score += 5;
      else if (n.isTest) score += 0.5;
      scored.push({ n, score });
    }
    scored.sort(
      (a, b) =>
        a.score - b.score ||
        a.n.label.length - b.n.label.length ||
        a.n.label.localeCompare(b.n.label),
    );
    return scored.slice(0, limit || 50).map((s) => s.n);
  }

  /** Unresolved call sites inside a node's span(s), innermost owner only. */
  function unresolvedIn(model, node, list) {
    const sp = spans(node);
    if (!sp.length) return [];
    return (list || model.unresolved).filter((u) =>
      sp.some(
        (s) =>
          u.file === s.file &&
          u.line >= s.startLine &&
          u.line <= s.endLine &&
          nodeAt(model, u.file, u.line) === node,
      ),
    );
  }

  function location(n) {
    if (n.external) return n.origin || n.extKind;
    return `${baseName(n.file)}:${n.startLine}`;
  }

  return {
    buildModel,
    neighbourhood,
    wholeGraph,
    fileScope,
    isChanged,
    initializerWords,
    hubs,
    nodeAt,
    search,
    callers,
    callees,
    unresolvedIn,
    location,
    baseName,
    splitQualified,
    spans,
  };
});
