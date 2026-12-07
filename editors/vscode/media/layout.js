// Layered left-to-right layout (callers left, callees right) keyed by
// `topo_layer`. Pure: shared by the webview (global `UhLayout`) and tests.
((root, factory) => {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    root.UhLayout = factory();
  }
})(typeof self !== "undefined" ? self : this, () => {
  const DEFAULTS = {
    colGap: 84,
    nodeGap: 12,
    dummyGap: 8,
    padding: 32,
    sweeps: 8,
    relax: 6,
  };

  /**
   * @param {{nodes: {id: string, layer: number, w: number, h: number,
   *   rank?: number}[], edges: {key: string, from: string, to: string}[]}} g
   * @returns {{nodes: Map<string, {x: number, y: number, w: number,
   *   h: number, col: number}>, edges: {key: string, from: string,
   *   to: string, points: {x: number, y: number}[], back: boolean}[],
   *   width: number, height: number, columns: number}}
   */
  function layout(g, options) {
    const o = Object.assign({}, DEFAULTS, options || {});
    const layers = Array.from(new Set(g.nodes.map((n) => n.layer))).sort(
      (a, b) => b - a,
    );
    const colOf = new Map(layers.map((l, i) => [l, i]));
    const columns = layers.map(() => []);
    const verts = new Map();
    g.nodes.forEach((n, i) => {
      const v = {
        id: n.id,
        dummy: false,
        col: colOf.get(n.layer),
        w: n.w,
        h: n.h,
        rank: n.rank === undefined ? i : n.rank,
        left: [],
        right: [],
        y: 0,
      };
      verts.set(n.id, v);
      columns[v.col].push(v);
    });
    for (const col of columns) col.sort((a, b) => a.rank - b.rank);

    const chains = [];
    let dummyId = 0;
    for (const e of g.edges) {
      const a = verts.get(e.from);
      const b = verts.get(e.to);
      if (!a || !b) continue;
      let src = a;
      let dst = b;
      const back = a.col > b.col;
      if (back) {
        src = b;
        dst = a;
      }
      const chain = [src];
      if (src.col === dst.col) {
        chains.push({ e, chain: [a, b], back: false, same: true });
        continue;
      }
      for (let c = src.col + 1; c < dst.col; c++) {
        const d = {
          id: `\u0000d${dummyId++}`,
          dummy: true,
          col: c,
          w: 0,
          h: 0,
          rank: src.rank,
          left: [],
          right: [],
          y: 0,
        };
        columns[c].push(d);
        chain.push(d);
      }
      chain.push(dst);
      for (let i = 0; i + 1 < chain.length; i++) {
        chain[i].right.push(chain[i + 1]);
        chain[i + 1].left.push(chain[i]);
      }
      chains.push({ e, chain, back, same: false });
    }

    order(columns, o.sweeps);
    place(columns, o);

    // x coordinates: one column width per layer.
    let x = o.padding;
    const colX = [];
    for (const col of columns) {
      colX.push(x);
      const w = col.reduce((m, v) => Math.max(m, v.w), 0);
      x += (w || 24) + o.colGap;
    }
    const width = x - o.colGap + o.padding;
    let minY = Infinity;
    let maxY = -Infinity;
    for (const col of columns) {
      for (const v of col) {
        minY = Math.min(minY, v.y);
        maxY = Math.max(maxY, v.y + v.h);
      }
    }
    if (!Number.isFinite(minY)) {
      minY = 0;
      maxY = 0;
    }
    const shift = o.padding - minY;
    const nodes = new Map();
    columns.forEach((col, ci) => {
      for (const v of col) {
        v.x = colX[ci];
        v.y += shift;
        if (!v.dummy) {
          nodes.set(v.id, { x: v.x, y: v.y, w: v.w, h: v.h, col: ci });
        }
      }
    });

    const edges = chains.map(({ e, chain, back, same }) => {
      const pts = [];
      if (same) {
        const a = chain[0];
        const b = chain[1];
        pts.push({ x: a.x + a.w, y: a.y + a.h / 2 });
        pts.push({ x: b.x + b.w, y: b.y + b.h / 2 });
      } else {
        const first = chain[0];
        const last = chain[chain.length - 1];
        pts.push({ x: first.x + first.w, y: first.y + first.h / 2 });
        for (let i = 1; i < chain.length - 1; i++) {
          const d = chain[i];
          const colW = columnWidth(columns[d.col]);
          pts.push({ x: d.x, y: d.y });
          pts.push({ x: d.x + colW, y: d.y });
        }
        pts.push({ x: last.x, y: last.y + last.h / 2 });
        if (back) pts.reverse();
      }
      return { key: e.key, from: e.from, to: e.to, points: pts, back, same };
    });
    return {
      nodes,
      edges,
      width,
      height: maxY - minY + 2 * o.padding,
      columns: columns.length,
    };
  }

  function columnWidth(col) {
    return col.reduce((m, v) => Math.max(m, v.w), 0);
  }

  function bary(v, side) {
    const ns = side < 0 ? v.left : v.right;
    if (!ns.length) return -1;
    let s = 0;
    for (const n of ns) s += n.pos;
    return s / ns.length;
  }

  function crossings(columns) {
    let total = 0;
    for (let c = 0; c + 1 < columns.length; c++) {
      const segs = [];
      for (const v of columns[c]) {
        for (const w of v.right) segs.push([v.pos, w.pos]);
      }
      segs.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      for (let i = 0; i < segs.length; i++) {
        for (let j = i + 1; j < segs.length; j++) {
          if (segs[j][0] > segs[i][0] && segs[j][1] < segs[i][1]) total++;
        }
      }
    }
    return total;
  }

  function index(columns) {
    for (const col of columns) {
      col.forEach((v, i) => {
        v.pos = i;
      });
    }
  }

  function order(columns, sweeps) {
    index(columns);
    let best = columns.map((c) => c.slice());
    let bestX = crossings(columns);
    for (let s = 0; s < sweeps && bestX > 0; s++) {
      const down = s % 2 === 0;
      const range = down
        ? columns.map((_, i) => i).slice(1)
        : columns
            .map((_, i) => i)
            .reverse()
            .slice(1);
      for (const c of range) {
        const col = columns[c];
        const keyed = col.map((v) => {
          const b = bary(v, down ? -1 : 1);
          return { v, b: b < 0 ? v.pos : b };
        });
        keyed.sort((a, b) => a.b - b.b || a.v.pos - b.v.pos);
        columns[c] = keyed.map((k) => k.v);
        columns[c].forEach((v, i) => {
          v.pos = i;
        });
      }
      const x = crossings(columns);
      if (x < bestX) {
        bestX = x;
        best = columns.map((c) => c.slice());
      }
    }
    for (let c = 0; c < columns.length; c++) columns[c] = best[c];
    index(columns);
  }

  function gap(a, b, o) {
    return a.dummy || b.dummy ? o.dummyGap : o.nodeGap;
  }

  function centre(v) {
    return v.y + v.h / 2;
  }

  function place(columns, o) {
    // Stack each column, then pull nodes toward the mean centre of their
    // neighbours while keeping order and minimum gaps.
    let tallest = 0;
    const heights = columns.map((col) => {
      let h = 0;
      col.forEach((v, i) => {
        if (i) h += gap(col[i - 1], v, o);
        h += v.h;
      });
      tallest = Math.max(tallest, h);
      return h;
    });
    columns.forEach((col, ci) => {
      let y = (tallest - heights[ci]) / 2;
      col.forEach((v, i) => {
        if (i) y += gap(col[i - 1], v, o);
        v.y = y;
        y += v.h;
      });
    });
    for (let it = 0; it < o.relax; it++) {
      const forward = it % 2 === 0;
      const idx = columns.map((_, i) => i);
      if (!forward) idx.reverse();
      for (const ci of idx) {
        const col = columns[ci];
        const want = col.map((v) => {
          const ns = v.left.concat(v.right);
          if (!ns.length) return v.y;
          let s = 0;
          for (const n of ns) s += centre(n);
          return s / ns.length - v.h / 2;
        });
        settle(col, want, o);
      }
    }
  }

  function settle(col, want, o) {
    const n = col.length;
    if (!n) return;
    const y = want.slice();
    for (let i = 1; i < n; i++) {
      const min = y[i - 1] + col[i - 1].h + gap(col[i - 1], col[i], o);
      if (y[i] < min) y[i] = min;
    }
    for (let i = n - 2; i >= 0; i--) {
      const max = y[i + 1] - col[i].h - gap(col[i], col[i + 1], o);
      if (y[i] > max) y[i] = max;
    }
    // Upward pulls may now overlap at the top; a final forward pass
    // restores the gaps without moving nodes up again.
    for (let i = 1; i < n; i++) {
      const min = y[i - 1] + col[i - 1].h + gap(col[i - 1], col[i], o);
      if (y[i] < min) y[i] = min;
    }
    for (let i = 0; i < n; i++) col[i].y = y[i];
  }

  /** SVG path through layout points with horizontal tangents. */
  function edgePath(points) {
    if (points.length < 2) return "";
    const f = (v) => Math.round(v * 10) / 10;
    let d = `M${f(points[0].x)},${f(points[0].y)}`;
    for (let i = 1; i < points.length; i++) {
      const p = points[i - 1];
      const q = points[i];
      if (Math.abs(q.y - p.y) < 0.5) {
        d += ` L${f(q.x)},${f(q.y)}`;
        continue;
      }
      const dx = Math.max(Math.abs(q.x - p.x) / 2, 24);
      d += ` C${f(p.x + dx)},${f(p.y)} ${f(q.x - dx)},${f(q.y)}`;
      d += ` ${f(q.x)},${f(q.y)}`;
    }
    return d;
  }

  /** Loop drawn on the right of two nodes in the same column. */
  function sameColumnPath(points) {
    const [a, b] = points;
    const bulge = 36 + Math.min(Math.abs(b.y - a.y) / 6, 40);
    const r = (v) => Math.round(v * 10) / 10;
    return (
      `M${r(a.x)},${r(a.y)} C${r(a.x + bulge)},${r(a.y)} ` +
      `${r(b.x + bulge)},${r(b.y)} ${r(b.x)},${r(b.y)}`
    );
  }

  /** Weakly connected components, as arrays of node ids. */
  function components(g) {
    const parent = new Map(g.nodes.map((n) => [n.id, n.id]));
    const find = (x) => {
      while (parent.get(x) !== x) {
        parent.set(x, parent.get(parent.get(x)));
        x = parent.get(x);
      }
      return x;
    };
    for (const e of g.edges) {
      if (!parent.has(e.from) || !parent.has(e.to)) continue;
      const a = find(e.from);
      const b = find(e.to);
      if (a !== b) parent.set(a, b);
    }
    const groups = new Map();
    for (const n of g.nodes) {
      const r = find(n.id);
      if (!groups.has(r)) groups.set(r, []);
      groups.get(r).push(n.id);
    }
    return Array.from(groups.values());
  }

  /**
   * Lays out each connected component on its own and packs them in rows
   * (largest first) towards the given width/height `aspect`. A polyglot
   * workspace is many unrelated call graphs; one shared set of columns
   * would interleave them all.
   */
  function layoutPacked(g, options, aspect) {
    const comps = components(g);
    if (comps.length < 2) return layout(g, options);
    const parts = comps.map((ids) => {
      const set = new Set(ids);
      const lay = layout(
        {
          nodes: g.nodes.filter((n) => set.has(n.id)),
          edges: g.edges.filter((e) => set.has(e.from) && set.has(e.to)),
        },
        options,
      );
      return { lay, ids };
    });
    // Largest first; or, with `byRank`, in the order of each part's
    // best-ranked node (a file graph puts what changed first).
    if (options && options.byRank) {
      const rank = new Map(
        g.nodes.map((n, i) => [n.id, n.rank === undefined ? i : n.rank]),
      );
      for (const p of parts) {
        p.rank = Math.min(...p.ids.map((id) => rank.get(id)));
      }
    }
    parts.sort(
      (a, b) =>
        (a.rank || 0) - (b.rank || 0) ||
        b.ids.length - a.ids.length ||
        b.lay.height - a.lay.height ||
        a.ids[0].localeCompare(b.ids[0]),
    );
    let area = 0;
    let widest = 0;
    for (const p of parts) {
      area += p.lay.width * p.lay.height;
      widest = Math.max(widest, p.lay.width);
    }
    // Rows as wide as the caller says (`targetWidth`: a panel to fill), or
    // wide enough for the whole drawing to have the given aspect ratio.
    const target = Math.max(
      widest,
      (options && options.targetWidth) || Math.sqrt(area * (aspect || 1.5)),
    );
    let x = 0;
    let y = 0;
    let rowH = 0;
    let width = 0;
    const nodes = new Map();
    const edges = [];
    parts.forEach((p, i) => {
      if (x > 0 && x + p.lay.width > target) {
        x = 0;
        y += rowH;
        rowH = 0;
      }
      for (const [id, b] of p.lay.nodes) {
        nodes.set(id, {
          x: b.x + x,
          y: b.y + y,
          w: b.w,
          h: b.h,
          col: `${i}:${b.col}`,
        });
      }
      for (const e of p.lay.edges) {
        edges.push(
          Object.assign({}, e, {
            points: e.points.map((q) => ({ x: q.x + x, y: q.y + y })),
          }),
        );
      }
      x += p.lay.width;
      width = Math.max(width, x);
      rowH = Math.max(rowH, p.lay.height);
    });
    return {
      nodes,
      edges,
      width,
      height: y + rowH,
      columns: parts.reduce((s, p) => s + p.lay.columns, 0),
      parts: parts.length,
    };
  }

  return { layout, layoutPacked, components, edgePath, sameColumnPath };
});
