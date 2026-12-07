// Runs inside headless Chrome after media/main.js (see browser-test.js).
// Drives the real webview through its message protocol and DOM, then writes
// a JSON report into <pre id="uh-test-result">.
(() => {
  const results = [];
  const check = (name, ok, info) =>
    results.push({
      name,
      ok: Boolean(ok),
      info: info === undefined ? "" : info,
    });
  const sent = window.__uhSent;
  const post = (msg) => window.postMessage(msg, "*");
  const tick = () => new Promise((r) => setTimeout(r, 30));
  const $ = (s) => document.querySelector(s);
  const $$ = (s) => Array.from(document.querySelectorAll(s));

  function boxes() {
    return $$("#nodes .node").map((g) => {
      const m = /translate\(([-\d.]+),([-\d.]+)\)/.exec(
        g.getAttribute("transform"),
      );
      const r = g.querySelector("rect.box");
      return {
        g,
        x: Number(m[1]),
        y: Number(m[2]),
        w: Number(r.getAttribute("width")),
        h: Number(r.getAttribute("height")),
      };
    });
  }

  function layoutChecks(label) {
    const bs = boxes();
    let overlaps = 0;
    for (let i = 0; i < bs.length; i++) {
      for (let j = i + 1; j < bs.length; j++) {
        const a = bs[i];
        const b = bs[j];
        if (
          a.x < b.x + b.w &&
          b.x < a.x + a.w &&
          a.y < b.y + b.h &&
          b.y < a.y + a.h
        ) {
          overlaps++;
        }
      }
    }
    check(`${label}: no overlapping nodes`, overlaps === 0, overlaps);
    let clipped = [];
    for (const b of bs) {
      for (const t of b.g.querySelectorAll("text")) {
        if (t.classList.contains("badge-t")) continue;
        const x = Number(t.getAttribute("x"));
        const anchorMid = getComputedStyle(t).textAnchor === "middle";
        const len = t.getComputedTextLength();
        const right = anchorMid ? x + len / 2 : x + len;
        if (right > b.w - 4)
          clipped.push(`${t.textContent} ${right.toFixed(0)}>${b.w}`);
      }
    }
    check(
      `${label}: no text overflows its node`,
      clipped.length === 0,
      clipped.join("; "),
    );
    // Labels must not run into the badge either.
    clipped = [];
    for (const b of bs) {
      const badge = b.g.querySelector("rect.badge");
      const loc = b.g.querySelector("text.loc");
      if (!badge || !loc) continue;
      const right = Number(loc.getAttribute("x")) + loc.getComputedTextLength();
      if (right > Number(badge.getAttribute("x")) - 2)
        clipped.push(loc.textContent);
    }
    check(
      `${label}: location text clears badge`,
      clipped.length === 0,
      clipped.join("; "),
    );
    return bs.length;
  }

  async function run() {
    for (let i = 0; i < 50 && !sent.some((m) => m.type === "ready"); i++)
      await tick();
    check(
      "webview posts ready",
      sent.some((m) => m.type === "ready"),
    );

    const fixture = window.UH_TEST_FIXTURE;
    const run = "app/svc.go::svc.Service.Run";
    post({
      type: "graph",
      graph: fixture,
      root: "/repo",
      focusId: run,
      options: { up: 2, down: 2 },
    });
    await tick();
    const n = layoutChecks("fixture focus");
    check("fixture focus draws the neighbourhood", n === 8, n);
    check("focus node is marked", $(`#nodes .node.focus`)?.dataset.id === run);
    check(
      "details show the focus",
      /svc\.Service\.Run/.test($("#details").textContent),
    );
    check(
      "crumbs show counts",
      /8 shown/.test($("#crumbs").textContent),
      $("#crumbs").textContent,
    );
    check(
      "edges drawn with arrow markers",
      $$("#edges path.edge").every((p) =>
        /url\(#m-/.test(p.getAttribute("marker-end")),
      ),
    );
    check("possible edge styled", $$("#edges path.edge.possible").length === 1);
    check(
      "override edge styled",
      $$("#edges path.edge.d-override").length === 1,
    );

    check(
      "legend lists function references",
      /fn ref/.test($("#legend").textContent),
      $("#legend").textContent,
    );
    const sccG = $$("#nodes .node").find(
      (g) => g.dataset.id === "scc::app/rec.go::ping",
    );
    sccG.dispatchEvent(new MouseEvent("click", { bubbles: true }));
    await tick();
    const spans = $$("#details a.member-span").map((a) => a.textContent);
    check(
      "recursive group details link each member span",
      spans.length === 2 && /pong rec\.go:22/.test(spans[1]),
      JSON.stringify(spans),
    );

    const theme = getComputedStyle($("#nodes .node:not(.focus) rect.box")).fill;
    check(
      "node fill comes from theme variables",
      theme === "rgb(37, 37, 38)",
      theme,
    );

    // Click reveals in editor; double-click refocuses.
    const helper = $$("#nodes .node").find(
      (g) => g.dataset.id === "app/svc.go::svc.helper",
    );
    helper.dispatchEvent(new MouseEvent("click", { bubbles: true }));
    const open = sent.filter((m) => m.type === "open").pop();
    check(
      "click posts open at start_line",
      open && open.file === "app/svc.go" && open.line === 14,
      JSON.stringify(open),
    );
    const edgeHit = $("#edges .edge-hit");
    edgeHit.dispatchEvent(new MouseEvent("click", { bubbles: true }));
    const callSite = sent.filter((m) => m.type === "open").pop();
    check(
      "edge click posts open at call line",
      callSite && callSite !== open && callSite.line > 0,
      JSON.stringify(callSite),
    );

    // Keyboard: select focus, ArrowRight goes to a callee, Enter opens.
    const focusG = $(`#nodes .node.focus`);
    focusG.focus();
    await tick();
    $("#stage").dispatchEvent(
      new KeyboardEvent("keydown", { key: "ArrowRight", bubbles: true }),
    );
    await tick();
    const selected = $("#nodes .node.selected");
    check(
      "ArrowRight selects a callee",
      selected && selected.dataset.id !== run,
      selected?.dataset.id,
    );
    check(
      "keyboard selection moves DOM focus",
      document.activeElement === selected,
    );
    $("#stage").dispatchEvent(
      new KeyboardEvent("keydown", { key: "f", bubbles: true }),
    );
    await tick();
    const fc = sent.filter((m) => m.type === "focusChanged").pop();
    check(
      "F refocuses and notifies host",
      fc && fc.id === selected.dataset.id,
      JSON.stringify(fc),
    );

    // Depth stepper.
    post({ type: "focus", id: run });
    await tick();
    $("#down-dec").click();
    await tick();
    const ids = boxes().map((b) => b.g.dataset.id);
    check(
      "callee depth 1 hides 2-hop callee",
      !ids.includes("app/sql.go::svc.SqlStore.Load"),
      ids.join(","),
    );
    $("#down-inc").click();
    await tick();

    // Search.
    const input = $("#search");
    input.value = "sqlstore";
    input.dispatchEvent(new Event("input"));
    check("search lists matches", $$("#results .result").length >= 1);
    input.dispatchEvent(new KeyboardEvent("keydown", { key: "Enter" }));
    await tick();
    check(
      "Enter focuses the top match",
      $(`#nodes .node.focus`)?.dataset.id === "app/sql.go::svc.SqlStore.Load",
    );

    // Host cursor highlight.
    post({ type: "cursor", id: "app/sql.go::svc.SqlStore.Load" });
    await tick();
    check("cursor message highlights node", $("#nodes .node.cursor") !== null);

    // All mode on a small graph.
    $("#mode-all").click();
    await tick();
    const all = layoutChecks("fixture all");
    check("All mode draws every callable, no boundaries", all === 7, all);

    // Big synthetic graph: All refuses, focus stays bounded.
    const big = { nodes: [], edges: [], external_boundaries: [] };
    const N = 4000;
    for (let i = 0; i < N; i++) {
      big.nodes.push({
        id: `src/m${i % 40}.rs::Type${i % 97}.method_${i}`,
        kind: "callable",
        name: `method_${i}`,
        qualified_name: `src/m${i % 40}.rs::Type${i % 97}.method_${i}`,
        file: `src/m${i % 40}.rs`,
        start_line: i,
        end_line: i + 3,
        topo_layer: Math.floor(i / 200),
      });
    }
    let seed = 7;
    const rnd = () => {
      seed = (seed * 16807) % 2147483647;
      return seed / 2147483647;
    };
    for (let i = 0; i < 40000; i++) {
      const a = Math.floor(rnd() * N);
      const b = Math.floor(rnd() * N);
      if (Math.floor(a / 200) > Math.floor(b / 200)) {
        big.edges.push({
          from: big.nodes[a].id,
          to: big.nodes[b].id,
          dispatch: "direct",
          call_lines: [a],
        });
      }
    }
    let t = performance.now();
    post({
      type: "graph",
      graph: big,
      root: "/big",
      options: { up: 2, down: 2 },
    });
    await tick();
    check(
      "big graph in All mode shows the picker",
      !$("#message").hidden && $$(".hub").length > 0,
    );
    $$(".hub")[0].click();
    const t2 = performance.now();
    await tick();
    const bigCount = layoutChecks("big focus");
    const renderMs = performance.now() - t2;
    check(
      "big focus view is bounded",
      bigCount > 10 && bigCount <= 161 + 40,
      bigCount,
    );
    check(
      "big focus renders quickly",
      renderMs < 1500,
      `${renderMs.toFixed(0)} ms`,
    );
    check(
      "big graph collapses extra neighbours",
      $$("#nodes .node.more").length > 0,
    );
    t = performance.now() - t;
    results.push({
      name: "timing",
      ok: true,
      info: `big graph load+focus ${t.toFixed(0)} ms, focus render ${renderMs.toFixed(0)} ms, ${bigCount} nodes, ${big.edges.length} edges in graph`,
    });

    // Every draw is reported to the host with what it drew.
    const rendered = sent.filter((m) => m.type === "rendered");
    const lastGraph = rendered.filter((m) => m.view === "graph").pop();
    check(
      "rendered messages report drawn counts and CSS",
      lastGraph &&
        lastGraph.nodes + lastGraph.more === bigCount &&
        lastGraph.cssLoaded === true,
      JSON.stringify(lastGraph),
    );

    // Gaps view, with a bucket and a field this version has never seen.
    const withBucket = Object.assign({}, fixture, {
      unresolved_opaque_values: [
        {
          file: "app/svc.go",
          line: 12,
          expression: "c.Do()",
          reason: "call on an opaque third-party value",
        },
      ],
      some_future_field: { anything: true },
    });
    post({ type: "graph", graph: withBucket, root: "/repo", options: {} });
    await tick();
    post({ type: "view", mode: "gaps" });
    await tick();
    const gaps = sent.filter((m) => m.type === "rendered").pop();
    check(
      "gaps view renders",
      gaps && gaps.view === "gaps" && gaps.rows > 0,
      JSON.stringify(gaps),
    );
    check(
      "unknown unresolved bucket listed",
      /Unresolved opaque values · 1/.test($("#message").textContent),
      $("#message").textContent.slice(0, 200),
    );
    const firstGroup = $(".gap");
    firstGroup.open = true;
    firstGroup.dispatchEvent(new Event("toggle"));
    await tick();
    check("gap group lists call sites", $$(".gap-row").length > 0);

    // A 60-member recursive group with many callers and callees: the
    // details strip stays a strip, the legend never covers a node and the
    // fit keeps every node in view.
    {
      const N = 60;
      const f = "big/types.rs";
      const mem = (i) => `${f}::resolve_qualified_path_segment_variant_${i}`;
      const members = Array.from({ length: N }, (_, i) => mem(i));
      const gid = `scc::${mem(0)}`;
      const nodes = [
        {
          id: gid,
          kind: "recursive_group",
          name: `recursive(${N})`,
          file: f,
          start_line: 1,
          end_line: 9000,
          members,
          member_spans: members.map((id, i) => ({
            id,
            kind: "callable",
            file: f,
            start_line: 1 + i * 100,
            end_line: 90 + i * 100,
          })),
        },
      ];
      const edges = [];
      for (let i = 0; i < 30; i++) {
        const c = `big/calls.rs::emit_caller_number_${i}`;
        const d = `big/lib.rs::callee_number_${i}`;
        nodes.push({
          id: c,
          name: `emit_caller_number_${i}`,
          file: "big/calls.rs",
          start_line: i * 10 + 1,
          end_line: i * 10 + 5,
        });
        nodes.push({
          id: d,
          name: `callee_number_${i}`,
          file: "big/lib.rs",
          start_line: i * 10 + 1,
          end_line: i * 10 + 5,
        });
        edges.push({
          from: c,
          to: gid,
          dispatch: "direct",
          call_lines: [i * 10 + 2],
        });
        edges.push({ from: gid, to: d, dispatch: "direct", call_lines: [3] });
      }
      post({
        type: "graph",
        graph: { nodes, edges },
        root: "/repo",
        options: { up: 1, down: 2, maxNodes: 160, fanout: 40 },
      });
      await tick();
      post({ type: "focus", id: gid });
      await tick();
      const frame = () => new Promise((r) => setTimeout(r, 60));
      await frame();
      const stage = $("#stage").getBoundingClientRect();
      const legend = $("#legend").getBoundingClientRect();
      const det = $("#details").getBoundingClientRect();
      const H = window.innerHeight;
      check(
        "60-member group: canvas keeps at least 55% of the panel",
        stage.height >= 0.55 * H,
        `canvas ${Math.round(stage.height)} of ${H} px, details ${Math.round(det.height)} px`,
      );
      const rects = $$("#nodes .node rect.box").map((r) =>
        r.getBoundingClientRect(),
      );
      const hit = (a, b) =>
        a.left < b.right &&
        b.left < a.right &&
        a.top < b.bottom &&
        b.top < a.bottom;
      check(
        "60-member group: no node intersects the legend",
        rects.length > 20 &&
          legend.height > 0 &&
          !rects.some((r) => hit(r, legend)),
        `${rects.length} nodes, legend ${Math.round(legend.top)}-${Math.round(legend.bottom)}`,
      );
      const out = rects.filter(
        (r) =>
          r.left < stage.left - 0.5 ||
          r.right > stage.right + 0.5 ||
          r.top < stage.top - 0.5 ||
          r.bottom > stage.bottom + 0.5,
      ).length;
      check(
        "60-member group: fit keeps every node inside the canvas",
        out === 0,
        `${out} outside`,
      );
      const chips = () => $$("#details .d-members .member-span").length;
      check(
        "60-member group: first 12 members, then +N more",
        chips() === 12 &&
          /\+48 more/.test(($("#details .more-btn") || {}).textContent || ""),
        chips(),
      );
      const filter = $("#details .member-filter");
      filter.value = "variant_5";
      filter.dispatchEvent(new Event("input"));
      check("60-member group: member filter", chips() === 11, chips()); // 5, 50..59
      filter.value = "";
      filter.dispatchEvent(new Event("input"));
      $("#details .more-btn").click();
      check("60-member group: +N more expands", chips() === N, chips());
      const cur = $("#crumbs .crumb.current");
      const stats = $("#crumbs .crumb-stats");
      check(
        "long group title truncates before the stats, with a tooltip",
        cur.getBoundingClientRect().right <=
          stats.getBoundingClientRect().left + 0.5 &&
          cur.scrollWidth > cur.clientWidth &&
          cur.title.length > 100,
        `${Math.round(cur.getBoundingClientRect().right)} vs ${Math.round(stats.getBoundingClientRect().left)}`,
      );
      const before = stage.height;
      $("#details-toggle").click();
      await frame();
      const grown = $("#stage").getBoundingClientRect().height;
      check(
        "details strip collapses to its bar and the canvas grows",
        $("#details").classList.contains("collapsed") && grown > before + 40,
        `${Math.round(before)} -> ${Math.round(grown)}`,
      );
      const outAfter = $$("#nodes .node rect.box")
        .map((r) => r.getBoundingClientRect())
        .filter(
          (r) => r.bottom > $("#stage").getBoundingClientRect().bottom + 0.5,
        ).length;
      check("canvas refits when the strip collapses", outAfter === 0, outAfter);
      $("#details-toggle").click();
      await frame();
    }

    check(
      "no webview errors reported",
      !sent.some((m) => m.type === "webviewError"),
      JSON.stringify(sent.filter((m) => m.type === "webviewError")),
    );

    // Error state.
    post({ type: "error", text: "uh graph exited with code 2" });
    await tick();
    check(
      "error message shown",
      /exited with code 2/.test($("#message").textContent),
    );

    const pre = document.createElement("pre");
    pre.id = "uh-test-result";
    pre.textContent = JSON.stringify(results);
    document.body.appendChild(pre);
  }
  run().catch((err) => {
    const pre = document.createElement("pre");
    pre.id = "uh-test-result";
    pre.textContent = JSON.stringify(
      results.concat([
        { name: "exception", ok: false, info: String(err && err.stack) },
      ]),
    );
    document.body.appendChild(pre);
  });
})();
