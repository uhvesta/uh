// Review steps of the real-host test (see index.js): the Changes view, the
// native diff and multi-diff editors, the file graph, viewed files, lenses,
// the built-in Call Hierarchy, draft comments and a pull request served by
// a fake `uh`. With screenshots on, saves review-*.png of the real
// workbench.
const assert = require("node:assert/strict");
const cp = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");
const vscode = require("vscode");
const G = require("../../media/graphModel");

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

/**
 * @param {{step: Function, api: object, conf: object, root: string,
 *   waitFor: Function, snap: Function, rendered: Function,
 *   setCfg: Function}} t
 */
async function reviewSteps(t) {
  const { step, api, conf, root, waitFor, snap, rendered, setCfg } = t;
  const R = api.review;
  const git = (...args) =>
    cp
      .execFileSync("git", ["-C", root].concat(args), { maxBuffer: 1 << 28 })
      .toString("utf8");
  const exec = (id, ...args) => vscode.commands.executeCommand(id, ...args);
  const activeTab = () => vscode.window.tabGroups.activeTabGroup.activeTab;
  const text = async (uri) =>
    (await vscode.workspace.openTextDocument(uri)).getText();

  // The rows the view shows, flattened, with their TreeItems.
  const rows = async () => {
    const out = [];
    const walk = async (el) => {
      for (const c of await R.provider.getChildren(el)) {
        out.push({ el: c, item: R.provider.getTreeItem(c) });
        await walk(c);
      }
    };
    await walk(undefined);
    return out;
  };
  const rowFor = async (pred, what) => {
    const hit = (await rows()).find(pred);
    assert.ok(hit, `no row for ${what}`);
    return hit;
  };
  // What a click on a row does: run its command, as the tree would.
  const click = async (row) => {
    await R.view.reveal(row.el, { select: true, focus: false }).then(
      () => undefined,
      () => undefined,
    );
    await exec(row.item.command.command, ...row.item.command.arguments);
    await sleep(400);
  };
  const diffTab = async (what) => {
    const tab = await waitFor(() => {
      const a = activeTab();
      return a && a.input instanceof vscode.TabInputTextDiff ? a : null;
    }, `a diff editor for ${what}`);
    return tab.input;
  };
  const closeAll = async () => {
    if (api.panel()) api.panel().panel.dispose();
    await exec("workbench.action.closeAllEditors");
    await exec("workbench.action.closePanel");
  };
  const showChanges = async () => {
    await exec("workbench.view.extension.uh");
    await exec("uh.changes.focus");
  };

  await closeAll();
  // Earlier steps leave `uh.path` on one of their fake binaries.
  await setCfg("path", conf.uhBin);

  await step(
    "review: uncommitted changes open in the native diff editor",
    async () => {
      await showChanges();
      assert.equal(await exec("uh.reviewUncommitted"), true);
      const review = R.state.review;
      assert.equal(review.workingTree, true);
      assert.deepEqual(
        review.files.map((f) => f.path),
        ["go/refund.go", "java/PaymentProcessor.java"],
      );
      // notes/ and zz-empty/ (a CLI with `compare.untracked` counts its own).
      assert.match(
        String(R.view.message),
        /[12] untracked files? (is|are) not included/,
      );
      const row = await rowFor(
        (r) => r.el.path === "go/refund.go" && r.el.type === "file",
        "go/refund.go",
      );
      assert.equal(row.item.command.command, "vscode.diff");
      await click(row);
      const input = await diffTab("go/refund.go");
      // Left: HEAD's blob. Right: the file itself, so it can be edited.
      assert.equal(input.original.scheme, "uh-review");
      assert.equal(input.modified.scheme, "file");
      assert.equal(input.modified.fsPath, path.join(root, "go/refund.go"));
      assert.equal(
        await text(input.original),
        git("show", "HEAD:go/refund.go"),
      );
      assert.match(activeTab().label, /refund\.go \(HEAD ↔ Working Tree\)/);
      return `${review.files.length} files; ${activeTab().label}`;
    },
  );

  await step("review: compare two refs through the pickers", async () => {
    // Base: the first ref listed (main, the newest). Head: the next one.
    const done = exec("uh.reviewRefs");
    await sleep(900);
    await exec("workbench.action.acceptSelectedQuickOpenItem");
    await sleep(900);
    await exec("workbench.action.quickOpenSelectNext");
    await exec("workbench.action.acceptSelectedQuickOpenItem");
    assert.equal(await done, true);
    const review = R.state.review;
    assert.equal(review.title, "main ↔ feature/refunds");
    assert.equal(
      review.baseRev,
      conf.repo.initial,
      "base is the merge base, not main's tip",
    );
    assert.equal(review.files.length, 10);
    return `${review.title}: ${review.files.length} files, ${review.symbols.length} symbols`;
  });

  await step(
    "review: Files view as tree and as list, with status and counts",
    async () => {
      await exec("uh.changes.showFiles");
      await exec("uh.changes.viewAsTree");
      const tree = await rows();
      const folders = tree
        .filter((r) => r.el.type === "folder")
        .map((r) => r.item.label);
      assert.deepEqual(folders, [
        "assets",
        "docs",
        "go",
        "python",
        "rust",
        "win",
      ]);
      const ledger = tree.find(
        (r) => r.el.path === "go/ledger.go" && r.el.type === "file",
      );
      assert.equal(ledger.item.description, "+18 −4");
      assert.equal(ledger.item.resourceUri.scheme, "uh-review");
      assert.equal(
        ledger.item.checkboxState.state,
        vscode.TreeItemCheckboxState.Unchecked,
      );
      await exec("uh.changes.viewAsList");
      const list = await rows();
      assert.equal(list.length, 10);
      assert.ok(list.every((r) => r.el.type === "file"));
      const renamed = list.find((r) => r.el.path === "python/fee_table.py");
      assert.match(renamed.item.description, /python · ← fees\.py · \+1 −0/);
      await exec("uh.changes.viewAsTree");
      return `${folders.length} folders, ${list.length} files`;
    },
  );

  await step(
    "review: clicking a file opens base and head in a diff editor",
    async () => {
      const out = [];
      // Not edited since the head commit: the right side is the real file.
      await click(
        await rowFor(
          (r) => r.el.path === "go/ledger.go" && r.el.type === "file",
          "go/ledger.go",
        ),
      );
      let input = await diffTab("go/ledger.go");
      assert.equal(input.original.scheme, "uh-review");
      assert.deepEqual(JSON.parse(input.original.query).rev, conf.repo.initial);
      assert.equal(input.modified.fsPath, path.join(root, "go/ledger.go"));
      assert.equal(
        await text(input.original),
        git("show", `${conf.repo.initial}:go/ledger.go`),
      );
      assert.match(activeTab().label, /ledger\.go \(main ↔ feature\/refunds\)/);
      out.push(activeTab().label);
      await snap("review-1-files-diff-dark");
      // Edited locally: the right side is the head commit's blob.
      await click(
        await rowFor(
          (r) => r.el.path === "go/refund.go" && r.el.type === "file",
          "go/refund.go",
        ),
      );
      input = await diffTab("go/refund.go");
      assert.equal(input.modified.scheme, "uh-review");
      assert.equal(
        await text(input.modified),
        git("show", `${conf.repo.head}:go/refund.go`),
      );
      assert.equal(
        await text(input.original),
        "",
        "an added file has an empty base",
      );
      // Removed file, renamed file, a path with spaces, CRLF, binary.
      await click(
        await rowFor((r) => r.el.path === "go/legacy.go", "go/legacy.go"),
      );
      input = await diffTab("go/legacy.go");
      assert.equal(await text(input.modified), "");
      assert.match(await text(input.original), /LegacyBalance/);
      await click(
        await rowFor(
          (r) => r.el.path === "python/fee_table.py",
          "the renamed file",
        ),
      );
      input = await diffTab("python/fee_table.py");
      assert.equal(R.content.parse(input.original).path, "python/fees.py");
      assert.equal(input.original.path, path.join(root, "python/fees.py"));
      assert.equal(
        await text(input.original),
        git("show", `${conf.repo.initial}:python/fees.py`),
      );
      await click(
        await rowFor(
          (r) => r.el.path === "docs/release notes.md",
          "the path with spaces",
        ),
      );
      input = await diffTab("docs/release notes.md");
      assert.equal(
        await text(input.original),
        git("show", `${conf.repo.initial}:docs/release notes.md`),
      );
      await click(
        await rowFor((r) => r.el.path === "win/crlf.txt", "the CRLF file"),
      );
      input = await diffTab("win/crlf.txt");
      assert.match(await text(input.original), /second line\r\n/);
      await click(
        await rowFor((r) => r.el.path === "assets/logo.bin", "the binary file"),
      );
      input = await diffTab("assets/logo.bin");
      assert.match(await text(input.original), /^Binary file \(14 bytes\)/);
      out.push("added, removed, renamed, spaces, CRLF and binary files read");
      return out.join("; ");
    },
  );

  await step(
    "review: Symbols view; clicking a symbol reveals it in the diff",
    async () => {
      await exec("uh.changes.showSymbols");
      const all = await rows();
      const names = all
        .filter((r) => r.el.type === "symbol")
        .map((r) => r.item.label);
      for (const want of [
        "MemoryLedger.Reverse",
        "MemoryLedger.PostEntry",
        "TransferService.ExecuteRefund",
        "ledger.RefundRequest",
      ]) {
        assert.ok(names.includes(want), `${want} in ${names.join(", ")}`);
      }
      const reverse = all.find((r) => r.item.label === "MemoryLedger.Reverse");
      assert.ok(reverse.item.iconPath instanceof vscode.ThemeIcon);
      assert.equal(reverse.item.iconPath.id, "symbol-method");
      assert.equal(reverse.item.description, "L85–99");
      assert.equal(JSON.parse(reverse.item.resourceUri.query).sym, "added");
      await click(reverse);
      let input = await diffTab("MemoryLedger.Reverse");
      assert.equal(input.modified.fsPath, path.join(root, "go/ledger.go"));
      await waitFor(() => {
        const e = vscode.window.activeTextEditor;
        return (
          e &&
          e.document.uri.fsPath === input.modified.fsPath &&
          e.selection.active.line === 84
        );
      }, "the cursor on MemoryLedger.Reverse (line 85)");
      await snap("review-2-symbols-diff-dark");
      // A removed function: where it used to be, on the head side.
      const gone = all.find((r) => r.item.label === "MemoryLedger.JournalLen");
      assert.equal(JSON.parse(gone.item.resourceUri.query).sym, "removed");
      await click(gone);
      input = await diffTab("MemoryLedger.JournalLen");
      const line = gone.item.command.arguments[3].selection.start.line;
      const headLines = (await text(input.modified)).split("\n");
      assert.match(
        headLines[line],
        /Reverse posts the opposite/,
        `line ${line + 1}: ${headLines[line]}`,
      );
      return `${names.length} symbols; Reverse at line 85; removed JournalLen shown at line ${line + 1}`;
    },
  );

  await step(
    "review: file graph beside the diff, node click reveals in the diff",
    async () => {
      await exec("uh.changes.showFiles");
      const row = await rowFor(
        (r) => r.el.path === "go/ledger.go" && r.el.type === "file",
        "go/ledger.go",
      );
      await click(row);
      const next = rendered(
        (m) => m.mode === "file" && m.file === "go/ledger.go",
        "the file graph",
        30000,
      );
      await exec("uh.showFileGraph", row.el);
      const r = await next;
      const review = R.state.review;
      const want = G.fileScope(review.model, "go/ledger.go", {});
      assert.equal(r.nodes, want.ids.length);
      assert.equal(r.more, want.more.length);
      assert.equal(r.changed, want.changed);
      assert.ok(r.changed >= 3, `${r.changed} changed callables`);
      assert.ok(
        r.drawnWidth <= r.stageWidth,
        `drawn ${r.drawnWidth}px in a ${r.stageWidth}px panel`,
      );
      assert.equal(api.panel().panel.title, "File Graph: ledger.go");
      assert.notEqual(
        api.panel().panel.viewColumn,
        vscode.ViewColumn.One,
        "beside the diff",
      );
      await sleep(600);
      await snap("review-3-file-graph-dark");
      // What the webview posts when a node is clicked.
      const node = review.model.nodes.get(
        "go/ledger.go::MemoryLedger.PostEntry",
      );
      api.panel().onMessage({
        type: "open",
        id: node.id,
        file: node.file,
        line: node.startLine,
        preserveFocus: false,
      });
      const input = await diffTab("the clicked node");
      assert.equal(input.modified.fsPath, path.join(root, "go/ledger.go"));
      await waitFor(
        () =>
          vscode.window.activeTextEditor &&
          vscode.window.activeTextEditor.selection.active.line ===
            node.startLine - 1,
        "the cursor on PostEntry",
      );
      // Follow: another file's diff retargets the same panel.
      await setCfg("followCursor", true);
      const moved = rendered(
        (m) => m.mode === "file" && m.file === "go/service.go",
        "the graph to follow",
        30000,
      );
      await exec(
        ...["vscode.diff"].concat(
          R.diffArgs(review.byPath.get("go/service.go"), 0, {
            viewColumn: vscode.ViewColumn.One,
          }),
        ),
      );
      const f = await moved;
      await setCfg("followCursor", false);
      return `${r.nodes} nodes (${r.changed} changed, ${r.more} stubs) at ${Math.round(r.zoom * 100)}% in ${r.stageWidth}px; followed to service.go (${f.nodes} nodes)`;
    },
  );

  await step(
    "review: Open All Changes uses the native multi-diff editor",
    async () => {
      await closeAll();
      await exec("uh.changes.openAll");
      const tab = await waitFor(
        () => {
          const a = activeTab();
          // VS Code appends the count: "... (10 files)".
          return a && a.label.startsWith("uh: main ↔ feature/refunds")
            ? a
            : null;
        },
        "the multi-diff tab",
        8000,
      ).catch((err) => {
        const labels = vscode.window.tabGroups.all.flatMap((g) =>
          g.tabs.map((x) => x.label),
        );
        throw new Error(`${err.message}; tabs: ${JSON.stringify(labels)}`);
      });
      assert.ok(
        !(tab.input instanceof vscode.TabInputTextDiff),
        "not a single diff",
      );
      await sleep(2500);
      await snap("review-4-all-changes-dark");
      return tab.label;
    },
  );

  await step("review: viewed files are kept per comparison", async () => {
    await R.setViewed(["go/ledger.go", "go/service.go"], true);
    const row = await rowFor(
      (r) => r.el.path === "go/ledger.go" && r.el.type === "file",
      "go/ledger.go",
    );
    assert.equal(
      row.item.checkboxState.state,
      vscode.TreeItemCheckboxState.Checked,
    );
    assert.match(String(R.view.description), /2\/10 viewed/);
    assert.equal(R.view.badge.value, 8);
    return String(R.view.description);
  });

  await step(
    "review: CodeLens on changed functions of the head side",
    async () => {
      const uri = vscode.Uri.file(path.join(root, "go/ledger.go"));
      const lenses = await exec("vscode.executeCodeLensProvider", uri, 100);
      const ours = (lenses || []).filter(
        (l) => l.command && l.command.command === "uh.showFileGraph",
      );
      const at = ours.find((l) => l.range.start.line === 84);
      assert.ok(
        at,
        `no review lens on Reverse: ${ours.map((l) => l.range.start.line)}`,
      );
      assert.match(
        at.command.title,
        /^added · \d+ callers? · \d+ callees? · graph$/,
      );
      return `${ours.length} lenses; ${at.command.title}`;
    },
  );

  await step("built-in Call Hierarchy answers from the uh graph", async () => {
    await api.service.ensure(false);
    const n = Array.from(api.service.model.nodes.values()).find(
      (x) => x.id === "go/service.go::TransferService.ExecuteTransfer",
    );
    const uri = vscode.Uri.file(path.join(root, n.file));
    const items = await exec(
      "vscode.prepareCallHierarchy",
      uri,
      new vscode.Position(n.startLine, 4),
    );
    assert.ok(items && items.length === 1, "one call hierarchy item");
    assert.equal(items[0].name, n.label);
    const incoming = await exec("vscode.provideIncomingCalls", items[0]);
    const outgoing = await exec("vscode.provideOutgoingCalls", items[0]);
    const callers = new Set(
      G.callers(api.service.model, n.id).map((e) => e.from),
    );
    const callees = new Set(
      G.callees(api.service.model, n.id)
        .map((e) => e.to)
        .filter((id) => !api.service.model.nodes.get(id).external),
    );
    assert.equal(incoming.length, callers.size);
    assert.equal(outgoing.length, callees.size);
    assert.ok(outgoing.every((c) => c.fromRanges.length > 0));
    return `${n.label}: ${incoming.length} incoming, ${outgoing.length} outgoing`;
  });

  await step(
    "review: draft comments are stored locally and copied as Markdown",
    async () => {
      const review = R.state.review;
      const [, right] = R.diffArgs(review.byPath.get("go/ledger.go"));
      const thread = R.comments.controller.createCommentThread(
        right,
        new vscode.Range(84, 0, 84, 0),
        [],
      );
      await R.comments.add({ thread, text: "Why re-scan the journal?" });
      await R.comments.add({ thread, text: "A per-account index would do." });
      assert.equal(R.comments.count(), 2);
      assert.equal(thread.comments.length, 2);
      const md = await R.comments.copy();
      assert.match(
        md,
        /### go\/ledger\.go\n\n- \*\*L85\*\*: Why re-scan the journal\?\n {2}- A per-account index would do\./,
      );
      return md.split("\n")[0];
    },
  );

  await step(
    "review: Review… Quick Pick lists the ways in and recent reviews",
    async () => {
      await closeAll();
      await click(
        await rowFor(
          (r) => r.el.path === "go/ledger.go" && r.el.type === "file",
          "go/ledger.go",
        ),
      );
      const done = exec("uh.review");
      await sleep(1200);
      await snap("review-6-quick-pick-dark");
      await exec("workbench.action.closeQuickOpen");
      assert.equal(await done, false);
    },
  );

  if (conf.shotsDir) {
    await step("review: light theme", async () => {
      await vscode.workspace
        .getConfiguration("workbench")
        .update(
          "colorTheme",
          "Default Light Modern",
          vscode.ConfigurationTarget.Global,
        );
      await waitFor(
        () =>
          vscode.window.activeColorTheme.kind === vscode.ColorThemeKind.Light,
        "the workbench to turn light",
        10000,
      );
      await exec("uh.changes.showSymbols");
      const row = await rowFor(
        (r) => r.item.label === "TransferService.ExecuteRefund",
        "ExecuteRefund",
      );
      await click(row);
      const next = rendered(
        (m) => m.mode === "file" && m.file === "go/refund.go",
        "the file graph",
        30000,
      );
      await exec("uh.showFileGraph", { path: "go/refund.go" });
      await next;
      await sleep(1500);
      await snap("review-5-symbols-graph-light");
      await exec("uh.changes.showFiles");
      await vscode.workspace
        .getConfiguration("workbench")
        .update(
          "colorTheme",
          "Default Dark Modern",
          vscode.ConfigurationTarget.Global,
        );
      await waitFor(
        () =>
          vscode.window.activeColorTheme.kind === vscode.ColorThemeKind.Dark,
        "the workbench to turn dark",
        10000,
      );
    });
  }

  // ------------------------------------------------------------ pull request

  // `gh` must be the fake one from setup.js, never the real one: the
  // extension starts it from this process, so put <work>/bin first here.
  const fakeGh = fs.existsSync(path.join(conf.binDir, "gh"));
  const pathBefore = process.env.PATH;
  if (fakeGh) process.env.PATH = `${conf.binDir}${path.delimiter}${pathBefore}`;

  await step(
    "review: a pull request, sides rebuilt from the payload",
    async () => {
      await closeAll();
      await setCfg("path", path.join(conf.binDir, "uh-pr"));
      assert.equal(
        await R.load({
          kind: "pr",
          url: "https://github.com/acme/ledger/pull/7",
          pr: { owner: "acme", repo: "ledger", number: 7 },
        }),
        true,
      );
      const review = R.state.review;
      assert.equal(review.kind, "pr");
      assert.equal(review.title, "#7 Refunds");
      // No clone of acme/ledger anywhere: no git directory to read from.
      assert.equal(review.gitDir, "");
      await click(
        await rowFor(
          (r) => r.el.path === "go/ledger.go" && r.el.type === "file",
          "go/ledger.go",
        ),
      );
      const input = await diffTab("go/ledger.go");
      assert.equal(input.original.scheme, "uh-review");
      assert.equal(input.modified.scheme, "uh-review");
      assert.equal(
        await text(input.original),
        git("show", `${conf.repo.initial}:go/ledger.go`),
      );
      assert.equal(
        await text(input.modified),
        git("show", `${conf.repo.head}:go/ledger.go`),
      );
      assert.match(activeTab().label, /ledger\.go \(PR #7\)/);
      return `${review.title}: ${review.files.length} files`;
    },
  );

  if (fakeGh) {
    await step(
      "review: Pull Request… lists open PRs with gh (read-only) and reads them with git",
      async () => {
        git("remote", "add", "origin", "https://github.com/acme/ledger.git");
        try {
          const done = exec("uh.reviewPullRequest");
          await sleep(1500);
          // First row is "Enter a number or URL…"; the next is #7.
          await exec("workbench.action.quickOpenSelectNext");
          await exec("workbench.action.acceptSelectedQuickOpenItem");
          assert.equal(await done, true);
          const review = R.state.review;
          assert.equal(review.pr.number, 7);
          // The repository on disk is the PR's: read with git, from the real
          // merge base (the payload names main's tip).
          assert.equal(review.gitDir, root);
          assert.equal(review.baseRev, conf.repo.initial);
          const calls = fs.readFileSync(conf.ghLog, "utf8").trim().split("\n");
          assert.ok(
            calls.length > 0 && calls.every((c) => /^pr list /.test(c)),
            calls.join(" | "),
          );
          return `gh calls: ${calls.join(" | ")}`;
        } finally {
          git("remote", "remove", "origin");
          process.env.PATH = pathBefore;
        }
      },
    );
  }

  // Leave the two-ref review open, with two files viewed, for the reload.
  await setCfg("path", conf.uhBin);
  await closeAll();
  assert.equal(
    await R.load({
      kind: "range",
      root,
      base: "main",
      head: "feature/refunds",
    }),
    true,
  );
  await showChanges();
  return {
    key: R.state.review.key,
    files: R.state.review.files.length,
    viewed: R.state.review.files.filter((f) => R.isViewed(f.path)).length,
  };
}

module.exports = { reviewSteps };
