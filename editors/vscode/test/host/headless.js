// Runs test/host/index.js in a real VS Code extension host with no window:
// the VS Code server (`code-server` from `code serve-web`) runs the node
// extension host, headless Chrome runs the workbench, and this script
// drives Chrome over the DevTools protocol.
//
//   UH_BIN=/path/to/uh node test/host/headless.js [work-dir]
//   (or ELECTRON_RUN_AS_NODE=1 ".../Visual Studio Code.app/Contents/MacOS/Code" ...)
//
// Steps: find or download the server (`code serve-web` downloads it into
// <work>/cli on first use, about 200 MB), start it on 127.0.0.1 with a
// scratch --server-data-dir, open
//   /?folder=<work>/ws&payload=[[extensionDevelopmentPath,..],[extensionTestsPath,..]]
// in headless Chrome, take screenshots when the runner asks
// (<work>/shots/<name>.req -> real-*.png via Page.captureScreenshot), wait
// for <work>/results.json, then reload the page without the test runner and
// check the Call Graph panel comes back and draws. Prints the results and
// the extension host log lines about the extension, then stops everything.
//
// Environment: UH_BIN (required); VSCODE_SERVER (a server folder with
// bin/code-server; default: the one under <work>/cli); VSCODE_CLI (default:
// the macOS app's bin/code); CHROME; UH_HUGE_JSON (see setup.js);
// UH_HOST_TIMEOUT_MS (default 300000); UH_HOST_VIEWPORT (default
// 1600x1000); UH_HOST_ONLY=review runs only the review steps (and, with
// screenshots on, saves <work>/shots/review-*.png).
const cp = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { prepare, scratchEnv, SETTINGS, ext } = require("./setup");

const work = path.resolve(
  process.argv[2] || path.join(os.tmpdir(), "uh-vscode-headless"),
);
const uhBin = process.env.UH_BIN;
const cli =
  process.env.VSCODE_CLI ||
  "/Applications/Visual Studio Code.app/Contents/Resources/app/bin/code";
const chromeBin =
  process.env.CHROME ||
  "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome";
const timeoutMs = Number(process.env.UH_HOST_TIMEOUT_MS || 300000);
// UH_HOST_PR=<pull request URL>: the opt-in real pull request check (see
// pr.js). Needs the network and a logged-in `gh`; only reads from GitHub.
const realPr = process.env.UH_HOST_PR || "";
const only = realPr ? "pr" : process.env.UH_HOST_ONLY || "";
const [vw, vh] = (process.env.UH_HOST_VIEWPORT || "1600x1000")
  .split("x")
  .map(Number);
if (!uhBin || !fs.existsSync(uhBin)) {
  console.error("set UH_BIN to the uh binary");
  process.exit(2);
}

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const children = [];
const temps = [];
function cleanup() {
  for (const c of children) {
    try {
      process.kill(-c.pid, "SIGTERM"); // the whole process group
    } catch (_err) {
      try {
        c.kill("SIGTERM");
      } catch (_err2) {
        // gone
      }
    }
  }
  // Wait (synchronously: this runs on exit) for them to go before removing
  // their data dirs, which Chrome writes to until it exits.
  const nap = new Int32Array(new SharedArrayBuffer(4));
  for (let i = 0; i < 50; i++) {
    const alive = children.filter((c) => {
      try {
        process.kill(c.pid, 0);
        return true;
      } catch (_err) {
        return false;
      }
    });
    if (!alive.length) break;
    if (i === 30) for (const c of alive) c.kill("SIGKILL");
    Atomics.wait(nap, 0, 0, 100);
  }
  for (const t of temps) {
    try {
      fs.rmSync(t, { recursive: true, force: true, maxRetries: 5 });
    } catch (err) {
      console.log(`could not remove ${t}: ${err.message}`);
    }
  }
}
process.on("exit", cleanup);
for (const sig of ["SIGINT", "SIGTERM", "SIGHUP"]) {
  process.on(sig, () => process.exit(130));
}

function spawnGroup(bin, args, opts) {
  const c = cp.spawn(bin, args, Object.assign({ detached: true }, opts));
  children.push(c);
  return c;
}

async function waitFor(pred, what, ms) {
  const t = Date.now();
  for (;;) {
    const v = await pred();
    if (v) return v;
    if (Date.now() - t > ms) throw new Error(`timed out waiting for ${what}`);
    await sleep(200);
  }
}

// ---------------------------------------------------------------- server

function findServer() {
  if (process.env.VSCODE_SERVER) return process.env.VSCODE_SERVER;
  const root = path.join(work, "cli/serve-web");
  if (!fs.existsSync(root)) return null;
  for (const d of fs.readdirSync(root)) {
    const p = path.join(root, d);
    if (fs.existsSync(path.join(p, "bin/code-server"))) return p;
  }
  return null;
}

async function downloadServer() {
  console.log("downloading the VS Code server with `code serve-web` ...");
  const port = 40000 + Math.floor(Math.random() * 20000);
  const sw = spawnGroup(
    cli,
    [
      "serve-web",
      "--host",
      "127.0.0.1",
      "--port",
      String(port),
      "--without-connection-token",
      "--accept-server-license-terms",
      "--cli-data-dir",
      path.join(work, "cli"),
      "--server-data-dir",
      path.join(work, "cli/server-data"),
    ],
    { stdio: "ignore" },
  );
  // The server is fetched on the first page request.
  await waitFor(
    async () => {
      try {
        const r = await fetch(`http://127.0.0.1:${port}/`);
        return r.status === 200;
      } catch (_err) {
        return false;
      }
    },
    "serve-web to download the server",
    600000,
  );
  process.kill(-sw.pid, "SIGTERM");
  await sleep(500);
}

// ---------------------------------------------------------------- chrome

class Cdp {
  constructor(url) {
    this.ws = new WebSocket(url);
    this.id = 0;
    this.pending = new Map();
    this.handlers = [];
    this.ws.onmessage = (ev) => {
      const m = JSON.parse(ev.data);
      if (m.id && this.pending.has(m.id)) {
        const { resolve, reject } = this.pending.get(m.id);
        this.pending.delete(m.id);
        if (m.error) reject(new Error(m.error.message));
        else resolve(m.result);
      } else if (m.method) {
        for (const h of this.handlers) h(m);
      }
    };
    this.open = new Promise((r) => {
      this.ws.onopen = r;
    });
  }
  send(method, params, sessionId) {
    const id = ++this.id;
    this.ws.send(
      JSON.stringify({ id, method, params: params || {}, sessionId }),
    );
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
    });
  }
}

// ---------------------------------------------------------------- main

(async () => {
  const killer = setTimeout(() => {
    console.log(`timed out after ${timeoutMs} ms`);
    process.exit(1);
  }, timeoutMs);
  fs.mkdirSync(work, { recursive: true });
  let server = findServer();
  if (!server) {
    await downloadServer();
    server = findServer();
    if (!server) throw new Error("serve-web did not leave a server behind");
  }
  const version = JSON.parse(
    fs.readFileSync(path.join(server, "package.json"), "utf8"),
  ).version;
  console.log(`VS Code server ${version}: ${server}`);

  const shots = path.join(work, "shots");
  fs.mkdirSync(shots, { recursive: true });
  for (const f of fs.readdirSync(shots)) {
    if (/\.(req|err|keys|done)$/.test(f)) fs.rmSync(path.join(shots, f));
  }
  const renderLog = path.join(work, "render-log.jsonl");
  fs.rmSync(renderLog, { force: true });
  const { ws, results } = prepare(work, uhBin, {
    shotsDir: shots,
    only,
    pr: realPr,
    foreignPr: process.env.UH_HOST_FOREIGN_PR || "",
  });
  // The real `gh` reads its login from its own config directory; nothing
  // may change there.
  const ghDir =
    process.env.GH_CONFIG_DIR || path.join(os.homedir(), ".config/gh");
  const ghState = () =>
    fs.existsSync(ghDir)
      ? fs
          .readdirSync(ghDir)
          .sort()
          .map(
            (f) =>
              `${f}:${fs.statSync(path.join(ghDir, f)).mtimeMs}:${fs.statSync(path.join(ghDir, f)).size}`,
          )
          .join("|")
      : "";
  const ghBefore = ghState();

  // Short paths: the server and Chrome put sockets in their data dirs.
  const data = fs.mkdtempSync(path.join(os.tmpdir(), "uhs-"));
  const profile = fs.mkdtempSync(path.join(os.tmpdir(), "uhc-"));
  temps.push(data, profile);
  const settings = Object.assign({ "uh.path": uhBin }, SETTINGS);
  for (const d of ["data/User", "data/Machine"]) {
    fs.mkdirSync(path.join(data, d), { recursive: true });
    fs.writeFileSync(
      path.join(data, d, "settings.json"),
      JSON.stringify(settings, null, 2),
    );
  }

  const srv = spawnGroup(
    path.join(server, "bin/code-server"),
    [
      "--host",
      "127.0.0.1",
      "--port",
      "0",
      "--without-connection-token",
      "--accept-server-license-terms",
      "--server-data-dir",
      data,
      "--telemetry-level",
      "off",
      // A built server ignores the URL's extensionDevelopmentPath and
      // extensionTestsPath unless it runs with the smoke-test driver on.
      "--enable-smoke-test-driver",
    ],
    {
      // The extension host inherits this: scratch CLI config and caches,
      // and the fake `gh` first on PATH. For a real pull request: the real
      // `gh`, with its own configuration (XDG_CONFIG_HOME is scratch).
      env: Object.assign(
        {},
        process.env,
        scratchEnv(work),
        realPr ? { PATH: process.env.PATH, GH_CONFIG_DIR: ghDir } : {},
        { UH_HOST_RENDER_LOG: renderLog },
      ),
      stdio: ["ignore", "pipe", "pipe"],
    },
  );
  let srvOut = "";
  srv.stdout.on("data", (b) => {
    srvOut += b.toString();
  });
  srv.stderr.on("data", (b) => {
    srvOut += b.toString();
  });
  const port = await waitFor(
    () => {
      const m = /listening on (\d+)/.exec(srvOut);
      return m && m[1];
    },
    "the server to listen",
    60000,
  ).catch((err) => {
    console.log(srvOut);
    throw err;
  });
  console.log(`server on 127.0.0.1:${port}`);

  const chrome = spawnGroup(
    chromeBin,
    [
      "--headless=new",
      `--user-data-dir=${profile}`,
      "--remote-debugging-port=0",
      "--no-first-run",
      "--no-default-browser-check",
      "--disable-background-networking",
      `--window-size=${vw},${vh}`,
      "about:blank",
    ],
    { stdio: "ignore" },
  );
  const devPort = await waitFor(
    () => {
      const f = path.join(profile, "DevToolsActivePort");
      return fs.existsSync(f) && fs.readFileSync(f, "utf8").split("\n")[0];
    },
    "Chrome's DevTools port",
    30000,
  );
  const targets = await (
    await fetch(`http://127.0.0.1:${devPort}/json/list`)
  ).json();
  const page = targets.find((t) => t.type === "page");
  const cdp = new Cdp(page.webSocketDebuggerUrl);
  await cdp.open;
  await cdp.send("Page.enable");
  await cdp.send("Runtime.enable");
  await cdp.send("Emulation.setDeviceMetricsOverride", {
    width: vw,
    height: vh,
    deviceScaleFactor: 1,
    mobile: false,
  });
  const consoleErrors = [];
  cdp.handlers.push((m) => {
    if (m.method === "Runtime.consoleAPICalled" && m.params.type === "error") {
      const text = m.params.args.map((a) => a.value || a.description).join(" ");
      // The error-path tests show these on purpose.
      const expected =
        /uh binary not found|exited with code 3|printed invalid JSON|found no callables/;
      if (/uh|webview|Content Security/i.test(text) && !expected.test(text)) {
        consoleErrors.push(text);
      }
    }
  });

  const remote = (p) => `vscode-remote://127.0.0.1:${port}${p}`;
  const url = (tests) => {
    const payload = [
      ["extensionDevelopmentPath", remote(ext)],
      ["skipWelcome", "true"],
    ];
    if (tests) {
      payload.push([
        "extensionTestsPath",
        remote(path.join(__dirname, "index.js")),
      ]);
    }
    return (
      `http://127.0.0.1:${port}/?folder=${encodeURIComponent(ws)}` +
      `&payload=${encodeURIComponent(JSON.stringify(payload))}`
    );
  };

  // Real input for the runner: <shots>/<name>.keys holds a JSON list of
  // steps, run in order; <name>.done gets each step's result.
  //   {text}            typed into whatever has the focus
  //   {key}             Enter, Escape, ArrowDown, ArrowUp or Tab
  //   {eval}            a JS expression evaluated in the workbench page
  //   {waitFor, ms}     the same, polled until truthy (default 15 s)
  //   {click}           a JS expression giving an element: clicked with the mouse
  //   {mouseTo: [x, y]} moves the pointer (off a row, say)
  //   {wait}            milliseconds
  const KEYS = { Enter: 13, Escape: 27, ArrowDown: 40, ArrowUp: 38, Tab: 9 };
  const evaluate = async (expression) => {
    const r = await cdp.send("Runtime.evaluate", {
      expression,
      returnByValue: true,
      awaitPromise: true,
    });
    if (r.exceptionDetails)
      throw new Error(`${expression}: ${r.exceptionDetails.text}`);
    return r.result.value;
  };
  async function input(steps) {
    const out = [];
    for (const s of steps) {
      if (s.text !== undefined) {
        await cdp.send("Input.insertText", { text: s.text });
        out.push(true);
      } else if (s.key) {
        const base = {
          key: s.key,
          code: s.key,
          windowsVirtualKeyCode: KEYS[s.key],
          nativeVirtualKeyCode: KEYS[s.key],
        };
        await cdp.send(
          "Input.dispatchKeyEvent",
          Object.assign({ type: "rawKeyDown" }, base),
        );
        if (s.key === "Enter")
          await cdp.send(
            "Input.dispatchKeyEvent",
            Object.assign({ type: "char", text: "\r" }, base),
          );
        await cdp.send(
          "Input.dispatchKeyEvent",
          Object.assign({ type: "keyUp" }, base),
        );
        out.push(true);
      } else if (s.eval) {
        out.push(await evaluate(s.eval));
      } else if (s.waitFor) {
        const until = Date.now() + (s.ms || 15000);
        let v = null;
        for (;;) {
          v = await evaluate(s.waitFor);
          if (v || Date.now() > until) break;
          await sleep(100);
        }
        if (!v) throw new Error(`timed out waiting for ${s.waitFor}`);
        out.push(v);
      } else if (s.click) {
        const box = await evaluate(
          `(() => { const e = ${s.click}; if (!e) return null; e.scrollIntoView({ block: "nearest" }); const r = e.getBoundingClientRect(); return { x: r.x + Math.min(r.width / 2, 40), y: r.y + r.height / 2 }; })()`,
        );
        if (!box) throw new Error(`nothing to click: ${s.click}`);
        for (const type of ["mouseMoved", "mousePressed", "mouseReleased"]) {
          await cdp.send("Input.dispatchMouseEvent", {
            type,
            x: box.x,
            y: box.y,
            button: type === "mouseMoved" ? "none" : "left",
            clickCount: type === "mouseMoved" ? 0 : 1,
          });
        }
        out.push(box);
      } else if (s.mouseTo) {
        await cdp.send("Input.dispatchMouseEvent", {
          type: "mouseMoved",
          x: s.mouseTo[0],
          y: s.mouseTo[1],
          button: "none",
        });
        out.push(true);
      } else if (s.wait) {
        await sleep(s.wait);
        out.push(true);
      }
    }
    return out;
  }

  // Screenshot and input requests from the runner.
  let shooting = false;
  const shotTimer = setInterval(async () => {
    if (shooting) return;
    for (const f of fs.readdirSync(shots)) {
      if (f.endsWith(".keys")) {
        shooting = true;
        const name = f.slice(0, -5);
        const steps = JSON.parse(fs.readFileSync(path.join(shots, f), "utf8"));
        fs.rmSync(path.join(shots, f));
        let result;
        try {
          result = { ok: true, values: await input(steps) };
        } catch (err) {
          result = { ok: false, error: String(err) };
        }
        fs.writeFileSync(
          path.join(shots, `${name}.done`),
          JSON.stringify(result),
        );
        shooting = false;
        break;
      }
      if (!f.endsWith(".req")) continue;
      shooting = true;
      const name = f.slice(0, -4);
      fs.rmSync(path.join(shots, f));
      try {
        const r = await cdp.send("Page.captureScreenshot", { format: "png" });
        fs.writeFileSync(
          path.join(shots, `${name}.png`),
          Buffer.from(r.data, "base64"),
        );
        console.log(`shot ${path.join(shots, `${name}.png`)}`);
      } catch (err) {
        fs.writeFileSync(path.join(shots, `${name}.err`), String(err));
      }
      shooting = false;
      break;
    }
  }, 150);

  const t0 = Date.now();
  await cdp.send("Page.navigate", { url: url(true) });
  await waitFor(
    () => fs.existsSync(results),
    "the test runner's results",
    timeoutMs,
  );
  console.log(`tests finished in ${((Date.now() - t0) / 1000).toFixed(1)} s`);

  // Reload without the runner: the serializer must bring the panel back,
  // on the symbol it last showed. The browser workbench saves webview state
  // to IndexedDB on a timer, so give it a moment first.
  const logLines = () =>
    fs.existsSync(renderLog)
      ? fs
          .readFileSync(renderLog, "utf8")
          .trim()
          .split("\n")
          .filter(Boolean)
          .map((l) => JSON.parse(l))
      : [];
  const lastBefore = logLines()
    .filter((m) => m.view === "graph")
    .pop();
  // The review the runner left open, and how many of its files are viewed.
  const reviewBefore = JSON.parse(fs.readFileSync(results, "utf8")).review;
  await sleep(Number(process.env.UH_HOST_SETTLE_MS || 5000));
  fs.rmSync(renderLog, { force: true });
  await cdp.send("Page.navigate", { url: url(false) });
  let restore = null;
  let reviewAfter = null;
  try {
    if (reviewBefore) {
      reviewAfter = await waitFor(
        () => logLines().find((m) => m.type === "review"),
        "the review to come back after the reload",
        60000,
      );
    }
    if (!only) {
      restore = await waitFor(
        () => logLines().find((m) => m.view === "graph"),
        "the restored panel to draw",
        60000,
      );
    }
    await sleep(1500);
    const r = await cdp.send("Page.captureScreenshot", { format: "png" });
    fs.writeFileSync(
      path.join(shots, "real-restored-after-reload.png"),
      Buffer.from(r.data, "base64"),
    );
  } catch (err) {
    console.log(String(err));
  }
  clearInterval(shotTimer);

  // Extension host log lines about us, and the TextEditor warning.
  const logs = [];
  const walk = (d) => {
    if (!fs.existsSync(d)) return;
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) walk(p);
      else if (e.name.endsWith(".log")) logs.push(p);
    }
  };
  walk(path.join(data, "data/logs"));
  const logOut = path.join(work, "logs");
  fs.rmSync(logOut, { recursive: true, force: true });
  fs.cpSync(path.join(data, "data/logs"), logOut, { recursive: true });
  let illegal = 0;
  const hits = [];
  for (const p of logs) {
    for (const l of fs.readFileSync(p, "utf8").split("\n")) {
      if (/Illegal argument: TextEditor/.test(l)) illegal++;
      if (/uh-call-graph|\[error\].*uh/i.test(l))
        hits.push(`${path.basename(p)}: ${l}`);
    }
  }

  const r = JSON.parse(fs.readFileSync(results, "utf8"));
  console.log("");
  for (const t of r.tests) {
    console.log(
      `${t.ok ? "ok  " : "FAIL"} ${t.name}${t.info ? `  (${t.info})` : ""}`,
    );
    if (!t.ok && t.error)
      console.log(`     ${t.error.split("\n").slice(0, 6).join("\n     ")}`);
  }
  const extra = [];
  if (!only) {
    extra.push({
      name: "panel restored after a page reload, focus kept",
      ok: Boolean(
        restore && lastBefore && restore.focusId === lastBefore.focusId,
      ),
      info: restore
        ? `${restore.focusLabel || restore.mode}: ${restore.nodes} nodes` +
          ` (before reload: ${lastBefore && (lastBefore.focusLabel || lastBefore.mode)})`
        : "no render",
    });
  }
  if (reviewBefore) {
    extra.push({
      name: "review and its viewed files restored after a page reload",
      ok: Boolean(
        reviewAfter &&
          reviewAfter.key === reviewBefore.key &&
          reviewAfter.viewed === reviewBefore.viewed &&
          reviewBefore.viewed > 0,
      ),
      info: reviewAfter
        ? `${reviewAfter.viewed}/${reviewAfter.files} viewed (before reload: ${reviewBefore.viewed}/${reviewBefore.files})`
        : "the review did not come back",
    });
  }
  if (realPr) {
    extra.push({
      name: "gh configuration files untouched",
      ok: ghState() === ghBefore,
      info: ghBefore
        ? `${ghBefore.split("|").length} files in gh's config directory`
        : "no gh config directory",
    });
  }
  extra.push(
    {
      name: "no 'Illegal argument: TextEditor' in the extension host log",
      ok: illegal === 0,
      info: `${illegal} occurrence(s)`,
    },
    {
      name: "no workbench console errors about the extension",
      ok: consoleErrors.length === 0,
      info: consoleErrors.slice(0, 3).join(" | "),
    },
  );
  for (const t of extra)
    console.log(`${t.ok ? "ok  " : "FAIL"} ${t.name}  (${t.info})`);
  if (hits.length) {
    console.log(
      `\nextension host log lines about the extension (${hits.length}):`,
    );
    for (const h of hits.slice(0, 20)) console.log(`  ${h}`);
  }
  const all = r.tests.concat(extra);
  const failed = all.filter((t) => !t.ok).length;
  console.log(
    `\nheadless host: ${all.length - failed}/${all.length} passed ` +
      `(VS Code server ${version}, extension host ${r.vscodeVersion})`,
  );
  clearTimeout(killer);
  cdp.ws.close();
  process.exit(failed ? 1 : 0);
})().catch((err) => {
  console.error(err && err.stack ? err.stack : err);
  process.exit(1);
});
