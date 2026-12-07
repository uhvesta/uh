// Runs test/host/index.js inside a real VS Code extension host, hidden.
//
//   UH_BIN=/path/to/uh node test/host/launch.js [work-dir]
//
// Without `node`, VS Code's own binary works as Node:
//   ELECTRON_RUN_AS_NODE=1 "/Applications/Visual Studio Code.app/Contents/MacOS/Code" \
//     test/host/launch.js [work-dir]
//
// macOS: VS Code starts through `open -n -g -j -W` (new instance, not
// brought to the foreground, launched hidden), with a fresh
// --user-data-dir and --extensions-dir (your own profile, settings and
// extensions are never read or written), on a copy of examples/demo. A
// watchdog lists on-screen windows of that instance every 250 ms and
// reports any it sees; with UH_HOST_STRICT=1 it kills the instance at the
// first one and fails. Note: VS Code 1.148 shows its window even when
// launched hidden (`-j`), so expect one window for the length of the run. When the
// runner's run() settles, VS Code exits. Results: <work-dir>/results.json;
// logs: <work-dir>/logs. Environment:
//   UH_BIN         uh binary (required)
//   VSCODE_APP     VS Code app bundle (default /Applications/Visual Studio Code.app)
//   UH_HUGE_JSON   a large `uh graph --json` output for the huge-graph case
//                  (default: generated from <repo>/crates)
//   UH_HOST_RUNNER test runner module (default test/host/index.js)
//   UH_HOST_TIMEOUT_MS  kill VS Code after this long (default 240000)
const cp = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");

const ext = path.resolve(__dirname, "../..");
const work = path.resolve(
  process.argv[2] || path.join(os.tmpdir(), "uh-vscode-host"),
);
const uhBin = process.env.UH_BIN;
const app = process.env.VSCODE_APP || "/Applications/Visual Studio Code.app";
const runner = path.resolve(
  process.env.UH_HOST_RUNNER || path.join(__dirname, "index.js"),
);
const timeoutMs = Number(process.env.UH_HOST_TIMEOUT_MS || 240000);

if (!uhBin || !fs.existsSync(uhBin)) {
  console.error("set UH_BIN to the uh binary");
  process.exit(2);
}

// ---------------------------------------------------------------- set up

const { prepare, SETTINGS } = require("./setup");
// VS Code puts its IPC socket in the user data dir, and macOS caps socket
// paths at 103 bytes: keep the profile under a short temp dir, then move
// its logs to <work-dir>/logs.
const user = fs.mkdtempSync(path.join(os.tmpdir(), "uhv-"));
const logsOut = path.join(work, "logs");
const exts = path.join(work, "exts");
for (const d of [exts, logsOut]) fs.rmSync(d, { recursive: true, force: true });
fs.mkdirSync(path.join(user, "User"), { recursive: true });
fs.mkdirSync(exts, { recursive: true });
const { ws, results } = prepare(work, uhBin);
fs.writeFileSync(
  path.join(user, "User/settings.json"),
  JSON.stringify(Object.assign({ "uh.path": uhBin }, SETTINGS), null, 2),
);

// ---------------------------------------------------------------- watchdog

// On-screen windows (any layer) owned by the given processes. Hidden apps
// have none.
function onScreenWindows(pids) {
  const jxa = `
ObjC.import('CoreGraphics');
function run() {
  const l = ObjC.castRefToObject($.CGWindowListCopyWindowInfo($.kCGWindowListOptionOnScreenOnly, 0));
  const out = [];
  for (let i = 0; i < l.count; i++) {
    const w = l.objectAtIndex(i);
    const b = w.objectForKey('kCGWindowBounds');
    out.push({
      id: ObjC.unwrap(w.objectForKey('kCGWindowNumber')),
      pid: ObjC.unwrap(w.objectForKey('kCGWindowOwnerPID')),
      layer: ObjC.unwrap(w.objectForKey('kCGWindowLayer')),
      name: ObjC.unwrap(w.objectForKey('kCGWindowName')) || '',
      w: ObjC.unwrap(b.objectForKey('Width')),
      h: ObjC.unwrap(b.objectForKey('Height')),
    });
  }
  return JSON.stringify(out);
}`;
  const out = cp.execFileSync("osascript", ["-l", "JavaScript", "-e", jxa], {
    encoding: "utf8",
  });
  return JSON.parse(out).filter((w) => pids.has(w.pid));
}

// ---------------------------------------------------------------- run

const stdoutLog = path.join(work, "stdout.log");
const stderrLog = path.join(work, "stderr.log");
fs.writeFileSync(stdoutLog, "");
fs.writeFileSync(stderrLog, "");

const args = [
  "-n",
  "-g",
  "-j",
  "-W",
  "--stdout",
  stdoutLog,
  "--stderr",
  stderrLog,
  "-a",
  app,
  "--args",
  ws,
  `--extensionDevelopmentPath=${ext}`,
  `--extensionTestsPath=${runner}`,
  `--user-data-dir=${user}`,
  `--extensions-dir=${exts}`,
  "--disable-workspace-trust",
  "--skip-welcome",
  "--skip-release-notes",
  "--disable-updates",
  "--disable-telemetry",
  "--new-window",
];
console.log(`$ open ${args.join(" ")}`);
const t0 = Date.now();
const env = Object.assign({}, process.env);
delete env.ELECTRON_RUN_AS_NODE;
const child = cp.spawn("open", args, { env, stdio: "ignore" });

// Watchdog: processes of this instance are the ones naming our profile.
const seen = new Map();
const watch = setInterval(() => {
  let pids;
  try {
    pids = cp
      .execFileSync("pgrep", ["-f", `user-data-dir=${user}`], {
        encoding: "utf8",
      })
      .split("\n")
      .filter(Boolean)
      .map(Number);
  } catch (_err) {
    return; // not started yet, or gone
  }
  try {
    for (const w of onScreenWindows(new Set(pids))) {
      const key = `${w.id}`;
      if (!seen.has(key)) {
        seen.set(key, w);
        console.log(
          `visible window: id ${w.id} layer ${w.layer} ${w.w}x${w.h} "${w.name}" at +${Date.now() - t0} ms`,
        );
        if (process.env.UH_HOST_STRICT === "1") {
          console.log("UH_HOST_STRICT=1: stopping the visible instance");
          try {
            cp.execFileSync("pkill", ["-f", `user-data-dir=${user}`]);
          } catch (_err) {
            // already gone
          }
        }
      }
    }
  } catch (_err) {
    // window listing failed this tick
  }
}, 250);

const killer = setTimeout(() => {
  console.log(`timed out after ${timeoutMs} ms; killing VS Code`);
  try {
    cp.execFileSync("pkill", ["-f", `user-data-dir=${user}`]);
  } catch (_err) {
    // already gone
  }
}, timeoutMs);

child.on("exit", (code, signal) => {
  clearTimeout(killer);
  clearInterval(watch);
  for (const [tag, f] of [
    ["|", stdoutLog],
    ["!", stderrLog],
  ]) {
    for (const l of fs.readFileSync(f, "utf8").split("\n")) {
      if (!l) continue;
      if (tag === "!" && !/uh|error|Error|CSP|Content Security/.test(l))
        continue;
      console.log(`${tag} ${l}`);
    }
  }
  console.log(
    `VS Code exited with ${signal || code} after ${((Date.now() - t0) / 1000).toFixed(1)} s`,
  );
  // Extension host log lines that mention this extension or the webview.
  const logs = [];
  const walk = (d) => {
    if (!fs.existsSync(d)) return;
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) walk(p);
      else if (/\.log$/.test(e.name)) logs.push(p);
    }
  };
  fs.cpSync(path.join(user, "logs"), logsOut, { recursive: true });
  fs.rmSync(user, { recursive: true, force: true });
  walk(logsOut);
  const hits = [];
  for (const p of logs) {
    for (const l of fs.readFileSync(p, "utf8").split("\n")) {
      if (
        /uh-call-graph|uh\.callGraph|Content Security Policy|\[error\].*(uh|webview)/i.test(
          l,
        )
      ) {
        hits.push(`${path.relative(logsOut, p)}: ${l}`);
      }
    }
  }
  if (hits.length) {
    console.log(`\nlog lines about the extension (${hits.length}):`);
    for (const h of hits.slice(0, 40)) console.log(`  ${h}`);
  }
  if (!fs.existsSync(results)) {
    console.log("no results file: the test runner did not finish");
    console.log(
      seen.size
        ? `${seen.size} window(s) were on screen`
        : "no window was on screen",
    );
    process.exit(1);
  }
  const r = JSON.parse(fs.readFileSync(results, "utf8"));
  console.log("");
  for (const t of r.tests) {
    console.log(
      `${t.ok ? "ok  " : "FAIL"} ${t.name}${t.info ? `  (${t.info})` : ""}`,
    );
    if (!t.ok && t.error)
      console.log(`     ${t.error.split("\n").join("\n     ")}`);
  }
  const failed = r.tests.filter((t) => !t.ok).length;
  console.log(
    `\nhost: ${r.tests.length - failed}/${r.tests.length} passed (VS Code ${r.vscodeVersion})`,
  );
  console.log(
    seen.size
      ? `WARNING: ${seen.size} window(s) of the test instance were on screen`
      : "no window of the test instance was ever on screen",
  );
  const strict = process.env.UH_HOST_STRICT === "1" && seen.size > 0;
  process.exit(failed || code || strict ? 1 : 0);
});
