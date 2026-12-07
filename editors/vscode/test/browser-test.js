// Loads the real webview (media/*) in headless Chrome with the render stub,
// runs test/webview-checks.js against it and prints the results.
//   node test/browser-test.js [work-dir]
const cp = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { pathToFileURL } = require("node:url");
const { webviewHtml } = require("../src/webviewHtml");

const ext = path.resolve(__dirname, "..");
const work = path.resolve(
  process.argv[2] || fs.mkdtempSync(path.join(os.tmpdir(), "uh-webview-")),
);
const chrome =
  process.env.CHROME ||
  "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome";
const url = (p) => pathToFileURL(p).href;

fs.mkdirSync(work, { recursive: true });
const fixture = fs.readFileSync(path.join(__dirname, "fixture.json"), "utf8");
fs.writeFileSync(
  path.join(work, "fixture.js"),
  `window.UH_TEST_FIXTURE = ${fixture};\n`,
);
const page = path.join(work, "webview-test.html");
fs.writeFileSync(
  page,
  webviewHtml({
    cspSource: "file:",
    nonce: "testnonce",
    styleUri: url(path.join(ext, "media/main.css")),
    prelude: [
      url(path.join(ext, "render/themes.js")),
      url(path.join(ext, "render/stub.js")),
      url(path.join(work, "fixture.js")),
    ],
    scriptUris: [
      url(path.join(ext, "media/graphModel.js")),
      url(path.join(ext, "media/layout.js")),
      url(path.join(ext, "media/main.js")),
      url(path.join(__dirname, "webview-checks.js")),
    ],
  }),
);

const dom = cp.execFileSync(
  chrome,
  [
    "--headless=new",
    "--disable-gpu",
    "--allow-file-access-from-files",
    "--window-size=1200,800",
    "--virtual-time-budget=10000",
    "--dump-dom",
    `${url(page)}?theme=dark`,
  ],
  { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] },
);
const m = /<pre id="uh-test-result">([\s\S]*?)<\/pre>/.exec(dom);
if (!m) {
  console.log("no result block; the checks did not finish");
  process.exit(1);
}
const decode = (s) =>
  s
    .replace(/&lt;/g, "<")
    .replace(/&gt;/g, ">")
    .replace(/&quot;/g, '"')
    .replace(/&amp;/g, "&");
const results = JSON.parse(decode(m[1]));
let failed = 0;
for (const r of results) {
  if (!r.ok) failed++;
  console.log(
    `${r.ok ? "ok  " : "FAIL"} ${r.name}${r.info ? `  (${r.info})` : ""}`,
  );
}
console.log(`\n${results.length - failed}/${results.length} passed`);
process.exit(failed ? 1 : 0);
