// HTML shell of the Call Graph webview. Used by extension.js with
// `webview.asWebviewUri` URIs and by render/build.js with file:// URIs.

function escapeAttr(s) {
  return String(s)
    .replace(/&/g, "&amp;")
    .replace(/"/g, "&quot;")
    .replace(/</g, "&lt;");
}

/**
 * @param {{cspSource: string, nonce: string, styleUri: string,
 *   scriptUris: string[], prelude?: string[]}} o
 */
function webviewHtml(o) {
  const csp = [
    "default-src 'none'",
    `style-src ${o.cspSource}`,
    `img-src ${o.cspSource} data:`,
    `font-src ${o.cspSource}`,
    `script-src 'nonce-${o.nonce}'`,
  ].join("; ");
  const scripts = (o.prelude || [])
    .concat(o.scriptUris)
    .map(
      (src) =>
        `    <script nonce="${escapeAttr(o.nonce)}" ` +
        `src="${escapeAttr(src)}"></script>`,
    )
    .join("\n");
  return `<!doctype html>
<html lang="en">
  <head>
    <meta charset="utf-8" />
    <meta http-equiv="Content-Security-Policy" content="${escapeAttr(csp)}" />
    <meta name="viewport" content="width=device-width, initial-scale=1" />
    <link rel="stylesheet" href="${escapeAttr(o.styleUri)}" />
    <title>Call Graph</title>
  </head>
  <body>
    <div id="app" class="app" data-state="loading">
      <div class="toolbar" role="toolbar" aria-label="Call graph controls">
        <div class="search">
          <input id="search" type="search" placeholder="Go to symbol…"
            aria-label="Search symbols" autocomplete="off" spellcheck="false"
            role="combobox" aria-expanded="false" aria-controls="results" />
          <ul id="results" class="results" role="listbox" hidden></ul>
        </div>
        <div class="seg" role="radiogroup" aria-label="View">
          <button id="mode-file" role="radio" aria-checked="false" hidden
            >File</button>
          <button id="mode-focus" role="radio" aria-checked="true"
            title="Show the focused symbol's neighbourhood">Focus</button>
          <button id="mode-all" role="radio" aria-checked="false"
            title="Show the whole graph when it is small enough">All</button>
          <button id="mode-gaps" role="radio" aria-checked="false"
            title="Unresolved calls and external boundaries">Gaps</button>
        </div>
        <div class="stepper" title="Caller hops shown left of the focus">
          <span class="stepper-label">Callers</span>
          <button id="up-dec" aria-label="Fewer caller hops">−</button>
          <span id="up-val" class="stepper-val" aria-live="polite">2</span>
          <button id="up-inc" aria-label="More caller hops">+</button>
        </div>
        <div class="stepper" title="Callee hops shown right of the focus">
          <span class="stepper-label">Callees</span>
          <button id="down-dec" aria-label="Fewer callee hops">−</button>
          <span id="down-val" class="stepper-val" aria-live="polite">2</span>
          <button id="down-inc" aria-label="More callee hops">+</button>
        </div>
        <div class="toggles">
          <button id="toggle-ext" class="toggle" aria-pressed="true"
            title="Show external boundaries (stdlib and dependencies)"
            >External</button>
          <button id="toggle-tests" class="toggle" aria-pressed="true"
            title="Show test callables">Tests</button>
          <button id="toggle-edges" class="toggle" aria-pressed="false"
            title="Also draw shortcut and sibling calls between shown nodes"
            >All edges</button>
          <button id="toggle-layers" class="toggle" aria-pressed="false"
            title="Columns by topo_layer instead of hops from the focus"
            >Topo layers</button>
        </div>
        <div class="spacer"></div>
        <div class="zoom">
          <button id="zoom-out" class="icon" aria-label="Zoom out"
            title="Zoom out (-)">−</button>
          <button id="zoom-fit" class="icon wide" aria-label="Fit to view"
            title="Fit (0)"><span id="zoom-val">100%</span></button>
          <button id="zoom-in" class="icon" aria-label="Zoom in"
            title="Zoom in (+)">+</button>
        </div>
      </div>
      <div class="crumbs" id="crumbs" aria-live="polite"></div>
      <div class="stage" id="stage" tabindex="-1">
        <svg id="canvas" class="canvas" role="group"
          aria-label="Call graph" xmlns="http://www.w3.org/2000/svg">
          <defs id="defs"></defs>
          <g id="viewport"><g id="edges"></g><g id="nodes"></g></g>
        </svg>
        <div id="message" class="message" hidden></div>
        <div id="hover" class="hover" role="tooltip" hidden></div>
      </div>
      <div id="legend" class="legend" aria-hidden="true"></div>
      <div id="details-bar" class="details-bar" role="separator"
        aria-orientation="horizontal" aria-controls="details" hidden
        title="Drag to resize the details">
        <button id="details-toggle" class="details-toggle" aria-expanded="true"
          aria-controls="details">Details</button>
      </div>
      <section id="details" class="details" aria-label="Selection details"
        aria-live="polite"></section>
    </div>
${scripts}
  </body>
</html>
`;
}

function makeNonce() {
  const chars =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
  let s = "";
  for (let i = 0; i < 32; i++) {
    s += chars.charAt(Math.floor(Math.random() * chars.length));
  }
  return s;
}

module.exports = { webviewHtml, makeNonce };
