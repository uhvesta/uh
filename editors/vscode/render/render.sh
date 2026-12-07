#!/usr/bin/env bash
# Renders the Call Graph webview inside a mock VS Code workbench to PNG.
#
#   UH_BIN=/path/to/uh editors/vscode/render/render.sh [out-dir]
#
# Needs `uh`, Google Chrome and a Node runtime (`node`, or VS Code's own
# binary run with ELECTRON_RUN_AS_NODE=1).
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
repo="$(cd "$here/../../.." && pwd)"
out="${1:-$here/out}"
uh="${UH_BIN:-uh}"
chrome="${CHROME:-/Applications/Google Chrome.app/Contents/MacOS/Google Chrome}"
code_bin="/Applications/Visual Studio Code.app/Contents/MacOS/Code"

run_node() {
	if command -v node >/dev/null 2>&1; then
		node "$@"
	else
		ELECTRON_RUN_AS_NODE=1 "$code_bin" "$@"
	fi
}

mkdir -p "$out"
# UH_REUSE_JSON=1 keeps demo.json / crates.json already in <out-dir>.
for pair in "demo:examples/demo" "crates:crates"; do
	name="${pair%%:*}"
	if [ -z "${UH_REUSE_JSON:-}" ] || [ ! -s "$out/$name.json" ]; then
		"$uh" graph "$repo/${pair#*:}" --json --progress off >"$out/$name.json"
	fi
done
run_node "$here/build.js" "$out" >/dev/null

for page in "$out"/vscode-*.html; do
	name="$(basename "$page" .html)"
	"$chrome" --headless=new --disable-gpu --hide-scrollbars \
		--allow-file-access-from-files --window-size=1600,1000 \
		--virtual-time-budget=5000 --screenshot="$out/$name.png" \
		"file://$page" 2>/dev/null
	# Second pass: what the webview reported (draw and layout times, errors).
	"$chrome" --headless=new --disable-gpu --allow-file-access-from-files \
		--window-size=1600,1000 --virtual-time-budget=5000 --dump-dom \
		"file://$page" 2>/dev/null |
		sed -n 's/.*<pre id="uh-rendered" hidden="">\(.*\)<\/pre>.*/\1/p' |
		sed 's/&quot;/"/g' >"$out/$name.rendered.json"
	echo "$out/$name.png  $(run_node "$here/summary.js" "$out/$name.rendered.json")"
done
