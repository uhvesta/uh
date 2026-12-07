// Stands in for VS Code's webview host when webview.html is opened as a
// plain page: applies theme variables and supplies acquireVsCodeApi(),
// forwarding the webview's messages to the parent (mock workbench) page.
(() => {
  const params = new URLSearchParams(location.search);
  window.uhApplyTheme(params.get("theme") || "dark", document);
  let saved;
  const sent = [];
  window.__uhSent = sent;
  window.acquireVsCodeApi = () => ({
    postMessage(msg) {
      sent.push(msg);
      if (window.parent && window.parent !== window) {
        window.parent.postMessage({ uhWebview: msg }, "*");
      }
    },
    getState() {
      return saved;
    },
    setState(s) {
      saved = s;
      return s;
    },
  });
})();
