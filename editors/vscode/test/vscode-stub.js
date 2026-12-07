// Minimal stand-in for the `vscode` module: enough of the API surface for
// extension.js to activate and run outside VS Code. Records registrations.
function createStub(settings) {
  const rec = {
    commands: new Map(),
    executed: [],
    treeViews: new Map(),
    serializers: new Map(),
    codeLensProviders: [],
    contentProviders: new Map(),
    decorationProviders: [],
    callHierarchyProviders: [],
    commentControllers: [],
    clipboard: "",
    // Answers for showQuickPick / showInputBox, consumed in order: a
    // function (items or options) => choice, or a value. Default: the
    // first item / undefined.
    picks: [],
    inputs: [],
    quickPicks: [],
    statusItems: [],
    panels: [],
    messages: [],
    opened: [],
    context: new Map(),
    configListeners: new Set(),
    // Cancellation tokens handed to withProgress tasks, newest last.
    progress: [],
  };

  class EventEmitter {
    constructor() {
      this.listeners = new Set();
      this.event = (fn) => {
        this.listeners.add(fn);
        return { dispose: () => this.listeners.delete(fn) };
      };
    }
    fire(v) {
      for (const fn of Array.from(this.listeners)) fn(v);
    }
    dispose() {
      this.listeners.clear();
    }
  }

  class Uri {
    constructor(fsPath, scheme, query) {
      this.fsPath = fsPath;
      this.path = fsPath;
      this.scheme = scheme || "file";
      this.query = query || "";
    }
    static file(p) {
      return new Uri(p, "file");
    }
    static from(c) {
      return new Uri(c.path, c.scheme, c.query);
    }
    static joinPath(base, ...parts) {
      return new Uri([base.fsPath].concat(parts).join("/"), base.scheme);
    }
    toString() {
      return `${this.scheme}://${this.fsPath}${this.query ? `?${this.query}` : ""}`;
    }
  }

  class Position {
    constructor(line, character) {
      this.line = line;
      this.character = character;
    }
  }
  class Range {
    constructor(a, b, c, d) {
      if (typeof a === "number") {
        this.start = new Position(a, b);
        this.end = new Position(c, d);
      } else {
        this.start = a;
        this.end = b;
      }
    }
  }
  class TreeItem {
    constructor(label, collapsibleState) {
      this.label = label;
      this.collapsibleState = collapsibleState;
    }
  }
  class ThemeIcon {
    constructor(id, color) {
      this.id = id;
      this.color = color;
    }
  }
  ThemeIcon.File = new ThemeIcon("file");
  ThemeIcon.Folder = new ThemeIcon("folder");
  class FileDecoration {
    constructor(badge, tooltip, color) {
      this.badge = badge;
      this.tooltip = tooltip;
      this.color = color;
    }
  }
  class MarkdownString {
    constructor(value) {
      this.value = value;
    }
  }
  class CallHierarchyItem {
    constructor(kind, name, detail, uri, range, selectionRange) {
      Object.assign(this, { kind, name, detail, uri, range, selectionRange });
    }
  }
  class CallHierarchyIncomingCall {
    constructor(from, fromRanges) {
      this.from = from;
      this.fromRanges = fromRanges;
    }
  }
  class CallHierarchyOutgoingCall {
    constructor(to, fromRanges) {
      this.to = to;
      this.fromRanges = fromRanges;
    }
  }
  class ThemeColor {
    constructor(id) {
      this.id = id;
    }
  }
  class CodeLens {
    constructor(range, command) {
      this.range = range;
      this.command = command;
    }
  }

  const disposable = { dispose() {} };
  const config = Object.assign({}, settings || {});

  function makePanel(viewType) {
    const received = new EventEmitter();
    const disposed = new EventEmitter();
    const panel = {
      viewType,
      viewColumn: 2,
      posted: [],
      webview: {
        html: "",
        options: {},
        cspSource: "vscode-resource:",
        asWebviewUri: (u) => new Uri(u.fsPath, "vscode-resource"),
        postMessage(m) {
          panel.posted.push(m);
          return Promise.resolve(true);
        },
        onDidReceiveMessage: received.event,
      },
      reveal() {},
      onDidDispose: disposed.event,
      dispose() {
        disposed.fire();
      },
      receive: (m) => received.fire(m),
    };
    rec.panels.push(panel);
    return panel;
  }

  const vscode = {
    EventEmitter,
    Uri,
    Position,
    Range,
    TreeItem,
    ThemeIcon,
    ThemeColor,
    CodeLens,
    FileDecoration,
    MarkdownString,
    CallHierarchyItem,
    CallHierarchyIncomingCall,
    CallHierarchyOutgoingCall,
    TreeItemCollapsibleState: { None: 0, Collapsed: 1, Expanded: 2 },
    TreeItemCheckboxState: { Unchecked: 0, Checked: 1 },
    QuickPickItemKind: { Separator: -1, Default: 0 },
    CommentMode: { Editing: 0, Preview: 1 },
    SymbolKind: { Namespace: 2, Method: 5, Interface: 10, Function: 11 },
    env: {
      clipboard: {
        writeText(t) {
          rec.clipboard = t;
          return Promise.resolve();
        },
      },
    },
    comments: {
      createCommentController(id, label) {
        const c = {
          id,
          label,
          threads: [],
          createCommentThread(uri, range, comments) {
            const t = {
              uri,
              range,
              comments,
              disposed: false,
              dispose() {
                t.disposed = true;
              },
            };
            c.threads.push(t);
            return t;
          },
          dispose() {},
        };
        rec.commentControllers.push(c);
        return c;
      },
    },
    StatusBarAlignment: { Left: 1, Right: 2 },
    ViewColumn: { Active: -1, Beside: -2, One: 1, Two: 2 },
    ProgressLocation: { SourceControl: 1, Window: 10, Notification: 15 },
    TextEditorRevealType: { InCenterIfOutsideViewport: 2 },
    ConfigurationTarget: { Global: 1, Workspace: 2 },
    commands: {
      registerCommand(id, fn) {
        if (rec.commands.has(id)) throw new Error(`duplicate command ${id}`);
        rec.commands.set(id, fn);
        return { dispose: () => rec.commands.delete(id) };
      },
      executeCommand(id, ...args) {
        rec.executed.push([id, ...args]);
        if (id === "setContext") rec.context.set(args[0], args[1]);
        const fn = rec.commands.get(id);
        return Promise.resolve(fn ? fn(...args) : undefined);
      },
    },
    window: {
      activeTextEditor: undefined,
      visibleTextEditors: [],
      createOutputChannel: () => ({
        lines: [],
        appendLine(l) {
          this.lines.push(l);
        },
        append(l) {
          this.lines.push(l);
        },
        show() {},
        dispose() {},
      }),
      createTreeView(id, opts) {
        const checks = new EventEmitter();
        const view = Object.assign(
          { visible: true, onDidChangeVisibility: () => disposable },
          { dispose() {} },
          {
            provider: opts.treeDataProvider,
            options: opts,
            onDidChangeCheckboxState: checks.event,
            // What a click on a row's checkbox does.
            check: (el, state) => checks.fire({ items: [[el, state]] }),
          },
        );
        rec.treeViews.set(id, view);
        return view;
      },
      registerFileDecorationProvider(p) {
        rec.decorationProviders.push(p);
        return disposable;
      },
      createStatusBarItem(id) {
        const item = {
          id,
          visible: false,
          show() {
            item.visible = true;
          },
          hide() {
            item.visible = false;
          },
          dispose() {},
        };
        rec.statusItems.push(item);
        return item;
      },
      createWebviewPanel: (viewType) => makePanel(viewType),
      registerWebviewPanelSerializer(viewType, s) {
        rec.serializers.set(viewType, s);
        return disposable;
      },
      withProgress(_opts, task) {
        const listeners = new Set();
        const token = {
          onCancellationRequested(fn) {
            listeners.add(fn);
            return disposable;
          },
          cancel() {
            for (const fn of listeners) fn();
          },
        };
        rec.progress.push(token);
        return task({ report() {} }, token);
      },
      showInformationMessage: (m) => {
        rec.messages.push(["info", m]);
        return Promise.resolve();
      },
      showWarningMessage: (m) => {
        rec.messages.push(["warn", m]);
        return Promise.resolve();
      },
      showErrorMessage: (m) => {
        rec.messages.push(["error", m]);
        return Promise.resolve();
      },
      showQuickPick(items, options) {
        rec.quickPicks.push({ items, options });
        const real = items.filter((i) => i.kind !== -1);
        if (!rec.picks.length) return Promise.resolve(real[0]);
        const next = rec.picks.shift();
        return Promise.resolve(
          typeof next === "function" ? next(real, options) : next,
        );
      },
      async showInputBox(options) {
        const next = rec.inputs.shift();
        const value = typeof next === "function" ? next(options) : next;
        if (value !== undefined && options && options.validateInput) {
          const problem = await options.validateInput(value);
          if (problem) {
            rec.messages.push(["invalid", problem]);
            return undefined;
          }
        }
        return value;
      },
      showTextDocument(uri, opts) {
        rec.opened.push({ uri, opts });
        return Promise.resolve({ revealRange() {} });
      },
      onDidChangeTextEditorSelection: () => disposable,
      onDidChangeActiveTextEditor: () => disposable,
      onDidChangeActiveColorTheme: () => disposable,
    },
    workspace: {
      workspaceFolders: [],
      getWorkspaceFolder: () => undefined,
      getConfiguration: () => ({
        get: (k, d) => (k in config ? config[k] : d),
        update: (k, v) => {
          config[k] = v;
          const e = { affectsConfiguration: (sec) => sec === `uh.${k}` };
          for (const fn of Array.from(rec.configListeners)) fn(e);
          return Promise.resolve();
        },
      }),
      onDidSaveTextDocument: () => disposable,
      registerTextDocumentContentProvider(scheme, p) {
        rec.contentProviders.set(scheme, p);
        return disposable;
      },
      onDidChangeConfiguration(fn) {
        rec.configListeners.add(fn);
        return { dispose: () => rec.configListeners.delete(fn) };
      },
    },
    languages: {
      registerCodeLensProvider(selector, provider) {
        rec.codeLensProviders.push(provider);
        return disposable;
      },
      registerCallHierarchyProvider(selector, provider) {
        rec.callHierarchyProviders.push({ selector, provider });
        return disposable;
      },
    },
  };
  return { vscode, rec, config };
}

module.exports = { createStub };
