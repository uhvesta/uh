// Builds a scratch git repository for the review tests and screenshots: a
// copy of examples/demo on `main`, a `feature/refunds` branch with three
// commits (edits in several languages, an added file, a deleted file, a
// rename, a binary file, a path with spaces, a CRLF file), one later commit
// on `main` (so the merge base is not its tip), a tag, and optionally
// uncommitted edits plus an untracked file. Uses its own git identity and
// ignores the user's git configuration.
//
//   node test/review-repo.js <dir>     # also runnable by hand
const cp = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const demo = path.resolve(__dirname, "../../../examples/demo");

const GIT_ENV = {
  GIT_CONFIG_GLOBAL: "/dev/null",
  GIT_CONFIG_NOSYSTEM: "1",
  GIT_AUTHOR_NAME: "Review Test",
  GIT_AUTHOR_EMAIL: "review@example.invalid",
  GIT_COMMITTER_NAME: "Review Test",
  GIT_COMMITTER_EMAIL: "review@example.invalid",
  GIT_TERMINAL_PROMPT: "0",
};

function makeReviewRepo(dir, options) {
  const opts = Object.assign({ uncommitted: true }, options || {});
  fs.rmSync(dir, { recursive: true, force: true });
  fs.mkdirSync(dir, { recursive: true });
  let clock = 1750000000;
  const git = (...args) => {
    const date = `${clock} +0000`;
    return cp
      .execFileSync("git", args, {
        cwd: dir,
        env: Object.assign({}, process.env, GIT_ENV, {
          GIT_AUTHOR_DATE: date,
          GIT_COMMITTER_DATE: date,
        }),
        stdio: ["ignore", "pipe", "pipe"],
      })
      .toString("utf8")
      .trim();
  };
  const file = (rel) => path.join(dir, rel);
  const write = (rel, text) => {
    fs.mkdirSync(path.dirname(file(rel)), { recursive: true });
    fs.writeFileSync(file(rel), text);
  };
  const edit = (rel, from, to) => {
    const before = fs.readFileSync(file(rel), "utf8");
    if (!before.includes(from)) throw new Error(`${rel}: no '${from}'`);
    fs.writeFileSync(file(rel), before.replace(from, to));
  };
  const commit = (msg) => {
    clock += 3600;
    git("add", "-A");
    git("commit", "-q", "-m", msg);
    return git("rev-parse", "HEAD");
  };

  // ---- main
  git("init", "-q", "-b", "main");
  git("config", "core.autocrlf", "false");
  fs.cpSync(demo, dir, { recursive: true });
  write(
    "go/legacy.go",
    [
      "package ledger",
      "",
      "// LegacyBalance predates LedgerBackend. Nothing calls it any more.",
      "func LegacyBalance(m *MemoryLedger, accountID string) int64 {",
      "\treturn m.Balance(accountID)",
      "}",
      "",
      "func legacyHasFunds(m *MemoryLedger, accountID string, cents int64) bool {",
      "\treturn LegacyBalance(m, accountID) >= cents",
      "}",
      "",
    ].join("\n"),
  );
  write(
    "python/fees.py",
    [
      "FEE_TABLE_BPS = {",
      '    "card": 290,',
      '    "ach": 80,',
      '    "wire": 45,',
      "}",
      "",
      "",
      "def fee_bps_for(channel: str) -> int:",
      "    return FEE_TABLE_BPS.get(channel.lower(), 300)",
      "",
      "",
      "def fee_cents(amount_cents: int, channel: str) -> int:",
      "    return (amount_cents * fee_bps_for(channel)) // 10_000",
      "",
    ].join("\n"),
  );
  write(
    "docs/release notes.md",
    "# Release notes\n\n## 0.1\n\n- Transfers between accounts.\n- Fee estimates.\n",
  );
  write("win/crlf.txt", "first line\r\nsecond line\r\nthird line\r\n");
  fs.mkdirSync(file("assets"), { recursive: true });
  fs.writeFileSync(
    file("assets/logo.bin"),
    Buffer.from([0x89, 0x50, 0x4e, 0x47, 0, 1, 2, 3, 0xff, 0xfe, 0, 0, 9, 9]),
  );
  const initial = commit("Initial import of the demo");
  git("tag", "v0.1");

  // ---- feature/refunds
  git("checkout", "-q", "-b", "feature/refunds");
  edit(
    "go/ledger.go",
    '\tif deltaCents == 0 {\n\t\treturn errors.New("delta must be non-zero")\n\t}\n',
    "\tif deltaCents == 0 {\n\t\treturn ErrZeroDelta\n\t}\n",
  );
  edit(
    "go/ledger.go",
    "// LedgerBackend abstracts",
    '// ErrZeroDelta is returned for a posting that would change nothing.\nvar ErrZeroDelta = errors.New("delta must be non-zero")\n\n// LedgerBackend abstracts',
  );
  edit(
    "go/ledger.go",
    "func (m *MemoryLedger) JournalLen() int {\n\tm.mu.RLock()\n\tdefer m.mu.RUnlock()\n\treturn len(m.journal)\n}\n\n",
    "",
  );
  edit(
    "go/ledger.go",
    "func (m *MemoryLedger) SnapshotBalances()",
    "// Reverse posts the opposite of the last entry for an account.\n" +
      "func (m *MemoryLedger) Reverse(accountID string) error {\n" +
      "\tm.mu.RLock()\n" +
      "\tvar last *EntryRecord\n" +
      "\tfor i := len(m.journal) - 1; i >= 0; i-- {\n" +
      "\t\tif m.journal[i].AccountID == accountID {\n" +
      "\t\t\tlast = &m.journal[i]\n" +
      "\t\t\tbreak\n" +
      "\t\t}\n" +
      "\t}\n" +
      "\tm.mu.RUnlock()\n" +
      "\tif last == nil {\n" +
      '\t\treturn errors.New("nothing to reverse")\n' +
      "\t}\n" +
      "\treturn m.PostEntry(accountID, -last.DeltaCents)\n" +
      "}\n\n" +
      "func (m *MemoryLedger) SnapshotBalances()",
  );
  commit("ledger: ErrZeroDelta, Reverse; drop JournalLen");

  write(
    "go/refund.go",
    [
      "package ledger",
      "",
      'import "errors"',
      "",
      "// RefundRequest undoes part or all of an earlier transfer.",
      "type RefundRequest struct {",
      "\tOriginal    TransferReceipt",
      "\tFromAccount string",
      "\tToAccount   string",
      "\tAmountCents int64",
      "}",
      "",
      "func (s *TransferService) validateRefund(req RefundRequest) error {",
      "\tif req.AmountCents <= 0 {",
      '\t\treturn errors.New("refund amount must be positive")',
      "\t}",
      "\tif req.AmountCents > req.Original.SettledCents {",
      '\t\treturn errors.New("refund exceeds the settled amount")',
      "\t}",
      "\tif err := s.ValidateAccount(req.FromAccount); err != nil {",
      "\t\treturn err",
      "\t}",
      "\treturn s.ValidateAccount(req.ToAccount)",
      "}",
      "",
      "// ExecuteRefund moves the money back and returns the platform fee share.",
      "func (s *TransferService) ExecuteRefund(req RefundRequest) (*TransferReceipt, error) {",
      "\tif err := s.validateRefund(req); err != nil {",
      "\t\treturn nil, err",
      "\t}",
      "\tfee := s.refundedFee(req)",
      "\tif err := s.backend.PostEntry(req.ToAccount, -req.AmountCents); err != nil {",
      "\t\treturn nil, err",
      "\t}",
      "\tif err := s.backend.PostEntry(req.FromAccount, req.AmountCents+fee); err != nil {",
      "\t\treturn nil, err",
      "\t}",
      "\tif fee > 0 {",
      "\t\tif err := s.backend.PostEntry(s.feeAccount, -fee); err != nil {",
      "\t\t\treturn nil, err",
      "\t\t}",
      "\t}",
      "\treturn &TransferReceipt{",
      "\t\tReference:     req.Original.Reference,",
      "\t\tAmountCents:   -req.AmountCents,",
      "\t\tFeeCents:      -fee,",
      "\t\tSettledCents:  -(req.AmountCents + fee),",
      "\t\tSourceBalance: s.backend.Balance(req.FromAccount),",
      "\t\tDestBalance:   s.backend.Balance(req.ToAccount),",
      "\t}, nil",
      "}",
      "",
      "func (s *TransferService) refundedFee(req RefundRequest) int64 {",
      "\tif req.Original.SettledCents == 0 {",
      "\t\treturn 0",
      "\t}",
      "\treturn s.ComputeTransferFee(req.AmountCents)",
      "}",
      "",
    ].join("\n"),
  );
  edit(
    "go/service.go",
    "\tfee := s.ComputeTransferFee(req.AmountCents)\n\tsettled := req.AmountCents - fee\n",
    "\tquote, err := s.EstimateNetTransfer(req.AmountCents, req.Currency)\n\tif err != nil {\n\t\treturn nil, err\n\t}\n\tfee, settled := quote.FeeCents, quote.SettledCents\n",
  );
  fs.rmSync(file("go/legacy.go"));
  fs.renameSync(file("python/fees.py"), file("python/fee_table.py"));
  edit(
    "python/fee_table.py",
    '    "wire": 45,\n',
    '    "wire": 45,\n    "sepa": 35,\n',
  );
  edit(
    "python/router.py",
    "        fee_cents = (amount_cents * chosen.fee_bps) // 10_000\n        return chosen.name, fee_cents\n",
    "        fee_cents = self._fee_for(amount_cents, chosen)\n        return chosen.name, fee_cents\n\n" +
      "    def _fee_for(self, amount_cents: int, channel: ChannelOption) -> int:\n" +
      "        return max(1, (amount_cents * channel.fee_bps) // 10_000)\n",
  );
  commit("refunds: ExecuteRefund, fee table rename, drop legacy helpers");

  edit(
    "docs/release notes.md",
    "- Fee estimates.\n",
    "- Fee estimates.\n\n## 0.2\n\n- Refunds.\n- SEPA fees.\n",
  );
  fs.writeFileSync(
    file("assets/logo.bin"),
    Buffer.from([
      0x89, 0x50, 0x4e, 0x47, 0, 4, 5, 6, 0xff, 0xfe, 0, 0, 7, 7, 7,
    ]),
  );
  write("win/crlf.txt", "first line\r\nsecond line, edited\r\nthird line\r\n");
  edit(
    "rust/pricing.rs",
    "        1 => 150,\n        2 => 275,\n",
    "        1 => 150,\n        2 => 300,\n        3 => 350,\n",
  );
  const head = commit("docs, assets and tier discounts");

  // ---- main moves on after the branch point
  git("checkout", "-q", "main");
  edit(
    "docs/release notes.md",
    "# Release notes\n",
    "# Release notes\n\nSee the changelog.\n",
  );
  const mainTip = commit("docs: point at the changelog");
  git("checkout", "-q", "feature/refunds");

  // ---- uncommitted work on the branch
  if (opts.uncommitted) {
    edit(
      "java/PaymentProcessor.java",
      '            throw new IllegalArgumentException("amountCents must be positive");\n',
      '            throw new IllegalArgumentException("amountCents must be positive: " + amountCents);\n',
    );
    edit(
      "go/refund.go",
      "\tif req.AmountCents > req.Original.SettledCents {\n",
      "\tif req.FromAccount == req.ToAccount {\n" +
        '\t\treturn errors.New("refund accounts must differ")\n' +
        "\t}\n" +
        "\tif req.AmountCents > req.Original.SettledCents {\n",
    );
    write("notes/todo.txt", "untracked scratch file\n");
  }
  return {
    dir,
    initial,
    head,
    mainTip,
    branch: "feature/refunds",
    env: GIT_ENV,
  };
}

module.exports = { makeReviewRepo, GIT_ENV };

/**
 * Rewrites test/review-fixture.json: the payloads `uh review --json` prints
 * for the repository above (branch comparison and uncommitted changes),
 * without the parts no test reads. Run after examples/demo or the payload
 * changes: `node test/review-repo.js <scratch dir> --fixture <uh binary>`.
 */
function writeFixture(dir, uh) {
  const repo = makeReviewRepo(path.join(dir, "repo"));
  const env = Object.assign({}, process.env, GIT_ENV, {
    UHDIFF_CONFIG: path.join(dir, "cfg", "config.toml"),
    XDG_CONFIG_HOME: path.join(dir, "cfg"),
    XDG_CACHE_HOME: path.join(dir, "cache"),
  });
  const run = (...args) => {
    const raw = JSON.parse(
      cp.execFileSync(uh, ["review", repo.dir].concat(args, "--json"), {
        env,
        maxBuffer: 1 << 28,
        stdio: ["ignore", "pipe", "ignore"],
      }),
    );
    for (const k of ["gh_auth", "ui_settings", "source_cache"]) delete raw[k];
    raw.source.repo_path = "<repo>";
    if (raw.source.compare) delete raw.source.compare.command;
    return raw;
  };
  const out = path.join(__dirname, "review-fixture.json");
  fs.writeFileSync(
    out,
    `${JSON.stringify({ branch: run("main...feature/refunds"), uncommitted: run() })}\n`,
  );
  return out;
}

module.exports.writeFixture = writeFixture;

if (require.main === module) {
  const [dir, flag, uh] = process.argv.slice(2);
  if (!dir || (flag && (flag !== "--fixture" || !uh))) {
    console.error("usage: review-repo.js <dir> [--fixture <uh binary>]");
    process.exit(2);
  }
  if (flag) console.log(writeFixture(path.resolve(dir), path.resolve(uh)));
  else console.log(JSON.stringify(makeReviewRepo(path.resolve(dir)), null, 2));
}
