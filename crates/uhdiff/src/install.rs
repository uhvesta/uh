//! Agent plugin and explicit-only skills installer for `uh install`.
//!
//! Installs two explicit-invocation-only skills (`uhdiff-local-review` and
//! `uhdiff-github-review`) into supported coding agent harnesses:
//!
//! - **Claude Code**: `~/.claude/skills/<skill>/SKILL.md`
//! - **Codex**: `~/.codex/skills/<skill>/SKILL.md` + `agents/openai.yaml`
//! - **Antigravity**: `~/.gemini/config/plugins/uhdiff/` (`plugin.json` + `skills/<skill>/SKILL.md`)
//! - **`OpenCode`**: `~/.config/opencode/skills/<skill>/SKILL.md`
//! - **GitHub Copilot**: `~/.copilot/skills/<skill>/SKILL.md`
//!
//! Every managed directory carries a `.managed-by-uhdiff` marker file so
//! re-runs are idempotent and user-owned directories are never overwritten or
//! removed.

use alloc::collections::{BTreeMap, BTreeSet};
use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process;

use clap::{Args, ValueEnum};
use serde::Serialize;

/// Marker file placed inside every directory managed by `uh install`.
const MARKER_FILENAME: &str = ".managed-by-uhdiff";

/// Contents written into `.managed-by-uhdiff`.
const MARKER_CONTENTS: &str = "\
Installed and managed by `uh install`.\n\
Delete this file to keep your own edits; `uh install` will then leave this directory untouched.\n";

/// Name of the local review skill.
const SKILL_LOCAL_REVIEW_NAME: &str = "uhdiff-local-review";

/// Name of the GitHub PR review skill.
const SKILL_GITHUB_REVIEW_NAME: &str = "uhdiff-github-review";

/// Relative path for Codex's explicit-invocation policy file inside a skill directory.
const CODEX_POLICY_REL_PATH: &str = "agents/openai.yaml";

/// Codex skill policy disabling implicit model invocation.
const CODEX_POLICY_CONTENTS: &str = "policy:\n  allow_implicit_invocation: false\n";

/// Antigravity plugin directory name under `~/.gemini/config/plugins/`.
const PLUGIN_NAME: &str = "uhdiff";

/// Plugin version embedded from Cargo package metadata.
const PLUGIN_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Plugin description written into Antigravity's `plugin.json`.
const PLUGIN_DESCRIPTION: &str =
    "Explicit user-invoked skills for launching local and GitHub PR code reviews with uhdiff.";

/// Embedded `SKILL.md` for `uhdiff-local-review`.
const SKILL_LOCAL_REVIEW_MD: &str = "\
---
name: uhdiff-local-review
description: Explicit user-only skill. Launch or queue a local uh review for working tree changes, a commit range, or a branch diff against main. Do not auto-invoke; run only when explicitly requested by the user.
disable-model-invocation: true
user-invocable: true
---

# Local Code Review with `uhdiff`

**Explicit invocation only:** Never trigger this skill automatically. Run it only when the user explicitly asks to launch or queue a `uhdiff` local review.

## Option A -- Add to the Review Queue (`uh queue`, recommended when submitting a titled summary or reviewing multiple diffs)

1. Submit the local repo/branch with an optional title, Markdown description (rendered in the pre-code `Overview` tab), and `--ephemeral` flag (1-click Discard after looking):
   - `uh queue add . --target main --head HEAD --title \"Short summary\" --body \"Markdown overview...\" --ephemeral`
   - Omit `--head` to diff uncommitted working-tree changes against `--target`.
   - `uhdiff` automatically diffs against `git merge-base <target> <head>` (`origin/main...HEAD` semantics) and flags any merge conflicts via read-only `git merge-tree`.
2. Open the two-column Review Queue Home Page (`Pull Requests` | `Local Diffs & Draft Branches`):
   - `uh queue --open` (or `uh queue` headless to print the localhost URL).

## Option B -- Direct Single-Diff Review (`uh review`, pure/stateless)

1. Identify the target repository path (default `.`) and diff scope:
   - Uncommitted working tree changes (or latest commit if clean): `uh review .`
   - Branch diff against `main`: `uh review . main...HEAD`
   - Explicit revision range: `uh review . <base>..<head>` or `uh review . --base <rev> --head <rev>`
   - Unified patch file or stdin: `uh review . --diff <path-or-dash>`
2. Choose options:
   - Add `--open` to open the browser automatically; omit `--open` to print `http://127.0.0.1:<port>` headlessly.
   - Add `--ast-diff` to start with opt-in structural AST token diff enabled (off by default).
   - Optionally pass `--port <port>` or `--dump-html <path>` for a static snapshot.
3. Run the server in the background and share the printed URL with the user (noting inline diffs, `moved` symbol detection, call/type graphs, opt-in AST Diff, and inline draft comments with 1-click Copy as Markdown).
";

/// Embedded `SKILL.md` for `uhdiff-github-review`.
const SKILL_GITHUB_REVIEW_MD: &str = "\
---
name: uhdiff-github-review
description: Explicit user-only skill. Launch or queue a local uh review for a GitHub pull request URL. Do not auto-invoke; run only when explicitly requested by the user.
disable-model-invocation: true
user-invocable: true
---

# GitHub PR Review with `uhdiff`

**Explicit invocation only:** Never trigger this skill automatically. Run it only when the user explicitly asks to review a GitHub pull request with `uhdiff`.

## Steps

1. Confirm the GitHub PR URL (`https://github.com/<owner>/<repo>/pull/<number>` or GitHub Enterprise equivalent).
2. Handle `gh` CLI authentication when multiple accounts exist:
   - Pass `--gh-account <login>` to override the account for this review.
   - To persist a default account in `~/.config/uhdiff/config.toml`, run `uh config set default_gh_account <login>`.
3. Launch or queue the PR review:
   - **Review Queue Home Page (with PR description Overview, manual refresh, merge-conflict badges, and inline comments with Copy as Markdown / Post to GitHub):**
     - `uh queue add <github-pr-url>`
     - `uh queue --open` (or `uh queue` headless to print the URL)
   - **Direct single-PR review (pure/stateless):**
     - `uh review <github-pr-url>` (add `--open` to launch browser, `--ast-diff` for opt-in structural AST diff)
4. Run the server in the background, capture the listening URL (`http://127.0.0.1:<port>`), and present it cleanly so the user can inspect the PR description, call/type graphs, `moved` symbols, and inline diffs.
";

/// Monotonic counter used to generate unique staging directory names.
static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);

/// CLI arguments for `uh install`.
#[derive(Debug, Clone, Default, Args)]
pub(crate) struct InstallArgs {
    /// Target agent harnesses to install or uninstall (`claude`, `codex`, `antigravity`, `opencode`, `copilot`, or `all`).
    /// When omitted during install, targets every detected harness. When omitted during uninstall, targets all harnesses.
    #[arg(long, value_enum, value_delimiter = ',')]
    pub target: Vec<TargetArg>,
    /// Remove installed `uhdiff` skills and plugin files instead of installing.
    #[arg(long)]
    pub uninstall: bool,
    /// Show planned changes without writing or deleting any files.
    #[arg(long)]
    pub dry_run: bool,
    /// Override `$HOME` for hermetic installation or testing.
    #[arg(long)]
    pub home: Option<PathBuf>,
}

/// CLI value enum for `--target`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, ValueEnum)]
pub(crate) enum TargetArg {
    /// Claude Code (`~/.claude/skills/`).
    #[value(alias = "claude-code")]
    Claude,
    /// Codex (`~/.codex/skills/`).
    Codex,
    /// Antigravity (`~/.gemini/config/plugins/uhdiff/`).
    #[value(alias = "agy")]
    Antigravity,
    /// `OpenCode` (`~/.config/opencode/skills/`).
    Opencode,
    /// GitHub Copilot (`~/.copilot/skills/`).
    Copilot,
    /// All five supported agent harnesses.
    All,
}

/// Supported coding agent harnesses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Harness {
    /// Claude Code.
    Claude,
    /// `OpenAI` Codex.
    Codex,
    /// Antigravity.
    Antigravity,
    /// `OpenCode`.
    Opencode,
    /// GitHub Copilot.
    Copilot,
}

impl Harness {
    /// All supported harnesses in canonical display order.
    pub(crate) const ALL: [Self; 5] = [
        Self::Claude,
        Self::Codex,
        Self::Antigravity,
        Self::Opencode,
        Self::Copilot,
    ];

    /// Canonical lowercase identifier for this harness.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Claude => "claude",
            Self::Codex => "codex",
            Self::Antigravity => "antigravity",
            Self::Opencode => "opencode",
            Self::Copilot => "copilot",
        }
    }

    /// Human-friendly display name for this harness.
    pub(crate) const fn display_name(self) -> &'static str {
        match self {
            Self::Claude => "Claude Code",
            Self::Codex => "Codex",
            Self::Antigravity => "Antigravity",
            Self::Opencode => "OpenCode",
            Self::Copilot => "GitHub Copilot",
        }
    }

    /// Executable name probed on `PATH` when auto-detecting this harness.
    const fn cli_program(self) -> &'static str {
        match self {
            Self::Claude => "claude",
            Self::Codex => "codex",
            Self::Antigravity => "agy",
            Self::Opencode => "opencode",
            Self::Copilot => "copilot",
        }
    }
}

impl fmt::Display for Harness {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Outcome of installing, updating, or removing a managed skill or plugin directory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum ItemOutcome {
    /// Directory did not exist and was freshly installed.
    Installed,
    /// Managed directory existed with different contents and was updated.
    Updated,
    /// Managed directory already matched byte-for-byte.
    Unchanged,
    /// Directory existed without our marker file and was left untouched.
    KeptUserOwned,
    /// Managed directory was removed during uninstall.
    Removed,
    /// Directory was not present during uninstall.
    NotPresent,
    /// Dry-run: directory would be freshly installed.
    WouldInstall,
    /// Dry-run: managed directory would be updated.
    WouldUpdate,
    /// Dry-run: managed directory would be removed.
    WouldRemove,
}

impl ItemOutcome {
    /// Concise human-readable status label.
    const fn label(self) -> &'static str {
        match self {
            Self::Installed => "installed",
            Self::Updated => "updated",
            Self::Unchanged => "unchanged",
            Self::KeptUserOwned => "skipped (user-owned)",
            Self::Removed => "removed",
            Self::NotPresent => "not present",
            Self::WouldInstall => "would install",
            Self::WouldUpdate => "would update",
            Self::WouldRemove => "would remove",
        }
    }
}

/// Outcome for a single skill or plugin bundle installed into a harness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub(crate) struct ItemReport {
    /// Skill or plugin name (e.g. `"uhdiff-local-review"` or `"uhdiff"`).
    pub name: String,
    /// Filesystem path of the installed directory.
    pub path: PathBuf,
    /// Action taken (or planned under `--dry-run`).
    pub outcome: ItemOutcome,
}

/// Per-harness installation or uninstallation summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub(crate) struct HarnessReport {
    /// The agent harness.
    pub harness: Harness,
    /// Whether this harness was detected under `home` or on `PATH`.
    pub detected: bool,
    /// Aggregate outcome across this harness's items.
    pub outcome: ItemOutcome,
    /// Root path managed for this harness.
    pub path: PathBuf,
    /// Individual skill or plugin outcomes.
    pub items: Vec<ItemReport>,
}

/// Full report returned by [`execute_install`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub(crate) struct InstallReport {
    /// Whether `--uninstall` was requested.
    pub uninstall: bool,
    /// Whether `--dry-run` was requested.
    pub dry_run: bool,
    /// Results for each processed harness.
    pub harnesses: Vec<HarnessReport>,
}

/// Static definition of a bundled skill.
struct BundledSkill {
    /// Skill directory name and frontmatter `name`.
    name: &'static str,
    /// Full `SKILL.md` contents.
    skill_md: &'static str,
}

/// All skills bundled into `uhdiff`.
const BUNDLED_SKILLS: [BundledSkill; 2] = [
    BundledSkill {
        name: SKILL_LOCAL_REVIEW_NAME,
        skill_md: SKILL_LOCAL_REVIEW_MD,
    },
    BundledSkill {
        name: SKILL_GITHUB_REVIEW_NAME,
        skill_md: SKILL_GITHUB_REVIEW_MD,
    },
];

/// Runs `uh install` using process environment defaults and writes a human-readable summary.
pub(crate) fn run_install(args: &InstallArgs, out: &mut impl io::Write) -> io::Result<()> {
    let (home, path_env) = if let Some(override_home) = &args.home {
        // Hermetic mode: avoid probing the host's PATH when `--home` is explicitly provided.
        (override_home.clone(), None)
    } else {
        let resolved_home = env::var_os("HOME")
            .filter(|val| !val.is_empty())
            .map(PathBuf::from)
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::NotFound,
                    "HOME is not set; pass --home <path> explicitly",
                )
            })?;
        (resolved_home, env::var_os("PATH"))
    };

    let report = execute_install(args, &home, path_env.as_deref())?;
    write_report(&report, out)
}

/// Executes install or uninstall against `home` and returns a structured [`InstallReport`].
pub(crate) fn execute_install(
    args: &InstallArgs,
    home: &Path,
    path_env: Option<&OsStr>,
) -> io::Result<InstallReport> {
    let targets = resolve_targets(args, home, path_env);
    let mut harnesses = Vec::with_capacity(targets.len());

    for harness in targets {
        let detected = is_harness_detected(home, harness, path_env);
        let report = if args.uninstall {
            uninstall_harness(home, harness, detected, args.dry_run)?
        } else {
            install_harness(home, harness, detected, args.dry_run)?
        };
        harnesses.push(report);
    }

    Ok(InstallReport {
        uninstall: args.uninstall,
        dry_run: args.dry_run,
        harnesses,
    })
}

/// Formats `report` as a clean human-readable summary to `out`.
pub(crate) fn write_report(report: &InstallReport, out: &mut impl io::Write) -> io::Result<()> {
    let prefix = if report.dry_run { "[dry-run] " } else { "" };
    let verb = if report.uninstall {
        "uninstall"
    } else {
        "install"
    };

    if report.harnesses.is_empty() {
        writeln!(
            out,
            "{prefix}uhdiff {verb}: no supported agent harnesses detected (claude, codex, antigravity, opencode, copilot)."
        )?;
        writeln!(
            out,
            "Pass `--target all` or `--target claude,codex,...` to target specific harnesses."
        )?;
        return Ok(());
    }

    writeln!(out, "{prefix}uhdiff {verb} summary:")?;
    for entry in &report.harnesses {
        writeln!(
            out,
            "  {:<12} ({:<14}) : {} ({})",
            entry.harness.as_str(),
            entry.harness.display_name(),
            entry.outcome.label(),
            entry.path.display()
        )?;
        for item in &entry.items {
            writeln!(out, "    - {:<22} : {}", item.name, item.outcome.label())?;
        }
    }
    Ok(())
}

/// Resolves which harnesses to operate on based on `--target`, `--uninstall`, and detection.
fn resolve_targets(args: &InstallArgs, home: &Path, path_env: Option<&OsStr>) -> Vec<Harness> {
    if !args.target.is_empty() {
        let mut selected = BTreeSet::new();
        for target in &args.target {
            match target {
                TargetArg::Claude => {
                    let _: bool = selected.insert(Harness::Claude);
                }
                TargetArg::Codex => {
                    let _: bool = selected.insert(Harness::Codex);
                }
                TargetArg::Antigravity => {
                    let _: bool = selected.insert(Harness::Antigravity);
                }
                TargetArg::Opencode => {
                    let _: bool = selected.insert(Harness::Opencode);
                }
                TargetArg::Copilot => {
                    let _: bool = selected.insert(Harness::Copilot);
                }
                TargetArg::All => {
                    selected.extend(Harness::ALL);
                }
            }
        }
        return selected.into_iter().collect();
    }

    if args.uninstall {
        return Harness::ALL.to_vec();
    }

    Harness::ALL
        .into_iter()
        .filter(|harness| is_harness_detected(home, *harness, path_env))
        .collect()
}

/// Returns `true` if `harness` appears to be installed under `home` or on `path_env`.
fn is_harness_detected(home: &Path, harness: Harness, path_env: Option<&OsStr>) -> bool {
    if program_on_path(harness.cli_program(), path_env) {
        return true;
    }
    match harness {
        Harness::Claude => home.join(".claude").exists() || home.join(".claude.json").exists(),
        Harness::Codex => home.join(".codex").exists(),
        Harness::Antigravity => {
            home.join(".gemini/config").exists()
                || home.join(".gemini/antigravity-cli").exists()
                || home.join(".gemini/antigravity").exists()
        }
        Harness::Opencode => home.join(".config/opencode").exists(),
        Harness::Copilot => home.join(".copilot").exists(),
    }
}

/// Returns `true` if `program` exists as a file in any directory of `path_env`.
fn program_on_path(program: &str, path_env: Option<&OsStr>) -> bool {
    let Some(paths) = path_env else {
        return false;
    };
    env::split_paths(paths).any(|dir| dir.join(program).is_file())
}

/// Returns the root path managed by `uh install` for `harness`.
fn harness_root_path(home: &Path, harness: Harness) -> PathBuf {
    match harness {
        Harness::Claude => home.join(".claude/skills"),
        Harness::Codex => home.join(".codex/skills"),
        Harness::Antigravity => home.join(".gemini/config/plugins").join(PLUGIN_NAME),
        Harness::Opencode => home.join(".config/opencode/skills"),
        Harness::Copilot => home.join(".copilot/skills"),
    }
}

/// Installs or updates skills/plugin files for a single `harness`.
fn install_harness(
    home: &Path,
    harness: Harness,
    detected: bool,
    dry_run: bool,
) -> io::Result<HarnessReport> {
    let root = harness_root_path(home, harness);

    if harness == Harness::Antigravity {
        let expected = build_antigravity_plugin_files()?;
        let outcome = sync_managed_dir(&root, &expected, dry_run)?;
        let items = vec![ItemReport {
            name: format!("{PLUGIN_NAME} plugin"),
            path: root.clone(),
            outcome,
        }];
        return Ok(HarnessReport {
            harness,
            detected,
            outcome,
            path: root,
            items,
        });
    }

    let include_codex_policy = harness == Harness::Codex;
    let mut items = Vec::with_capacity(BUNDLED_SKILLS.len());
    for skill in &BUNDLED_SKILLS {
        let slot = root.join(skill.name);
        let expected = build_skill_dir_files(skill, include_codex_policy);
        let outcome = sync_managed_dir(&slot, &expected, dry_run)?;
        items.push(ItemReport {
            name: skill.name.to_owned(),
            path: slot,
            outcome,
        });
    }

    let aggregate = aggregate_outcomes(&items, false);
    Ok(HarnessReport {
        harness,
        detected,
        outcome: aggregate,
        path: root,
        items,
    })
}

/// Removes managed skills/plugin files for a single `harness`.
fn uninstall_harness(
    home: &Path,
    harness: Harness,
    detected: bool,
    dry_run: bool,
) -> io::Result<HarnessReport> {
    let root = harness_root_path(home, harness);

    if harness == Harness::Antigravity {
        let outcome = remove_managed_dir(&root, dry_run)?;
        let items = vec![ItemReport {
            name: format!("{PLUGIN_NAME} plugin"),
            path: root.clone(),
            outcome,
        }];
        return Ok(HarnessReport {
            harness,
            detected,
            outcome,
            path: root,
            items,
        });
    }

    let mut items = Vec::with_capacity(BUNDLED_SKILLS.len());
    for skill in &BUNDLED_SKILLS {
        let slot = root.join(skill.name);
        let outcome = remove_managed_dir(&slot, dry_run)?;
        items.push(ItemReport {
            name: skill.name.to_owned(),
            path: slot,
            outcome,
        });
    }

    let aggregate = aggregate_outcomes(&items, true);
    Ok(HarnessReport {
        harness,
        detected,
        outcome: aggregate,
        path: root,
        items,
    })
}

/// Builds the expected file map for a standalone skill directory.
fn build_skill_dir_files(
    skill: &BundledSkill,
    include_codex_policy: bool,
) -> BTreeMap<String, Vec<u8>> {
    let mut files = BTreeMap::new();
    drop(files.insert("SKILL.md".to_owned(), skill.skill_md.as_bytes().to_vec()));
    drop(files.insert(
        MARKER_FILENAME.to_owned(),
        MARKER_CONTENTS.as_bytes().to_vec(),
    ));
    if include_codex_policy {
        drop(files.insert(
            CODEX_POLICY_REL_PATH.to_owned(),
            CODEX_POLICY_CONTENTS.as_bytes().to_vec(),
        ));
    }
    files
}

/// Builds the expected file map for Antigravity's native plugin directory.
fn build_antigravity_plugin_files() -> io::Result<BTreeMap<String, Vec<u8>>> {
    let manifest = serde_json::json!({
        "name": PLUGIN_NAME,
        "version": PLUGIN_VERSION,
        "description": PLUGIN_DESCRIPTION,
    });
    let mut manifest_text = serde_json::to_string_pretty(&manifest).map_err(io::Error::other)?;
    manifest_text.push('\n');

    let mut files = BTreeMap::new();
    drop(files.insert("plugin.json".to_owned(), manifest_text.into_bytes()));
    drop(files.insert(
        MARKER_FILENAME.to_owned(),
        MARKER_CONTENTS.as_bytes().to_vec(),
    ));
    for skill in &BUNDLED_SKILLS {
        let rel = format!("skills/{}/SKILL.md", skill.name);
        drop(files.insert(rel, skill.skill_md.as_bytes().to_vec()));
    }
    Ok(files)
}

/// Summarizes item outcomes into a single harness-level [`ItemOutcome`].
fn aggregate_outcomes(items: &[ItemReport], uninstall: bool) -> ItemOutcome {
    if items
        .iter()
        .any(|item| item.outcome == ItemOutcome::KeptUserOwned)
    {
        return ItemOutcome::KeptUserOwned;
    }
    if uninstall {
        if items
            .iter()
            .any(|item| item.outcome == ItemOutcome::WouldRemove)
        {
            return ItemOutcome::WouldRemove;
        }
        if items
            .iter()
            .any(|item| item.outcome == ItemOutcome::Removed)
        {
            return ItemOutcome::Removed;
        }
        return ItemOutcome::NotPresent;
    }
    if items
        .iter()
        .any(|item| item.outcome == ItemOutcome::WouldUpdate)
    {
        return ItemOutcome::WouldUpdate;
    }
    if items
        .iter()
        .any(|item| item.outcome == ItemOutcome::WouldInstall)
    {
        return ItemOutcome::WouldInstall;
    }
    if items
        .iter()
        .any(|item| item.outcome == ItemOutcome::Updated)
    {
        return ItemOutcome::Updated;
    }
    if items
        .iter()
        .any(|item| item.outcome == ItemOutcome::Installed)
    {
        return ItemOutcome::Installed;
    }
    ItemOutcome::Unchanged
}

/// Ownership state of a target installation slot.
enum SlotState {
    /// Target path does not exist.
    Free,
    /// Target path is a directory containing our `.managed-by-uhdiff` marker file.
    Managed,
    /// Target path exists without our marker file (user-owned).
    UserOwned,
}

/// Inspects `slot` without following symlinks to determine ownership.
fn inspect_slot(slot: &Path) -> io::Result<SlotState> {
    match fs::symlink_metadata(slot) {
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(SlotState::Free),
        Err(err) => Err(err),
        Ok(meta) if meta.is_dir() => {
            let has_marker = fs::symlink_metadata(slot.join(MARKER_FILENAME))
                .is_ok_and(|marker_meta| marker_meta.is_file());
            if has_marker {
                Ok(SlotState::Managed)
            } else {
                Ok(SlotState::UserOwned)
            }
        }
        Ok(_) => Ok(SlotState::UserOwned),
    }
}

/// Installs or atomically updates a managed directory at `slot`.
fn sync_managed_dir(
    slot: &Path,
    expected: &BTreeMap<String, Vec<u8>>,
    dry_run: bool,
) -> io::Result<ItemOutcome> {
    match inspect_slot(slot)? {
        SlotState::UserOwned => Ok(ItemOutcome::KeptUserOwned),
        SlotState::Managed if dir_matches_expected(slot, expected)? => Ok(ItemOutcome::Unchanged),
        SlotState::Managed => {
            if dry_run {
                return Ok(ItemOutcome::WouldUpdate);
            }
            swap_in_dir(slot, expected, true)?;
            Ok(ItemOutcome::Updated)
        }
        SlotState::Free => {
            if dry_run {
                return Ok(ItemOutcome::WouldInstall);
            }
            if let Some(parent) = slot.parent() {
                fs::create_dir_all(parent)?;
            }
            swap_in_dir(slot, expected, false)?;
            Ok(ItemOutcome::Installed)
        }
    }
}

/// Removes a managed directory at `slot`, leaving user-owned directories untouched.
fn remove_managed_dir(slot: &Path, dry_run: bool) -> io::Result<ItemOutcome> {
    match inspect_slot(slot)? {
        SlotState::Free => Ok(ItemOutcome::NotPresent),
        SlotState::UserOwned => Ok(ItemOutcome::KeptUserOwned),
        SlotState::Managed => {
            if dry_run {
                return Ok(ItemOutcome::WouldRemove);
            }
            fs::remove_dir_all(slot)?;
            Ok(ItemOutcome::Removed)
        }
    }
}

/// Returns `true` if `slot` contains regular files matching `expected` byte-for-byte with no extras.
fn dir_matches_expected(slot: &Path, expected: &BTreeMap<String, Vec<u8>>) -> io::Result<bool> {
    let mut found = BTreeMap::new();
    let mut has_non_regular = false;
    collect_files(slot, "", &mut found, &mut has_non_regular)?;
    if has_non_regular || found.len() != expected.len() {
        return Ok(false);
    }
    for (rel, want) in expected {
        let Some(path) = found.get(rel) else {
            return Ok(false);
        };
        let actual = fs::read(path)?;
        if actual != *want {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Recursively collects regular files under `dir` keyed by forward-slash relative path.
fn collect_files(
    dir: &Path,
    prefix: &str,
    out: &mut BTreeMap<String, PathBuf>,
    has_non_regular: &mut bool,
) -> io::Result<()> {
    for entry_res in fs::read_dir(dir)? {
        let entry = entry_res?;
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        let rel = if prefix.is_empty() {
            name
        } else {
            format!("{prefix}/{name}")
        };
        let meta = fs::symlink_metadata(&path)?;
        if meta.is_dir() {
            collect_files(&path, &rel, out, has_non_regular)?;
        } else if meta.is_file() {
            drop(out.insert(rel, path));
        } else {
            *has_non_regular = true;
            return Ok(());
        }
    }
    Ok(())
}

/// Stages `expected` into a sibling temporary directory and atomically swaps it into `slot`.
fn swap_in_dir(slot: &Path, expected: &BTreeMap<String, Vec<u8>>, replace: bool) -> io::Result<()> {
    let parent = slot.parent().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("cannot install into root path '{}'", slot.display()),
        )
    })?;
    fs::create_dir_all(parent)?;

    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = process::id();
    let stage = parent.join(format!(".uhdiff-stage-{pid}-{seq}"));
    let backup = parent.join(format!(".uhdiff-old-{pid}-{seq}"));

    fs::create_dir_all(&stage)?;
    for (rel, bytes) in expected {
        let dest = stage.join(rel);
        if let Some(dest_parent) = dest.parent()
            && let Err(err) = fs::create_dir_all(dest_parent)
        {
            drop(fs::remove_dir_all(&stage));
            return Err(err);
        }
        if let Err(err) = fs::write(&dest, bytes) {
            drop(fs::remove_dir_all(&stage));
            return Err(err);
        }
    }

    if replace && let Err(err) = fs::rename(slot, &backup) {
        drop(fs::remove_dir_all(&stage));
        return Err(err);
    }

    if let Err(err) = fs::rename(&stage, slot) {
        if replace {
            drop(fs::rename(&backup, slot));
        }
        drop(fs::remove_dir_all(&stage));
        return Err(err);
    }

    if replace {
        drop(fs::remove_dir_all(&backup));
    }
    Ok(())
}

#[cfg(test)]
#[expect(
    clippy::panic_in_result_fn,
    reason = "unit tests combine `?` error propagation with `assert!`"
)]
mod tests {
    use core::sync::atomic::{AtomicU64, Ordering};
    use std::path::{Path, PathBuf};
    use std::{env, fs, io, process};

    use serde_json::Value;

    use super::{
        CODEX_POLICY_REL_PATH, Harness, InstallArgs, ItemOutcome, MARKER_FILENAME,
        SKILL_GITHUB_REVIEW_NAME, SKILL_LOCAL_REVIEW_NAME, TargetArg, execute_install, run_install,
    };

    static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

    fn temp_home(tag: &str) -> io::Result<PathBuf> {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!("uhdiff_install_{tag}_{}_{seq}", process::id()));
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir)?;
        Ok(dir)
    }

    fn assert_explicit_only_frontmatter(skill_md: &str, expected_name: &str) -> io::Result<()> {
        let rest = skill_md.strip_prefix("---\n").ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "SKILL.md must start with YAML frontmatter",
            )
        })?;
        let (frontmatter, _body) = rest.split_once("\n---\n").ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "SKILL.md must close YAML frontmatter",
            )
        })?;
        assert!(
            frontmatter
                .lines()
                .any(|line| line.trim() == format!("name: {expected_name}")),
            "frontmatter missing `name: {expected_name}`:\n{frontmatter}"
        );
        assert!(
            frontmatter
                .lines()
                .any(|line| line.trim() == "disable-model-invocation: true"),
            "frontmatter missing `disable-model-invocation: true`:\n{frontmatter}"
        );
        assert!(
            frontmatter
                .lines()
                .any(|line| line.trim() == "user-invocable: true"),
            "frontmatter missing `user-invocable: true`:\n{frontmatter}"
        );
        Ok(())
    }

    fn verify_all_five_layouts(home: &Path) -> io::Result<()> {
        for skill_root in [
            home.join(".claude/skills"),
            home.join(".codex/skills"),
            home.join(".config/opencode/skills"),
            home.join(".copilot/skills"),
        ] {
            for skill_name in [SKILL_LOCAL_REVIEW_NAME, SKILL_GITHUB_REVIEW_NAME] {
                let skill_dir = skill_root.join(skill_name);
                let md = fs::read_to_string(skill_dir.join("SKILL.md"))?;
                assert_explicit_only_frontmatter(&md, skill_name)?;
                assert!(skill_dir.join(MARKER_FILENAME).is_file());
            }
        }

        for skill_name in [SKILL_LOCAL_REVIEW_NAME, SKILL_GITHUB_REVIEW_NAME] {
            let policy = fs::read_to_string(
                home.join(".codex/skills")
                    .join(skill_name)
                    .join(CODEX_POLICY_REL_PATH),
            )?;
            assert!(
                policy.contains("allow_implicit_invocation: false"),
                "codex policy must disable implicit invocation: {policy}"
            );
        }

        let agy_plugin = home.join(".gemini/config/plugins/uhdiff");
        let manifest_raw = fs::read_to_string(agy_plugin.join("plugin.json"))?;
        let manifest: Value = serde_json::from_str(&manifest_raw).map_err(io::Error::other)?;
        assert_eq!(manifest.get("name").and_then(Value::as_str), Some("uhdiff"));
        assert!(agy_plugin.join(MARKER_FILENAME).is_file());
        for skill_name in [SKILL_LOCAL_REVIEW_NAME, SKILL_GITHUB_REVIEW_NAME] {
            let md =
                fs::read_to_string(agy_plugin.join("skills").join(skill_name).join("SKILL.md"))?;
            assert_explicit_only_frontmatter(&md, skill_name)?;
        }
        Ok(())
    }

    #[test]
    fn install_idempotent_reinstall_and_uninstall_all_five_targets() -> io::Result<()> {
        let home = temp_home("all_five")?;

        let install_args = InstallArgs {
            target: vec![TargetArg::All],
            uninstall: false,
            dry_run: false,
            home: Some(home.clone()),
        };

        // 1. Fresh install across all 5 harnesses.
        let first = execute_install(&install_args, &home, None)?;
        assert_eq!(first.harnesses.len(), 5);
        for entry in &first.harnesses {
            assert_eq!(
                entry.outcome,
                ItemOutcome::Installed,
                "expected Installed for {}",
                entry.harness
            );
        }
        verify_all_five_layouts(&home)?;

        // 2. Idempotent re-install must report Unchanged everywhere.
        let second = execute_install(&install_args, &home, None)?;
        for entry in &second.harnesses {
            assert_eq!(
                entry.outcome,
                ItemOutcome::Unchanged,
                "expected Unchanged on re-install for {}",
                entry.harness
            );
        }

        // 3. Mutating a managed file triggers Updated on re-install.
        let claude_local_md = home
            .join(".claude/skills")
            .join(SKILL_LOCAL_REVIEW_NAME)
            .join("SKILL.md");
        fs::write(&claude_local_md, "stale content")?;
        let third = execute_install(&install_args, &home, None)?;
        let claude_report = third
            .harnesses
            .iter()
            .find(|entry| entry.harness == Harness::Claude)
            .ok_or_else(|| io::Error::other("missing claude report"))?;
        assert_eq!(claude_report.outcome, ItemOutcome::Updated);
        assert_explicit_only_frontmatter(
            &fs::read_to_string(&claude_local_md)?,
            SKILL_LOCAL_REVIEW_NAME,
        )?;

        // 4. Uninstall removes all managed directories cleanly.
        let uninstall_args = InstallArgs {
            target: vec![TargetArg::All],
            uninstall: true,
            dry_run: false,
            home: Some(home.clone()),
        };
        let removed = execute_install(&uninstall_args, &home, None)?;
        for entry in &removed.harnesses {
            assert_eq!(
                entry.outcome,
                ItemOutcome::Removed,
                "expected Removed for {}",
                entry.harness
            );
        }
        assert!(!home.join(".gemini/config/plugins/uhdiff").exists());
        assert!(
            !home
                .join(".claude/skills")
                .join(SKILL_LOCAL_REVIEW_NAME)
                .exists()
        );
        assert!(
            !home
                .join(".codex/skills")
                .join(SKILL_GITHUB_REVIEW_NAME)
                .exists()
        );
        assert!(
            !home
                .join(".config/opencode/skills")
                .join(SKILL_LOCAL_REVIEW_NAME)
                .exists()
        );
        assert!(
            !home
                .join(".copilot/skills")
                .join(SKILL_GITHUB_REVIEW_NAME)
                .exists()
        );

        // 5. Second uninstall is idempotent (NotPresent).
        let removed_again = execute_install(&uninstall_args, &home, None)?;
        for entry in &removed_again.harnesses {
            assert_eq!(entry.outcome, ItemOutcome::NotPresent);
        }

        drop(fs::remove_dir_all(&home));
        Ok(())
    }

    #[test]
    fn autodetects_only_present_harnesses_and_respects_dry_run() -> io::Result<()> {
        let home = temp_home("detect_dry_run")?;
        fs::create_dir_all(home.join(".claude"))?;
        fs::create_dir_all(home.join(".config/opencode"))?;

        let dry_args = InstallArgs {
            target: Vec::new(),
            uninstall: false,
            dry_run: true,
            home: Some(home.clone()),
        };

        let mut out = Vec::new();
        run_install(&dry_args, &mut out)?;
        let summary = String::from_utf8(out).map_err(io::Error::other)?;
        assert!(summary.contains("[dry-run]"));
        assert!(summary.contains("claude"));
        assert!(summary.contains("opencode"));
        assert!(!summary.contains("codex"));
        assert!(!summary.contains("antigravity"));
        assert!(!summary.contains("copilot"));
        // Dry run must not create any skill directories.
        assert!(!home.join(".claude/skills").exists());
        assert!(!home.join(".config/opencode/skills").exists());

        drop(fs::remove_dir_all(&home));
        Ok(())
    }

    #[test]
    fn preserves_user_owned_skill_and_plugin_directories() -> io::Result<()> {
        let home = temp_home("user_owned")?;

        // Pre-create a user-owned Claude skill (no marker file).
        let user_skill = home.join(".claude/skills").join(SKILL_LOCAL_REVIEW_NAME);
        fs::create_dir_all(&user_skill)?;
        fs::write(user_skill.join("SKILL.md"), "my custom skill")?;

        // Pre-create a user-owned Antigravity plugin (no marker file).
        let user_plugin = home.join(".gemini/config/plugins/uhdiff");
        fs::create_dir_all(&user_plugin)?;
        fs::write(user_plugin.join("plugin.json"), "{\"name\":\"custom\"}")?;

        let install_args = InstallArgs {
            target: vec![TargetArg::Claude, TargetArg::Antigravity],
            uninstall: false,
            dry_run: false,
            home: Some(home.clone()),
        };
        let report = execute_install(&install_args, &home, None)?;
        for entry in &report.harnesses {
            assert_eq!(entry.outcome, ItemOutcome::KeptUserOwned);
        }
        assert_eq!(
            fs::read_to_string(user_skill.join("SKILL.md"))?,
            "my custom skill"
        );
        assert_eq!(
            fs::read_to_string(user_plugin.join("plugin.json"))?,
            "{\"name\":\"custom\"}"
        );

        // Uninstall must also leave user-owned directories intact.
        let uninstall_args = InstallArgs {
            target: vec![TargetArg::Claude, TargetArg::Antigravity],
            uninstall: true,
            dry_run: false,
            home: Some(home.clone()),
        };
        let un_report = execute_install(&uninstall_args, &home, None)?;
        for entry in &un_report.harnesses {
            assert_eq!(entry.outcome, ItemOutcome::KeptUserOwned);
        }
        assert!(user_skill.join("SKILL.md").is_file());
        assert!(user_plugin.join("plugin.json").is_file());

        drop(fs::remove_dir_all(&home));
        Ok(())
    }
}
