//! CLI handlers for `uhdiff review` and `uhdiff explore`.

#![expect(
    clippy::exhaustive_structs,
    reason = "internal workspace clap CLI args structs"
)]

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use std::env;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};

use uhdiff_hir::language::Registry;
use uhdiff_hir::progress::Phase;

use crate::config;
use crate::progress::{ProgressBar, ProgressMode};

use super::compare::{self, CompareKind, LocalComparison, OpenRequest, OpenTarget, WorktreeScope};
use super::git_diff::{self, CommitInfo};
use super::github;
use super::graph_extract;
use super::model::{
    CompareInfo, GhAuthState, REVIEW_SCHEMA_VERSION, RepoSymbolIndex, ReviewPayload, ReviewSource,
};
use super::patch;
use super::server;
use super::settings::{self, Settings};

/// HTML shell template embedded at compile time.
const UI_HTML: &str = include_str!("../ui/index.html");
/// CSS stylesheet embedded at compile time.
const UI_CSS: &str = include_str!("../ui/styles.css");
/// Vanilla JS application embedded at compile time.
const UI_JS: &str = include_str!("../ui/app.js");

/// Provider mapping a language identifier (e.g. `"rust"`, `"go"`) to its Tree-sitter grammar.
pub type LanguageProvider = Arc<dyn Fn(&str) -> Option<tree_sitter::Language> + Send + Sync>;

/// Examples printed after the option list of `uh review --help`.
const REVIEW_AFTER_HELP: &str = "\
What to review (WHAT):
  uh review                         local changes: uncommitted changes if there are any,
                                    otherwise this branch against the default branch
  uh review main feature            what feature adds since it left main (main...feature)
  uh review main..feature           the two tips compared directly
  uh review <pr-url>                a pull request
  uh review 123  |  '#123'          pull request 123 of this repository (needs gh)
  uh review owner/repo#123          pull request 123 of owner/repo on github.com

Less common:
  uh review main                    what HEAD adds since it left main (main...HEAD)
  uh review 1a2b3c4                 that one commit against its parent
  uh review --commit[=<rev>]        one commit against its parent (default HEAD)
  uh review --pr                    the pull request of the current branch (needs gh)
  uh review --uncommitted | --staged | --unstaged
  uh review main --include-uncommitted
                                    main...HEAD plus uncommitted changes
  uh review <dir> [...]             any of the above in another repository
  uh review <commit-url>            a commit on GitHub
  uh review change.patch            a patch file (same as --diff change.patch)
  uh review --dirs old/ new/        two directories or two files outside git

On a clean default branch, plain `uh review` shows unpushed commits, else the last commit.
The page opens on the simple screen (file and symbol picker beside the diff); --advanced
opens the flow reader, lenses and graph canvas instead.

A word that could be two things (a directory and a branch, a number and a tag) is an
error that shows how to write each one.";

/// CLI arguments for `uhdiff review`.
#[derive(Debug, Clone, Default, clap::Args)]
#[command(after_help = REVIEW_AFTER_HELP)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent clap CLI boolean flags"
)]
pub struct ReviewArgs {
    /// What to review: a pull request (URL, `#123`, `123`, `owner/repo#123`), a repository
    /// directory, a revision, a range (`<base>..<head>`, `<base>...<head>`), two revisions,
    /// or a patch file. See the examples below.
    #[arg(value_name = "WHAT", num_args = 0..=3)]
    pub what: Vec<String>,
    /// Base git revision: compare `<head>` with its merge base with `<rev>`.
    #[arg(long, value_name = "REV")]
    pub base: Option<String>,
    /// Head git revision (default `HEAD`). Without `--base`, the base is the default branch.
    #[arg(long, value_name = "REV")]
    pub head: Option<String>,
    /// Review the pull request of the current branch, or `--pr=<number|url>`. Uses `gh`.
    #[arg(long, value_name = "NUMBER", num_args = 0..=1, require_equals = true, default_missing_value = "")]
    pub pr: Option<String>,
    /// Review one commit against its parent: `HEAD`, or `--commit=<rev>`.
    #[arg(long, value_name = "REV", num_args = 0..=1, require_equals = true, default_missing_value = "")]
    pub commit: Option<String>,
    /// Review staged and unstaged changes against `HEAD`.
    #[arg(long)]
    pub uncommitted: bool,
    /// Review staged changes only: the index against `HEAD`.
    #[arg(long)]
    pub staged: bool,
    /// Review unstaged changes only: the working tree against the index.
    #[arg(long)]
    pub unstaged: bool,
    /// Add uncommitted changes on top of a branch comparison whose head is `HEAD`.
    #[arg(long)]
    pub include_uncommitted: bool,
    /// Compare two directories, or two files, that need not be in git.
    #[arg(long, num_args = 2, value_names = ["OLD", "NEW"])]
    pub dirs: Option<Vec<String>>,
    /// Unified diff patch file path, or `"-"` to read from stdin.
    #[arg(long)]
    pub diff: Option<String>,
    /// HTTP port to bind on `127.0.0.1` (`0` picks an ephemeral port).
    #[arg(long, default_value_t = 0)]
    pub port: u16,
    /// Open the review URL in the system browser automatically.
    #[arg(long)]
    pub open: bool,
    /// Write the self-contained HTML review file to `<path>` and exit without serving.
    #[arg(long)]
    pub dump_html: Option<PathBuf>,
    /// Print the review payload JSON to stdout and exit without serving.
    #[arg(long)]
    pub json: bool,
    /// Override the authenticated `gh` CLI account login for GitHub PR or commit reviews.
    #[arg(long)]
    pub gh_account: Option<String>,
    /// Save `<login>` as the default `gh` account in `~/.config/uhdiff/settings.json`.
    #[arg(long)]
    pub set_default_gh_account: Option<String>,
    /// Override path to `settings.json` (defaults to `~/.config/uhdiff/settings.json`).
    #[arg(long)]
    pub settings_path: Option<PathBuf>,
    /// Enable opt-in scoped structural AST diff highlighting by default in the review UI.
    #[arg(long)]
    pub ast_diff: bool,
    /// Open in classic flat file-order PR diff mode with inline definition peeks.
    #[arg(long)]
    pub classic: bool,
    /// Open on the simple review screen (the default), whatever the saved setting says.
    #[arg(long, conflicts_with_all = ["classic", "advanced"])]
    pub simple: bool,
    /// Open on the advanced screen: flow reader, lenses and graph canvas.
    #[arg(long, conflicts_with = "classic")]
    pub advanced: bool,
    /// Enable opt-in inline LSP-style type/call diff inlays by default in the review UI.
    #[arg(long)]
    pub inlay_diffs: bool,
}

/// CLI arguments for `uhdiff explore` (and `uhdiff view`).
#[derive(Debug, Clone, clap::Args)]
pub struct ExploreArgs {
    /// Local repository path OR remote git/GitHub repository URL (defaults to `.`).
    #[arg(default_value = ".")]
    pub target: String,
    /// Optional git ref/branch/tag/SHA to explore (used with remote URLs or local git repos).
    #[arg(long)]
    pub rev: Option<String>,
    /// Override the authenticated `gh` CLI account login when cloning a GitHub repository URL.
    #[arg(long)]
    pub gh_account: Option<String>,
    /// HTTP port to bind on `127.0.0.1` (`0` picks an ephemeral port).
    #[arg(long, default_value_t = 0)]
    pub port: u16,
    /// Open the explore URL in the system browser automatically.
    #[arg(long)]
    pub open: bool,
    /// Write the self-contained HTML explorer file to `<path>` and exit without serving.
    #[arg(long)]
    pub dump_html: Option<PathBuf>,
    /// Print the explore payload JSON to stdout and exit without serving.
    #[arg(long)]
    pub json: bool,
    /// Override path to `settings.json` (defaults to `~/.config/uhdiff/settings.json`).
    #[arg(long)]
    pub settings_path: Option<PathBuf>,
}

/// Runs `uhdiff review` without a language grammar provider (AST diff falls back to line diff).
///
/// # Errors
///
/// Returns an error if settings, git/GitHub diff extraction, DAG analysis, or HTTP server startup fails.
pub fn run_review<W>(args: &ReviewArgs, registry: &Registry, out: &mut W) -> io::Result<()>
where
    W: io::Write,
{
    run_review_with_languages(args, registry, None, out)
}

/// Runs `uhdiff review` with an optional [`LanguageProvider`] for opt-in scoped structural AST diff.
///
/// # Errors
///
/// Returns an error if settings, git/GitHub diff extraction, DAG analysis, or HTTP server startup fails.
pub fn run_review_with_languages<W>(
    args: &ReviewArgs,
    registry: &Registry,
    language_provider: Option<LanguageProvider>,
    out: &mut W,
) -> io::Result<()>
where
    W: io::Write,
{
    let resolved_settings_path = settings::resolve_settings_path(args.settings_path.as_deref())?;
    let mut cfg = settings::load_settings(&resolved_settings_path)?;

    if let Some(new_default) = args.set_default_gh_account.as_deref() {
        cfg.default_gh_account = if new_default.is_empty() {
            None
        } else {
            Some(new_default.to_owned())
        };
        settings::save_settings(&resolved_settings_path, &cfg)?;
        if args.what.is_empty() && args.diff.is_none() && args.base.is_none() {
            writeln!(
                out,
                "Saved default GitHub account '{}' to {}",
                new_default,
                resolved_settings_path.display()
            )?;
            return Ok(());
        }
    }

    if args.ast_diff {
        cfg.ui.ast_diff = Some(true);
    }
    if args.classic {
        cfg.ui.default_view = Some("classic".to_owned());
    }
    if args.simple {
        cfg.ui.default_view = Some("simple".to_owned());
        cfg.ui.classic = None;
    }
    if args.advanced {
        cfg.ui.default_view = Some("advanced".to_owned());
        cfg.ui.classic = None;
    }
    if args.inlay_diffs {
        cfg.ui.inlay_diffs = Some(true);
    }

    let global_cfg = config::load_config(&resolved_settings_path).unwrap_or_default();
    let progress_mode = if global_cfg.progress == Some(false) {
        ProgressMode::Off
    } else {
        ProgressMode::Auto
    };

    let request = open_request_from_args(args)?;
    let target = compare::resolve(&request, Path::new("."))?;
    let opener = ReviewOpener {
        registry,
        cfg,
        settings_path: Some(resolved_settings_path),
        repo_cache_dir: global_cfg.repo_cache_dir,
        gh_account: args.gh_account.clone(),
    };

    let mut bar = ProgressBar::start(progress_mode);
    let review_res = opener.open(target, &|phase, detail| {
        bar.state().set_phase(phase);
        if !detail.is_empty() {
            bar.state().set_detail(detail);
        }
    });
    bar.finish();
    let review = review_res?;
    if let Some(note) = review.note.as_deref() {
        let mut stderr = io::stderr().lock();
        drop(writeln!(stderr, "uh review: {note}"));
    }

    let _workspace = review.workspace;
    emit_or_serve(
        review.payload,
        Some(review.symbol_index),
        language_provider,
        Some(&opener),
        args.json,
        args.dump_html.as_deref(),
        args.port,
        args.open,
        args.settings_path.clone(),
        out,
    )
}

/// Collects the positional words and comparison flags of `uh review` into an [`OpenRequest`].
fn open_request_from_args(args: &ReviewArgs) -> io::Result<OpenRequest> {
    let scopes: Vec<WorktreeScope> = [
        (args.uncommitted, WorktreeScope::Uncommitted),
        (args.staged, WorktreeScope::Staged),
        (args.unstaged, WorktreeScope::Unstaged),
    ]
    .iter()
    .filter(|(set, _)| *set)
    .map(|(_, scope)| *scope)
    .collect();
    if scopes.len() > 1 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "--uncommitted, --staged and --unstaged each say what to compare; use one of them",
        ));
    }
    let dirs = match args.dirs.as_deref() {
        Some([base, head]) => Some((base.clone(), head.clone())),
        Some(_) => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "--dirs takes exactly two paths: --dirs <old> <new>",
            ));
        }
        None => None,
    };
    Ok(OpenRequest {
        positionals: args.what.clone(),
        base: args.base.clone(),
        head: args.head.clone(),
        diff: args.diff.clone(),
        pr: args.pr.clone(),
        commit: args.commit.clone(),
        dirs,
        scope: scopes.first().copied(),
        include_uncommitted: args.include_uncommitted,
    })
}

/// A built review, with anything that has to outlive it.
pub(crate) struct OpenedReview {
    /// Review payload for the web UI.
    pub payload: ReviewPayload,
    /// Symbol index backing peeks, links and references.
    pub symbol_index: RepoSymbolIndex,
    /// Why this comparison was chosen, when it was a default rather than asked for.
    pub note: Option<String>,
    /// Scratch repository that must stay on disk while the review is open (`--dirs`).
    pub workspace: Option<github::TempWorkspace>,
}

/// Everything needed to build a review for any [`OpenTarget`]: shared by the command line
/// and by the server's `POST /api/compare`.
pub(crate) struct ReviewOpener<'reg> {
    /// Language adapters.
    pub registry: &'reg Registry,
    /// Review settings, including command-line overrides of UI preferences.
    pub cfg: Settings,
    /// Resolved settings file path reported to the UI.
    pub settings_path: Option<PathBuf>,
    /// Directory for cached clones of remote repositories.
    pub repo_cache_dir: Option<PathBuf>,
    /// `gh` account override.
    pub gh_account: Option<String>,
}

impl ReviewOpener<'_> {
    /// Builds the review for `target`, reporting coarse progress through `progress`.
    ///
    /// # Errors
    ///
    /// Returns an error when `git` or `gh` fails, or graph extraction fails.
    pub(crate) fn open(
        &self,
        target: OpenTarget,
        progress: &dyn Fn(Phase, &str),
    ) -> io::Result<OpenedReview> {
        let settings_path = self.settings_path.as_deref();
        match target {
            OpenTarget::PullRequestRef { repo_root, number } => {
                progress(Phase::FetchingRepo, "finding the pull request");
                let pr = compare::resolve_pr_ref(&repo_root, number)?;
                self.open(OpenTarget::PullRequest(pr), progress)
            }
            OpenTarget::PullRequest(pr) => {
                progress(
                    Phase::FetchingRepo,
                    &format!("{}/{}#{}", pr.owner, pr.repo, pr.number),
                );
                let (payload, symbol_index) = build_pr_payload_for_url(
                    &pr,
                    self.gh_account.as_deref(),
                    self.registry,
                    &self.cfg,
                    self.repo_cache_dir.as_deref(),
                    settings_path,
                )?;
                Ok(OpenedReview {
                    payload,
                    symbol_index,
                    note: None,
                    workspace: None,
                })
            }
            OpenTarget::RemoteCommit(commit) => {
                let short_sha: String = commit.sha.chars().take(7).collect();
                progress(
                    Phase::FetchingRepo,
                    &format!("{}/{}@{short_sha}", commit.owner, commit.repo),
                );
                let (payload, symbol_index) = build_commit_payload_for_url(
                    &commit,
                    self.gh_account.as_deref(),
                    self.registry,
                    &self.cfg,
                    self.repo_cache_dir.as_deref(),
                    settings_path,
                )?;
                Ok(OpenedReview {
                    payload,
                    symbol_index,
                    note: None,
                    workspace: None,
                })
            }
            OpenTarget::Patch { repo_root, source } => {
                progress(Phase::Diffing, "reading the patch");
                let (payload, symbol_index) = build_patch_payload(
                    &repo_root,
                    &source,
                    self.registry,
                    &self.cfg,
                    settings_path,
                )?;
                Ok(OpenedReview {
                    payload,
                    symbol_index,
                    note: None,
                    workspace: None,
                })
            }
            OpenTarget::Dirs { base, head } => {
                progress(Phase::Diffing, "snapshotting both directories");
                let (workspace, comparison) = compare::prepare_dirs_comparison(&base, &head)?;
                let (payload, symbol_index) = build_comparison_payload(
                    &comparison,
                    None,
                    None,
                    self.registry,
                    &self.cfg,
                    settings_path,
                )?;
                Ok(OpenedReview {
                    payload,
                    symbol_index,
                    note: None,
                    workspace: Some(workspace),
                })
            }
            OpenTarget::Local(comparison) => {
                progress(Phase::Diffing, &comparison.spec);
                let (payload, symbol_index) = build_comparison_payload(
                    &comparison,
                    None,
                    None,
                    self.registry,
                    &self.cfg,
                    settings_path,
                )?;
                Ok(OpenedReview {
                    payload,
                    symbol_index,
                    note: comparison.note,
                    workspace: None,
                })
            }
        }
    }
}

impl server::CompareService for ReviewOpener<'_> {
    fn open_spec(
        &self,
        repo: &Path,
        spec: &str,
        progress: &dyn Fn(&str),
    ) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
        let request = OpenRequest::from_spec(spec)?;
        progress("Working out what to compare");
        let target = compare::resolve(&request, repo)?;
        if matches!(
            target,
            OpenTarget::Dirs { base: _, head: _ }
                | OpenTarget::Patch {
                    repo_root: _,
                    source: _
                }
        ) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "patch files and directory pairs can only be opened from the command line",
            ));
        }
        let opened = self.open(target, &|phase, detail| {
            let label = if phase == Phase::FetchingRepo {
                "Fetching"
            } else if phase == Phase::Diffing {
                "Computing the diff"
            } else {
                phase.label()
            };
            if detail.is_empty() {
                progress(label);
            } else {
                progress(&format!("{label}: {detail}"));
            }
        })?;
        Ok((opened.payload, opened.symbol_index))
    }
}

/// Runs `uhdiff explore` on either a local repository path or a remote git/GitHub URL.
///
/// # Errors
///
/// Returns an error if settings, repository cloning/checkout, DAG analysis, or HTTP server startup fails.
pub fn run_explore<W>(args: &ExploreArgs, registry: &Registry, out: &mut W) -> io::Result<()>
where
    W: io::Write,
{
    let resolved_settings_path = settings::resolve_settings_path(args.settings_path.as_deref())?;
    let cfg = settings::load_settings(&resolved_settings_path)?;
    let global_cfg = config::load_config(&resolved_settings_path).unwrap_or_default();
    let progress_mode = if global_cfg.progress == Some(false) {
        ProgressMode::Off
    } else {
        ProgressMode::Auto
    };
    let mut bar = ProgressBar::start(progress_mode);

    let remote_opt = github::parse_remote_repo_url(&args.target);
    let mut gh_auth = if let Some(remote) = remote_opt.as_ref().filter(|remote| remote.is_github) {
        github::detect_gh_auth(
            Some(remote.host.as_str()),
            cfg.default_gh_account.as_deref(),
            None,
            cfg.theme.as_deref(),
            Some(&resolved_settings_path),
        )
    } else {
        local_gh_auth(&cfg, Some(&resolved_settings_path))
    };

    let (_temp_guard, repo_path, repo_name) = if let Some(remote) = remote_opt {
        bar.state().set_phase(Phase::FetchingRepo);
        bar.state().set_detail(&remote.slug);
        let chosen = if remote.is_github {
            github::select_gh_account(
                args.gh_account.as_deref(),
                cfg.default_gh_account.as_deref(),
                gh_auth.active_account.as_deref(),
                &gh_auth.accounts,
            )
            .map(str::to_owned)
        } else {
            None
        };
        gh_auth.used_account.clone_from(&chosen);
        let cloned = github::shallow_clone_repo_with_cache(
            &remote,
            args.rev.as_deref(),
            chosen.as_deref(),
            global_cfg.repo_cache_dir.as_deref(),
        )?;
        let cloned_path = cloned.path.clone();
        (Some(cloned), cloned_path, remote.slug)
    } else if let Some(rev) = args.rev.as_deref() {
        bar.state().set_phase(Phase::FetchingRepo);
        let local_path = PathBuf::from(&args.target);
        let temp_dir = clone_local_rev_shallow(&local_path, rev)?;
        let temp_path = temp_dir.path.clone();
        (Some(temp_dir), temp_path, repo_display_name(&local_path))
    } else {
        let local_path = PathBuf::from(&args.target);
        let name = repo_display_name(&local_path);
        (None, local_path, name)
    };

    bar.state().set_phase(Phase::Extracting);
    let explore_layers = graph_extract::build_explore_layers(&repo_path, registry)?;
    bar.finish();

    let rev_note = args
        .rev
        .as_deref()
        .map_or_else(String::new, |rev| format!("@{rev} · "));
    let title = format!(
        "{rev_note}{} files · {} functions · {} types",
        explore_layers.files.len(),
        explore_layers.functions_dag.nodes.len(),
        explore_layers.types_dag.nodes.len()
    );

    let payload = ReviewPayload {
        schema_version: REVIEW_SCHEMA_VERSION,
        mode: "explore".to_owned(),
        source: ReviewSource {
            kind: "explore".to_owned(),
            title,
            repo: repo_name,
            base_ref: args.rev.clone(),
            ..ReviewSource::default()
        },
        gh_auth,
        ui_settings: cfg.ui,
        queue: None,
        files: explore_layers.files,
        functions_dag: explore_layers.functions_dag,
        types_dag: explore_layers.types_dag,
        source_cache: BTreeMap::new(),
        base_source_cache: BTreeMap::new(),
        static_data: None,
    };

    emit_or_serve(
        payload,
        Some(explore_layers.symbol_index),
        None,
        None,
        args.json,
        args.dump_html.as_deref(),
        args.port,
        args.open,
        args.settings_path.clone(),
        out,
    )
}

/// Extracts `rev` of a local git repo into an isolated temporary tree via `git archive`.
fn clone_local_rev_shallow(local_repo: &Path, rev: &str) -> io::Result<github::TempWorkspace> {
    let dest = env::temp_dir().join(format!("uhdiff_local_rev_{}", process::id()));
    drop(fs::remove_dir_all(&dest));
    fs::create_dir_all(&dest)?;

    let archive_out = Command::new("git")
        .arg("-C")
        .arg(local_repo)
        .args(["archive", "--format=tar", rev])
        .output()?;
    if !archive_out.status.success() {
        let stderr = String::from_utf8_lossy(&archive_out.stderr);
        return Err(io::Error::other(format!(
            "git archive '{rev}' failed: {stderr}"
        )));
    }
    let mut tar = Command::new("tar")
        .arg("-xf")
        .arg("-")
        .arg("-C")
        .arg(&dest)
        .stdin(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = tar.stdin.take() {
        stdin.write_all(&archive_out.stdout)?;
    }
    let status = tar.wait()?;
    if !status.success() {
        return Err(io::Error::other(format!(
            "tar extract for '{rev}' exited with {status}"
        )));
    }
    Ok(github::TempWorkspace { path: dest })
}

/// Fetches a GitHub PR via `gh` and builds its [`ReviewPayload`] and [`RepoSymbolIndex`].
pub(crate) fn build_pr_payload_for_url(
    pr: &github::PrUrl,
    gh_account: Option<&str>,
    registry: &Registry,
    cfg: &Settings,
    repo_cache_dir: Option<&Path>,
    settings_path: Option<&Path>,
) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
    let mut gh_auth = github::detect_gh_auth(
        Some(&pr.host),
        cfg.default_gh_account.as_deref(),
        None,
        cfg.theme.as_deref(),
        settings_path,
    );
    let chosen = github::select_gh_account(
        gh_account,
        cfg.default_gh_account.as_deref(),
        gh_auth.active_account.as_deref(),
        &gh_auth.accounts,
    )
    .map(str::to_owned);
    gh_auth.used_account.clone_from(&chosen);

    let bundle = github::fetch_pr_bundle_with_cache(pr, chosen.as_deref(), repo_cache_dir)?;
    let mut files = patch::parse_unified_diff(&bundle.patch, registry);
    for file in &mut files {
        if let Some(src) = bundle.head_files.get(&file.path) {
            file.new_lines = Some(src.lines().map(str::to_owned).collect());
        }
    }

    let layers = graph_extract::build_diff_layers(
        &bundle.temp_dir.path,
        registry,
        &bundle.patch,
        &mut files,
        None,
        None,
        Some(&bundle.base_files),
        Some(&bundle.head_files),
    )?;

    let pr_compare = CompareInfo {
        kind: "pr".to_owned(),
        summary: format!(
            "Pull request #{}: what {} adds to {}",
            bundle.number, bundle.head_ref, bundle.base_ref
        ),
        command: Some(format!("uh review {}", compare::shell_quote(&bundle.url))),
        spec: Some(bundle.url.clone()),
        ..CompareInfo::default()
    };

    Ok((
        ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "github_pr".to_owned(),
                title: bundle.title,
                repo: bundle.repo_slug,
                queue_id: None,
                base_ref: Some(bundle.base_ref),
                head_ref: Some(bundle.head_ref),
                merge_base_sha: (!bundle.base_sha.is_empty()).then_some(bundle.base_sha.clone()),
                base_sha: (!bundle.base_sha.is_empty()).then_some(bundle.base_sha),
                head_sha: (!bundle.head_sha.is_empty()).then_some(bundle.head_sha),
                pr_number: Some(bundle.number),
                pr_url: Some(bundle.url),
                pr_state: (!bundle.state.is_empty()).then_some(bundle.state),
                author: (!bundle.author.is_empty()).then_some(bundle.author),
                description_md: Some(bundle.description_md),
                labels: bundle.labels,
                conflicts: Vec::new(),
                has_conflict: bundle.has_conflict,
                repo_path: None,
                compare: Some(pr_compare),
                commits: Vec::new(),
            },
            gh_auth,
            ui_settings: cfg.ui.clone(),
            queue: None,
            files,
            functions_dag: layers.functions_dag,
            types_dag: layers.types_dag,
            source_cache: layers.source_cache,
            base_source_cache: layers.base_source_cache,
            static_data: None,
        },
        layers.symbol_index,
    ))
}

/// Fetches a GitHub commit via cached git clone / `gh` and builds its [`ReviewPayload`] and
/// [`RepoSymbolIndex`].
pub(crate) fn build_commit_payload_for_url(
    commit: &github::CommitUrl,
    gh_account: Option<&str>,
    registry: &Registry,
    cfg: &Settings,
    repo_cache_dir: Option<&Path>,
    settings_path: Option<&Path>,
) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
    let mut gh_auth = github::detect_gh_auth(
        Some(&commit.host),
        cfg.default_gh_account.as_deref(),
        None,
        cfg.theme.as_deref(),
        settings_path,
    );
    let chosen = github::select_gh_account(
        gh_account,
        cfg.default_gh_account.as_deref(),
        gh_auth.active_account.as_deref(),
        &gh_auth.accounts,
    )
    .map(str::to_owned);
    gh_auth.used_account.clone_from(&chosen);

    let bundle = github::prepare_commit_review(commit, chosen.as_deref(), repo_cache_dir)?;
    let mut files = patch::parse_unified_diff(&bundle.patch, registry);
    for file in &mut files {
        if let Some(src) = bundle.head_files.get(&file.path) {
            file.new_lines = Some(src.lines().map(str::to_owned).collect());
        }
    }

    let layers = graph_extract::build_diff_layers(
        &bundle.temp_dir.path,
        registry,
        &bundle.patch,
        &mut files,
        None,
        None,
        Some(&bundle.base_files),
        Some(&bundle.head_files),
    )?;

    let short_head: String = bundle.full_sha.chars().take(7).collect();
    let base_ref_label = if bundle.parent_sha == github::EMPTY_TREE_SHA {
        "empty".to_owned()
    } else {
        bundle.parent_sha.chars().take(7).collect()
    };
    let title = if bundle.title.is_empty() {
        format!("Commit {short_head}")
    } else {
        bundle.title
    };
    let commit_compare = CompareInfo {
        kind: "remote-commit".to_owned(),
        summary: format!("Commit {short_head} compared with its parent"),
        command: Some(format!("uh review {}", compare::shell_quote(&bundle.url))),
        spec: Some(bundle.url.clone()),
        ..CompareInfo::default()
    };

    Ok((
        ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "github_commit".to_owned(),
                title,
                repo: bundle.repo_slug,
                queue_id: None,
                base_ref: Some(base_ref_label),
                head_ref: Some(short_head),
                merge_base_sha: Some(bundle.parent_sha.clone()),
                base_sha: Some(bundle.parent_sha),
                head_sha: Some(bundle.full_sha),
                pr_number: None,
                pr_url: Some(bundle.url),
                pr_state: None,
                author: (!bundle.author.is_empty()).then_some(bundle.author),
                description_md: (!bundle.description_md.is_empty())
                    .then_some(bundle.description_md),
                labels: Vec::new(),
                conflicts: Vec::new(),
                has_conflict: false,
                repo_path: None,
                compare: Some(commit_compare),
                commits: Vec::new(),
            },
            gh_auth,
            ui_settings: cfg.ui.clone(),
            queue: None,
            files,
            functions_dag: layers.functions_dag,
            types_dag: layers.types_dag,
            source_cache: layers.source_cache,
            base_source_cache: layers.base_source_cache,
            static_data: None,
        },
        layers.symbol_index,
    ))
}

/// Builds [`GhAuthState`] from local saved settings without spawning `gh auth status`.
pub(crate) fn local_gh_auth(cfg: &Settings, settings_path: Option<&Path>) -> GhAuthState {
    GhAuthState {
        accounts: Vec::new(),
        active_account: None,
        default_account: cfg.default_gh_account.clone(),
        used_account: None,
        theme: cfg.theme.clone(),
        settings_path: settings_path.map(|path| path.display().to_string()),
    }
}

/// Builds the review of a unified patch (a file, or `-` for stdin) applied on top of the
/// working tree of `repo_root`.
fn build_patch_payload(
    repo_root: &Path,
    source: &str,
    registry: &Registry,
    cfg: &Settings,
    settings_path: Option<&Path>,
) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
    let gh_auth = local_gh_auth(cfg, settings_path);
    let repo_name = repo_display_name(repo_root);
    let canonical_repo_path = fs::canonicalize(repo_root)
        .unwrap_or_else(|_err| repo_root.to_path_buf())
        .display()
        .to_string();

    let from_stdin = source == "-";
    let patch_text = if from_stdin {
        let mut buf = String::new();
        let _: usize = io::Read::read_to_string(&mut io::stdin(), &mut buf)?;
        buf
    } else {
        fs::read_to_string(source).map_err(|err| {
            io::Error::new(err.kind(), format!("could not read patch {source}: {err}"))
        })?
    };
    if !patch_text.trim().is_empty()
        && !patch_text.contains("\n@@ ")
        && !patch_text.contains("diff --git ")
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!(
                "{} is not a unified diff: expected 'diff --git' or '@@' lines, as written by 'git diff'",
                if from_stdin { "standard input" } else { source }
            ),
        ));
    }
    let patch_name = if from_stdin {
        "stdin".to_owned()
    } else {
        Path::new(source)
            .file_name()
            .and_then(|name| name.to_str())
            .unwrap_or(source)
            .to_owned()
    };
    let patch_compare = CompareInfo {
        kind: "patch".to_owned(),
        summary: format!("Patch from {patch_name}, on top of the working tree"),
        command: (!from_stdin).then(|| {
            format!(
                "uh review {} --diff {}",
                compare::shell_quote(&canonical_repo_path),
                compare::shell_quote(source)
            )
        }),
        ..CompareInfo::default()
    };

    let mut files = patch::parse_unified_diff(&patch_text, registry);
    let layers = graph_extract::build_diff_layers(
        repo_root,
        registry,
        &patch_text,
        &mut files,
        None,
        Some("HEAD"),
        None,
        None,
    )?;

    Ok((
        ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "git".to_owned(),
                title: format!("Patch {patch_name}"),
                repo: repo_name,
                queue_id: None,
                base_ref: Some("patch".to_owned()),
                head_ref: Some("working-tree".to_owned()),
                merge_base_sha: None,
                base_sha: None,
                head_sha: None,
                pr_number: None,
                pr_url: None,
                pr_state: None,
                author: None,
                description_md: None,
                labels: Vec::new(),
                conflicts: Vec::new(),
                has_conflict: false,
                repo_path: Some(canonical_repo_path),
                compare: Some(patch_compare),
                commits: Vec::new(),
            },
            gh_auth,
            ui_settings: cfg.ui.clone(),
            queue: None,
            files,
            functions_dag: layers.functions_dag,
            types_dag: layers.types_dag,
            source_cache: layers.source_cache,
            base_source_cache: layers.base_source_cache,
            static_data: None,
        },
        layers.symbol_index,
    ))
}

/// Computes a local branch or working-tree diff [`ReviewPayload`] using merge-base diffing and
/// read-only merge conflict detection.
#[expect(
    clippy::too_many_arguments,
    reason = "local diff builder accepts repo, refs, optional title/body, registry, and settings"
)]
pub(crate) fn build_local_diff_payload(
    repo_root: &Path,
    target_ref: &str,
    head_ref: Option<&str>,
    title_override: Option<&str>,
    description_md: Option<&str>,
    registry: &Registry,
    cfg: &Settings,
    settings_path: Option<&Path>,
) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
    let head = head_ref.filter(|val| !val.is_empty());
    let comparison = if head.is_some() {
        compare::merge_base_comparison(repo_root, target_ref, head, false)?
    } else {
        compare::worktree_against_target(repo_root, target_ref)?
    };
    let default_title = format!("{target_ref}...{}", head.unwrap_or("working-tree"));
    build_comparison_payload(
        &comparison,
        Some(
            title_override
                .filter(|val| !val.is_empty())
                .unwrap_or(&default_title),
        ),
        description_md.filter(|val| !val.trim().is_empty()),
        registry,
        cfg,
        settings_path,
    )
}

/// Most commits listed for one comparison; older ones are counted but not shown.
const MAX_COMPARISON_COMMITS: usize = 250;

/// Title, description and author that make a local comparison read like a pull request.
struct ComparisonHeadline {
    /// Review title.
    title: String,
    /// Markdown description, when the commits give one.
    description_md: Option<String>,
    /// Author, when every commit has the same one.
    author: Option<String>,
}

/// Derives a pull-request-like headline for `comparison` from its commits.
fn comparison_headline(comparison: &LocalComparison, commits: &[CommitInfo]) -> ComparisonHeadline {
    let author = commits
        .first()
        .map(|first| first.author.clone())
        .filter(|name| !name.is_empty() && commits.iter().all(|commit| commit.author == *name));
    let suffix = if comparison.include_uncommitted {
        " + uncommitted changes"
    } else {
        ""
    };
    let (title, description_md) = match (comparison.kind, commits) {
        (CompareKind::Uncommitted, _) => ("Uncommitted changes".to_owned(), None),
        (CompareKind::Staged, _) => ("Staged changes".to_owned(), None),
        (CompareKind::Unstaged, _) => ("Unstaged changes".to_owned(), None),
        (CompareKind::Dirs, _) => (
            format!(
                "{} compared with {}",
                path_tail(&comparison.head_label),
                path_tail(&comparison.base_label)
            ),
            None,
        ),
        (CompareKind::MergeBase | CompareKind::Direct | CompareKind::Commit, [only]) => (
            format!("{}{suffix}", only.subject),
            (!only.body.is_empty()).then(|| only.body.clone()),
        ),
        (CompareKind::Commit, _) => (format!("Commit {}", comparison.head_label), None),
        (CompareKind::MergeBase, _) => (
            format!(
                "{} compared with {}{suffix}",
                comparison.head_label, comparison.base_label
            ),
            None,
        ),
        (CompareKind::Direct, _) => (
            format!(
                "{}..{}{suffix}",
                comparison.base_label, comparison.head_label
            ),
            None,
        ),
    };
    ComparisonHeadline {
        title,
        description_md,
        author,
    }
}

/// Returns the last component of a path label, for titles.
fn path_tail(label: &str) -> String {
    Path::new(label)
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or(label)
        .to_owned()
}

/// Runs the `git diff` that a local comparison stands for.
fn comparison_patch(comparison: &LocalComparison) -> io::Result<String> {
    let repo_root = comparison.repo_root.as_path();
    match comparison.head_rev.as_deref() {
        Some(head_rev) => {
            graph_extract::git_diff_u3(repo_root, &comparison.diff_base_rev, head_rev)
        }
        None if comparison.diff_base_rev == "HEAD" => {
            graph_extract::git_diff_worktree_u3(repo_root)
        }
        None => git_diff::diff_patch(repo_root, &[&comparison.diff_base_rev]),
    }
}

/// Builds the review of a local comparison: its patch, graphs, commits and a
/// pull-request-like title and description.
pub(crate) fn build_comparison_payload(
    comparison: &LocalComparison,
    title_override: Option<&str>,
    description_override: Option<&str>,
    registry: &Registry,
    cfg: &Settings,
    settings_path: Option<&Path>,
) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
    let repo_root = comparison.repo_root.as_path();
    let gh_auth = local_gh_auth(cfg, settings_path);
    let is_dirs = comparison.kind == CompareKind::Dirs;
    let repo_name = if is_dirs {
        path_tail(&comparison.head_label)
    } else {
        repo_display_name(repo_root)
    };
    let canonical_repo_path = fs::canonicalize(repo_root)
        .unwrap_or_else(|_err| repo_root.to_path_buf())
        .display()
        .to_string();

    let patch_text = comparison_patch(comparison)?;
    let mut files = patch::parse_unified_diff(&patch_text, registry);
    let layers = graph_extract::build_diff_layers(
        repo_root,
        registry,
        &patch_text,
        &mut files,
        comparison.head_rev.as_deref(),
        Some(&comparison.diff_base_rev),
        None,
        None,
    )?;

    let commits = if is_dirs {
        Vec::new()
    } else {
        comparison
            .commit_range()
            .map_or_else(Vec::new, |(base, head)| {
                git_diff::list_commits(repo_root, base, head, MAX_COMPARISON_COMMITS)
            })
    };
    let headline = comparison_headline(comparison, &commits);
    let worktree_head = comparison.head_rev.is_none();
    let compare_info = CompareInfo {
        kind: comparison.kind.as_str().to_owned(),
        summary: comparison.summary(),
        include_uncommitted: comparison.include_uncommitted,
        command: Some(if is_dirs {
            format!("uh review {}", comparison.spec)
        } else {
            comparison.command()
        }),
        spec: (!is_dirs).then(|| comparison.spec.clone()),
        branch: comparison.branch.clone(),
        untracked: if worktree_head {
            git_diff::untracked_file_count(repo_root)
        } else {
            0
        },
    };
    let analysis = &comparison.analysis;

    Ok((
        ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "git".to_owned(),
                title: title_override.map_or(headline.title, str::to_owned),
                repo: repo_name,
                queue_id: None,
                base_ref: Some(comparison.base_label.clone()),
                head_ref: Some(if worktree_head && comparison.include_uncommitted {
                    format!("{} + uncommitted", comparison.head_label)
                } else {
                    comparison.head_label.clone()
                }),
                merge_base_sha: analysis.merge_base_sha.clone(),
                base_sha: analysis.target_sha.clone(),
                head_sha: analysis.head_sha.clone(),
                pr_number: None,
                pr_url: None,
                pr_state: None,
                author: headline.author,
                description_md: description_override
                    .map(str::to_owned)
                    .or(headline.description_md),
                labels: Vec::new(),
                conflicts: analysis.conflicts.clone(),
                has_conflict: analysis.has_conflict,
                repo_path: (!is_dirs).then_some(canonical_repo_path),
                compare: Some(compare_info),
                commits,
            },
            gh_auth,
            ui_settings: cfg.ui.clone(),
            queue: None,
            files,
            functions_dag: layers.functions_dag,
            types_dag: layers.types_dag,
            source_cache: layers.source_cache,
            base_source_cache: layers.base_source_cache,
            static_data: None,
        },
        layers.symbol_index,
    ))
}

/// Returns the human-friendly repository folder name for `root`.
pub(crate) fn repo_display_name(root: &Path) -> String {
    fs::canonicalize(root)
        .ok()
        .and_then(|abs| {
            abs.file_name()
                .and_then(|name| name.to_str())
                .map(str::to_owned)
        })
        .unwrap_or_else(|| root.display().to_string())
}

/// Streaming `io::Write` adapter that escapes `</` as `<\/` directly into a byte buffer,
/// avoiding intermediate full-payload JSON copies when embedding inside `<script>`.
struct ScriptSafeWriter<'buf> {
    /// Destination UTF-8 byte buffer.
    out: &'buf mut Vec<u8>,
    /// Whether the immediately preceding written byte was `<`.
    prev_lt: bool,
}

#[expect(
    clippy::missing_trait_methods,
    reason = "io::Write default methods delegate to write() and flush()"
)]
impl io::Write for ScriptSafeWriter<'_> {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        if !self.prev_lt && !buf.contains(&b'<') {
            self.out.extend_from_slice(buf);
            return Ok(buf.len());
        }
        let mut start = 0_usize;
        if self.prev_lt {
            self.prev_lt = false;
            if buf.first() == Some(&b'/') {
                self.out.push(b'\\');
            }
        }
        let mut scan = 0_usize;
        while let Some(rel) = buf
            .get(scan..)
            .and_then(|slice| slice.iter().position(|&byte| byte == b'<'))
        {
            let lt = scan.saturating_add(rel);
            let next = lt.saturating_add(1);
            if let Some(&after) = buf.get(next) {
                if after == b'/' {
                    if let Some(slice) = buf.get(start..next) {
                        self.out.extend_from_slice(slice);
                    }
                    self.out.push(b'\\');
                    start = next;
                }
                scan = next;
            } else {
                self.prev_lt = true;
                break;
            }
        }
        if let Some(tail) = buf.get(start..) {
            self.out.extend_from_slice(tail);
        }
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Renders the self-contained HTML page in a single non-recursive pass so code diffs containing
/// placeholder tokens (e.g. `/* {{SCRIPT}} */`) never corrupt substituted JSON or JS.
pub(crate) fn render_html(payload: &ReviewPayload) -> io::Result<String> {
    let (before_css, after_css) = UI_HTML
        .split_once("/* {{STYLES}} */")
        .ok_or_else(|| io::Error::other("missing /* {{STYLES}} */ placeholder"))?;
    let (before_data, after_data) = after_css
        .split_once("/* {{DATA_JSON}} */")
        .ok_or_else(|| io::Error::other("missing /* {{DATA_JSON}} */ placeholder"))?;
    let (before_js, after_js) = after_data
        .split_once("/* {{SCRIPT}} */")
        .ok_or_else(|| io::Error::other("missing /* {{SCRIPT}} */ placeholder"))?;

    let static_len = before_css
        .len()
        .saturating_add(UI_CSS.len())
        .saturating_add(before_data.len())
        .saturating_add(before_js.len())
        .saturating_add(UI_JS.len())
        .saturating_add(after_js.len());
    let est_json = payload
        .functions_dag
        .nodes
        .len()
        .saturating_mul(2048)
        .saturating_add(payload.functions_dag.edges.len().saturating_mul(256))
        .saturating_add(payload.files.len().saturating_mul(32 * 1024))
        .saturating_add(payload.source_cache.len().saturating_mul(16 * 1024))
        .saturating_add(payload.base_source_cache.len().saturating_mul(16 * 1024));
    let mut out = Vec::with_capacity(static_len.saturating_add(est_json));
    out.extend_from_slice(before_css.as_bytes());
    out.extend_from_slice(UI_CSS.as_bytes());
    out.extend_from_slice(before_data.as_bytes());
    {
        let mut writer = ScriptSafeWriter {
            out: &mut out,
            prev_lt: false,
        };
        serde_json::to_writer(&mut writer, payload).map_err(io::Error::other)?;
    }
    out.extend_from_slice(before_js.as_bytes());
    out.extend_from_slice(UI_JS.as_bytes());
    out.extend_from_slice(after_js.as_bytes());
    String::from_utf8(out).map_err(io::Error::other)
}

/// Emits JSON / dumps HTML or starts the blocking local HTTP server.
#[expect(
    clippy::too_many_arguments,
    reason = "dispatches CLI output modes and local HTTP server options"
)]
fn emit_or_serve(
    mut payload: ReviewPayload,
    symbol_index: Option<RepoSymbolIndex>,
    language_provider: Option<LanguageProvider>,
    compare_service: Option<&dyn server::CompareService>,
    json_only: bool,
    dump_html: Option<&Path>,
    port: u16,
    open_browser: bool,
    settings_path: Option<PathBuf>,
    out: &mut impl io::Write,
) -> io::Result<()> {
    if json_only {
        let json = serde_json::to_string_pretty(&payload).map_err(io::Error::other)?;
        writeln!(out, "{json}")?;
        return Ok(());
    }

    if let Some(dest) = dump_html {
        payload.static_data = Some(server::build_static_export_data(
            &payload,
            symbol_index.as_ref(),
            language_provider.as_ref(),
        ));
        let html = render_html(&payload)?;
        if let Some(parent) = dest.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        fs::write(dest, &html)?;
        writeln!(out, "Wrote {}", dest.display())?;
        return Ok(());
    }

    let html = render_html(&payload)?;

    server::serve(
        port,
        html,
        payload,
        settings_path,
        symbol_index,
        language_provider,
        compare_service,
        |addr| {
            let url = format!("http://{addr}");
            writeln!(out, "uhdiff UI listening at {url} (Ctrl-C to stop)")?;
            out.flush()?;
            if open_browser {
                open_url(&url);
            }
            Ok(())
        },
    )
}

/// Opens `url` in the platform default browser on best-effort basis.
pub(crate) fn open_url(url: &str) {
    #[cfg(target_os = "macos")]
    let cmd = "open";
    #[cfg(not(target_os = "macos"))]
    let cmd = "xdg-open";
    drop(Command::new(cmd).arg(url).spawn());
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use core::net::SocketAddr;
    use std::env;
    use std::fs;
    use std::io::{Read as _, Write as _};
    use std::net::TcpStream;
    use std::path::{Path, PathBuf};
    use std::process::{self, Command};
    use std::sync::mpsc;
    use std::thread;

    use clap::Parser as _;
    use clap::error::ErrorKind;
    use serde_json::Value;
    use uhdiff_go::GoAdapter;
    use uhdiff_hir::language::Registry;
    use uhdiff_python::PythonAdapter;
    use uhdiff_rust::RustAdapter;

    use super::{
        ExploreArgs, REVIEW_SCHEMA_VERSION, ReviewArgs, ReviewPayload, ReviewSource, render_html,
        run_explore, run_review,
    };
    use crate::model::{GhAccountInfo, GhAuthState, LayerDag};
    use crate::{server, settings};

    fn test_registry() -> Registry {
        let mut registry = Registry::new();
        registry.register(RustAdapter::default());
        registry.register(GoAdapter::default());
        registry.register(PythonAdapter::default());
        registry
    }

    fn run_git(repo: &Path, args: &[&str]) {
        let out = Command::new("git")
            .arg("-C")
            .arg(repo)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Tester")
            .env("GIT_AUTHOR_EMAIL", "tester@example.com")
            .env("GIT_COMMITTER_NAME", "Tester")
            .env("GIT_COMMITTER_EMAIL", "tester@example.com")
            .output()
            .expect("spawn git");
        assert!(
            out.status.success(),
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    fn write_repo_file(repo: &Path, rel: &str, content: &str) {
        let full = repo.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(full, content).expect("write fixture file");
    }

    fn commit_base_fixture(repo: &Path) {
        write_repo_file(
            repo,
            "src/lib.rs",
            "\
pub struct Engine {
    pub val: i32,
}

pub fn leaf(num: i32) -> i32 {
    num + 1
}

pub fn unchanged_bridge() -> i32 {
    leaf(1)
}

pub fn branch_a(num: i32) -> i32 {
    leaf(num)
}

pub fn branch_b(num: i32) -> i32 {
    leaf(num * 2)
}

pub fn entry(num: i32) -> i32 {
    branch_a(num) + branch_b(num) + unchanged_bridge()
}
",
        );
        write_repo_file(
            repo,
            "pkg/service.go",
            "\
package pkg

type Store interface {
    Load(id string) int
}

type SqlStore struct{}

func (SqlStore) Load(id string) int { return 1 }

func Dispatch(store Store) int {
    return store.Load(\"k\")
}
",
        );
        write_repo_file(
            repo,
            "app/main.py",
            "\
def helper(val):
    return val + 1
",
        );
        run_git(repo, &["add", "."]);
        run_git(repo, &["commit", "-m", "initial commit"]);
    }

    fn commit_head_fixture(repo: &Path) {
        write_repo_file(
            repo,
            "src/lib.rs",
            "\
pub struct Engine {
    pub val: i32,
    pub enabled: bool,
}

pub struct Config {
    pub engine: Engine,
}

pub fn leaf(num: i32) -> i32 {
    num + 2
}

pub fn unchanged_bridge() -> i32 {
    leaf(1)
}

pub fn branch_a(num: i32) -> i32 {
    leaf(num) + 1
}

pub fn branch_b(num: i32) -> i32 {
    leaf(num * 3)
}

pub fn entry(num: i32) -> i32 {
    ping(num) + branch_a(num) + branch_b(num) + unchanged_bridge()
}

pub fn ping(num: i32) -> i32 {
    if num <= 0 { 0 } else { pong(num - 1) }
}

pub fn pong(num: i32) -> i32 {
    if num <= 0 { 1 } else { ping(num - 1) }
}
",
        );
        write_repo_file(
            repo,
            "tests/smoke_test.rs",
            "\
#[test]
fn smoke_runs() {
    let val = crate::entry(2);
    assert!(val > 0);
}
",
        );
        write_repo_file(
            repo,
            "pkg/service.go",
            "\
package pkg

type Store interface {
    Load(id string) int
}

type SqlStore struct{}

func (SqlStore) Load(id string) int { return 1 }

type MemoryStore struct {
    Items int
}

func (MemoryStore) Load(id string) int { return 2 }

func Dispatch(store Store, flag bool) int {
    if flag {
        return MemoryStore{}.Load(\"m\")
    }
    return store.Load(\"k\")
}
",
        );
        write_repo_file(
            repo,
            "pkg/service_test.go",
            "\
package pkg

import \"testing\"

func TestDispatch(t *testing.T) {
    _ = Dispatch(SqlStore{}, true)
}
",
        );
        write_repo_file(
            repo,
            "app/main.py",
            "\
def helper(val):
    return val * 10
",
        );
        run_git(repo, &["add", "."]);
        run_git(repo, &["commit", "-m", "head changes"]);
    }

    fn build_multilang_git_fixture(tag: &str) -> PathBuf {
        let repo = env::temp_dir().join(format!("uhdiff_review_fixture_{tag}_{}", process::id()));
        drop(fs::remove_dir_all(&repo));
        fs::create_dir_all(&repo).expect("create repo dir");
        run_git(&repo, &["init", "-b", "main"]);
        commit_base_fixture(&repo);
        commit_head_fixture(&repo);
        repo
    }

    fn http_request(addr: SocketAddr, raw_req: &str) -> String {
        let mut stream = TcpStream::connect(addr).expect("connect to local review server");
        stream
            .write_all(raw_req.as_bytes())
            .expect("write HTTP request");
        let mut resp = String::new();
        let _: usize = stream
            .read_to_string(&mut resp)
            .expect("read HTTP response");
        resp
    }

    #[test]
    fn review_extracts_multilang_diff_layers() {
        let repo = build_multilang_git_fixture("layers");
        let settings_file = repo.join(".tmp_settings/settings.json");
        let html_out = repo.join(".tmp_out/review.html");
        let registry = test_registry();

        let review_args = ReviewArgs {
            what: vec![
                repo.to_string_lossy().into_owned(),
                "HEAD~1..HEAD".to_owned(),
            ],
            json: true,
            set_default_gh_account: Some("bob".to_owned()),
            settings_path: Some(settings_file),
            ..ReviewArgs::default()
        };
        let mut json_buf = Vec::new();
        run_review(&review_args, &registry, &mut json_buf).expect("run_review --json");
        let payload: Value = serde_json::from_slice(&json_buf).expect("valid JSON payload");
        assert_eq!(payload["mode"], "diff");
        assert_eq!(payload["gh_auth"]["default_account"], "bob");

        let files = payload["files"].as_array().expect("files array");
        assert!(
            files
                .iter()
                .any(|item| item["language"] == "rust" && item["is_test"] == false)
        );
        assert!(
            files
                .iter()
                .any(|item| item["language"] == "go" && item["is_test"] == true)
        );
        assert!(files.iter().any(|item| item["language"] == "python"));

        let fn_nodes = payload["functions_dag"]["nodes"]
            .as_array()
            .expect("functions_dag nodes");
        assert!(
            fn_nodes
                .iter()
                .any(|node| node["name"] == "leaf" && node["changed"] == true)
        );
        assert!(
            payload["types_dag"]["nodes"]
                .as_array()
                .expect("types_dag nodes")
                .iter()
                .any(|node| node["name"] == "Config" || node["name"] == "Engine")
        );

        let dump_args = ReviewArgs {
            dump_html: Some(html_out.clone()),
            json: false,
            set_default_gh_account: None,
            ..review_args
        };
        let mut out_msg = Vec::new();
        run_review(&dump_args, &registry, &mut out_msg).expect("run_review --dump-html");
        let html = fs::read_to_string(&html_out).expect("read dumped review HTML");
        assert!(html.contains("Control Flow"));
        assert!(html.contains("Structure"));
        assert!(html.contains("Looks good"));

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    fn explore_supports_local_rev_and_remote_file_shallow_clone() {
        let repo = build_multilang_git_fixture("explore");
        let settings_file = repo.join(".tmp_settings/settings.json");
        let registry = test_registry();

        let explore_args = ExploreArgs {
            target: repo.to_string_lossy().into_owned(),
            rev: Some("HEAD~1".to_owned()),
            gh_account: None,
            port: 0,
            open: false,
            dump_html: None,
            json: true,
            settings_path: Some(settings_file.clone()),
        };
        let mut explore_buf = Vec::new();
        run_explore(&explore_args, &registry, &mut explore_buf).expect("run_explore --json");
        let explore_payload: Value =
            serde_json::from_slice(&explore_buf).expect("valid explore JSON");
        assert_eq!(explore_payload["mode"], "explore");
        assert!(
            explore_payload["files"]
                .as_array()
                .expect("explore files")
                .iter()
                .all(|file| file["new_lines"].is_array() && file["change"] == "unchanged")
        );

        let remote_url = format!("file://{}", repo.display());
        let remote_explore_args = ExploreArgs {
            target: remote_url,
            rev: None,
            gh_account: None,
            port: 0,
            open: false,
            dump_html: None,
            json: true,
            settings_path: Some(settings_file),
        };
        let mut remote_buf = Vec::new();
        run_explore(&remote_explore_args, &registry, &mut remote_buf)
            .expect("run_explore remote file:// shallow clone");
        let remote_payload: Value =
            serde_json::from_slice(&remote_buf).expect("valid remote explore JSON");
        assert_eq!(remote_payload["mode"], "explore");
        let remote_nodes = remote_payload["functions_dag"]["nodes"]
            .as_array()
            .expect("remote fn nodes");
        assert!(remote_nodes.iter().any(|node| node["name"] == "leaf"));

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    fn http_server_serves_ui_and_persists_settings() {
        let root = env::temp_dir().join(format!("uhdiff_srv_test_{}", process::id()));
        drop(fs::remove_dir_all(&root));
        fs::create_dir_all(&root).expect("create temp dir");
        let settings_file = root.join("settings.json");

        let payload = ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "git".to_owned(),
                title: "HEAD~1..HEAD".to_owned(),
                repo: "fixture".to_owned(),
                base_ref: Some("HEAD~1".to_owned()),
                head_ref: Some("HEAD".to_owned()),
                ..ReviewSource::default()
            },
            gh_auth: GhAuthState {
                accounts: vec![
                    GhAccountInfo {
                        host: "github.com".to_owned(),
                        login: "uhvesta".to_owned(),
                        active: true,
                        scopes: "repo".to_owned(),
                    },
                    GhAccountInfo {
                        host: "github.com".to_owned(),
                        login: "bob".to_owned(),
                        active: false,
                        scopes: "repo".to_owned(),
                    },
                ],
                active_account: Some("uhvesta".to_owned()),
                default_account: Some("bob".to_owned()),
                used_account: Some("bob".to_owned()),
                theme: None,
                settings_path: Some(settings_file.display().to_string()),
            },
            ui_settings: settings::UiSettings::default(),
            queue: None,
            files: Vec::new(),
            functions_dag: LayerDag::default(),
            types_dag: LayerDag::default(),
            source_cache: BTreeMap::new(),
            base_source_cache: BTreeMap::new(),
            static_data: None,
        };
        let html = render_html(&payload).expect("render self-contained HTML");

        let (tx, rx) = mpsc::channel();
        let srv_settings = Some(settings_file.clone());
        drop(thread::spawn(move || {
            drop(server::serve(
                0,
                html,
                payload,
                srv_settings,
                None,
                None,
                None,
                |addr| {
                    tx.send(addr).expect("send bound addr");
                    Ok(())
                },
            ));
        }));
        let addr = rx.recv().expect("receive bound addr");

        let home_resp = http_request(addr, "GET / HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(home_resp.starts_with("HTTP/1.1 200 OK"));
        assert!(home_resp.contains("<!DOCTYPE html>"));

        let api_resp = http_request(addr, "GET /api/review HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(api_resp.starts_with("HTTP/1.1 200 OK"));
        assert!(api_resp.contains("\"schema_version\":1"));

        let post_body = r#"{"default_gh_account":"uhvesta","theme":"dark","ui_settings":{"scroll_align":"top","auto_hide_topbar":false}}"#;
        let post_req = format!(
            "POST /api/settings HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{post_body}",
            post_body.len()
        );
        let post_resp = http_request(addr, &post_req);
        assert!(post_resp.starts_with("HTTP/1.1 200 OK"));
        assert!(post_resp.contains("\"default_account\":\"uhvesta\""));

        let persisted = settings::load_settings(&settings_file).expect("settings persisted");
        assert_eq!(persisted.default_gh_account.as_deref(), Some("uhvesta"));
        assert_eq!(persisted.theme.as_deref(), Some("dark"));
        assert_eq!(persisted.ui.scroll_align.as_deref(), Some("top"));
        assert_eq!(persisted.ui.auto_hide_topbar, Some(false));
        assert_eq!(persisted.ui.dedent_symbols, None);

        drop(fs::remove_dir_all(&root));
    }

    #[test]
    fn render_html_preserves_template_sentinels_in_diff() {
        let mut payload = ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "git".to_owned(),
                title: "test /* {{SCRIPT}} */ /* {{DATA_JSON}} */ </script>".to_owned(),
                repo: "repo".to_owned(),
                ..ReviewSource::default()
            },
            gh_auth: GhAuthState::default(),
            ui_settings: settings::UiSettings::default(),
            queue: None,
            files: Vec::new(),
            functions_dag: LayerDag::default(),
            types_dag: LayerDag::default(),
            source_cache: BTreeMap::new(),
            base_source_cache: BTreeMap::new(),
            static_data: None,
        };
        drop(payload.source_cache.insert(
            "sentinel.rs".to_owned(),
            vec!["// /* {{SCRIPT}} */ /* {{STYLES}} */ </script>".to_owned()],
        ));
        let html = render_html(&payload).expect("render safe html");
        assert!(
            html.contains("\"title\":\"test /* {{SCRIPT}} */ /* {{DATA_JSON}} */ <\\/script>\"")
        );
        assert_eq!(html.matches("(function () {").count(), 1);
    }

    #[derive(Debug, clap::Parser)]
    struct ReviewCli {
        #[command(flatten)]
        args: ReviewArgs,
    }

    fn parse_review(words: &[&str]) -> Result<ReviewArgs, clap::Error> {
        let mut argv = vec!["uh-review"];
        argv.extend_from_slice(words);
        ReviewCli::try_parse_from(argv).map(|cli| cli.args)
    }

    #[test]
    fn review_command_line_accepts_the_documented_forms() {
        assert_eq!(parse_review(&[]).expect("no arguments").what.len(), 0);
        for words in [
            &["main", "feature"][..],
            &["main..feature"],
            &["main...feature"],
            &["https://github.com/owner/repo/pull/123"],
            &["#123"],
            &["123"],
            &["owner/repo#123"],
            &["some/dir", "main", "feature"],
        ] {
            let parsed = parse_review(words).expect("parses");
            assert_eq!(parsed.what, words, "words are kept in order");
            assert!(!parsed.json && !parsed.advanced && !parsed.simple && !parsed.classic);
        }
        let json = parse_review(&["main", "feature", "--json"]).expect("parses");
        assert!(json.json);
        assert_eq!(json.what, ["main", "feature"]);

        assert!(parse_review(&["--advanced"]).expect("parses").advanced);
        assert!(parse_review(&["--simple"]).expect("parses").simple);
        assert!(parse_review(&["--classic"]).expect("parses").classic);
        for clash in [
            &["--simple", "--advanced"][..],
            &["--simple", "--classic"],
            &["--advanced", "--classic"],
        ] {
            let err = parse_review(clash).expect_err("screens exclude each other");
            assert_eq!(err.kind(), ErrorKind::ArgumentConflict);
        }
        let too_many = parse_review(&["a", "b", "c", "d"]).expect_err("at most three words");
        assert_eq!(too_many.kind(), ErrorKind::TooManyValues);
    }

    fn review_json(words: &[&str], settings_file: &Path, advanced: bool) -> Value {
        let review_args = ReviewArgs {
            what: words.iter().map(|word| (*word).to_owned()).collect(),
            json: true,
            advanced,
            settings_path: Some(settings_file.to_path_buf()),
            ..ReviewArgs::default()
        };
        let mut json_buf = Vec::new();
        run_review(&review_args, &test_registry(), &mut json_buf).expect("run_review --json");
        serde_json::from_slice(&json_buf).expect("valid JSON payload")
    }

    fn file_paths(payload: &Value) -> Vec<&str> {
        payload["files"]
            .as_array()
            .expect("files array")
            .iter()
            .filter_map(|file| file["path"].as_str())
            .collect()
    }

    fn assert_branch_against_main(branch: &Value, canonical_repo: &Path) {
        assert_eq!(branch["mode"], "diff");
        assert_eq!(branch["schema_version"], REVIEW_SCHEMA_VERSION);
        assert_eq!(branch["source"]["kind"], "git");
        assert_eq!(branch["source"]["base_ref"], "main");
        assert_eq!(branch["source"]["head_ref"], "feature");
        assert_eq!(
            branch["source"]["repo_path"],
            canonical_repo.to_string_lossy().as_ref()
        );
        assert_eq!(branch["source"]["compare"]["kind"], "merge-base");
        assert_eq!(branch["source"]["compare"]["spec"], "main...feature");
        assert_eq!(branch["source"]["compare"]["branch"], "feature");
        assert_eq!(
            branch["source"]["commits"].as_array().map(Vec::len),
            Some(1)
        );
        assert_eq!(
            branch["source"]["commits"][0]["subject"], "feature work",
            "commits are listed newest first with their subject"
        );
        assert_eq!(file_paths(branch), ["src/extra.rs"]);
        assert!(
            branch["ui_settings"].get("default_view").is_none(),
            "the simple screen is the default and is stored as nothing"
        );
    }

    #[test]
    fn json_payload_says_what_each_local_form_compares() {
        let repo = build_multilang_git_fixture("forms");
        let settings_file =
            env::temp_dir().join(format!("uhdiff_review_forms_{}.toml", process::id()));
        drop(fs::remove_file(&settings_file));
        run_git(&repo, &["checkout", "-q", "-b", "feature"]);
        write_repo_file(&repo, "src/extra.rs", "pub fn extra() -> i32 {\n    1\n}\n");
        run_git(&repo, &["add", "-A"]);
        run_git(&repo, &["commit", "-q", "-m", "feature work"]);
        let dir = repo.to_string_lossy().into_owned();
        let canonical = fs::canonicalize(&repo).expect("canonical repo path");

        // Clean branch: `uh review` is the branch against the default branch, like a PR.
        let branch = review_json(&[&dir], &settings_file, false);
        assert_branch_against_main(&branch, &canonical);

        // `<base> <head>` and `<base>...<head>` are the same pull-request-like comparison.
        for words in [&[&dir, "main", "feature"][..], &[&dir, "main...feature"]] {
            let same = review_json(words, &settings_file, false);
            assert_eq!(same["source"]["compare"]["kind"], "merge-base");
            assert_eq!(same["source"]["base_ref"], "main");
            assert_eq!(same["source"]["head_ref"], "feature");
            assert_eq!(same["source"]["head_sha"], branch["source"]["head_sha"]);
            assert_eq!(file_paths(&same), ["src/extra.rs"]);
        }

        // `<base>..<head>` compares the two tips directly.
        let direct = review_json(&[&dir, "main..feature"], &settings_file, true);
        assert_eq!(direct["source"]["compare"]["kind"], "direct");
        assert_eq!(direct["source"]["compare"]["spec"], "main..feature");
        assert_eq!(file_paths(&direct), ["src/extra.rs"]);
        assert_eq!(direct["ui_settings"]["default_view"], "advanced");

        // With uncommitted changes, `uh review` shows those.
        write_repo_file(&repo, "src/extra.rs", "pub fn extra() -> i32 {\n    2\n}\n");
        let dirty = review_json(&[&dir], &settings_file, false);
        assert_eq!(dirty["source"]["compare"]["kind"], "uncommitted");
        assert_eq!(dirty["source"]["compare"]["spec"], "--uncommitted");
        assert_eq!(dirty["source"]["base_ref"], "HEAD");
        assert_eq!(dirty["source"]["head_ref"], "working-tree");
        assert_eq!(file_paths(&dirty), ["src/extra.rs"]);
        assert_eq!(dirty["files"][0]["added"], 1_u64);
        assert_eq!(dirty["files"][0]["removed"], 1_u64);

        drop(fs::remove_file(&settings_file));
        drop(fs::remove_dir_all(&repo));
    }
}
