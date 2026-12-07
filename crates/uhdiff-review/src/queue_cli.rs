//! CLI handlers and multi-review HTTP backend for `uhdiff queue`.
//!
//! Completely decoupled from `uhdiff review` and from `~/.cache/uhdiff/` analysis caches:
//! persists the 2-list review queue in `$XDG_DATA_HOME/uhdiff/queue.json`
//! (`~/.local/share/uhdiff/queue.json`).

#![expect(
    clippy::exhaustive_structs,
    clippy::exhaustive_enums,
    reason = "internal workspace clap CLI args structs and subcommand enums"
)]

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use uhdiff_hir::language::Registry;

use crate::config;

use super::cli::{
    LanguageProvider, ReviewOpener, build_commit_payload_for_url, build_local_diff_payload,
    build_pr_payload_for_url, local_gh_auth, open_url, render_html, repo_display_name,
};
use super::forge::{self, PrCoordinate};
use super::git_diff;
use super::github;
use super::model::{LayerDag, REVIEW_SCHEMA_VERSION, RepoSymbolIndex, ReviewPayload, ReviewSource};
use super::queue::{
    self, LocalDiffEntry, QueueStats, ReviewQueue, commit_queue_id, local_diff_id, now_unix_secs,
    pr_entry_from_metadata, stats_from_payload,
};
use super::server::{self, CompareService, QueueAddRequest, QueueCheckResponse, QueueService};
use super::settings::{self, Settings};

/// CLI arguments for `uhdiff queue`.
#[derive(Debug, Clone, clap::Args)]
pub struct QueueArgs {
    /// Optional subcommand (`open`, `add`, `list`, `remove`). Defaults to `open` when omitted.
    #[command(subcommand)]
    pub command: Option<QueueCommand>,
    /// HTTP port to bind on `127.0.0.1` (`0` picks an ephemeral port) when launching the Home UI.
    #[arg(long, default_value_t = 0)]
    pub port: u16,
    /// Open the Review Home Page URL in the system browser automatically.
    #[arg(long)]
    pub open: bool,
    /// Override path to `queue.json` (defaults to `$XDG_DATA_HOME/uhdiff/queue.json`).
    #[arg(long)]
    pub queue_file: Option<PathBuf>,
    /// Override path to `settings.json` / `config.toml`.
    #[arg(long)]
    pub settings_path: Option<PathBuf>,
    /// Override the authenticated `gh` CLI account login for GitHub PR fetches.
    #[arg(long)]
    pub gh_account: Option<String>,
    /// Enable opt-in scoped structural AST diff highlighting by default in the review UI.
    #[arg(long)]
    pub ast_diff: bool,
}

/// Subcommands for `uhdiff queue`.
#[derive(Debug, Clone, clap::Subcommand)]
pub enum QueueCommand {
    /// Start the Review Home Page web UI showing both Pull Requests and Local Diffs lists.
    Open {
        /// HTTP port to bind on `127.0.0.1` (`0` picks an ephemeral port).
        #[arg(long, default_value_t = 0)]
        port: u16,
        /// Open the Review Home Page URL in the system browser automatically.
        #[arg(long)]
        open: bool,
        /// Override path to `queue.json`.
        #[arg(long)]
        queue_file: Option<PathBuf>,
        /// Override path to `settings.json` / `config.toml`.
        #[arg(long)]
        settings_path: Option<PathBuf>,
        /// Override the authenticated `gh` CLI account login.
        #[arg(long)]
        gh_account: Option<String>,
        /// Enable opt-in scoped structural AST diff highlighting by default.
        #[arg(long)]
        ast_diff: bool,
    },
    /// Add a forge PR URL, GitHub commit URL, or local git repository/branch diff to the review queue.
    Add {
        /// Forge PR URL (`https://github.com/owner/repo/pull/123`), GitHub commit URL
        /// (`https://github.com/owner/repo/commit/<sha>`), OR local git repository path.
        source: String,
        /// Target/base branch ref for local diffs (e.g. `origin/main`, `main`, `HEAD`).
        #[arg(long)]
        target: Option<String>,
        /// Head branch ref for local diffs (omit to diff the uncommitted working tree).
        #[arg(long)]
        head: Option<String>,
        /// Optional custom display title for local diffs.
        #[arg(long)]
        title: Option<String>,
        /// Optional Markdown description body for local diffs (rendered in the Overview tab).
        #[arg(long)]
        body: Option<String>,
        /// Mark this local review entry as ephemeral (easy one-click discard after review).
        #[arg(long)]
        ephemeral: bool,
        /// Override path to `queue.json`.
        #[arg(long)]
        queue_file: Option<PathBuf>,
        /// Override path to `settings.json` / `config.toml`.
        #[arg(long)]
        settings_path: Option<PathBuf>,
        /// Override the authenticated `gh` CLI account login.
        #[arg(long)]
        gh_account: Option<String>,
    },
    /// Print both lists (`Pull Requests` and `Local Diffs`) in the terminal.
    List {
        /// Output raw queue JSON instead of formatted text.
        #[arg(long)]
        json: bool,
        /// Override path to `queue.json`.
        #[arg(long)]
        queue_file: Option<PathBuf>,
    },
    /// Remove an entry from the review queue by its ID.
    Remove {
        /// Queue entry ID printed by `uhdiff queue list`.
        id: String,
        /// Override path to `queue.json`.
        #[arg(long)]
        queue_file: Option<PathBuf>,
    },
}

/// Runs `uhdiff queue` without a Tree-sitter AST-diff language provider.
///
/// # Errors
///
/// Returns an error if queue persistence, forge/git resolution, or HTTP server startup fails.
pub fn run_queue<W>(args: &QueueArgs, registry: Arc<Registry>, out: &mut W) -> io::Result<()>
where
    W: io::Write,
{
    run_queue_with_languages(args, registry, None, out)
}

/// Runs `uhdiff queue` with an optional [`LanguageProvider`] for opt-in scoped structural AST diff.
///
/// # Errors
///
/// Returns an error if queue persistence, forge/git resolution, or HTTP server startup fails.
pub fn run_queue_with_languages<W>(
    args: &QueueArgs,
    registry: Arc<Registry>,
    language_provider: Option<LanguageProvider>,
    out: &mut W,
) -> io::Result<()>
where
    W: io::Write,
{
    match &args.command {
        None => run_queue_open(
            args.port,
            args.open,
            args.queue_file.as_deref(),
            args.settings_path.as_deref(),
            args.gh_account.as_deref(),
            args.ast_diff,
            registry,
            language_provider,
            out,
        ),
        Some(QueueCommand::Open {
            port,
            open,
            queue_file,
            settings_path,
            gh_account,
            ast_diff,
        }) => run_queue_open(
            if *port != 0 { *port } else { args.port },
            *open || args.open,
            queue_file.as_deref().or(args.queue_file.as_deref()),
            settings_path.as_deref().or(args.settings_path.as_deref()),
            gh_account.as_deref().or(args.gh_account.as_deref()),
            *ast_diff || args.ast_diff,
            registry,
            language_provider,
            out,
        ),
        Some(QueueCommand::Add {
            source,
            target,
            head,
            title,
            body,
            ephemeral,
            queue_file,
            settings_path,
            gh_account,
        }) => run_queue_add(
            source,
            target.as_deref(),
            head.as_deref(),
            title.as_deref(),
            body.as_deref(),
            *ephemeral,
            queue_file.as_deref().or(args.queue_file.as_deref()),
            settings_path.as_deref().or(args.settings_path.as_deref()),
            gh_account.as_deref().or(args.gh_account.as_deref()),
            registry,
            out,
        ),
        Some(QueueCommand::List { json, queue_file }) => {
            let qpath =
                queue::resolve_queue_path(queue_file.as_deref().or(args.queue_file.as_deref()))?;
            let loaded = queue::load_queue(&qpath)?;
            if *json {
                let text = serde_json::to_string_pretty(&loaded).map_err(io::Error::other)?;
                return writeln!(out, "{text}");
            }
            print_queue_list(&loaded, out)
        }
        Some(QueueCommand::Remove { id, queue_file }) => {
            let qpath =
                queue::resolve_queue_path(queue_file.as_deref().or(args.queue_file.as_deref()))?;
            let mut loaded = queue::load_queue(&qpath)?;
            if loaded.remove(id) {
                queue::save_queue(&qpath, &loaded)?;
                writeln!(out, "Removed {id} from {}", qpath.display())
            } else {
                writeln!(out, "Entry not found: {id}")
            }
        }
    }
}

/// Starts the Review Home Page HTTP server backed by [`LocalQueueService`].
#[expect(
    clippy::too_many_arguments,
    reason = "CLI open wiring passes port, browser flag, config paths, and registries"
)]
fn run_queue_open<W>(
    port: u16,
    open_browser: bool,
    queue_file: Option<&Path>,
    settings_path: Option<&Path>,
    gh_account: Option<&str>,
    ast_diff: bool,
    registry: Arc<Registry>,
    language_provider: Option<LanguageProvider>,
    out: &mut W,
) -> io::Result<()>
where
    W: io::Write,
{
    let qpath = queue::resolve_queue_path(queue_file)?;
    let spath = settings::resolve_settings_path(settings_path)?;
    let mut cfg = settings::load_settings(&spath)?;
    if ast_diff {
        cfg.ui.ast_diff = Some(true);
    }
    let global_cfg = config::load_config(&spath).unwrap_or_default();
    let initial_queue = queue::load_queue(&qpath)?;

    let gh_auth = local_gh_auth(&cfg, Some(&spath));
    let home_payload = ReviewPayload {
        schema_version: REVIEW_SCHEMA_VERSION,
        mode: "home".to_owned(),
        source: ReviewSource {
            kind: "home".to_owned(),
            title: "Review Queue".to_owned(),
            repo: "uhdiff".to_owned(),
            ..ReviewSource::default()
        },
        gh_auth,
        ui_settings: cfg.ui.clone(),
        queue: Some(initial_queue),
        files: Vec::new(),
        functions_dag: LayerDag::default(),
        types_dag: LayerDag::default(),
        source_cache: BTreeMap::new(),
        base_source_cache: BTreeMap::new(),
        static_data: None,
    };
    let html = render_html(&home_payload)?;

    let svc = Arc::new(LocalQueueService::new(
        qpath,
        Some(spath.clone()),
        cfg,
        global_cfg.repo_cache_dir,
        gh_account.map(str::to_owned),
        registry,
    ));
    let compare_svc = Arc::clone(&svc);

    server::serve_with_queue(
        port,
        html,
        home_payload,
        Some(spath),
        None,
        language_provider,
        Some(svc),
        Some(compare_svc.as_ref()),
        |addr| {
            let url = format!("http://{addr}");
            writeln!(out, "uhdiff queue UI listening at {url} (Ctrl-C to stop)")?;
            out.flush()?;
            if open_browser {
                open_url(&url);
            }
            Ok(())
        },
    )
}

/// Handles `uhdiff queue add` for either a forge PR URL or a local git repository diff.
#[expect(
    clippy::too_many_arguments,
    reason = "forwards CLI add flags and config paths cleanly"
)]
fn run_queue_add<W>(
    source: &str,
    target: Option<&str>,
    head: Option<&str>,
    title: Option<&str>,
    body: Option<&str>,
    ephemeral: bool,
    queue_file: Option<&Path>,
    settings_path: Option<&Path>,
    gh_account: Option<&str>,
    registry: Arc<Registry>,
    out: &mut W,
) -> io::Result<()>
where
    W: io::Write,
{
    let qpath = queue::resolve_queue_path(queue_file)?;
    let spath = settings::resolve_settings_path(settings_path)?;
    let cfg = settings::load_settings(&spath)?;
    let global_cfg = config::load_config(&spath).unwrap_or_default();
    let svc = LocalQueueService::new(
        qpath.clone(),
        Some(spath),
        cfg,
        global_cfg.repo_cache_dir,
        gh_account.map(str::to_owned),
        registry,
    );
    let req = if forge::parse_any_pr_url(source).is_some()
        || github::parse_commit_url(source).is_some()
    {
        QueueAddRequest {
            url: Some(source.to_owned()),
            repo: None,
            target: None,
            head: None,
            title: title.map(str::to_owned),
            body: body.map(str::to_owned),
            ephemeral: Some(ephemeral),
        }
    } else {
        QueueAddRequest {
            url: None,
            repo: Some(source.to_owned()),
            target: target.map(str::to_owned),
            head: head.map(str::to_owned),
            title: title.map(str::to_owned),
            body: body.map(str::to_owned),
            ephemeral: Some(ephemeral),
        }
    };
    let (entry_id, _queue) = svc.add_entry(req)?;
    writeln!(out, "Added {entry_id} to {}", qpath.display())
}

/// Formats both queue lists cleanly for `uhdiff queue list`.
fn print_queue_list<W>(queue: &ReviewQueue, out: &mut W) -> io::Result<()>
where
    W: io::Write,
{
    writeln!(out, "Pull Requests ({}):", queue.pull_requests.len())?;
    if queue.pull_requests.is_empty() {
        writeln!(out, "  (none)")?;
    } else {
        for pr in &queue.pull_requests {
            let conflict = if pr.has_conflict { " [CONFLICT]" } else { "" };
            writeln!(
                out,
                "  #{} {} ({}) [{} <- {}] +{} -{}{conflict}\n    id: {}",
                pr.pr_number,
                pr.title,
                pr.repo,
                pr.base_ref,
                pr.head_ref,
                pr.stats.lines_added,
                pr.stats.lines_removed,
                pr.id
            )?;
        }
    }
    writeln!(out)?;
    writeln!(
        out,
        "Local Diffs & Draft Branches ({}):",
        queue.local_diffs.len()
    )?;
    if queue.local_diffs.is_empty() {
        writeln!(out, "  (none)")?;
    } else {
        for item in &queue.local_diffs {
            let head_label = item.head_ref.as_deref().unwrap_or("working-tree");
            let conflict = if item.has_conflict {
                format!(" [CONFLICT: {} files]", item.conflicts.len())
            } else {
                String::new()
            };
            writeln!(
                out,
                "  {} ({}) [{}...{}] +{} -{}{conflict}\n    id: {}",
                item.title,
                item.repo_name,
                item.target_ref,
                head_label,
                item.stats.lines_added,
                item.stats.lines_removed,
                item.id
            )?;
        }
    }
    Ok(())
}

/// File-backed [`QueueService`] implementation used by `uhdiff queue`.
struct LocalQueueService {
    /// Path to `queue.json` under `$XDG_DATA_HOME/uhdiff/`.
    queue_path: PathBuf,
    /// Optional settings path.
    settings_path: Option<PathBuf>,
    /// Loaded settings snapshot.
    cfg: Settings,
    /// Optional bare repo cache directory (read-only reuse for PR fetches).
    repo_cache_dir: Option<PathBuf>,
    /// Optional explicit GitHub CLI account override.
    gh_account: Option<String>,
    /// Language adapter registry for semantic DAG extraction.
    registry: Arc<Registry>,
    /// Mutex serializing read-modify-write updates to `queue.json`.
    file_lock: Mutex<()>,
}

impl LocalQueueService {
    /// Creates a new [`LocalQueueService`].
    const fn new(
        queue_path: PathBuf,
        settings_path: Option<PathBuf>,
        cfg: Settings,
        repo_cache_dir: Option<PathBuf>,
        gh_account: Option<String>,
        registry: Arc<Registry>,
    ) -> Self {
        Self {
            queue_path,
            settings_path,
            cfg,
            repo_cache_dir,
            gh_account,
            registry,
            file_lock: Mutex::new(()),
        }
    }

    /// Resolves the effective GitHub account login for `host`.
    fn resolve_gh_account(&self, host: &str) -> Option<String> {
        let gh_auth = github::detect_gh_auth(
            Some(host),
            self.cfg.default_gh_account.as_deref(),
            None,
            self.cfg.theme.as_deref(),
            self.settings_path.as_deref(),
        );
        github::select_gh_account(
            self.gh_account.as_deref(),
            self.cfg.default_gh_account.as_deref(),
            gh_auth.active_account.as_deref(),
            &gh_auth.accounts,
        )
        .map(str::to_owned)
    }

    /// Adds a forge PR URL to List 1 (`pull_requests`).
    fn add_pr_url(&self, raw_url: &str) -> io::Result<(String, ReviewQueue)> {
        let coord = forge::parse_any_pr_url(raw_url).ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("unsupported pull request URL: {raw_url}"),
            )
        })?;
        let forge_impl = forge::forge_for_kind(coord.forge);
        let account = self.resolve_gh_account(&coord.host);
        let meta = forge_impl.fetch_pr_metadata(&coord, account.as_deref())?;
        let entry_id = coord.queue_id();
        let entry = pr_entry_from_metadata(entry_id.clone(), meta, QueueStats::default());

        let _guard = self
            .file_lock
            .lock()
            .map_err(|_poison| io::Error::other("queue lock poisoned"))?;
        let mut loaded = queue::load_queue(&self.queue_path)?;
        loaded.upsert_pr(entry);
        queue::save_queue(&self.queue_path, &loaded)?;
        Ok((entry_id, loaded))
    }

    /// Adds a GitHub commit URL to the review queue (List 2: local/commit diffs).
    fn add_commit_url(
        &self,
        commit: &github::CommitUrl,
        title_opt: Option<&str>,
        body_opt: Option<&str>,
        ephemeral: bool,
    ) -> io::Result<(String, ReviewQueue)> {
        let (payload, _sym) = build_commit_payload_for_url(
            commit,
            self.gh_account.as_deref(),
            &self.registry,
            &self.cfg,
            self.repo_cache_dir.as_deref(),
            self.settings_path.as_deref(),
        )?;
        let stats = stats_from_payload(&payload);
        let full_sha = payload
            .source
            .head_sha
            .clone()
            .unwrap_or_else(|| commit.sha.clone());
        let parent_sha = payload
            .source
            .base_sha
            .clone()
            .unwrap_or_else(|| github::EMPTY_TREE_SHA.to_owned());
        let canonical_url = payload.source.pr_url.clone().unwrap_or_else(|| {
            format!(
                "https://{}/{}/{}/commit/{full_sha}",
                commit.host, commit.owner, commit.repo
            )
        });
        let title = title_opt
            .map(str::trim)
            .filter(|val| !val.is_empty())
            .map_or_else(|| payload.source.title.clone(), str::to_owned);
        let description_md = body_opt
            .map(str::trim)
            .filter(|val| !val.is_empty())
            .map_or_else(
                || payload.source.description_md.clone().unwrap_or_default(),
                str::to_owned,
            );
        let entry_id = commit_queue_id(&commit.host, &commit.owner, &commit.repo, &full_sha);
        let now = now_unix_secs();
        let entry = LocalDiffEntry {
            id: entry_id.clone(),
            title,
            description_md,
            ephemeral,
            repo_name: payload.source.repo,
            repo_path: canonical_url.clone(),
            url: Some(canonical_url),
            author: payload.source.author,
            target_ref: parent_sha,
            head_ref: Some(full_sha),
            merge_base_sha: payload.source.merge_base_sha,
            head_sha: payload.source.head_sha,
            has_conflict: false,
            conflicts: Vec::new(),
            stats,
            added_at: now,
            updated_at: now,
        };

        let _guard = self
            .file_lock
            .lock()
            .map_err(|_poison| io::Error::other("queue lock poisoned"))?;
        let mut loaded = queue::load_queue(&self.queue_path)?;
        loaded.upsert_local(entry);
        queue::save_queue(&self.queue_path, &loaded)?;
        Ok((entry_id, loaded))
    }

    /// Adds a local repo/branch or working-tree diff to List 2 (`local_diffs`).
    fn add_local_diff(
        &self,
        repo_raw: &str,
        target_opt: Option<&str>,
        head_opt: Option<&str>,
        title_opt: Option<&str>,
        body_opt: Option<&str>,
        ephemeral: bool,
    ) -> io::Result<(String, ReviewQueue)> {
        let repo_path = Path::new(repo_raw.trim());
        if !repo_path.exists() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("repository path does not exist: {}", repo_path.display()),
            ));
        }
        let canonical = fs::canonicalize(repo_path).unwrap_or_else(|_err| repo_path.to_path_buf());
        let canonical_str = canonical.display().to_string();
        let repo_name = repo_display_name(&canonical);

        let target_ref = target_opt
            .map(str::trim)
            .filter(|val| !val.is_empty())
            .map_or_else(|| default_target_ref(&canonical), str::to_owned);
        let head_ref = head_opt
            .map(str::trim)
            .filter(|val| !val.is_empty())
            .map(str::to_owned);

        let (payload, _sym) = build_local_diff_payload(
            &canonical,
            &target_ref,
            head_ref.as_deref(),
            title_opt,
            body_opt,
            &self.registry,
            &self.cfg,
            self.settings_path.as_deref(),
        )?;
        let stats = stats_from_payload(&payload);
        let entry_id = local_diff_id(&canonical_str, &target_ref, head_ref.as_deref());
        let now = now_unix_secs();
        let entry = LocalDiffEntry {
            id: entry_id.clone(),
            title: payload.source.title,
            description_md: body_opt.unwrap_or("").to_owned(),
            ephemeral,
            repo_name,
            repo_path: canonical_str,
            url: None,
            author: None,
            target_ref,
            head_ref,
            merge_base_sha: payload.source.merge_base_sha,
            head_sha: payload.source.head_sha,
            has_conflict: payload.source.has_conflict,
            conflicts: payload.source.conflicts,
            stats,
            added_at: now,
            updated_at: now,
        };

        let _guard = self
            .file_lock
            .lock()
            .map_err(|_poison| io::Error::other("queue lock poisoned"))?;
        let mut loaded = queue::load_queue(&self.queue_path)?;
        loaded.upsert_local(entry);
        queue::save_queue(&self.queue_path, &loaded)?;
        Ok((entry_id, loaded))
    }

    /// Loads a queued local diff or GitHub commit review, refreshing persisted stats/SHAs.
    fn load_local_or_commit_review(
        &self,
        id: &str,
        local_entry: LocalDiffEntry,
    ) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
        let (mut payload, sym) = if let Some(commit_url) = local_entry
            .url
            .as_deref()
            .and_then(github::parse_commit_url)
        {
            let (mut commit_payload, commit_sym) = build_commit_payload_for_url(
                &commit_url,
                self.gh_account.as_deref(),
                &self.registry,
                &self.cfg,
                self.repo_cache_dir.as_deref(),
                self.settings_path.as_deref(),
            )?;
            if !local_entry.title.trim().is_empty() {
                commit_payload.source.title.clone_from(&local_entry.title);
            }
            if !local_entry.description_md.trim().is_empty() {
                commit_payload.source.description_md = Some(local_entry.description_md.clone());
            }
            (commit_payload, commit_sym)
        } else {
            build_local_diff_payload(
                Path::new(&local_entry.repo_path),
                &local_entry.target_ref,
                local_entry.head_ref.as_deref(),
                Some(&local_entry.title),
                (!local_entry.description_md.is_empty())
                    .then_some(local_entry.description_md.as_str()),
                &self.registry,
                &self.cfg,
                self.settings_path.as_deref(),
            )?
        };
        payload.source.queue_id = Some(id.to_owned());

        let stats = stats_from_payload(&payload);
        let mut updated = local_entry;
        updated
            .merge_base_sha
            .clone_from(&payload.source.merge_base_sha);
        updated.head_sha.clone_from(&payload.source.head_sha);
        updated.has_conflict = payload.source.has_conflict;
        updated.conflicts.clone_from(&payload.source.conflicts);
        updated.stats = stats;
        updated.updated_at = now_unix_secs();

        let _guard = self
            .file_lock
            .lock()
            .map_err(|_poison| io::Error::other("queue lock poisoned"))?;
        let mut current_queue = queue::load_queue(&self.queue_path)?;
        current_queue.upsert_local(updated);
        queue::save_queue(&self.queue_path, &current_queue)?;
        Ok((payload, sym))
    }
}

impl CompareService for LocalQueueService {
    fn open_spec(
        &self,
        repo: &Path,
        spec: &str,
        progress: &dyn Fn(&str),
    ) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
        ReviewOpener {
            registry: &self.registry,
            cfg: self.cfg.clone(),
            settings_path: self.settings_path.clone(),
            repo_cache_dir: self.repo_cache_dir.clone(),
            gh_account: self.gh_account.clone(),
        }
        .open_spec(repo, spec, progress)
    }
}

impl QueueService for LocalQueueService {
    fn load_queue(&self) -> io::Result<ReviewQueue> {
        let _guard = self
            .file_lock
            .lock()
            .map_err(|_poison| io::Error::other("queue lock poisoned"))?;
        queue::load_queue(&self.queue_path)
    }

    fn add_entry(&self, req: QueueAddRequest) -> io::Result<(String, ReviewQueue)> {
        if let Some(url) = req
            .url
            .as_deref()
            .map(str::trim)
            .filter(|val| !val.is_empty())
        {
            if let Some(commit) = github::parse_commit_url(url) {
                return self.add_commit_url(
                    &commit,
                    req.title.as_deref(),
                    req.body.as_deref(),
                    req.ephemeral.unwrap_or(false),
                );
            }
            return self.add_pr_url(url);
        }
        if let Some(repo) = req
            .repo
            .as_deref()
            .map(str::trim)
            .filter(|val| !val.is_empty())
        {
            return self.add_local_diff(
                repo,
                req.target.as_deref(),
                req.head.as_deref(),
                req.title.as_deref(),
                req.body.as_deref(),
                req.ephemeral.unwrap_or(false),
            );
        }
        Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "provide either `url` (pull request URL) or `repo` (local git repository path)",
        ))
    }

    fn remove_entry(&self, id: &str) -> io::Result<(bool, ReviewQueue)> {
        let _guard = self
            .file_lock
            .lock()
            .map_err(|_poison| io::Error::other("queue lock poisoned"))?;
        let mut loaded = queue::load_queue(&self.queue_path)?;
        let removed = loaded.remove(id);
        if removed {
            queue::save_queue(&self.queue_path, &loaded)?;
        }
        Ok((removed, loaded))
    }

    fn check_entry(&self, id: &str) -> io::Result<QueueCheckResponse> {
        let loaded = self.load_queue()?;
        if let Some(pr) = loaded.find_pr(id) {
            let coord = forge::parse_any_pr_url(&pr.url).ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("invalid stored PR URL: {}", pr.url),
                )
            })?;
            let forge_impl = forge::forge_for_kind(pr.forge);
            let account = self.resolve_gh_account(&coord.host);
            let current_sha = forge_impl.fetch_head_sha(&coord, account.as_deref())?;
            let stale =
                !pr.head_sha.is_empty() && !current_sha.is_empty() && pr.head_sha != current_sha;
            return Ok(QueueCheckResponse {
                id: id.to_owned(),
                stale,
                snapshot_head_sha: (!pr.head_sha.is_empty()).then(|| pr.head_sha.clone()),
                current_head_sha: (!current_sha.is_empty()).then_some(current_sha),
                has_conflict: pr.has_conflict,
                conflicts: pr.conflicts.clone(),
            });
        }
        if let Some(local) = loaded.find_local(id) {
            if local
                .url
                .as_deref()
                .and_then(github::parse_commit_url)
                .is_some()
            {
                return Ok(QueueCheckResponse {
                    id: id.to_owned(),
                    stale: false,
                    snapshot_head_sha: local.head_sha.clone(),
                    current_head_sha: local.head_sha.clone(),
                    has_conflict: false,
                    conflicts: Vec::new(),
                });
            }
            let analysis = git_diff::analyze_branch_comparison(
                Path::new(&local.repo_path),
                &local.target_ref,
                local.head_ref.as_deref(),
            )?;
            let stale = local.head_sha != analysis.head_sha
                || local.merge_base_sha != analysis.merge_base_sha
                || local.has_conflict != analysis.has_conflict;
            return Ok(QueueCheckResponse {
                id: id.to_owned(),
                stale,
                snapshot_head_sha: local.head_sha.clone(),
                current_head_sha: analysis.head_sha,
                has_conflict: analysis.has_conflict,
                conflicts: analysis.conflicts,
            });
        }
        Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("queue entry not found: {id}"),
        ))
    }

    fn load_review(&self, id: &str) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
        let loaded = self.load_queue()?;
        if let Some(pr_entry) = loaded.find_pr(id).cloned() {
            let coord: PrCoordinate = forge::parse_any_pr_url(&pr_entry.url).ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("invalid stored PR URL: {}", pr_entry.url),
                )
            })?;
            let pr_url = github::PrUrl {
                host: coord.host,
                owner: coord.owner,
                repo: coord.repo,
                number: coord.number,
            };
            let (mut payload, sym) = build_pr_payload_for_url(
                &pr_url,
                self.gh_account.as_deref(),
                &self.registry,
                &self.cfg,
                self.repo_cache_dir.as_deref(),
                self.settings_path.as_deref(),
            )?;
            payload.source.queue_id = Some(id.to_owned());

            // Refresh persisted stats/SHAs/metadata in queue.json.
            let stats = stats_from_payload(&payload);
            let mut updated = pr_entry;
            updated.title.clone_from(&payload.source.title);
            if let Some(desc) = payload.source.description_md.as_ref() {
                updated.description_md.clone_from(desc);
            }
            if let Some(st) = payload.source.pr_state.as_ref() {
                updated.state.clone_from(st);
            }
            updated.labels.clone_from(&payload.source.labels);
            if let Some(sha) = payload.source.base_sha.as_ref() {
                updated.base_sha.clone_from(sha);
            }
            if let Some(sha) = payload.source.head_sha.as_ref() {
                updated.head_sha.clone_from(sha);
            }
            updated.has_conflict = payload.source.has_conflict;
            updated.conflicts.clone_from(&payload.source.conflicts);
            updated.stats = stats;
            updated.updated_at = now_unix_secs();

            let _guard = self
                .file_lock
                .lock()
                .map_err(|_poison| io::Error::other("queue lock poisoned"))?;
            let mut current_queue = queue::load_queue(&self.queue_path)?;
            current_queue.upsert_pr(updated);
            queue::save_queue(&self.queue_path, &current_queue)?;
            return Ok((payload, sym));
        }

        if let Some(local_entry) = loaded.find_local(id).cloned() {
            return self.load_local_or_commit_review(id, local_entry);
        }

        Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("queue entry not found: {id}"),
        ))
    }
}

/// Picks a sensible default target ref for a local git repo (`origin/main`, `main`, `master`, or `HEAD`).
fn default_target_ref(repo_root: &Path) -> String {
    for candidate in ["origin/main", "main", "origin/master", "master"] {
        if git_diff::resolve_rev_sha(repo_root, candidate).is_some() {
            if git_diff::current_branch_name(repo_root).as_deref() == Some(candidate) {
                continue;
            }
            return candidate.to_owned();
        }
    }
    "HEAD".to_owned()
}
