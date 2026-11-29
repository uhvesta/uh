//! Persistent 2-list review queue (`$XDG_DATA_HOME/uhdiff/queue.json` or `~/.local/share/uhdiff/queue.json`).
//!
//! Completely decoupled from analysis caches (`~/.cache/uhdiff/`) and from standalone `uhdiff review`.
//! Stores two distinct lists:
//! 1. `pull_requests`: real PRs from a [`CodeForge`] backend.
//! 2. `local_diffs`: local submitted diffs / pushed branches without a PR yet.

use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use serde::{Deserialize, Serialize};

use super::forge::{ForgeKind, PrMetadata};
use super::model::ReviewPayload;

/// Schema version of [`ReviewQueue`].
pub(crate) const QUEUE_SCHEMA_VERSION: u32 = 1;

/// Environment variable overriding the default queue JSON file path.
pub(crate) const QUEUE_FILE_ENV: &str = "UHDIFF_QUEUE_FILE";

/// Summary metrics displayed on each Review Home Page row.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct QueueStats {
    /// Number of changed files.
    pub files_changed: u32,
    /// Total added lines.
    pub lines_added: u32,
    /// Total removed lines.
    pub lines_removed: u32,
    /// Number of changed symbols (functions + types, excluding pure unchanged bridges).
    pub symbols_changed: u32,
    /// Number of moved symbols (`status == "moved"`).
    pub symbols_moved: u32,
}

/// One forge-backed pull request entry in List 1 (`pull_requests`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct PrQueueEntry {
    /// Deterministic unique identifier (e.g. `pr:github:github.com/owner/repo#42`).
    pub id: String,
    /// Hosting forge backend.
    pub forge: ForgeKind,
    /// Repository slug (`owner/repo`).
    pub repo: String,
    /// Pull request number.
    pub pr_number: u64,
    /// Canonical PR web URL.
    pub url: String,
    /// Pull request title.
    pub title: String,
    /// Markdown PR description body.
    #[serde(default)]
    pub description_md: String,
    /// Author login.
    #[serde(default)]
    pub author: String,
    /// Forge PR state (`"OPEN"`, `"CLOSED"`, `"MERGED"`).
    #[serde(default)]
    pub state: String,
    /// Labels attached to the PR.
    #[serde(default)]
    pub labels: Vec<String>,
    /// Target/base branch name.
    #[serde(default)]
    pub base_ref: String,
    /// Source/head branch name.
    #[serde(default)]
    pub head_ref: String,
    /// Snapshot base commit SHA.
    #[serde(default)]
    pub base_sha: String,
    /// Snapshot head commit SHA.
    #[serde(default)]
    pub head_sha: String,
    /// Whether the forge reports merge conflicts.
    #[serde(default)]
    pub has_conflict: bool,
    /// Conflicting file paths when known.
    #[serde(default)]
    pub conflicts: Vec<String>,
    /// Summary impact metrics.
    #[serde(default)]
    pub stats: QueueStats,
    /// Unix timestamp (seconds) when first added.
    #[serde(default)]
    pub added_at: u64,
    /// Unix timestamp (seconds) when last refreshed.
    #[serde(default)]
    pub updated_at: u64,
}

/// One local/branch diff entry in List 2 (`local_diffs`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct LocalDiffEntry {
    /// Deterministic unique identifier.
    pub id: String,
    /// Display title.
    pub title: String,
    /// Optional Markdown description body (rendered in the Overview tab).
    #[serde(default)]
    pub description_md: String,
    /// Whether this local review is marked ephemeral (easy 1-click discard).
    #[serde(default)]
    pub ephemeral: bool,
    /// Short repository display name.
    pub repo_name: String,
    /// Absolute or user-supplied local repository path (or canonical commit URL for remote commits).
    pub repo_path: String,
    /// Optional canonical web URL when this entry represents a remote GitHub commit.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub url: Option<String>,
    /// Optional author login or name (populated for remote GitHub commits).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub author: Option<String>,
    /// Target/base ref (e.g. `origin/main`, `main`, `HEAD`, or parent commit SHA).
    pub target_ref: String,
    /// Optional head ref (`None` for uncommitted working-tree diff).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub head_ref: Option<String>,
    /// Computed merge-base SHA (`git merge-base <target> <head>`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub merge_base_sha: Option<String>,
    /// Snapshot head commit SHA (`None` for working-tree diff).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub head_sha: Option<String>,
    /// Whether `git merge-tree` detected merge conflicts against `target_ref`.
    #[serde(default)]
    pub has_conflict: bool,
    /// Conflicting repo-relative file paths.
    #[serde(default)]
    pub conflicts: Vec<String>,
    /// Summary impact metrics.
    #[serde(default)]
    pub stats: QueueStats,
    /// Unix timestamp (seconds) when first added.
    #[serde(default)]
    pub added_at: u64,
    /// Unix timestamp (seconds) when last refreshed.
    #[serde(default)]
    pub updated_at: u64,
}

/// Persistent two-list review queue stored in `$XDG_DATA_HOME/uhdiff/queue.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct ReviewQueue {
    /// Schema version.
    #[serde(default = "default_schema_version")]
    pub schema_version: u32,
    /// List 1: real pull requests from a [`CodeForge`].
    #[serde(default)]
    pub pull_requests: Vec<PrQueueEntry>,
    /// List 2: local submitted diffs & draft branches without a PR yet.
    #[serde(default)]
    pub local_diffs: Vec<LocalDiffEntry>,
}

/// Serde default for `schema_version`.
const fn default_schema_version() -> u32 {
    QUEUE_SCHEMA_VERSION
}

impl Default for ReviewQueue {
    fn default() -> Self {
        Self::new()
    }
}

impl ReviewQueue {
    /// Creates an empty queue with the current schema version.
    pub(crate) const fn new() -> Self {
        Self {
            schema_version: QUEUE_SCHEMA_VERSION,
            pull_requests: Vec::new(),
            local_diffs: Vec::new(),
        }
    }

    /// Inserts or updates a forge PR entry (deduplicated by `id` or `url`), placing it at the front.
    pub(crate) fn upsert_pr(&mut self, mut entry: PrQueueEntry) {
        if let Some(pos) = self
            .pull_requests
            .iter()
            .position(|existing| existing.id == entry.id || existing.url == entry.url)
        {
            let prev = self.pull_requests.remove(pos);
            if prev.added_at > 0 {
                entry.added_at = prev.added_at;
            }
        }
        self.pull_requests.insert(0, entry);
    }

    /// Inserts or updates a local diff or commit entry (deduplicated by `id`, `url`, or
    /// `(repo_path, target_ref, head_ref)`).
    pub(crate) fn upsert_local(&mut self, mut entry: LocalDiffEntry) {
        if let Some(pos) = self.local_diffs.iter().position(|existing| {
            existing.id == entry.id
                || (entry.url.is_some() && existing.url == entry.url)
                || (existing.repo_path == entry.repo_path
                    && existing.target_ref == entry.target_ref
                    && existing.head_ref == entry.head_ref)
        }) {
            let prev = self.local_diffs.remove(pos);
            if prev.added_at > 0 {
                entry.added_at = prev.added_at;
            }
        }
        self.local_diffs.insert(0, entry);
    }

    /// Removes an entry by `id` from either list, returning `true` if found.
    pub(crate) fn remove(&mut self, id: &str) -> bool {
        if let Some(pos) = self.pull_requests.iter().position(|entry| entry.id == id) {
            drop(self.pull_requests.remove(pos));
            return true;
        }
        if let Some(pos) = self.local_diffs.iter().position(|entry| entry.id == id) {
            drop(self.local_diffs.remove(pos));
            return true;
        }
        false
    }

    /// Finds a pull request entry by `id`.
    pub(crate) fn find_pr(&self, id: &str) -> Option<&PrQueueEntry> {
        self.pull_requests.iter().find(|entry| entry.id == id)
    }

    /// Finds a local diff entry by `id`.
    pub(crate) fn find_local(&self, id: &str) -> Option<&LocalDiffEntry> {
        self.local_diffs.iter().find(|entry| entry.id == id)
    }
}

/// Builds a deterministic local diff queue ID from canonical repo path, target ref, and optional head ref.
pub(crate) fn local_diff_id(repo_path: &str, target_ref: &str, head_ref: Option<&str>) -> String {
    let head_part = head_ref.filter(|val| !val.is_empty()).unwrap_or("worktree");
    format!("local:{repo_path}::{target_ref}::{head_part}")
}

/// Builds a deterministic queue ID for a GitHub commit URL.
pub(crate) fn commit_queue_id(host: &str, owner: &str, repo: &str, full_sha: &str) -> String {
    format!("commit:{host}/{owner}/{repo}@{full_sha}")
}

/// Returns the current Unix timestamp in seconds.
pub(crate) fn now_unix_secs() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |dur| dur.as_secs())
}

/// Converts [`PrMetadata`] + [`QueueStats`] into a [`PrQueueEntry`].
pub(crate) fn pr_entry_from_metadata(
    id: String,
    meta: PrMetadata,
    stats: QueueStats,
) -> PrQueueEntry {
    let now = now_unix_secs();
    PrQueueEntry {
        id,
        forge: meta.forge,
        repo: meta.repo,
        pr_number: meta.pr_number,
        url: meta.url,
        title: meta.title,
        description_md: meta.description_md,
        author: meta.author,
        state: meta.state,
        labels: meta.labels,
        base_ref: meta.base_ref,
        head_ref: meta.head_ref,
        base_sha: meta.base_sha,
        head_sha: meta.head_sha,
        has_conflict: meta.has_conflict,
        conflicts: Vec::new(),
        stats,
        added_at: now,
        updated_at: now,
    }
}

/// Computes [`QueueStats`] from a built [`ReviewPayload`].
pub(crate) fn stats_from_payload(payload: &ReviewPayload) -> QueueStats {
    let files_changed = u32::try_from(payload.files.len()).unwrap_or(u32::MAX);
    let mut lines_added: u32 = 0;
    let mut lines_removed: u32 = 0;
    for file in &payload.files {
        lines_added = lines_added.saturating_add(file.added);
        lines_removed = lines_removed.saturating_add(file.removed);
    }
    let mut symbols_changed: u32 = 0;
    let mut symbols_moved: u32 = 0;
    for node in payload
        .functions_dag
        .nodes
        .iter()
        .chain(payload.types_dag.nodes.iter())
    {
        if node.status == "moved" {
            symbols_moved = symbols_moved.saturating_add(1);
        } else if node.changed {
            symbols_changed = symbols_changed.saturating_add(1);
        } else {
            // Unchanged bridge node; excluded from changed/moved counts.
        }
    }
    QueueStats {
        files_changed,
        lines_added,
        lines_removed,
        symbols_changed,
        symbols_moved,
    }
}

/// Resolves the persistent queue file path:
/// 1. Explicit `override_path` (`--queue-file`)
/// 2. `UHDIFF_QUEUE_FILE` environment variable
/// 3. `$XDG_DATA_HOME/uhdiff/queue.json`
/// 4. `$HOME/.local/share/uhdiff/queue.json`
pub(crate) fn resolve_queue_path(override_path: Option<&Path>) -> io::Result<PathBuf> {
    if let Some(path) = override_path {
        return Ok(path.to_path_buf());
    }
    if let Some(env_path) = env::var_os(QUEUE_FILE_ENV).filter(|val| !val.is_empty()) {
        return Ok(PathBuf::from(env_path));
    }
    if let Some(xdg_data) = env::var_os("XDG_DATA_HOME").filter(|val| !val.is_empty()) {
        return Ok(PathBuf::from(xdg_data).join("uhdiff").join("queue.json"));
    }
    let home = env::var_os("HOME")
        .or_else(|| env::var_os("USERPROFILE"))
        .ok_or_else(|| io::Error::other("cannot resolve HOME directory for queue.json"))?;
    Ok(PathBuf::from(home)
        .join(".local")
        .join("share")
        .join("uhdiff")
        .join("queue.json"))
}

/// Loads [`ReviewQueue`] from `path`, returning an empty queue if the file does not exist yet.
pub(crate) fn load_queue(path: &Path) -> io::Result<ReviewQueue> {
    match fs::read_to_string(path) {
        Ok(raw) => serde_json::from_str(&raw).map_err(|err| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("invalid queue JSON at {}: {err}", path.display()),
            )
        }),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(ReviewQueue::new()),
        Err(err) => Err(err),
    }
}

/// Persists [`ReviewQueue`] to `path` as pretty-printed JSON.
pub(crate) fn save_queue(path: &Path, queue: &ReviewQueue) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let json = serde_json::to_string_pretty(queue).map_err(io::Error::other)?;
    fs::write(path, json)
}

#[cfg(test)]
mod tests {
    use std::env;
    use std::fs;
    use std::process;

    use super::{LocalDiffEntry, PrQueueEntry, QueueStats, load_queue, local_diff_id, save_queue};
    use crate::forge::ForgeKind;

    #[test]
    fn persists_two_separate_lists_with_dedup_and_remove() {
        let dir = env::temp_dir().join(format!("uhdiff_queue_test_{}", process::id()));
        drop(fs::remove_dir_all(&dir));
        let path = dir.join("queue.json");

        // Missing file loads cleanly as empty queue.
        let mut queue = load_queue(&path).expect("load missing queue");
        assert_eq!(queue.pull_requests, Vec::<PrQueueEntry>::new());
        assert_eq!(queue.local_diffs, Vec::<LocalDiffEntry>::new());

        let pr_1 = PrQueueEntry {
            id: "pr:github:github.com/acme/service#12".to_owned(),
            forge: ForgeKind::GitHub,
            repo: "acme/service".to_owned(),
            pr_number: 12,
            url: "https://github.com/acme/service/pull/12".to_owned(),
            title: "Initial PR title".to_owned(),
            description_md: "## Summary\n- Adds retry budget".to_owned(),
            author: "alex".to_owned(),
            state: "OPEN".to_owned(),
            labels: vec!["backend".to_owned()],
            base_ref: "main".to_owned(),
            head_ref: "feat/retry".to_owned(),
            base_sha: "aaaa1111".to_owned(),
            head_sha: "bbbb2222".to_owned(),
            has_conflict: false,
            conflicts: Vec::new(),
            stats: QueueStats {
                files_changed: 3,
                lines_added: 42,
                lines_removed: 7,
                symbols_changed: 4,
                symbols_moved: 1,
            },
            added_at: 100,
            updated_at: 100,
        };
        queue.upsert_pr(pr_1.clone());

        // Upserting the same PR updates it in place and preserves `added_at`.
        let mut pr_1_updated = pr_1;
        pr_1_updated.title = "Updated PR title".to_owned();
        pr_1_updated.added_at = 200;
        pr_1_updated.updated_at = 200;
        queue.upsert_pr(pr_1_updated);
        assert_eq!(queue.pull_requests.len(), 1);
        assert_eq!(queue.pull_requests[0].title, "Updated PR title");
        assert_eq!(queue.pull_requests[0].added_at, 100);
        assert_eq!(queue.pull_requests[0].updated_at, 200);

        let local_id = local_diff_id("/tmp/demo-repo", "origin/main", Some("feat/local"));
        let local = LocalDiffEntry {
            id: local_id.clone(),
            title: "Draft local branch".to_owned(),
            description_md: "## Context\nLocal refactor draft".to_owned(),
            ephemeral: true,
            repo_name: "demo-repo".to_owned(),
            repo_path: "/tmp/demo-repo".to_owned(),
            url: None,
            author: None,
            target_ref: "origin/main".to_owned(),
            head_ref: Some("feat/local".to_owned()),
            merge_base_sha: Some("cccc3333".to_owned()),
            head_sha: Some("dddd4444".to_owned()),
            has_conflict: true,
            conflicts: vec!["src/router.rs".to_owned()],
            stats: QueueStats {
                files_changed: 2,
                lines_added: 18,
                lines_removed: 4,
                symbols_changed: 2,
                symbols_moved: 0,
            },
            added_at: 150,
            updated_at: 150,
        };
        queue.upsert_local(local.clone());
        // Dedup check on local list.
        queue.upsert_local(local);
        assert_eq!(queue.local_diffs.len(), 1);

        save_queue(&path, &queue).expect("save queue");
        let reloaded = load_queue(&path).expect("reload queue");
        assert_eq!(reloaded, queue);
        assert_eq!(reloaded.pull_requests.len(), 1);
        assert_eq!(reloaded.local_diffs.len(), 1);

        // Remove from each list independently.
        let mut trimmed = reloaded;
        assert!(trimmed.remove("pr:github:github.com/acme/service#12"));
        assert_eq!(trimmed.pull_requests, Vec::<PrQueueEntry>::new());
        assert_eq!(trimmed.local_diffs.len(), 1);
        assert!(trimmed.remove(&local_id));
        assert_eq!(trimmed.local_diffs, Vec::<LocalDiffEntry>::new());
        assert!(!trimmed.remove("nonexistent"));

        drop(fs::remove_dir_all(&dir));
    }
}
