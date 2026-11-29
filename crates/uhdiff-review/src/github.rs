//! GitHub CLI (`gh`) integration for PR diff reviews and multi-account authentication.

use alloc::collections::BTreeMap;
use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output};

use serde::Deserialize;

use super::model::{GhAccountInfo, GhAuthState};
use super::repo_cache;

/// Git's well-known empty tree object SHA, used as the diff base for root commits.
pub(crate) const EMPTY_TREE_SHA: &str = "4b825dc642cb6eb9a060e54bf8d69288fbee4904";

/// Parsed GitHub pull request URL coordinates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PrUrl {
    /// Hostname (e.g. `"github.com"`).
    pub host: String,
    /// Repository owner.
    pub owner: String,
    /// Repository name.
    pub repo: String,
    /// Pull request number.
    pub number: u64,
}

/// Parsed GitHub commit URL coordinates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CommitUrl {
    /// Hostname (e.g. `"github.com"`).
    pub host: String,
    /// Repository owner.
    pub owner: String,
    /// Repository name.
    pub repo: String,
    /// Commit SHA (7..=40 lowercase ASCII hex characters).
    pub sha: String,
}

/// Fetched GitHub commit metadata, diff patch, and temporary workspace holding changed files.
#[derive(Debug)]
pub(crate) struct CommitBundle {
    /// Commit subject line.
    pub title: String,
    /// Commit body text (rendered in the Overview tab).
    pub description_md: String,
    /// `owner/repo`.
    pub repo_slug: String,
    /// Canonical commit web URL (`https://<host>/<owner>/<repo>/commit/<full_sha>`).
    pub url: String,
    /// Commit author name or login.
    pub author: String,
    /// Parent commit SHA (or [`EMPTY_TREE_SHA`] for root commits).
    pub parent_sha: String,
    /// Full 40-character commit SHA.
    pub full_sha: String,
    /// Raw unified diff text (`parent_sha..full_sha`).
    pub patch: String,
    /// File contents at `full_sha` (`rel_path -> contents`).
    pub head_files: BTreeMap<String, String>,
    /// File contents at `parent_sha` (`rel_path -> contents`).
    pub base_files: BTreeMap<String, String>,
    /// Temp directory containing `head` files for tree-sitter DAG analysis.
    pub temp_dir: TempWorkspace,
}

/// Parsed remote repository URL for `uhdiff explore`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RemoteRepoUrl {
    /// Original URL string.
    pub raw: String,
    /// Hostname (e.g. `"github.com"`).
    pub host: String,
    /// Repository slug (`"owner/repo"` or path tail).
    pub slug: String,
    /// Whether this URL points to a GitHub host (`gh repo clone` eligible).
    pub is_github: bool,
}

/// Fetched pull request metadata, patch, and temporary workspace holding changed files.
#[derive(Debug)]
pub(crate) struct PrBundle {
    /// Pull request title.
    pub title: String,
    /// Markdown pull request description body.
    pub description_md: String,
    /// Pull request state (`"OPEN"`, `"CLOSED"`, `"MERGED"`, etc.).
    pub state: String,
    /// Label names attached to the pull request.
    pub labels: Vec<String>,
    /// `owner/repo`.
    pub repo_slug: String,
    /// Pull request number.
    pub number: u64,
    /// Canonical PR URL.
    pub url: String,
    /// Author login.
    pub author: String,
    /// Base branch name.
    pub base_ref: String,
    /// Head branch name.
    pub head_ref: String,
    /// Base commit SHA.
    pub base_sha: String,
    /// Head commit SHA.
    pub head_sha: String,
    /// Whether the forge reports merge conflicts.
    pub has_conflict: bool,
    /// Raw unified diff text.
    pub patch: String,
    /// File contents at `head` (`rel_path -> contents`).
    pub head_files: BTreeMap<String, String>,
    /// File contents at `base` (`rel_path -> contents`).
    pub base_files: BTreeMap<String, String>,
    /// Temp directory containing `head` files for tree-sitter DAG analysis.
    pub temp_dir: TempWorkspace,
}

/// RAII temporary workspace removed on drop.
#[derive(Debug)]
pub(crate) struct TempWorkspace {
    /// Root path on disk.
    pub path: PathBuf,
}

impl Drop for TempWorkspace {
    fn drop(&mut self) {
        drop(fs::remove_dir_all(&self.path));
    }
}

/// Parses `https://<host>/<owner>/<repo>/pull/<number>[/...]`.
pub(crate) fn parse_pr_url(raw: &str) -> Option<PrUrl> {
    let without_scheme = raw
        .trim()
        .strip_prefix("https://")
        .or_else(|| raw.trim().strip_prefix("http://"))?;
    let clean = without_scheme
        .split(['?', '#'])
        .next()
        .unwrap_or(without_scheme);
    let mut parts = clean.split('/').filter(|seg| !seg.is_empty());
    let host = parts.next()?.to_owned();
    let owner = parts.next()?.to_owned();
    let repo = parts.next()?.to_owned();
    let pull_kw = parts.next()?;
    if pull_kw != "pull" {
        return None;
    }
    let number = parts.next()?.parse::<u64>().ok()?;
    Some(PrUrl {
        host,
        owner,
        repo,
        number,
    })
}

/// Parses `https://<host>/<owner>/<repo>/commit/<sha>[/...][?...][#...]`.
///
/// Validates `<sha>` is 7..=40 ASCII hex characters (case-insensitive, lowercased) and rejects
/// non-`https://` URLs, `/pull/`, `/issues/`, and local paths.
pub(crate) fn parse_commit_url(raw: &str) -> Option<CommitUrl> {
    let without_scheme = raw.trim().strip_prefix("https://")?;
    let clean = without_scheme
        .split(['?', '#'])
        .next()
        .unwrap_or(without_scheme);
    let mut parts = clean.split('/').filter(|seg| !seg.is_empty());
    let host = parts.next()?.to_owned();
    let owner = parts.next()?.to_owned();
    let repo = parts.next()?.to_owned();
    let commit_kw = parts.next()?;
    if commit_kw != "commit" {
        return None;
    }
    let sha_raw = parts.next()?;
    if !looks_like_full_sha(sha_raw) {
        return None;
    }
    Some(CommitUrl {
        host,
        owner,
        repo,
        sha: sha_raw.to_ascii_lowercase(),
    })
}

/// Parses a remote git / GitHub repository URL (`https://...`, `http://...`, `ssh://...`, `file://...`, `git@...`).
pub(crate) fn parse_remote_repo_url(raw: &str) -> Option<RemoteRepoUrl> {
    let trimmed = raw.trim();
    if let Some(file_path) = trimmed.strip_prefix("file://") {
        let clean = file_path.trim_end_matches('/');
        if clean.is_empty() {
            return None;
        }
        let slug = clean
            .rsplit('/')
            .find(|seg| !seg.is_empty())
            .unwrap_or("repo")
            .trim_end_matches(".git")
            .to_owned();
        return Some(RemoteRepoUrl {
            raw: trimmed.to_owned(),
            host: "localhost".to_owned(),
            slug,
            is_github: false,
        });
    }
    if let Some(after_at) = trimmed.strip_prefix("git@") {
        let (host, path_raw) = after_at.split_once(':')?;
        let clean_path = path_raw.trim_end_matches('/').trim_end_matches(".git");
        if host.is_empty() || clean_path.is_empty() {
            return None;
        }
        return Some(RemoteRepoUrl {
            raw: trimmed.to_owned(),
            host: host.to_owned(),
            slug: clean_path.to_owned(),
            is_github: host.eq_ignore_ascii_case("github.com")
                || host.to_ascii_lowercase().contains("github"),
        });
    }

    let without_scheme = trimmed
        .strip_prefix("https://")
        .or_else(|| trimmed.strip_prefix("http://"))
        .or_else(|| trimmed.strip_prefix("ssh://"))
        .or_else(|| trimmed.strip_prefix("git://"))?;
    let clean = without_scheme
        .split(['?', '#'])
        .next()
        .unwrap_or(without_scheme)
        .trim_end_matches('/');
    let mut parts = clean.split('/').filter(|seg| !seg.is_empty());
    let host_raw = parts.next()?;
    let host = host_raw.rsplit('@').next().unwrap_or(host_raw).to_owned();
    let rest: Vec<&str> = parts.collect();
    if rest.is_empty() {
        return None;
    }
    let joined = rest.join("/");
    let slug = joined.strip_suffix(".git").unwrap_or(&joined).to_owned();
    let is_github = rest.len() == 2
        && (host.eq_ignore_ascii_case("github.com")
            || host.to_ascii_lowercase().contains("github"));
    Some(RemoteRepoUrl {
        raw: trimmed.to_owned(),
        host,
        slug,
        is_github,
    })
}

/// Clones a remote git or GitHub repository into a [`TempWorkspace`] using an optional
/// explicit repository cache root override.
pub(crate) fn shallow_clone_repo_with_cache(
    remote: &RemoteRepoUrl,
    rev: Option<&str>,
    account_login: Option<&str>,
    cache_root_override: Option<&Path>,
) -> io::Result<TempWorkspace> {
    let temp_root = env::temp_dir().join(format!(
        "uhdiff_explore_{}_{}",
        remote.slug.replace('/', "_"),
        process::id()
    ));
    drop(fs::remove_dir_all(&temp_root));
    if let Some(parent) = temp_root.parent() {
        fs::create_dir_all(parent)?;
    }

    if try_checkout_remote_from_cache(remote, rev, account_login, cache_root_override, &temp_root) {
        return Ok(TempWorkspace { path: temp_root });
    }
    drop(fs::remove_dir_all(&temp_root));

    if remote.is_github {
        clone_github_repo(remote, &temp_root, rev, account_login)?;
    } else {
        clone_generic_git_repo(&remote.raw, &temp_root, rev)?;
    }
    Ok(TempWorkspace { path: temp_root })
}

/// Attempts to materialize `remote` at `rev` into `temp_root` via the persistent bare cache.
fn try_checkout_remote_from_cache(
    remote: &RemoteRepoUrl,
    rev: Option<&str>,
    account_login: Option<&str>,
    cache_root_override: Option<&Path>,
    temp_root: &Path,
) -> bool {
    let Some((owner, repo)) = remote.slug.split_once('/') else {
        return false;
    };
    if repo.contains('/') {
        return false;
    }
    let Ok(cache_root) = repo_cache::resolve_cache_root(cache_root_override) else {
        return false;
    };
    let token = if remote.is_github {
        account_login.and_then(|login| resolve_gh_token(&remote.host, login).ok())
    } else {
        None
    };
    let clone_url = if remote.is_github {
        format!("https://{}/{}.git", remote.host, remote.slug)
    } else {
        remote.raw.clone()
    };
    let Ok(bare_dir) = repo_cache::ensure_cached_repo_with_auth(
        &cache_root,
        &clone_url,
        &remote.host,
        owner,
        repo,
        token.as_deref(),
    ) else {
        return false;
    };
    if let Some(target_rev) = rev {
        drop(repo_cache::fetch_refs_with_auth(
            &bare_dir,
            &[target_rev],
            Some(&remote.host),
            token.as_deref(),
        ));
    }
    repo_cache::clone_shared_checkout(
        &bare_dir,
        rev,
        temp_root,
        Some(&remote.host),
        token.as_deref(),
    )
    .is_ok()
}

/// Uses `gh repo clone` with `--depth 1` for GitHub repositories.
fn clone_github_repo(
    remote: &RemoteRepoUrl,
    temp_root: &Path,
    rev: Option<&str>,
    account_login: Option<&str>,
) -> io::Result<()> {
    let dest_str = temp_root.to_string_lossy().into_owned();
    let token = match account_login {
        Some(login) => Some(resolve_gh_token(&remote.host, login)?),
        None => None,
    };
    let repo_spec = if remote.host == "github.com" {
        remote.slug.clone()
    } else {
        format!("{}/{}", remote.host, remote.slug)
    };
    let mut args = vec!["repo", "clone", &repo_spec, &dest_str, "--", "--depth", "1"];
    let branch_flag;
    if let Some(target_rev) = rev.filter(|val| !looks_like_full_sha(val)) {
        branch_flag = target_rev.to_owned();
        args.push("--branch");
        args.push(&branch_flag);
    }
    let cloned = run_gh(&args, &remote.host, token.as_deref());
    if cloned.is_err() && rev.is_some() {
        drop(fs::remove_dir_all(temp_root));
        drop(run_gh(
            &["repo", "clone", &repo_spec, &dest_str, "--", "--depth", "1"],
            &remote.host,
            token.as_deref(),
        )?);
        if let Some(target_rev) = rev {
            fetch_and_checkout_rev(temp_root, target_rev)?;
        }
        return Ok(());
    }
    drop(cloned?);
    if let Some(target_rev) = rev.filter(|val| looks_like_full_sha(val)) {
        fetch_and_checkout_rev(temp_root, target_rev)?;
    }
    Ok(())
}

/// Uses `git clone --depth 1` for non-GitHub git URLs.
fn clone_generic_git_repo(raw_url: &str, temp_root: &Path, rev: Option<&str>) -> io::Result<()> {
    let dest_str = temp_root.to_string_lossy().into_owned();
    let mut git_args = vec!["clone", "--depth", "1"];
    if let Some(target_rev) = rev.filter(|val| !looks_like_full_sha(val)) {
        git_args.push("--branch");
        git_args.push(target_rev);
    }
    git_args.push(raw_url);
    git_args.push(&dest_str);

    let out = Command::new("git").args(&git_args).output()?;
    if out.status.success() {
        if let Some(target_rev) = rev.filter(|val| looks_like_full_sha(val)) {
            fetch_and_checkout_rev(temp_root, target_rev)?;
        }
        return Ok(());
    }
    if rev.is_none() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!("git clone failed: {stderr}")));
    }

    drop(fs::remove_dir_all(temp_root));
    let retry = Command::new("git")
        .args(["clone", "--depth", "1", raw_url, &dest_str])
        .output()?;
    if !retry.status.success() {
        let stderr = String::from_utf8_lossy(&retry.stderr);
        return Err(io::Error::other(format!("git clone failed: {stderr}")));
    }
    if let Some(target_rev) = rev {
        fetch_and_checkout_rev(temp_root, target_rev)?;
    }
    Ok(())
}

/// Returns `true` when `rev` resembles a 7..=40-char hexadecimal git object SHA.
fn looks_like_full_sha(rev: &str) -> bool {
    rev.len() >= 7 && rev.len() <= 40 && rev.bytes().all(|byte| byte.is_ascii_hexdigit())
}

/// Shallow-fetches a specific ref or commit SHA into `repo_dir` and checks out `FETCH_HEAD`.
fn fetch_and_checkout_rev(repo_dir: &Path, rev: &str) -> io::Result<()> {
    let fetch = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(["fetch", "--depth", "1", "origin", rev])
        .output()?;
    if !fetch.status.success() {
        let stderr = String::from_utf8_lossy(&fetch.stderr);
        return Err(io::Error::other(format!(
            "git fetch '{rev}' failed: {stderr}"
        )));
    }
    let checkout = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(["checkout", "FETCH_HEAD"])
        .output()?;
    if !checkout.status.success() {
        let stderr = String::from_utf8_lossy(&checkout.stderr);
        return Err(io::Error::other(format!(
            "git checkout '{rev}' failed: {stderr}"
        )));
    }
    Ok(())
}

/// JSON shape returned by `gh auth status --json hosts`.
#[derive(Debug, Deserialize)]
struct GhAuthStatusJson {
    /// Map of hostname to account entries.
    #[serde(default)]
    hosts: BTreeMap<String, Vec<GhAuthHostEntry>>,
}

/// One account entry inside `gh auth status --json hosts`.
#[derive(Debug, Deserialize)]
struct GhAuthHostEntry {
    /// GitHub account login.
    #[serde(default)]
    login: String,
    /// Whether this account is active on the host.
    #[serde(default)]
    active: bool,
    /// Hostname string.
    #[serde(default)]
    host: String,
    /// OAuth scopes granted to this token.
    #[serde(default)]
    scopes: String,
    /// Authentication state (`"success"`, etc.).
    #[serde(default)]
    state: String,
}

/// Parses `gh auth status --json hosts` output into [`GhAccountInfo`] entries.
pub(crate) fn parse_gh_auth_status_json(
    raw: &str,
    target_host: Option<&str>,
) -> Option<(Vec<GhAccountInfo>, Option<String>)> {
    let parsed: GhAuthStatusJson = serde_json::from_str(raw).ok()?;
    let mut accounts = Vec::new();
    let mut active_account = None;

    for (host_key, entries) in parsed.hosts {
        if let Some(filter_host) = target_host
            && !host_key.eq_ignore_ascii_case(filter_host)
        {
            continue;
        }
        for entry in entries {
            if entry.login.is_empty() || (!entry.state.is_empty() && entry.state != "success") {
                continue;
            }
            let host = if entry.host.is_empty() {
                host_key.clone()
            } else {
                entry.host
            };
            if entry.active && active_account.is_none() {
                active_account = Some(entry.login.clone());
            }
            accounts.push(GhAccountInfo {
                host,
                login: entry.login,
                active: entry.active,
                scopes: entry.scopes,
            });
        }
    }

    Some((accounts, active_account))
}

/// Queries local `gh auth status` to list authenticated GitHub accounts.
pub(crate) fn detect_gh_auth(
    target_host: Option<&str>,
    default_account: Option<&str>,
    used_account: Option<&str>,
    theme: Option<&str>,
    settings_path: Option<&Path>,
) -> GhAuthState {
    let output = Command::new("gh")
        .args(["auth", "status", "--json", "hosts"])
        .output();

    let (accounts, active_account) = match output {
        Ok(out) => {
            let stdout = String::from_utf8_lossy(&out.stdout);
            parse_gh_auth_status_json(&stdout, target_host).unwrap_or_default()
        }
        Err(_) => (Vec::new(), None),
    };

    GhAuthState {
        accounts,
        active_account,
        default_account: default_account.map(str::to_owned),
        used_account: used_account.map(str::to_owned),
        theme: theme.map(str::to_owned),
        settings_path: settings_path.map(|path| path.display().to_string()),
    }
}

/// Chooses the effective `gh` account: explicit CLI flag > saved default > active `gh` account.
pub(crate) fn select_gh_account<'sel>(
    cli_account: Option<&'sel str>,
    default_account: Option<&'sel str>,
    active_account: Option<&'sel str>,
    accounts: &'sel [GhAccountInfo],
) -> Option<&'sel str> {
    if let Some(explicit) = cli_account.filter(|val| !val.is_empty()) {
        return Some(explicit);
    }
    if let Some(saved) = default_account.filter(|val| !val.is_empty())
        && (accounts.is_empty() || accounts.iter().any(|acc| acc.login == saved))
    {
        return Some(saved);
    }
    active_account
        .filter(|val| !val.is_empty())
        .or_else(|| accounts.first().map(|acc| acc.login.as_str()))
}

/// Resolves an auth token for `(host, login)` via `gh auth token`, falling back
/// to standard `gh` environment variables (`GH_TOKEN` / `GITHUB_TOKEN` /
/// `GH_ENTERPRISE_TOKEN`) when `gh` is authenticated via an env token (e.g. CI).
pub(crate) fn resolve_gh_token(host: &str, login: &str) -> io::Result<String> {
    let output = Command::new("gh")
        .args(["auth", "token", "--hostname", host, "--user", login])
        .output()?;
    if output.status.success() {
        let token = String::from_utf8_lossy(&output.stdout).trim().to_owned();
        if !token.is_empty() {
            return Ok(token);
        }
    }
    if let Some(env_token) = env_gh_token(host) {
        return Ok(env_token);
    }
    let stderr = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        return Err(io::Error::other(format!(
            "gh auth token for '{login}' on '{host}' failed: {stderr}"
        )));
    }
    Err(io::Error::other(format!(
        "gh auth token returned an empty token for '{login}' on '{host}'"
    )))
}

/// Reads a GitHub auth token from the standard `gh` environment variables for `host`.
fn env_gh_token(host: &str) -> Option<String> {
    let vars: &[&str] = if host == "github.com" {
        &["GH_TOKEN", "GITHUB_TOKEN"]
    } else {
        &["GH_ENTERPRISE_TOKEN", "GH_TOKEN", "GITHUB_TOKEN"]
    };
    vars.iter()
        .find_map(|key| env::var(key).ok())
        .map(|val| val.trim().to_owned())
        .filter(|val| !val.is_empty())
}

/// Runs a `gh` command optionally pinned to a specific account token without mutating global config.
pub(crate) fn run_gh(args: &[&str], host: &str, token: Option<&str>) -> io::Result<Output> {
    let mut cmd = Command::new("gh");
    let _: &mut Command = cmd.args(args);
    if host == "github.com" {
        if let Some(tok) = token {
            let _: &mut Command = cmd.env("GH_TOKEN", tok);
        }
    } else {
        let _: &mut Command = cmd.env("GH_HOST", host);
        if let Some(tok) = token {
            let _: &mut Command = cmd.env("GH_ENTERPRISE_TOKEN", tok);
        }
    }
    let output = cmd.output()?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(io::Error::other(format!(
            "gh {} failed: {stderr}",
            args.join(" ")
        )));
    }
    Ok(output)
}

/// JSON returned by `gh pr view --json ...`.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct GhPrView {
    /// Pull request number.
    number: u64,
    /// Pull request title.
    title: String,
    /// Pull request Markdown body.
    #[serde(default)]
    body: String,
    /// Canonical PR web URL.
    url: String,
    /// Pull request state (`"OPEN"`, `"CLOSED"`, `"MERGED"`).
    #[serde(default)]
    state: String,
    /// Labels attached to the PR.
    #[serde(default)]
    labels: Vec<GhPrLabel>,
    /// Base branch ref name.
    base_ref_name: String,
    /// Head branch ref name.
    head_ref_name: String,
    /// Base commit SHA.
    #[serde(default)]
    base_ref_oid: String,
    /// Head commit SHA.
    #[serde(default)]
    head_ref_oid: String,
    /// Forge mergeability state (`"MERGEABLE"`, `"CONFLICTING"`, `"UNKNOWN"`).
    #[serde(default)]
    mergeable: String,
    /// Author descriptor.
    #[serde(default)]
    author: Option<GhPrAuthor>,
    /// Files changed in the PR.
    #[serde(default)]
    files: Vec<GhPrFile>,
}

/// Label sub-object in `gh pr view`.
#[derive(Debug, Deserialize)]
struct GhPrLabel {
    /// Label display name.
    #[serde(default)]
    name: String,
}

/// Author sub-object in `gh pr view`.
#[derive(Debug, Deserialize)]
struct GhPrAuthor {
    /// GitHub handle.
    #[serde(default)]
    login: String,
}

/// Changed file entry in `gh pr view`.
#[derive(Debug, Deserialize)]
struct GhPrFile {
    /// Repo-relative path.
    path: String,
}

/// Maximum number of PR files fetched individually via `gh api` to build full AST/DAGs.
const MAX_PR_CONTENT_FILES: usize = 80;

/// Fetches PR metadata, diff, and changed file trees using an optional explicit repository cache
/// root override.
pub(crate) fn fetch_pr_bundle_with_cache(
    pr: &PrUrl,
    account_login: Option<&str>,
    cache_root_override: Option<&Path>,
) -> io::Result<PrBundle> {
    let token = match account_login {
        Some(login) => Some(resolve_gh_token(&pr.host, login)?),
        None => None,
    };

    let repo_arg = if pr.host == "github.com" {
        format!("{}/{}", pr.owner, pr.repo)
    } else {
        format!("{}/{}/{}", pr.host, pr.owner, pr.repo)
    };
    let num_str = pr.number.to_string();

    let view_out = run_gh(
        &[
            "pr",
            "view",
            &num_str,
            "-R",
            &repo_arg,
            "--json",
            "number,title,body,url,state,labels,baseRefName,headRefName,baseRefOid,headRefOid,mergeable,author,files",
        ],
        &pr.host,
        token.as_deref(),
    )?;
    let pr_view: GhPrView = serde_json::from_slice(&view_out.stdout).map_err(|err| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("bad gh pr view JSON: {err}"),
        )
    })?;

    let diff_out = run_gh(
        &["pr", "diff", &num_str, "-R", &repo_arg],
        &pr.host,
        token.as_deref(),
    )?;
    let patch = String::from_utf8_lossy(&diff_out.stdout).into_owned();

    let temp_root = env::temp_dir().join(format!(
        "uhdiff_pr_{}_{}_{}",
        pr.owner,
        pr.number,
        process::id()
    ));
    drop(fs::remove_dir_all(&temp_root));
    fs::create_dir_all(&temp_root)?;

    let cached_bare_dir =
        prepare_pr_cached_repo(pr, &pr_view, token.as_deref(), cache_root_override);
    let (head_files, base_files) = populate_pr_files(
        pr,
        &pr_view,
        token.as_deref(),
        cached_bare_dir.as_deref(),
        &temp_root,
    );

    let has_conflict = pr_view.mergeable.eq_ignore_ascii_case("CONFLICTING");
    let labels = pr_view
        .labels
        .into_iter()
        .map(|label| label.name)
        .filter(|name| !name.is_empty())
        .collect();

    Ok(PrBundle {
        title: pr_view.title,
        description_md: pr_view.body,
        state: pr_view.state,
        labels,
        repo_slug: format!("{}/{}", pr.owner, pr.repo),
        number: pr_view.number,
        url: pr_view.url,
        author: pr_view.author.map_or_else(String::new, |val| val.login),
        base_ref: pr_view.base_ref_name,
        head_ref: pr_view.head_ref_name,
        base_sha: pr_view.base_ref_oid,
        head_sha: pr_view.head_ref_oid,
        has_conflict,
        patch,
        head_files,
        base_files,
        temp_dir: TempWorkspace { path: temp_root },
    })
}

/// Reads PR changed files at head and base from the cached bare repository when present, falling
/// back to `gh api` per-file fetches when a commit is unavailable locally.
fn populate_pr_files(
    pr: &PrUrl,
    pr_view: &GhPrView,
    token: Option<&str>,
    cached_bare_dir: Option<&Path>,
    temp_root: &Path,
) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    let head_in_cache =
        cached_bare_dir.is_some_and(|dir| repo_cache::has_commit(dir, &pr_view.head_ref_oid));
    let base_in_cache =
        cached_bare_dir.is_some_and(|dir| repo_cache::has_commit(dir, &pr_view.base_ref_oid));

    let mut head_files = BTreeMap::new();
    let mut base_files = BTreeMap::new();

    for file in pr_view.files.iter().take(MAX_PR_CONTENT_FILES) {
        if !pr_view.head_ref_oid.is_empty() {
            let head_content = if head_in_cache {
                cached_bare_dir.and_then(|dir| {
                    repo_cache::read_file_at_rev_with_auth(
                        dir,
                        &pr_view.head_ref_oid,
                        &file.path,
                        Some(&pr.host),
                        token,
                    )
                    .ok()
                    .flatten()
                })
            } else {
                fetch_repo_file_raw(pr, &file.path, &pr_view.head_ref_oid, token)
            };
            if let Some(content) = head_content {
                let dest = temp_root.join(&file.path);
                if let Some(parent) = dest.parent() {
                    drop(fs::create_dir_all(parent));
                }
                if fs::write(&dest, &content).is_ok() {
                    drop(head_files.insert(file.path.clone(), content));
                }
            }
        }
        if !pr_view.base_ref_oid.is_empty() {
            let base_content = if base_in_cache {
                cached_bare_dir.and_then(|dir| {
                    repo_cache::read_file_at_rev_with_auth(
                        dir,
                        &pr_view.base_ref_oid,
                        &file.path,
                        Some(&pr.host),
                        token,
                    )
                    .ok()
                    .flatten()
                })
            } else {
                fetch_repo_file_raw(pr, &file.path, &pr_view.base_ref_oid, token)
            };
            if let Some(content) = base_content {
                drop(base_files.insert(file.path.clone(), content));
            }
        }
    }

    (head_files, base_files)
}

/// Ensures the PR's repository exists in the persistent bare cache and fetches missing base/head
/// commits (including `refs/pull/<num>/head` for fork PRs).
fn prepare_pr_cached_repo(
    pr: &PrUrl,
    pr_view: &GhPrView,
    token: Option<&str>,
    cache_root_override: Option<&Path>,
) -> Option<PathBuf> {
    let cache_root = repo_cache::resolve_cache_root(cache_root_override).ok()?;
    let clone_url = format!("https://{}/{}/{}.git", pr.host, pr.owner, pr.repo);
    let bare_dir = repo_cache::ensure_cached_repo_with_auth(
        &cache_root,
        &clone_url,
        &pr.host,
        &pr.owner,
        &pr.repo,
        token,
    )
    .ok()?;

    if !pr_view.base_ref_oid.is_empty() && !repo_cache::has_commit(&bare_dir, &pr_view.base_ref_oid)
    {
        let base_oid_ok = repo_cache::fetch_refs_with_auth(
            &bare_dir,
            &[pr_view.base_ref_oid.as_str()],
            Some(&pr.host),
            token,
        )
        .is_ok();
        if !base_oid_ok && !pr_view.base_ref_name.is_empty() {
            drop(repo_cache::fetch_refs_with_auth(
                &bare_dir,
                &[pr_view.base_ref_name.as_str()],
                Some(&pr.host),
                token,
            ));
        }
    }

    if !pr_view.head_ref_oid.is_empty() && !repo_cache::has_commit(&bare_dir, &pr_view.head_ref_oid)
    {
        let pr_head_ref = format!("refs/pull/{}/head", pr.number);
        drop(repo_cache::fetch_refs_with_auth(
            &bare_dir,
            &[pr_head_ref.as_str()],
            Some(&pr.host),
            token,
        ));
        if !repo_cache::has_commit(&bare_dir, &pr_view.head_ref_oid) {
            drop(repo_cache::fetch_refs_with_auth(
                &bare_dir,
                &[pr_view.head_ref_oid.as_str()],
                Some(&pr.host),
                token,
            ));
        }
    }

    Some(bare_dir)
}

/// Fetches a single file at `git_ref` using `gh api` with raw media header.
fn fetch_repo_file_raw(
    pr: &PrUrl,
    rel_path: &str,
    git_ref: &str,
    token: Option<&str>,
) -> Option<String> {
    let endpoint = format!(
        "repos/{}/{}/contents/{}?ref={git_ref}",
        pr.owner, pr.repo, rel_path
    );
    let out = run_gh(
        &[
            "api",
            "-H",
            "Accept: application/vnd.github.raw+json",
            &endpoint,
        ],
        &pr.host,
        token,
    )
    .ok()?;
    String::from_utf8(out.stdout).ok()
}

/// Subset of JSON returned by `gh api repos/{owner}/{repo}/commits/{sha}`.
#[derive(Debug, Deserialize)]
struct GhCommitApiResponse {
    /// Full 40-character commit SHA.
    #[serde(default)]
    sha: String,
    /// GitHub author account object when linked to a user.
    #[serde(default)]
    author: Option<GhPrAuthor>,
}

/// Queries `gh api repos/{owner}/{repo}/commits/{sha}` to resolve short SHAs and author logins.
fn fetch_commit_api_metadata(
    commit: &CommitUrl,
    token: Option<&str>,
) -> Option<GhCommitApiResponse> {
    let endpoint = format!(
        "repos/{}/{}/commits/{}",
        commit.owner, commit.repo, commit.sha
    );
    let out = run_gh(&["api", &endpoint], &commit.host, token).ok()?;
    serde_json::from_slice::<GhCommitApiResponse>(&out.stdout).ok()
}

/// Ensures the commit's repository is cached locally, fetches the commit object if missing,
/// resolves `parent_sha..full_sha`, extracts commit metadata, and materializes changed files
/// for semantic DAG review.
pub(crate) fn prepare_commit_review(
    commit: &CommitUrl,
    account_login: Option<&str>,
    cache_root_override: Option<&Path>,
) -> io::Result<CommitBundle> {
    let token = match account_login {
        Some(login) => Some(resolve_gh_token(&commit.host, login)?),
        None => None,
    };

    let cache_root = repo_cache::resolve_cache_root(cache_root_override)?;
    let clone_url = format!(
        "https://{}/{}/{}.git",
        commit.host, commit.owner, commit.repo
    );
    let bare_dir = repo_cache::ensure_cached_repo_with_auth(
        &cache_root,
        &clone_url,
        &commit.host,
        &commit.owner,
        &commit.repo,
        token.as_deref(),
    )?;

    let (target_sha, api_author_login) =
        ensure_commit_fetched(&bare_dir, commit, token.as_deref())?;

    let full_sha = resolve_commit_sha(&bare_dir, &target_sha)?;
    let parent_sha = resolve_commit_parent(&bare_dir, &full_sha);
    let (title, git_author, description_md) = read_commit_metadata(&bare_dir, &full_sha)?;
    let author = if api_author_login.is_empty() {
        git_author
    } else {
        api_author_login
    };

    let patch = repo_cache::diff_revs_with_auth(
        &bare_dir,
        &parent_sha,
        &full_sha,
        Some(&commit.host),
        token.as_deref(),
    )?;

    let name_status_bytes = repo_cache::diff_name_status_z_with_auth(
        &bare_dir,
        &parent_sha,
        &full_sha,
        Some(&commit.host),
        token.as_deref(),
    )?;
    let changed_entries = parse_name_status_z(&name_status_bytes);

    let short_tag: String = full_sha.chars().take(12).collect();
    let temp_root = env::temp_dir().join(format!(
        "uhdiff_commit_{}_{}_{}",
        commit.owner,
        short_tag,
        process::id()
    ));
    drop(fs::remove_dir_all(&temp_root));
    fs::create_dir_all(&temp_root)?;

    let (head_files, base_files) = populate_commit_files(
        &bare_dir,
        &commit.host,
        token.as_deref(),
        &parent_sha,
        &full_sha,
        changed_entries,
        &temp_root,
    );

    let url = format!(
        "https://{}/{}/{}/commit/{full_sha}",
        commit.host, commit.owner, commit.repo
    );

    Ok(CommitBundle {
        title,
        description_md,
        repo_slug: format!("{}/{}", commit.owner, commit.repo),
        url,
        author,
        parent_sha,
        full_sha,
        patch,
        head_files,
        base_files,
        temp_dir: TempWorkspace { path: temp_root },
    })
}

/// Ensures `commit.sha` is present in `bare_dir`, falling back to `gh api` when a short SHA
/// or unadvertised commit requires resolving the full 40-char SHA before fetching.
fn ensure_commit_fetched(
    bare_dir: &Path,
    commit: &CommitUrl,
    token: Option<&str>,
) -> io::Result<(String, String)> {
    let mut target_sha = commit.sha.clone();
    let mut api_author_login = String::new();

    if repo_cache::has_commit(bare_dir, &target_sha) {
        return Ok((target_sha, api_author_login));
    }

    let direct_fetch = repo_cache::fetch_refs_with_auth(
        bare_dir,
        &[target_sha.as_str()],
        Some(&commit.host),
        token,
    );
    if direct_fetch.is_ok() && repo_cache::has_commit(bare_dir, &target_sha) {
        return Ok((target_sha, api_author_login));
    }

    if let Some(api_meta) = fetch_commit_api_metadata(commit, token) {
        if let Some(author) = api_meta.author
            && !author.login.is_empty()
        {
            api_author_login = author.login;
        }
        if !api_meta.sha.is_empty() {
            target_sha = api_meta.sha;
            if !repo_cache::has_commit(bare_dir, &target_sha) {
                repo_cache::fetch_refs_with_auth(
                    bare_dir,
                    &[target_sha.as_str()],
                    Some(&commit.host),
                    token,
                )?;
            }
        }
    } else {
        direct_fetch?;
    }

    Ok((target_sha, api_author_login))
}

/// Reads changed commit files at `full_sha` and `parent_sha` from `bare_dir` and writes head
/// files into `temp_root` for Tree-sitter DAG extraction.
fn populate_commit_files(
    bare_dir: &Path,
    host: &str,
    token: Option<&str>,
    parent_sha: &str,
    full_sha: &str,
    changed_entries: Vec<(Option<String>, Option<String>)>,
    temp_root: &Path,
) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    let mut head_files = BTreeMap::new();
    let mut base_files = BTreeMap::new();
    let is_root = parent_sha == EMPTY_TREE_SHA;

    for (base_path, head_path) in changed_entries.into_iter().take(MAX_PR_CONTENT_FILES) {
        if let Some(rel) = head_path
            && let Some(content) =
                repo_cache::read_file_at_rev_with_auth(bare_dir, full_sha, &rel, Some(host), token)
                    .ok()
                    .flatten()
        {
            let dest = temp_root.join(&rel);
            if let Some(parent) = dest.parent() {
                drop(fs::create_dir_all(parent));
            }
            if fs::write(&dest, &content).is_ok() {
                drop(head_files.insert(rel, content));
            }
        }
        if !is_root
            && let Some(rel) = base_path
            && let Some(content) = repo_cache::read_file_at_rev_with_auth(
                bare_dir,
                parent_sha,
                &rel,
                Some(host),
                token,
            )
            .ok()
            .flatten()
        {
            drop(base_files.insert(rel, content));
        }
    }

    (head_files, base_files)
}

/// Resolves `<sha>^{commit}` to its full 40-character SHA inside `repo_dir`.
fn resolve_commit_sha(repo_dir: &Path, sha: &str) -> io::Result<String> {
    let spec = format!("{sha}^{{commit}}");
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(["rev-parse", "--verify", &spec])
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "git rev-parse --verify '{spec}' failed: {stderr}"
        )));
    }
    let resolved = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    if resolved.is_empty() {
        return Err(io::Error::other(format!(
            "git rev-parse returned empty SHA for '{sha}'"
        )));
    }
    Ok(resolved)
}

/// Resolves `<full_sha>^1`, falling back to [`EMPTY_TREE_SHA`] for root commits.
fn resolve_commit_parent(repo_dir: &Path, full_sha: &str) -> String {
    let spec = format!("{full_sha}^1");
    let Ok(out) = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(["rev-parse", "--verify", &spec])
        .output()
    else {
        return EMPTY_TREE_SHA.to_owned();
    };
    if !out.status.success() {
        return EMPTY_TREE_SHA.to_owned();
    }
    let parent = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    if parent.is_empty() {
        EMPTY_TREE_SHA.to_owned()
    } else {
        parent
    }
}

/// Reads `(subject, author_name, body)` for `full_sha` from `repo_dir`.
fn read_commit_metadata(repo_dir: &Path, full_sha: &str) -> io::Result<(String, String, String)> {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_dir)
        .args(["show", "-s", "--format=%s%x00%an%x00%b", full_sha])
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "git show metadata for '{full_sha}' failed: {stderr}"
        )));
    }
    let raw = String::from_utf8_lossy(&out.stdout);
    let mut parts = raw.splitn(3, '\0');
    let subject = parts.next().unwrap_or("").trim().to_owned();
    let author = parts.next().unwrap_or("").trim().to_owned();
    let body = parts.next().unwrap_or("").trim().to_owned();
    Ok((subject, author, body))
}

/// Parses NUL-delimited `git diff --name-status -z` output into `(base_path, head_path)` pairs.
fn parse_name_status_z(raw: &[u8]) -> Vec<(Option<String>, Option<String>)> {
    let mut tokens = raw
        .split(|&byte| byte == 0)
        .filter(|slice| !slice.is_empty());
    let mut entries = Vec::new();
    while let Some(status_bytes) = tokens.next() {
        let status = String::from_utf8_lossy(status_bytes);
        let first_char = status.chars().next().unwrap_or('M');
        match first_char {
            'R' | 'C' => {
                let Some(old_bytes) = tokens.next() else {
                    break;
                };
                let Some(new_bytes) = tokens.next() else {
                    break;
                };
                let old_path = String::from_utf8_lossy(old_bytes).into_owned();
                let new_path = String::from_utf8_lossy(new_bytes).into_owned();
                entries.push((Some(old_path), Some(new_path)));
            }
            'A' => {
                let Some(path_bytes) = tokens.next() else {
                    break;
                };
                let path = String::from_utf8_lossy(path_bytes).into_owned();
                entries.push((None, Some(path)));
            }
            'D' => {
                let Some(path_bytes) = tokens.next() else {
                    break;
                };
                let path = String::from_utf8_lossy(path_bytes).into_owned();
                entries.push((Some(path), None));
            }
            _ => {
                let Some(path_bytes) = tokens.next() else {
                    break;
                };
                let path = String::from_utf8_lossy(path_bytes).into_owned();
                entries.push((Some(path.clone()), Some(path)));
            }
        }
    }
    entries
}

#[cfg(test)]
mod tests {
    use super::{
        EMPTY_TREE_SHA, parse_commit_url, parse_gh_auth_status_json, parse_name_status_z,
        parse_pr_url, parse_remote_repo_url, resolve_commit_parent, select_gh_account,
    };

    #[test]
    fn parses_remote_repo_urls_for_explore_mode() {
        let https = parse_remote_repo_url("https://github.com/octocat/hello-world.git")
            .expect("https github repo");
        assert!(https.is_github);
        assert_eq!(https.host, "github.com");
        assert_eq!(https.slug, "octocat/hello-world");

        let ssh = parse_remote_repo_url("git@github.com:octocat/hello-world.git")
            .expect("ssh github repo");
        assert!(ssh.is_github);
        assert_eq!(ssh.slug, "octocat/hello-world");

        let generic = parse_remote_repo_url("https://gitlab.example.org/team/service.git")
            .expect("generic gitlab url");
        assert!(!generic.is_github);
        assert_eq!(generic.host, "gitlab.example.org");
        assert_eq!(generic.slug, "team/service");

        assert!(parse_remote_repo_url("./local/repo").is_none());
    }

    #[test]
    fn parses_github_and_enterprise_pr_urls() {
        let std_pr = parse_pr_url("https://github.com/octocat/hello/pull/42/files?w=1")
            .expect("standard PR URL");
        assert_eq!(std_pr.host, "github.com");
        assert_eq!(std_pr.owner, "octocat");
        assert_eq!(std_pr.repo, "hello");
        assert_eq!(std_pr.number, 42);

        let ent_pr = parse_pr_url("https://github.acme.internal/core/api/pull/901")
            .expect("enterprise PR URL");
        assert_eq!(ent_pr.host, "github.acme.internal");
        assert_eq!(ent_pr.number, 901);

        assert!(parse_pr_url("https://github.com/octocat/hello/issues/42").is_none());
        assert!(parse_pr_url("./local/repo").is_none());
    }

    #[test]
    fn parses_multi_account_gh_auth_json_and_resolves_priority() {
        let json = r#"{
            "hosts": {
                "github.com": [
                    { "state": "success", "active": true, "host": "github.com", "login": "alice", "scopes": "repo" },
                    { "state": "success", "active": false, "host": "github.com", "login": "bob", "scopes": "repo" }
                ]
            }
        }"#;
        let (accounts, active) =
            parse_gh_auth_status_json(json, Some("github.com")).expect("valid auth JSON");
        assert_eq!(accounts.len(), 2);
        assert_eq!(active.as_deref(), Some("alice"));

        // Explicit CLI flag wins over saved default and active
        assert_eq!(
            select_gh_account(Some("bob"), Some("alice"), active.as_deref(), &accounts),
            Some("bob")
        );
        // Saved default wins over active
        assert_eq!(
            select_gh_account(None, Some("bob"), active.as_deref(), &accounts),
            Some("bob")
        );
        // Active wins when no override/default
        assert_eq!(
            select_gh_account(None, None, active.as_deref(), &accounts),
            Some("alice")
        );
    }

    #[test]
    fn parses_github_and_enterprise_commit_urls() {
        let full_sha = "0123456789abcdef0123456789abcdef01234567";
        let std_commit = parse_commit_url(&format!(
            "https://github.com/acme/service/commit/{full_sha}"
        ))
        .expect("standard full commit URL");
        assert_eq!(std_commit.host, "github.com");
        assert_eq!(std_commit.owner, "acme");
        assert_eq!(std_commit.repo, "service");
        assert_eq!(std_commit.sha, full_sha);

        // Short SHA + uppercase hex + trailing path, query, and fragment.
        let short_commit = parse_commit_url(
            "https://github.acme.internal/core/api/commit/AbCd123/extra?w=1#diff-0",
        )
        .expect("enterprise short commit URL");
        assert_eq!(short_commit.host, "github.acme.internal");
        assert_eq!(short_commit.owner, "core");
        assert_eq!(short_commit.repo, "api");
        assert_eq!(short_commit.sha, "abcd123");

        // Rejects non-https, non-commit paths, invalid SHAs, and local paths.
        assert!(parse_commit_url("http://github.com/acme/service/commit/0123456").is_none());
        assert!(parse_commit_url("https://github.com/acme/service/pull/42").is_none());
        assert!(parse_commit_url("https://github.com/acme/service/issues/42").is_none());
        assert!(parse_commit_url("https://github.com/acme/service/commit/123456").is_none());
        assert!(
            parse_commit_url(
                "https://github.com/acme/service/commit/0123456789abcdef0123456789abcdef012345678"
            )
            .is_none()
        );
        assert!(parse_commit_url("https://github.com/acme/service/commit/012345g").is_none());
        assert!(parse_commit_url("./local/repo").is_none());
    }

    #[test]
    fn parses_nul_delimited_name_status_entries() {
        let raw = b"A\0src/new.rs\0M\0src/lib.rs\0D\0src/old.rs\0R100\0src/a.rs\0src/b.rs\0";
        let parsed = parse_name_status_z(raw);
        assert_eq!(
            parsed,
            vec![
                (None, Some("src/new.rs".to_owned())),
                (Some("src/lib.rs".to_owned()), Some("src/lib.rs".to_owned())),
                (Some("src/old.rs".to_owned()), None),
                (Some("src/a.rs".to_owned()), Some("src/b.rs".to_owned())),
            ]
        );
    }

    #[test]
    fn resolves_parent_or_empty_tree_for_root_commit() {
        use std::env;
        use std::fs;
        use std::process::{self, Command};

        let dir = env::temp_dir().join(format!("uhdiff_commit_parent_test_{}", process::id()));
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir).expect("create temp repo");

        let run_git = |args: &[&str]| -> String {
            let out = Command::new("git")
                .arg("-C")
                .arg(&dir)
                .args(args)
                .env("GIT_AUTHOR_NAME", "Tester")
                .env("GIT_AUTHOR_EMAIL", "tester@example.test")
                .env("GIT_COMMITTER_NAME", "Tester")
                .env("GIT_COMMITTER_EMAIL", "tester@example.test")
                .output()
                .expect("run git");
            assert!(out.status.success(), "git {} failed", args.join(" "));
            String::from_utf8_lossy(&out.stdout).trim().to_owned()
        };

        drop(run_git(&["init", "-b", "main"]));
        fs::write(dir.join("a.txt"), "hello\n").expect("write a.txt");
        drop(run_git(&["add", "."]));
        drop(run_git(&["commit", "-m", "root commit"]));
        let root_sha = run_git(&["rev-parse", "HEAD"]);
        assert_eq!(resolve_commit_parent(&dir, &root_sha), EMPTY_TREE_SHA);

        fs::write(dir.join("a.txt"), "hello world\n").expect("update a.txt");
        drop(run_git(&["add", "."]));
        drop(run_git(&["commit", "-m", "second commit"]));
        let second_sha = run_git(&["rev-parse", "HEAD"]);
        assert_eq!(resolve_commit_parent(&dir, &second_sha), root_sha);

        drop(fs::remove_dir_all(&dir));
    }
}
