//! Branch-off merge-base diff resolution and read-only merge conflict detection.
//!
//! Uses `git merge-base <target> <head>` so commits landed on the target branch after
//! branching off never pollute the diff, and `git merge-tree --write-tree` to detect
//! conflicting file paths without touching the working tree or index.

use alloc::collections::BTreeSet;
use std::io;
use std::path::Path;
use std::process::Command;

use serde::Serialize;

/// Result of analyzing a target-vs-head git comparison.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct MergeBaseAnalysis {
    /// Merge-base commit SHA (`git merge-base <target> <head>`).
    pub merge_base_sha: Option<String>,
    /// Resolved target branch commit SHA.
    pub target_sha: Option<String>,
    /// Resolved head branch commit SHA (`None` for working-tree diffs).
    pub head_sha: Option<String>,
    /// Sorted list of conflicting repo-relative file paths when merging `<head>` into `<target>`.
    pub conflicts: Vec<String>,
    /// Whether merging `<head>` into `<target>` produces any merge conflicts.
    pub has_conflict: bool,
}

/// Computes `git merge-base <target_ref> <head_ref>`, returning `Ok(None)` if no common ancestor
/// exists or the command exits non-zero.
pub(crate) fn compute_merge_base(
    repo_root: &Path,
    target_ref: &str,
    head_ref: &str,
) -> io::Result<Option<String>> {
    let head = if head_ref.is_empty() {
        "HEAD"
    } else {
        head_ref
    };
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["merge-base", target_ref, head])
        .output()?;
    if !out.status.success() {
        return Ok(None);
    }
    let sha = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    Ok((!sha.is_empty()).then_some(sha))
}

/// Resolves a git ref or commit expression to its full 40-char commit SHA.
pub(crate) fn resolve_rev_sha(repo_root: &Path, rev: &str) -> Option<String> {
    if rev.is_empty() {
        return None;
    }
    let expr = format!("{rev}^{{commit}}");
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["rev-parse", "--verify", &expr])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let sha = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    (!sha.is_empty()).then_some(sha)
}

/// Detects merge conflicts cleanly without touching the working tree via
/// `git merge-tree --write-tree --name-only <target_ref> <head_ref>`.
///
/// Gracefully returns an empty `Vec` if git is older than 2.38 (unknown `--write-tree` option)
/// or if refs cannot be resolved.
pub(crate) fn detect_merge_conflicts(
    repo_root: &Path,
    target_ref: &str,
    head_ref: &str,
) -> Vec<String> {
    let head = if head_ref.is_empty() {
        "HEAD"
    } else {
        head_ref
    };
    let Ok(out) = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args([
            "merge-tree",
            "--write-tree",
            "--name-only",
            target_ref,
            head,
        ])
        .output()
    else {
        return Vec::new();
    };
    if out.status.success() {
        return Vec::new();
    }
    // Exit code 1 indicates a merge conflict in git >= 2.38; other non-zero exit codes
    // (such as 129 for unsupported `--write-tree` on older git) gracefully return empty.
    if out.status.code() != Some(1_i32) {
        return Vec::new();
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    parse_merge_tree_conflicts(&stdout)
}

/// Parses conflicting file paths from `git merge-tree --write-tree --name-only` stdout.
pub(crate) fn parse_merge_tree_conflicts(stdout: &str) -> Vec<String> {
    let mut paths = BTreeSet::new();
    let mut lines = stdout.lines();
    // Line 0 is the resulting tree OID.
    let _tree_oid = lines.next();
    // Subsequent non-empty lines before the blank separator are conflicting file paths.
    for line in lines.by_ref() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            break;
        }
        let _: bool = paths.insert(trimmed.to_owned());
    }
    // Fallback: parse `CONFLICT (...): ... in <path>` lines if the name-only section was empty.
    if paths.is_empty() {
        for line in stdout.lines() {
            if let Some(rest) = line.strip_prefix("CONFLICT (")
                && let Some((_, after_in)) = rest.rsplit_once(" in ")
            {
                let path = after_in.trim();
                if !path.is_empty() {
                    let _: bool = paths.insert(path.to_owned());
                }
            }
        }
    }
    paths.into_iter().collect()
}

/// Computes merge-base, commit SHAs, and read-only conflict list for a local git comparison.
pub(crate) fn analyze_branch_comparison(
    repo_root: &Path,
    target_ref: &str,
    head_ref: Option<&str>,
) -> io::Result<MergeBaseAnalysis> {
    let target_sha = resolve_rev_sha(repo_root, target_ref);
    let Some(head) = head_ref.filter(|val| !val.is_empty()) else {
        return Ok(MergeBaseAnalysis {
            merge_base_sha: target_sha.clone(),
            target_sha,
            head_sha: None,
            conflicts: Vec::new(),
            has_conflict: false,
        });
    };

    let merge_base_sha = compute_merge_base(repo_root, target_ref, head)?;
    let head_sha = resolve_rev_sha(repo_root, head);
    let conflicts = detect_merge_conflicts(repo_root, target_ref, head);
    let has_conflict = !conflicts.is_empty();
    Ok(MergeBaseAnalysis {
        merge_base_sha,
        target_sha,
        head_sha,
        conflicts,
        has_conflict,
    })
}

/// Returns the current checked-out branch name (or `None` when detached).
pub(crate) fn current_branch_name(repo_root: &Path) -> Option<String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["symbolic-ref", "--short", "HEAD"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let name = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    (!name.is_empty()).then_some(name)
}

/// Unit separator placed between fields in machine-readable `git` format strings.
const FIELD_SEP: char = '\u{1f}';

/// Record separator placed after each record in machine-readable `git log` output.
const RECORD_SEP: char = '\u{1e}';

/// Branch names tried, in order, when a repository does not say which branch is its default.
const FALLBACK_DEFAULT_BRANCHES: [&str; 4] = ["main", "master", "trunk", "develop"];

/// Runs `git -C <repo_root> <args>` and returns trimmed stdout when the command succeeds.
pub(crate) fn git_stdout(repo_root: &Path, args: &[&str]) -> Option<String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(args)
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// Returns `true` when `path` is inside a git working tree.
pub(crate) fn is_git_repo(path: &Path) -> bool {
    git_stdout(path, &["rev-parse", "--is-inside-work-tree"]).as_deref() == Some("true")
}

/// Returns `true` when `rev` could be mistaken for a command-line option by `git`.
pub(crate) fn is_option_like(rev: &str) -> bool {
    rev.starts_with('-')
}

/// Returns `true` when `rev` resolves to a commit in `repo_root`.
pub(crate) fn rev_resolves(repo_root: &Path, rev: &str) -> bool {
    !is_option_like(rev) && resolve_rev_sha(repo_root, rev).is_some()
}

/// Returns `true` when `text` is 7 to 40 ASCII hex digits, the shape of a commit SHA.
pub(crate) fn looks_like_sha(text: &str) -> bool {
    (7..=40).contains(&text.len()) && text.bytes().all(|byte| byte.is_ascii_hexdigit())
}

/// Returns `true` when the fully qualified ref `full_ref` (`refs/heads/main`) exists.
fn full_ref_exists(repo_root: &Path, full_ref: &str) -> bool {
    Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["show-ref", "--verify", "--quiet", full_ref])
        .output()
        .is_ok_and(|out| out.status.success())
}

/// Returns `true` when `name` is exactly the name of a local branch, a tag, or a
/// remote-tracking branch.
pub(crate) fn is_ref_name(repo_root: &Path, name: &str) -> bool {
    if name.is_empty() || is_option_like(name) {
        return false;
    }
    ["refs/heads/", "refs/tags/", "refs/remotes/"]
        .iter()
        .any(|prefix| full_ref_exists(repo_root, &format!("{prefix}{name}")))
}

/// Returns the first parent of `rev`, or `None` for a root commit.
pub(crate) fn first_parent_sha(repo_root: &Path, rev: &str) -> Option<String> {
    resolve_rev_sha(repo_root, &format!("{rev}^"))
}

/// Returns `true` when the repository is a shallow clone.
pub(crate) fn is_shallow_repo(repo_root: &Path) -> bool {
    git_stdout(repo_root, &["rev-parse", "--is-shallow-repository"]).as_deref() == Some("true")
}

/// Returns `true` when tracked files have staged or unstaged changes.
pub(crate) fn has_uncommitted_changes(repo_root: &Path) -> bool {
    git_stdout(
        repo_root,
        &["status", "--porcelain", "--untracked-files=no"],
    )
    .is_some_and(|out| !out.is_empty())
}

/// Counts untracked files that are not ignored.
pub(crate) fn untracked_file_count(repo_root: &Path) -> usize {
    git_stdout(repo_root, &["ls-files", "--others", "--exclude-standard"])
        .map_or(0, |out| out.lines().filter(|line| !line.is_empty()).count())
}

/// Counts commits reachable from `head` but not from `base`.
pub(crate) fn count_commits(repo_root: &Path, base: &str, head: &str) -> Option<u64> {
    if is_option_like(base) || is_option_like(head) {
        return None;
    }
    let range = format!("{base}..{head}");
    git_stdout(repo_root, &["rev-list", "--count", &range])?
        .parse::<u64>()
        .ok()
}

/// Returns the upstream of the current branch (`origin/feature`), when one is configured.
pub(crate) fn upstream_of_head(repo_root: &Path) -> Option<String> {
    git_stdout(
        repo_root,
        &[
            "rev-parse",
            "--abbrev-ref",
            "--symbolic-full-name",
            "@{upstream}",
        ],
    )
    .filter(|name| !name.is_empty() && name != "@{upstream}")
}

/// Writes the index as a tree object and returns its SHA, leaving index, working tree and
/// refs untouched.
pub(crate) fn write_index_tree(repo_root: &Path) -> io::Result<String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .arg("write-tree")
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "could not read the git index (git write-tree: {})",
            stderr.trim()
        )));
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// Runs `git -C <repo_root> diff -U3 --no-color <args>` and returns the patch text.
pub(crate) fn diff_patch(repo_root: &Path, args: &[&str]) -> io::Result<String> {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["diff", "-U3", "--no-color"])
        .args(args)
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        let first = stderr.lines().next().unwrap_or("").trim();
        return Err(io::Error::other(format!("git diff failed: {first}")));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The default branch of a repository, as a remote-tracking ref and as a local branch.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct DefaultBranch {
    /// Remote-tracking default branch, such as `origin/main`.
    pub remote: Option<String>,
    /// Local default branch, such as `main`.
    pub local: Option<String>,
}

impl DefaultBranch {
    /// Returns the remote-tracking ref when known, else the local branch.
    pub(crate) fn preferred(&self) -> Option<&str> {
        self.remote.as_deref().or(self.local.as_deref())
    }
}

/// Lists remote names with `origin` first, then `upstream`, then the rest alphabetically.
fn remote_names(repo_root: &Path) -> Vec<String> {
    let mut names: Vec<String> = git_stdout(repo_root, &["remote"])
        .unwrap_or_default()
        .lines()
        .map(str::trim)
        .filter(|name| !name.is_empty())
        .map(str::to_owned)
        .collect();
    names.sort_by_key(|name| match name.as_str() {
        "origin" => (0_u8, String::new()),
        "upstream" => (1_u8, String::new()),
        _ => (2_u8, name.clone()),
    });
    names
}

/// Branch names to try as the default: `init.defaultBranch` first, then the usual names.
fn default_branch_names(repo_root: &Path) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    if let Some(configured) = git_stdout(repo_root, &["config", "--get", "init.defaultBranch"])
        .filter(|name| !name.is_empty())
    {
        names.push(configured);
    }
    for fallback in FALLBACK_DEFAULT_BRANCHES {
        if !names.iter().any(|name| name == fallback) {
            names.push(fallback.to_owned());
        }
    }
    names
}

/// Finds the repository's default branch.
///
/// The remote-tracking side is `refs/remotes/<remote>/HEAD` of the first remote that has one
/// (`origin`, then `upstream`, then any other), else the first `<remote>/<name>` that exists
/// for `init.defaultBranch`, `main`, `master`, `trunk` or `develop`. The local side is the
/// local branch with the same short name, else the first of those names that exists locally.
pub(crate) fn detect_default_branch(repo_root: &Path) -> DefaultBranch {
    let remotes = remote_names(repo_root);
    let names = default_branch_names(repo_root);

    let from_remote_head = remotes.iter().find_map(|remote| {
        let head_ref = format!("refs/remotes/{remote}/HEAD");
        git_stdout(
            repo_root,
            &["symbolic-ref", "--quiet", "--short", &head_ref],
        )
        .filter(|target| !target.is_empty())
    });
    let remote = from_remote_head.or_else(|| {
        remotes.iter().find_map(|remote_name| {
            names.iter().find_map(|name| {
                full_ref_exists(repo_root, &format!("refs/remotes/{remote_name}/{name}"))
                    .then(|| format!("{remote_name}/{name}"))
            })
        })
    });

    let same_name_local = remote
        .as_deref()
        .and_then(|full| full.split_once('/'))
        .map(|(_, short)| short.to_owned())
        .filter(|short| full_ref_exists(repo_root, &format!("refs/heads/{short}")));
    let local = same_name_local.or_else(|| {
        names
            .iter()
            .find(|name| full_ref_exists(repo_root, &format!("refs/heads/{name}")))
            .cloned()
    });

    DefaultBranch { remote, local }
}

/// One commit in a comparison, shown in the Overview commit list.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub(crate) struct CommitInfo {
    /// Full commit SHA.
    pub sha: String,
    /// Abbreviated commit SHA.
    pub short_sha: String,
    /// Author name.
    pub author: String,
    /// Author date, strict ISO 8601.
    pub date: String,
    /// Subject line.
    pub subject: String,
    /// Message body after the subject, trimmed.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub body: String,
}

/// Parses `git log` output produced with [`COMMIT_LOG_FORMAT`].
fn parse_commit_log(raw: &str) -> Vec<CommitInfo> {
    raw.split(RECORD_SEP)
        .filter_map(|record| {
            let mut fields = record.trim_start_matches(['\n', '\r']).split(FIELD_SEP);
            let sha = fields.next()?.trim().to_owned();
            if sha.is_empty() {
                return None;
            }
            Some(CommitInfo {
                sha,
                short_sha: fields.next()?.to_owned(),
                author: fields.next()?.to_owned(),
                date: fields.next()?.to_owned(),
                subject: fields.next()?.to_owned(),
                body: fields.next().unwrap_or("").trim().to_owned(),
            })
        })
        .collect()
}

/// `git log --format` string: SHA, short SHA, author, ISO date, subject and body.
const COMMIT_LOG_FORMAT: &str = "--format=%H%x1f%h%x1f%an%x1f%aI%x1f%s%x1f%b%x1e";

/// Lists up to `limit` commits reachable from `head` but not from `base`, newest first.
///
/// With `base` set to `None`, lists the single commit `head`.
pub(crate) fn list_commits(
    repo_root: &Path,
    base: Option<&str>,
    head: &str,
    limit: usize,
) -> Vec<CommitInfo> {
    if is_option_like(head) || base.is_some_and(is_option_like) {
        return Vec::new();
    }
    let count = base.map_or(1, |_| limit).to_string();
    let range = base.map_or_else(|| head.to_owned(), |from| format!("{from}..{head}"));
    git_stdout(
        repo_root,
        &[
            "log",
            "--no-color",
            COMMIT_LOG_FORMAT,
            "-n",
            &count,
            &range,
            "--",
        ],
    )
    .map_or_else(Vec::new, |raw| parse_commit_log(&raw))
}

/// One branch or tag offered by the Open / Compare dialog.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub(crate) struct RefEntry {
    /// Short ref name, such as `main`, `origin/main` or `v1.2`.
    pub name: String,
    /// `"branch"`, `"remote"` or `"tag"`.
    pub kind: String,
    /// Abbreviated SHA of the commit the ref points to.
    pub short_sha: String,
    /// Subject of that commit.
    pub subject: String,
    /// Relative commit date, such as `3 days ago`.
    pub relative: String,
    /// Whether this is the checked-out branch.
    #[serde(default, skip_serializing_if = "core::ops::Not::not")]
    pub current: bool,
}

/// Branches, tags and recent commits of a repository for the Open / Compare dialog.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub(crate) struct RefListing {
    /// Canonical repository root.
    pub repo_path: String,
    /// Repository directory name.
    pub repo_name: String,
    /// Checked-out branch (`None` when HEAD is detached).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub current_branch: Option<String>,
    /// Abbreviated SHA of HEAD.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub head_short_sha: Option<String>,
    /// Default branch to compare against, such as `origin/main`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub default_branch: Option<String>,
    /// Upstream of the checked-out branch.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub upstream: Option<String>,
    /// Whether tracked files have uncommitted changes.
    pub dirty: bool,
    /// Local and remote-tracking branches, most recently committed first.
    pub branches: Vec<RefEntry>,
    /// Tags, newest first.
    pub tags: Vec<RefEntry>,
    /// Recent commits on HEAD, newest first.
    pub commits: Vec<CommitInfo>,
}

/// Maximum branches returned by [`list_refs`].
const MAX_LISTED_BRANCHES: usize = 300;
/// Maximum tags returned by [`list_refs`].
const MAX_LISTED_TAGS: usize = 100;
/// Maximum recent commits returned by [`list_refs`].
const MAX_LISTED_COMMITS: usize = 40;

/// Runs `git for-each-ref` over `patterns` and parses each row into a [`RefEntry`].
fn for_each_ref(
    repo_root: &Path,
    sort_key: &str,
    count: usize,
    patterns: &[&str],
) -> Vec<RefEntry> {
    let sort_arg = format!("--sort=-{sort_key}");
    let count_arg = format!("--count={count}");
    let mut args: Vec<&str> = vec![
        "for-each-ref",
        &sort_arg,
        &count_arg,
        "--format=%(refname)%1f%(refname:short)%1f%(objectname:short)%1f%(contents:subject)%1f%(committerdate:relative)%1f%(HEAD)",
    ];
    args.extend_from_slice(patterns);
    let Some(raw) = git_stdout(repo_root, &args) else {
        return Vec::new();
    };
    raw.lines()
        .filter_map(|line| {
            let mut fields = line.split(FIELD_SEP);
            let full = fields.next()?;
            let name = fields.next()?.to_owned();
            let kind = if full.starts_with("refs/heads/") {
                "branch"
            } else if full.starts_with("refs/remotes/") {
                "remote"
            } else {
                "tag"
            };
            if kind == "remote" && (full.ends_with("/HEAD") || !name.contains('/')) {
                return None;
            }
            Some(RefEntry {
                name,
                kind: kind.to_owned(),
                short_sha: fields.next()?.to_owned(),
                subject: fields.next()?.to_owned(),
                relative: fields.next()?.to_owned(),
                current: fields.next().is_some_and(|mark| mark.trim() == "*"),
            })
        })
        .collect()
}

/// Lists branches, tags and recent commits of the repository at `repo_root`.
///
/// # Errors
///
/// Returns [`io::ErrorKind::InvalidInput`] when `repo_root` is not inside a git working tree.
pub(crate) fn list_refs(repo_root: &Path) -> io::Result<RefListing> {
    let Some(top) =
        git_stdout(repo_root, &["rev-parse", "--show-toplevel"]).filter(|dir| !dir.is_empty())
    else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{} is not a git repository", repo_root.display()),
        ));
    };
    let top_path = Path::new(&top);
    let repo_name = top_path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or(&top)
        .to_owned();
    let defaults = detect_default_branch(top_path);
    Ok(RefListing {
        repo_name,
        current_branch: current_branch_name(top_path),
        head_short_sha: git_stdout(top_path, &["rev-parse", "--short", "HEAD"])
            .filter(|sha| !sha.is_empty()),
        default_branch: defaults.preferred().map(str::to_owned),
        upstream: upstream_of_head(top_path),
        dirty: has_uncommitted_changes(top_path),
        branches: for_each_ref(
            top_path,
            "committerdate",
            MAX_LISTED_BRANCHES,
            &["refs/heads", "refs/remotes"],
        ),
        tags: for_each_ref(top_path, "creatordate", MAX_LISTED_TAGS, &["refs/tags"]),
        commits: list_commits_on_head(top_path, MAX_LISTED_COMMITS),
        repo_path: top,
    })
}

/// Lists the `limit` most recent commits reachable from HEAD.
fn list_commits_on_head(repo_root: &Path, limit: usize) -> Vec<CommitInfo> {
    let count = limit.to_string();
    git_stdout(
        repo_root,
        &[
            "log",
            "--no-color",
            COMMIT_LOG_FORMAT,
            "-n",
            &count,
            "HEAD",
            "--",
        ],
    )
    .map_or_else(Vec::new, |raw| parse_commit_log(&raw))
}

#[cfg(test)]
mod tests {
    use std::env;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{self, Command};

    use super::{
        analyze_branch_comparison, compute_merge_base, detect_merge_conflicts,
        parse_merge_tree_conflicts, resolve_rev_sha,
    };

    fn git(repo: &Path, args: &[&str]) {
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

    fn make_temp_repo(label: &str) -> PathBuf {
        let dir = env::temp_dir().join(format!("uhdiff_git_diff_{label}_{}", process::id()));
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir).expect("create temp repo");
        git(&dir, &["init", "-b", "main"]);
        dir
    }

    #[test]
    fn merge_base_excludes_main_commits_after_branch_off_and_reports_no_conflict() {
        let repo = make_temp_repo("clean_branch");
        fs::write(repo.join("shared.rs"), "pub fn shared() -> i32 { 1 }\n").expect("write");
        fs::write(repo.join("feature.rs"), "pub fn feat() -> i32 { 10 }\n").expect("write");
        git(&repo, &["add", "."]);
        git(&repo, &["commit", "-m", "initial base"]);
        let base_sha = resolve_rev_sha(&repo, "main").expect("base sha");

        // Branch off `feature` and edit `feature.rs`.
        git(&repo, &["checkout", "-b", "feature"]);
        fs::write(repo.join("feature.rs"), "pub fn feat() -> i32 { 20 }\n").expect("write");
        git(&repo, &["add", "feature.rs"]);
        git(&repo, &["commit", "-m", "update feature"]);

        // Advance `main` on a disjoint file (`shared.rs`).
        git(&repo, &["checkout", "main"]);
        fs::write(repo.join("shared.rs"), "pub fn shared() -> i32 { 2 }\n").expect("write");
        git(&repo, &["add", "shared.rs"]);
        git(&repo, &["commit", "-m", "advance main"]);
        let main_sha = resolve_rev_sha(&repo, "main").expect("main sha");
        assert_ne!(base_sha, main_sha);

        let analysis = analyze_branch_comparison(&repo, "main", Some("feature"))
            .expect("analyze branch comparison");
        assert_eq!(analysis.merge_base_sha.as_deref(), Some(base_sha.as_str()));
        assert!(!analysis.has_conflict);
        assert_eq!(analysis.conflicts, Vec::<String>::new());

        // Diffing merge_base..feature must only touch feature.rs (NOT shared.rs from main!).
        let mb = compute_merge_base(&repo, "main", "feature")
            .expect("merge-base")
            .expect("merge-base sha");
        let diff_out = Command::new("git")
            .arg("-C")
            .arg(&repo)
            .args(["diff", "--name-only", &format!("{mb}..feature")])
            .output()
            .expect("git diff");
        let changed = String::from_utf8_lossy(&diff_out.stdout);
        assert!(
            changed.contains("feature.rs"),
            "expected feature.rs in diff: {changed}"
        );
        assert!(
            !changed.contains("shared.rs"),
            "main commit must not pollute merge-base diff: {changed}"
        );

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    fn merge_tree_detects_real_conflict_without_modifying_worktree() {
        let repo = make_temp_repo("conflict_branch");
        fs::write(repo.join("config.rs"), "pub const TIMEOUT: u32 = 10;\n").expect("write");
        git(&repo, &["add", "."]);
        git(&repo, &["commit", "-m", "base"]);

        git(&repo, &["checkout", "-b", "topic"]);
        fs::write(repo.join("config.rs"), "pub const TIMEOUT: u32 = 30;\n").expect("write");
        git(&repo, &["add", "config.rs"]);
        git(&repo, &["commit", "-m", "topic timeout"]);

        git(&repo, &["checkout", "main"]);
        fs::write(repo.join("config.rs"), "pub const TIMEOUT: u32 = 60;\n").expect("write");
        git(&repo, &["add", "config.rs"]);
        git(&repo, &["commit", "-m", "main timeout"]);

        let conflicts = detect_merge_conflicts(&repo, "main", "topic");
        assert_eq!(conflicts, vec!["config.rs".to_owned()]);

        let analysis =
            analyze_branch_comparison(&repo, "main", Some("topic")).expect("analyze conflict");
        assert!(analysis.has_conflict);
        assert_eq!(analysis.conflicts, vec!["config.rs".to_owned()]);

        // Verify working tree stayed completely clean.
        let status = Command::new("git")
            .arg("-C")
            .arg(&repo)
            .args(["status", "--porcelain"])
            .output()
            .expect("git status");
        assert!(
            String::from_utf8_lossy(&status.stdout).trim().is_empty(),
            "working tree must remain clean after merge-tree check"
        );

        drop(fs::remove_dir_all(&repo));
    }

    #[test]
    fn parses_merge_tree_name_only_and_fallback_output() {
        let sample = "deadbeef1234\nsrc/alpha.rs\nsrc/beta.rs\n\nCONFLICT (content): Merge conflict in src/alpha.rs\n";
        assert_eq!(
            parse_merge_tree_conflicts(sample),
            vec!["src/alpha.rs".to_owned(), "src/beta.rs".to_owned()]
        );
    }
}
