//! Branch-off merge-base diff resolution and read-only merge conflict detection.
//!
//! Uses `git merge-base <target> <head>` so commits landed on the target branch after
//! branching off never pollute the diff, and `git merge-tree --write-tree` to detect
//! conflicting file paths without touching the working tree or index.

use alloc::collections::BTreeSet;
use std::io;
use std::path::Path;
use std::process::Command;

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
