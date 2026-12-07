//! Works out what `uh review` and the Open / Compare dialog should compare.
//!
//! [`resolve`] turns positional words and flags into an [`OpenTarget`]: a pull request, a
//! remote commit, a patch file, two directories, or a [`LocalComparison`] between two places
//! in a local repository. Every ambiguous spelling is an error that says how to spell each
//! meaning; nothing is picked silently.

use core::fmt::Write as _;
use std::env;
use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::{SystemTime, UNIX_EPOCH};

use super::git_diff::{self, MergeBaseAnalysis};
use super::github::{self, CommitUrl, PrUrl, TempWorkspace};

/// How the two sides of a local comparison relate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CompareKind {
    /// Merge base of base and head, to head: what head adds, like a pull request.
    MergeBase,
    /// Base tip to head tip directly.
    Direct,
    /// One commit against its first parent.
    Commit,
    /// Staged and unstaged changes against `HEAD`.
    Uncommitted,
    /// The index against `HEAD`.
    Staged,
    /// The working tree against the index.
    Unstaged,
    /// Two directories or two files outside git.
    Dirs,
}

impl CompareKind {
    /// Returns the wire string used in the review payload.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::MergeBase => "merge-base",
            Self::Direct => "direct",
            Self::Commit => "commit",
            Self::Uncommitted => "uncommitted",
            Self::Staged => "staged",
            Self::Unstaged => "unstaged",
            Self::Dirs => "dirs",
        }
    }
}

/// Which working-tree state a flag asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum WorktreeScope {
    /// `--uncommitted`: staged and unstaged changes against `HEAD`.
    Uncommitted,
    /// `--staged`: the index against `HEAD`.
    Staged,
    /// `--unstaged`: the working tree against the index.
    Unstaged,
}

/// Everything a caller can say about what to open.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct OpenRequest {
    /// Positional words: a pull request, a directory, a revision, a range, or a mix.
    pub positionals: Vec<String>,
    /// `--base <rev>`.
    pub base: Option<String>,
    /// `--head <rev>`.
    pub head: Option<String>,
    /// `--diff <path|->`.
    pub diff: Option<String>,
    /// `--pr[=<number|url>]`; an empty string means the current branch's pull request.
    pub pr: Option<String>,
    /// `--commit[=<rev>]`; an empty string means `HEAD`.
    pub commit: Option<String>,
    /// `--dirs <base> <head>`.
    pub dirs: Option<(String, String)>,
    /// `--uncommitted`, `--staged` or `--unstaged`.
    pub scope: Option<WorktreeScope>,
    /// `--include-uncommitted`.
    pub include_uncommitted: bool,
}

impl OpenRequest {
    /// Parses a one-line specification as typed into the Open / Compare dialog: the same
    /// words and `--flags` the command line accepts, separated by whitespace.
    ///
    /// # Errors
    ///
    /// Returns [`io::ErrorKind::InvalidInput`] for an unknown flag.
    pub(crate) fn from_spec(spec: &str) -> io::Result<Self> {
        let mut req = Self::default();
        for word in spec.split_whitespace() {
            let Some(flag) = word.strip_prefix("--") else {
                req.positionals.push(word.to_owned());
                continue;
            };
            let (name, value) = flag
                .split_once('=')
                .map_or((flag, ""), |(left, right)| (left, right));
            match name {
                "uncommitted" => req.scope = Some(WorktreeScope::Uncommitted),
                "staged" => req.scope = Some(WorktreeScope::Staged),
                "unstaged" => req.scope = Some(WorktreeScope::Unstaged),
                "include-uncommitted" => req.include_uncommitted = true,
                "commit" => req.commit = Some(value.to_owned()),
                "pr" => req.pr = Some(value.to_owned()),
                "base" if !value.is_empty() => req.base = Some(value.to_owned()),
                "head" if !value.is_empty() => req.head = Some(value.to_owned()),
                _ => {
                    return Err(invalid(format!(
                        "unknown option '{word}'. Options here: --uncommitted, --staged, \
                         --unstaged, --include-uncommitted, --commit[=<rev>], --pr[=<number>], \
                         --base=<rev>, --head=<rev>"
                    )));
                }
            }
        }
        Ok(req)
    }
}

/// A fully resolved comparison between two places in a local git repository.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LocalComparison {
    /// Repository directory the comparison runs in.
    pub repo_root: PathBuf,
    /// How the two sides relate.
    pub kind: CompareKind,
    /// Base label shown in the UI (`main`, `HEAD`, `index`, a short SHA, or `empty`).
    pub base_label: String,
    /// Head label shown in the UI (`feature`, `working-tree`, `index`, or a short SHA).
    pub head_label: String,
    /// Revision or tree passed to `git diff` as the old side.
    pub diff_base_rev: String,
    /// Revision or tree passed to `git diff` as the new side; `None` is the working tree.
    pub head_rev: Option<String>,
    /// Whether uncommitted changes are shown on top of the head revision.
    pub include_uncommitted: bool,
    /// Words that reopen this comparison in the same repository.
    pub spec: String,
    /// Why this comparison was chosen, when it was a default rather than asked for.
    pub note: Option<String>,
    /// Checked-out branch at resolution time.
    pub branch: Option<String>,
    /// Merge base, resolved SHAs and merge conflicts.
    pub analysis: MergeBaseAnalysis,
}

impl LocalComparison {
    /// One sentence saying what the diff shows.
    pub(crate) fn summary(&self) -> String {
        let extra = if self.include_uncommitted {
            ", plus uncommitted changes"
        } else {
            ""
        };
        match self.kind {
            CompareKind::MergeBase => format!(
                "Changes on {} since it left {}{extra}",
                self.head_label, self.base_label
            ),
            CompareKind::Direct | CompareKind::Dirs => format!(
                "Everything different between {} and {}{extra}",
                self.base_label, self.head_label
            ),
            CompareKind::Commit => {
                if self.base_label == "empty" {
                    format!(
                        "Commit {} compared with an empty tree (it has no parent)",
                        self.head_label
                    )
                } else {
                    format!("Commit {} compared with its parent", self.head_label)
                }
            }
            CompareKind::Uncommitted => self.branch.as_deref().map_or_else(
                || "Uncommitted changes, staged and unstaged, compared with HEAD".to_owned(),
                |branch| format!("Uncommitted changes on {branch}, staged and unstaged"),
            ),
            CompareKind::Staged => "Staged changes: the index compared with HEAD".to_owned(),
            CompareKind::Unstaged => {
                "Unstaged changes: the working tree compared with the index".to_owned()
            }
        }
    }

    /// Shell command that reopens this comparison from any directory.
    pub(crate) fn command(&self) -> String {
        let repo = fs::canonicalize(&self.repo_root).unwrap_or_else(|_err| self.repo_root.clone());
        format!(
            "uh review {} {}",
            shell_quote(&repo.display().to_string()),
            self.spec
        )
    }

    /// Range to list commits for: `(base, head)`, with `base` of `None` meaning the single
    /// commit `head`. Returns `None` when the comparison has no commits of its own.
    pub(crate) fn commit_range(&self) -> Option<(Option<&str>, &str)> {
        match self.kind {
            CompareKind::MergeBase | CompareKind::Direct => {
                let head = self.analysis.head_sha.as_deref()?;
                Some((Some(self.diff_base_rev.as_str()), head))
            }
            CompareKind::Commit => Some((None, self.analysis.head_sha.as_deref()?)),
            CompareKind::Uncommitted
            | CompareKind::Staged
            | CompareKind::Unstaged
            | CompareKind::Dirs => None,
        }
    }
}

/// What to open, after every ambiguity has been settled.
#[derive(Debug)]
pub(crate) enum OpenTarget {
    /// A pull request with known coordinates.
    PullRequest(PrUrl),
    /// A pull request of the repository at `repo_root`: number `number`, or the current
    /// branch's pull request when `number` is `None`. Resolved with `gh`.
    PullRequestRef {
        /// Repository directory `gh` runs in.
        repo_root: PathBuf,
        /// Pull request number, or `None` for the current branch's pull request.
        number: Option<u64>,
    },
    /// A commit on a forge.
    RemoteCommit(CommitUrl),
    /// A patch file (or `-` for stdin) applied on top of the repository at `repo_root`.
    Patch {
        /// Repository directory that supplies the graphs.
        repo_root: PathBuf,
        /// Patch file path, or `-` for stdin.
        source: String,
    },
    /// Two directories or two files that need not be in git.
    Dirs {
        /// Old side.
        base: PathBuf,
        /// New side.
        head: PathBuf,
    },
    /// Two places in a local git repository.
    Local(Box<LocalComparison>),
}

/// How one positional word reads on its own.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Word {
    /// A pull request URL or `owner/repo#123`.
    Pr(PrUrl),
    /// A commit URL.
    RemoteCommit(CommitUrl),
    /// `#123`.
    PrNumber(u64),
    /// `.`, `..`, or a word starting with `/`, `./`, `../` or `~/`: always a path.
    ExplicitPath(String),
    /// `<base>..<head>` or `<base>...<head>`.
    Range(String),
    /// Anything else: a directory, a file, a revision or a bare pull request number.
    Plain(String),
}

/// Builds an [`io::ErrorKind::InvalidInput`] error.
fn invalid(message: String) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message)
}

/// Quotes `text` for a POSIX shell when it contains anything but plain path characters.
pub(crate) fn shell_quote(text: &str) -> String {
    let plain = !text.is_empty()
        && text
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || b"_-./:@%+=,~#^".contains(&byte));
    if plain {
        return text.to_owned();
    }
    format!("'{}'", text.replace('\'', "'\\''"))
}

/// Parses `owner/repo#123` or `host/owner/repo#123` into pull request coordinates.
fn parse_pr_slug(word: &str) -> Option<PrUrl> {
    let (path, number_text) = word.split_once('#')?;
    let number = number_text.parse::<u64>().ok()?;
    let segments: Vec<&str> = path.split('/').collect();
    if segments.iter().any(|segment| segment.is_empty()) {
        return None;
    }
    match segments.as_slice() {
        [owner, repo] => Some(PrUrl {
            host: "github.com".to_owned(),
            owner: (*owner).to_owned(),
            repo: (*repo).to_owned(),
            number,
        }),
        [host, owner, repo] => Some(PrUrl {
            host: (*host).to_owned(),
            owner: (*owner).to_owned(),
            repo: (*repo).to_owned(),
            number,
        }),
        _ => None,
    }
}

/// Reads one positional word on its own, without looking at the file system or git.
pub(crate) fn classify_word(word: &str) -> io::Result<Word> {
    if let Some(pr) = github::parse_pr_url(word) {
        return Ok(Word::Pr(pr));
    }
    if let Some(commit) = github::parse_commit_url(word) {
        return Ok(Word::RemoteCommit(commit));
    }
    if word.starts_with("https://") || word.starts_with("http://") {
        return Err(invalid(format!(
            "unsupported URL '{word}': expected a pull request (https://<host>/<owner>/<repo>/pull/<number>) \
             or a commit (https://<host>/<owner>/<repo>/commit/<sha>)"
        )));
    }
    if let Some(digits) = word.strip_prefix('#') {
        return digits.parse::<u64>().map(Word::PrNumber).map_err(|_err| {
            invalid(format!(
                "'{word}' is not a pull request number: write '#123'"
            ))
        });
    }
    if let Some(pr) = parse_pr_slug(word) {
        return Ok(Word::Pr(pr));
    }
    if word == "."
        || word == ".."
        || word == "~"
        || ["/", "./", "../", "~/"]
            .iter()
            .any(|prefix| word.starts_with(prefix))
    {
        return Ok(Word::ExplicitPath(word.to_owned()));
    }
    if word.contains("..") {
        return Ok(Word::Range(word.to_owned()));
    }
    Ok(Word::Plain(word.to_owned()))
}

/// Lists a few local branch names to put in an "unknown revision" error.
fn branch_hint(repo_root: &Path) -> String {
    let names = git_diff::git_stdout(
        repo_root,
        &[
            "for-each-ref",
            "--sort=-committerdate",
            "--count=6",
            "--format=%(refname:short)",
            "refs/heads",
        ],
    )
    .unwrap_or_default();
    let joined = names
        .lines()
        .filter(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join(", ");
    if joined.is_empty() {
        String::new()
    } else {
        format!(" Recent branches: {joined}.")
    }
}

/// Builds the error for a revision that does not resolve in `repo_root`.
fn unknown_revision(repo_root: &Path, rev: &str) -> io::Error {
    invalid(format!(
        "unknown revision '{rev}' in {}.{} If it lives on a remote, run 'git fetch' first.",
        repo_root.display(),
        branch_hint(repo_root)
    ))
}

/// Fails unless `repo_root` is inside a git working tree.
fn require_repo(repo_root: &Path) -> io::Result<()> {
    if !repo_root.exists() {
        return Err(invalid(format!("{} does not exist", repo_root.display())));
    }
    if git_diff::is_git_repo(repo_root) {
        return Ok(());
    }
    Err(invalid(format!(
        "{} is not a git repository. Pass a repository directory, a pull request URL, \
         or compare two directories with '--dirs <old> <new>'.",
        repo_root.display()
    )))
}

/// Fails unless `rev` resolves to a commit in `repo_root`.
fn require_rev(repo_root: &Path, rev: &str) -> io::Result<()> {
    if git_diff::rev_resolves(repo_root, rev) {
        Ok(())
    } else {
        Err(unknown_revision(repo_root, rev))
    }
}

/// Shortens a full SHA to seven characters for display.
fn short_sha(sha: &str) -> String {
    sha.chars().take(7).collect()
}

/// Label for an implied head: the checked-out branch, else `HEAD`.
fn implied_head_label(branch: Option<&str>) -> String {
    branch.unwrap_or("HEAD").to_owned()
}

/// Fails when `--include-uncommitted` is asked for a head that is not the checked-out commit.
fn require_head_checked_out(repo_root: &Path, head: &str) -> io::Result<()> {
    let head_sha = git_diff::resolve_rev_sha(repo_root, head);
    let checked_out = git_diff::resolve_rev_sha(repo_root, "HEAD");
    if head_sha.is_some() && head_sha == checked_out {
        return Ok(());
    }
    Err(invalid(format!(
        "--include-uncommitted needs the head to be the checked-out commit, but '{head}' is not HEAD. \
         Check out '{head}' first, or drop --include-uncommitted."
    )))
}

/// Resolves `<base>...<head>` semantics: the merge base of the two, to `head`.
///
/// `head` of `None` means the checked-out commit. When the two share no ancestor (unrelated
/// histories, or a shallow clone that does not reach it) the tips are compared directly and
/// the note says so.
pub(crate) fn merge_base_comparison(
    repo_root: &Path,
    base: &str,
    head: Option<&str>,
    include_uncommitted: bool,
) -> io::Result<LocalComparison> {
    require_rev(repo_root, base)?;
    let head_rev = head.unwrap_or("HEAD");
    require_rev(repo_root, head_rev)?;
    if include_uncommitted {
        require_head_checked_out(repo_root, head_rev)?;
    }
    let branch = git_diff::current_branch_name(repo_root);
    let head_label = head.map_or_else(|| implied_head_label(branch.as_deref()), str::to_owned);
    let analysis = git_diff::analyze_branch_comparison(repo_root, base, Some(head_rev))?;
    let (kind, diff_base_rev, note) = analysis.merge_base_sha.clone().map_or_else(
        || {
            let why = if git_diff::is_shallow_repo(repo_root) {
                "this shallow clone does not reach their common ancestor"
            } else {
                "they share no common ancestor"
            };
            (
                CompareKind::Direct,
                base.to_owned(),
                Some(format!(
                    "comparing {base} and {head_label} tip to tip, because {why}"
                )),
            )
        },
        |merge_base| (CompareKind::MergeBase, merge_base, None),
    );
    let separator = if kind == CompareKind::MergeBase {
        "..."
    } else {
        ".."
    };
    let mut spec = format!("{base}{separator}{head_label}");
    if include_uncommitted {
        spec.push_str(" --include-uncommitted");
    }
    Ok(LocalComparison {
        repo_root: repo_root.to_path_buf(),
        kind,
        base_label: base.to_owned(),
        head_label,
        diff_base_rev,
        head_rev: (!include_uncommitted).then(|| head_rev.to_owned()),
        include_uncommitted,
        spec,
        note,
        branch,
        analysis,
    })
}

/// Resolves `<base>..<head>` semantics: the two tips compared directly.
fn direct_comparison(
    repo_root: &Path,
    base: &str,
    head: Option<&str>,
    include_uncommitted: bool,
) -> io::Result<LocalComparison> {
    require_rev(repo_root, base)?;
    let head_rev = head.unwrap_or("HEAD");
    require_rev(repo_root, head_rev)?;
    if include_uncommitted {
        require_head_checked_out(repo_root, head_rev)?;
    }
    let branch = git_diff::current_branch_name(repo_root);
    let head_label = head.map_or_else(|| implied_head_label(branch.as_deref()), str::to_owned);
    let analysis = git_diff::analyze_branch_comparison(repo_root, base, Some(head_rev))?;
    let mut spec = format!("{base}..{head_label}");
    if include_uncommitted {
        spec.push_str(" --include-uncommitted");
    }
    Ok(LocalComparison {
        repo_root: repo_root.to_path_buf(),
        kind: CompareKind::Direct,
        base_label: base.to_owned(),
        head_label,
        diff_base_rev: base.to_owned(),
        head_rev: (!include_uncommitted).then(|| head_rev.to_owned()),
        include_uncommitted,
        spec,
        note: None,
        branch,
        analysis,
    })
}

/// Resolves one commit against its first parent (an empty tree for a root commit).
fn commit_comparison(repo_root: &Path, rev: &str) -> io::Result<LocalComparison> {
    require_rev(repo_root, rev)?;
    let Some(full_sha) = git_diff::resolve_rev_sha(repo_root, rev) else {
        return Err(unknown_revision(repo_root, rev));
    };
    let parent = git_diff::first_parent_sha(repo_root, &full_sha);
    if parent.is_none() && git_diff::is_shallow_repo(repo_root) {
        return Err(invalid(format!(
            "the parent of {} is not in this shallow clone. Run 'git fetch --deepen=1' \
             (or 'git fetch --unshallow') and try again.",
            short_sha(&full_sha)
        )));
    }
    let (base_label, diff_base_rev) = parent.map_or_else(
        || ("empty".to_owned(), github::EMPTY_TREE_SHA.to_owned()),
        |sha| (short_sha(&sha), sha),
    );
    let head_label = short_sha(&full_sha);
    Ok(LocalComparison {
        repo_root: repo_root.to_path_buf(),
        kind: CompareKind::Commit,
        base_label,
        spec: format!("--commit={head_label}"),
        head_label,
        analysis: MergeBaseAnalysis {
            merge_base_sha: Some(diff_base_rev.clone()),
            target_sha: Some(diff_base_rev.clone()),
            head_sha: Some(full_sha.clone()),
            conflicts: Vec::new(),
            has_conflict: false,
        },
        diff_base_rev,
        head_rev: Some(full_sha),
        include_uncommitted: false,
        note: None,
        branch: git_diff::current_branch_name(repo_root),
    })
}

/// Uncommitted changes as a queue entry without a head shows them: `git diff HEAD`, with
/// `target` supplying the base label, the merge base and the conflict check.
pub(crate) fn worktree_against_target(
    repo_root: &Path,
    target: &str,
) -> io::Result<LocalComparison> {
    let mut comparison = worktree_comparison(repo_root, WorktreeScope::Uncommitted)?;
    comparison.analysis = git_diff::analyze_branch_comparison(repo_root, target, None)?;
    target.clone_into(&mut comparison.base_label);
    Ok(comparison)
}

/// Resolves a working-tree comparison: uncommitted, staged only, or unstaged only.
fn worktree_comparison(repo_root: &Path, scope: WorktreeScope) -> io::Result<LocalComparison> {
    let Some(head_sha) = git_diff::resolve_rev_sha(repo_root, "HEAD") else {
        return Err(invalid(format!(
            "{} has no commits yet, so there is nothing to compare the working tree with",
            repo_root.display()
        )));
    };
    let branch = git_diff::current_branch_name(repo_root);
    let (kind, base_label, head_label, diff_base_rev, head_rev, spec) = match scope {
        WorktreeScope::Uncommitted => (
            CompareKind::Uncommitted,
            "HEAD",
            "working-tree",
            "HEAD".to_owned(),
            None,
            "--uncommitted",
        ),
        WorktreeScope::Staged => (
            CompareKind::Staged,
            "HEAD",
            "index",
            "HEAD".to_owned(),
            Some(git_diff::write_index_tree(repo_root)?),
            "--staged",
        ),
        WorktreeScope::Unstaged => (
            CompareKind::Unstaged,
            "index",
            "working-tree",
            git_diff::write_index_tree(repo_root)?,
            None,
            "--unstaged",
        ),
    };
    Ok(LocalComparison {
        repo_root: repo_root.to_path_buf(),
        kind,
        base_label: base_label.to_owned(),
        head_label: head_label.to_owned(),
        diff_base_rev,
        head_rev,
        include_uncommitted: false,
        spec: spec.to_owned(),
        note: None,
        branch,
        analysis: MergeBaseAnalysis {
            merge_base_sha: Some(head_sha.clone()),
            target_sha: Some(head_sha),
            head_sha: None,
            conflicts: Vec::new(),
            has_conflict: false,
        },
    })
}

/// Picks the default-branch ref whose fork point is nearest to `HEAD`, with how many
/// commits `HEAD` is ahead of it.
fn nearest_default_base(repo_root: &Path) -> Option<(String, u64)> {
    let defaults = git_diff::detect_default_branch(repo_root);
    let mut best: Option<(String, u64)> = None;
    for candidate in [defaults.remote, defaults.local].into_iter().flatten() {
        let Ok(Some(merge_base)) = git_diff::compute_merge_base(repo_root, &candidate, "HEAD")
        else {
            continue;
        };
        let Some(ahead) = git_diff::count_commits(repo_root, &merge_base, "HEAD") else {
            continue;
        };
        if ahead > 0 && best.as_ref().is_none_or(|(_, least)| ahead < *least) {
            best = Some((candidate, ahead));
        }
    }
    best
}

/// Says "1 commit" or "n commits".
fn commits_phrase(count: u64) -> String {
    if count == 1 {
        "1 commit".to_owned()
    } else {
        format!("{count} commits")
    }
}

/// Chooses what `uh review` shows when no revision, range or flag says what to compare.
///
/// 1. Uncommitted changes, when tracked files have any.
/// 2. Else the current branch against the default branch, when it is ahead of it: what a
///    pull request for this branch would show.
/// 3. Else the current branch against its upstream, when it has unpushed commits.
/// 4. Else the last commit.
fn default_comparison(repo_root: &Path, include_uncommitted: bool) -> io::Result<LocalComparison> {
    if git_diff::resolve_rev_sha(repo_root, "HEAD").is_none() {
        return Err(invalid(format!(
            "{} has no commits yet, so there is nothing to review",
            repo_root.display()
        )));
    }
    if include_uncommitted {
        let Some((base, _)) = nearest_default_base(repo_root) else {
            return Err(invalid(
                "--include-uncommitted needs a base to compare with, and this branch is not ahead of a \
                 default branch. Name one: 'uh review <base> --include-uncommitted'."
                    .to_owned(),
            ));
        };
        return merge_base_comparison(repo_root, &base, None, true);
    }
    if git_diff::has_uncommitted_changes(repo_root) {
        let mut comparison = worktree_comparison(repo_root, WorktreeScope::Uncommitted)?;
        comparison.note = Some(nearest_default_base(repo_root).map_or_else(
            || "showing uncommitted changes".to_owned(),
            |(base, ahead)| {
                format!(
                    "showing uncommitted changes. This branch is also {} ahead of {base}: \
                     'uh review {base} --include-uncommitted' shows both.",
                    commits_phrase(ahead)
                )
            },
        ));
        return Ok(comparison);
    }
    if let Some((base, ahead)) = nearest_default_base(repo_root) {
        let mut comparison = merge_base_comparison(repo_root, &base, None, false)?;
        comparison.note = Some(format!(
            "showing {} ahead of {base}, {} (the last commit alone: 'uh review --commit')",
            comparison.head_label,
            commits_phrase(ahead)
        ));
        return Ok(comparison);
    }
    if let Some(upstream) = git_diff::upstream_of_head(repo_root)
        && let Some(ahead) = git_diff::count_commits(repo_root, &upstream, "HEAD")
        && ahead > 0
    {
        let mut comparison = merge_base_comparison(repo_root, &upstream, None, false)?;
        comparison.note = Some(format!(
            "showing {} not yet on {upstream}",
            commits_phrase(ahead)
        ));
        return Ok(comparison);
    }
    let mut comparison = commit_comparison(repo_root, "HEAD")?;
    comparison.note = Some("showing the last commit".to_owned());
    Ok(comparison)
}

/// Resolves a single revision: a bare commit SHA is that commit against its parent; a
/// branch, tag or any other expression is everything on `HEAD` since it left that revision.
fn single_rev_comparison(
    repo_root: &Path,
    rev: &str,
    include_uncommitted: bool,
) -> io::Result<LocalComparison> {
    require_rev(repo_root, rev)?;
    if git_diff::looks_like_sha(rev) && !git_diff::is_ref_name(repo_root, rev) {
        if include_uncommitted {
            return Err(invalid(format!(
                "--include-uncommitted does not apply to a single commit. \
                 To see everything since {rev} plus uncommitted changes, write '{rev}...'"
            )));
        }
        return commit_comparison(repo_root, rev);
    }
    merge_base_comparison(repo_root, rev, None, include_uncommitted)
}

/// Resolves `<base>..<head>` or `<base>...<head>`; an empty side means `HEAD`.
fn range_comparison(
    repo_root: &Path,
    range: &str,
    include_uncommitted: bool,
) -> io::Result<LocalComparison> {
    let (base, head, three_dot) = if let Some((base, head)) = range.split_once("...") {
        (base, head, true)
    } else if let Some((base, head)) = range.split_once("..") {
        (base, head, false)
    } else {
        return single_rev_comparison(repo_root, range, include_uncommitted);
    };
    let base_rev = if base.is_empty() { "HEAD" } else { base };
    let head_opt = (!head.is_empty()).then_some(head);
    if three_dot {
        merge_base_comparison(repo_root, base_rev, head_opt, include_uncommitted)
    } else {
        direct_comparison(repo_root, base_rev, head_opt, include_uncommitted)
    }
}

/// Resolves the flags that name a local comparison when no positional revision does.
fn flags_comparison(repo_root: &Path, req: &OpenRequest) -> io::Result<LocalComparison> {
    require_repo(repo_root)?;
    if let Some(commit) = req.commit.as_deref() {
        let rev = if commit.is_empty() { "HEAD" } else { commit };
        return commit_comparison(repo_root, rev);
    }
    if let Some(scope) = req.scope {
        return worktree_comparison(repo_root, scope);
    }
    if let Some(base) = req.base.as_deref() {
        return merge_base_comparison(
            repo_root,
            base,
            req.head.as_deref(),
            req.include_uncommitted,
        );
    }
    if let Some(head) = req.head.as_deref() {
        let Some(base) = git_diff::detect_default_branch(repo_root)
            .preferred()
            .map(str::to_owned)
        else {
            return Err(invalid(format!(
                "--head {head} needs a base, and no default branch was found. Add '--base <rev>'."
            )));
        };
        return merge_base_comparison(repo_root, &base, Some(head), req.include_uncommitted);
    }
    default_comparison(repo_root, req.include_uncommitted)
}

/// Rejects flag combinations that cannot mean one thing.
fn check_flags(req: &OpenRequest) -> io::Result<()> {
    let has_range_flag = req.base.is_some() || req.head.is_some();
    let named: Vec<&str> = [
        (req.scope.is_some(), "--uncommitted/--staged/--unstaged"),
        (req.commit.is_some(), "--commit"),
        (req.pr.is_some(), "--pr"),
        (req.dirs.is_some(), "--dirs"),
        (req.diff.is_some(), "--diff"),
        (has_range_flag, "--base/--head"),
    ]
    .iter()
    .filter(|(set, _)| *set)
    .map(|(_, name)| *name)
    .collect();
    if let [first, second, ..] = named.as_slice() {
        return Err(invalid(format!(
            "{first} and {second} each say what to compare; use one of them"
        )));
    }
    if req.include_uncommitted
        && (req.scope.is_some()
            || req.commit.is_some()
            || req.pr.is_some()
            || req.dirs.is_some()
            || req.diff.is_some())
    {
        return Err(invalid(
            "--include-uncommitted adds uncommitted changes to a branch comparison; it does not \
             combine with --uncommitted, --staged, --unstaged, --commit, --pr, --dirs or --diff"
                .to_owned(),
        ));
    }
    Ok(())
}

/// Returns `true` when a flag already says what to compare.
const fn names_revisions(req: &OpenRequest) -> bool {
    req.base.is_some()
        || req.head.is_some()
        || req.commit.is_some()
        || req.scope.is_some()
        || req.diff.is_some()
        || req.pr.is_some()
}

/// Resolves a revision or range word inside `repo_root`.
fn rev_word_comparison(
    repo_root: &Path,
    word: &str,
    req: &OpenRequest,
) -> io::Result<LocalComparison> {
    require_repo(repo_root)?;
    if names_revisions(req) {
        return Err(invalid(format!(
            "'{word}' and a flag (--base, --head, --commit, --pr, --diff, --uncommitted, --staged \
             or --unstaged) each say what to compare; use one of them"
        )));
    }
    range_comparison(repo_root, word, req.include_uncommitted)
}

/// Resolves two revisions as `<base>...<head>`: what `head` adds since it left `base`.
fn two_rev_comparison(
    repo_root: &Path,
    base: &str,
    head: &str,
    req: &OpenRequest,
) -> io::Result<LocalComparison> {
    require_repo(repo_root)?;
    if names_revisions(req) {
        return Err(invalid(format!(
            "'{base} {head}' and a flag (--base, --head, --commit, --pr, --diff, --uncommitted, \
             --staged or --unstaged) each say what to compare; use one of them"
        )));
    }
    for rev in [base, head] {
        if rev.contains("..") {
            return Err(invalid(format!(
                "'{rev}' is already a range; give either one range or two revisions"
            )));
        }
    }
    merge_base_comparison(repo_root, base, Some(head), req.include_uncommitted)
}

/// Resolves `--pr[=<value>]`.
fn pr_flag_target(repo_root: &Path, value: &str) -> io::Result<OpenTarget> {
    if value.is_empty() {
        require_repo(repo_root)?;
        return Ok(OpenTarget::PullRequestRef {
            repo_root: repo_root.to_path_buf(),
            number: None,
        });
    }
    if let Some(pr) = github::parse_pr_url(value).or_else(|| parse_pr_slug(value)) {
        return Ok(OpenTarget::PullRequest(pr));
    }
    let digits = value.strip_prefix('#').unwrap_or(value);
    let Ok(number) = digits.parse::<u64>() else {
        return Err(invalid(format!(
            "--pr={value} is not a pull request: use a number, 'owner/repo#123' or a pull request URL"
        )));
    };
    require_repo(repo_root)?;
    Ok(OpenTarget::PullRequestRef {
        repo_root: repo_root.to_path_buf(),
        number: Some(number),
    })
}

/// Resolves `--dirs <old> <new>`.
fn dirs_target(base: &str, head: &str) -> io::Result<OpenTarget> {
    let base_path = PathBuf::from(base);
    let head_path = PathBuf::from(head);
    for path in [&base_path, &head_path] {
        if !path.exists() {
            return Err(invalid(format!("{} does not exist", path.display())));
        }
    }
    if base_path.is_dir() != head_path.is_dir() {
        return Err(invalid(format!(
            "--dirs compares two directories or two files, but {} and {} are one of each",
            base_path.display(),
            head_path.display()
        )));
    }
    Ok(OpenTarget::Dirs {
        base: base_path,
        head: head_path,
    })
}

/// Resolves the request when no positional word names a revision: only the repository
/// directory is known.
fn repo_only_target(repo_root: &Path, req: &OpenRequest) -> io::Result<OpenTarget> {
    if let Some(value) = req.pr.as_deref() {
        return pr_flag_target(repo_root, value);
    }
    if let Some(source) = req.diff.as_deref() {
        return Ok(OpenTarget::Patch {
            repo_root: repo_root.to_path_buf(),
            source: source.to_owned(),
        });
    }
    flags_comparison(repo_root, req).map(|cmp| OpenTarget::Local(Box::new(cmp)))
}

/// Builds the error for a word that reads as two different things.
fn ambiguous(word: &str, readings: &[(&str, String)]) -> io::Error {
    let mut message = format!("'{word}' is ambiguous here:");
    for (what, how) in readings {
        let _res = write!(message, "\n  for the {what}, write: {how}");
    }
    invalid(message)
}

/// Resolves a single [`Word::Plain`] word: a directory, a patch file, a revision or a bare
/// pull request number.
fn plain_word_target(cwd: &Path, word: &str, req: &OpenRequest) -> io::Result<OpenTarget> {
    let as_path = cwd.join(word);
    let is_dir = as_path.is_dir();
    let is_file = as_path.is_file();
    let in_repo = git_diff::is_git_repo(cwd);
    let is_rev = in_repo && git_diff::rev_resolves(cwd, word);
    let all_digits = !word.is_empty() && word.bytes().all(|byte| byte.is_ascii_digit());

    if all_digits {
        let named_ref = in_repo && git_diff::is_ref_name(cwd, word);
        if is_dir || is_file || named_ref {
            let mut readings = vec![("pull request", format!("uh review '#{word}'"))];
            if is_dir || is_file {
                readings.push(("path", format!("uh review ./{word}")));
            }
            if named_ref {
                readings.push(("branch or tag", format!("uh review {word}...")));
            }
            return Err(ambiguous(word, &readings));
        }
        if word.len() >= 7 && is_rev {
            return rev_word_comparison(cwd, word, req).map(|cmp| OpenTarget::Local(Box::new(cmp)));
        }
        let Ok(number) = word.parse::<u64>() else {
            return Err(invalid(format!("'{word}' is not a pull request number")));
        };
        require_repo(cwd)?;
        return Ok(OpenTarget::PullRequestRef {
            repo_root: cwd.to_path_buf(),
            number: Some(number),
        });
    }
    if (is_dir || is_file) && is_rev {
        return Err(ambiguous(
            word,
            &[
                ("path", format!("uh review ./{word}")),
                ("revision", format!("uh review {word}...")),
            ],
        ));
    }
    if is_dir {
        return repo_only_target(&as_path, req);
    }
    if is_file {
        if req.diff.is_some() {
            return Err(invalid(format!(
                "'{word}' is a file and --diff already names a patch; use one of them"
            )));
        }
        return Ok(OpenTarget::Patch {
            repo_root: cwd.to_path_buf(),
            source: as_path.display().to_string(),
        });
    }
    if is_rev {
        return rev_word_comparison(cwd, word, req).map(|cmp| OpenTarget::Local(Box::new(cmp)));
    }
    if in_repo {
        return Err(invalid(format!(
            "'{word}' is not a directory, a file, or a revision in {}.{} \
             For a pull request, write '#<number>' or paste its URL.",
            cwd.display(),
            branch_hint(cwd)
        )));
    }
    Err(invalid(format!(
        "'{word}' is not a directory or a file, and {} is not a git repository, \
         so it cannot be a revision either",
        cwd.display()
    )))
}

/// Resolves a path word that must name a repository directory or a patch file.
fn explicit_path_target(cwd: &Path, word: &str, req: &OpenRequest) -> io::Result<OpenTarget> {
    let path = word_path(cwd, word);
    if path.is_file() {
        return Ok(OpenTarget::Patch {
            repo_root: cwd.to_path_buf(),
            source: path.display().to_string(),
        });
    }
    if !path.exists() {
        return Err(invalid(format!("{} does not exist", path.display())));
    }
    repo_only_target(&path, req)
}

/// Resolves one positional word.
fn one_word_target(cwd: &Path, word: &str, req: &OpenRequest) -> io::Result<OpenTarget> {
    match classify_word(word)? {
        Word::Pr(pr) => Ok(OpenTarget::PullRequest(pr)),
        Word::RemoteCommit(commit) => Ok(OpenTarget::RemoteCommit(commit)),
        Word::PrNumber(number) => {
            require_repo(cwd)?;
            Ok(OpenTarget::PullRequestRef {
                repo_root: cwd.to_path_buf(),
                number: Some(number),
            })
        }
        Word::ExplicitPath(path) => explicit_path_target(cwd, &path, req),
        Word::Range(range) => {
            rev_word_comparison(cwd, &range, req).map(|cmp| OpenTarget::Local(Box::new(cmp)))
        }
        Word::Plain(plain) => plain_word_target(cwd, &plain, req),
    }
}

/// Resolves a word that follows a repository directory: a revision, a range, or `#123`.
fn word_in_repo_target(repo_root: &Path, word: &str, req: &OpenRequest) -> io::Result<OpenTarget> {
    match classify_word(word)? {
        Word::PrNumber(number) => {
            require_repo(repo_root)?;
            Ok(OpenTarget::PullRequestRef {
                repo_root: repo_root.to_path_buf(),
                number: Some(number),
            })
        }
        Word::Pr(_) | Word::RemoteCommit(_) => Err(invalid(format!(
            "'{word}' is a URL and needs no repository directory in front of it"
        ))),
        Word::ExplicitPath(_) => Err(invalid(format!(
            "'{word}' is a path, but a revision or range was expected after the repository \
             directory. To compare two directories, use '--dirs <old> <new>'."
        ))),
        Word::Range(text) | Word::Plain(text) => {
            rev_word_comparison(repo_root, &text, req).map(|cmp| OpenTarget::Local(Box::new(cmp)))
        }
    }
}

/// Resolves two positional words: `<dir> <rev-or-range>` or `<base> <head>`.
fn two_word_target(
    cwd: &Path,
    first: &str,
    second: &str,
    req: &OpenRequest,
) -> io::Result<OpenTarget> {
    match classify_word(first)? {
        Word::Pr(_) | Word::RemoteCommit(_) | Word::PrNumber(_) => Err(invalid(format!(
            "'{first}' already names what to review; '{second}' is one argument too many"
        ))),
        Word::Range(_) => Err(invalid(format!(
            "'{first}' is already a range; '{second}' is one argument too many"
        ))),
        Word::ExplicitPath(path) => {
            let repo_root = word_path(cwd, &path);
            if !repo_root.is_dir() {
                return Err(invalid(format!(
                    "{} is not a directory",
                    repo_root.display()
                )));
            }
            word_in_repo_target(&repo_root, second, req)
        }
        Word::Plain(plain) => {
            let as_path = cwd.join(&plain);
            let is_dir = as_path.is_dir();
            let is_rev = git_diff::is_git_repo(cwd) && git_diff::rev_resolves(cwd, &plain);
            if is_dir && is_rev {
                return Err(ambiguous(
                    &plain,
                    &[
                        ("directory", format!("uh review ./{plain} {second}")),
                        ("revision", format!("uh review {plain}...{second}")),
                    ],
                ));
            }
            if is_dir {
                return word_in_repo_target(&as_path, second, req);
            }
            two_rev_comparison(cwd, &plain, second, req).map(|cmp| OpenTarget::Local(Box::new(cmp)))
        }
    }
}

/// Works out what to open from positional words and flags, relative to `cwd`.
///
/// One word is tried in this order: a pull request or commit URL; `#123` or
/// `owner/repo#123`; an explicit path (`.`, or starting with `/`, `./`, `../` or `~/`); a
/// range containing `..`; then a directory, a patch file, a revision, or a bare pull request
/// number. Two words are a repository directory and a revision or range, or two revisions
/// compared as `<base>...<head>`. Three words are a repository directory and two revisions.
///
/// # Errors
///
/// Returns [`io::ErrorKind::InvalidInput`] when a word is ambiguous or resolves to nothing,
/// or when flags contradict each other. The message says how to fix it.
pub(crate) fn resolve(req: &OpenRequest, cwd: &Path) -> io::Result<OpenTarget> {
    let mut target = resolve_target(req, cwd)?;
    if let OpenTarget::Local(comparison) = &mut target
        && let Some(top) =
            git_diff::git_stdout(&comparison.repo_root, &["rev-parse", "--show-toplevel"])
                .filter(|path| !path.is_empty())
    {
        comparison.repo_root = PathBuf::from(top);
    }
    Ok(target)
}

/// Joins a path word onto `cwd`, expanding a leading `~` to the home directory.
fn word_path(cwd: &Path, word: &str) -> PathBuf {
    let home = env::var_os("HOME").map(PathBuf::from);
    match (word.strip_prefix('~'), home) {
        (Some(""), Some(dir)) => dir,
        (Some(rest), Some(dir)) if rest.starts_with('/') => dir.join(rest.trim_start_matches('/')),
        _ => cwd.join(word),
    }
}

/// Resolves the request without normalising the repository directory.
fn resolve_target(req: &OpenRequest, cwd: &Path) -> io::Result<OpenTarget> {
    check_flags(req)?;
    if let Some((base, head)) = req.dirs.as_ref() {
        if !req.positionals.is_empty() {
            return Err(invalid(
                "--dirs takes its two directories itself; drop the other arguments".to_owned(),
            ));
        }
        return dirs_target(base, head);
    }
    match req.positionals.as_slice() {
        [] => repo_only_target(cwd, req),
        [word] => one_word_target(cwd, word, req),
        [first, second] => two_word_target(cwd, first, second, req),
        [dir, base, head] => {
            let repo_root = word_path(cwd, dir);
            if !repo_root.is_dir() {
                return Err(invalid(format!(
                    "with three arguments the first is a repository directory, but {} is not a directory",
                    repo_root.display()
                )));
            }
            two_rev_comparison(&repo_root, base, head, req)
                .map(|cmp| OpenTarget::Local(Box::new(cmp)))
        }
        _ => Err(invalid(
            "too many arguments: expected at most a repository directory and two revisions"
                .to_owned(),
        )),
    }
}

/// Asks `gh` for the URL of pull request `number` (or of the current branch's pull request)
/// in the repository at `repo_root`.
///
/// # Errors
///
/// Returns an error when `gh` is missing, not logged in, or finds no pull request.
pub(crate) fn resolve_pr_ref(repo_root: &Path, number: Option<u64>) -> io::Result<PrUrl> {
    let mut cmd = Command::new("gh");
    let _: &mut Command = cmd.current_dir(repo_root).args(["pr", "view"]);
    if let Some(num) = number {
        let _: &mut Command = cmd.arg(num.to_string());
    }
    let out = cmd
        .args(["--json", "url", "--jq", ".url"])
        .output()
        .map_err(|err| {
            io::Error::new(
                err.kind(),
                format!("could not run 'gh' to find the pull request ({err}). Install the GitHub CLI and run 'gh auth login', or paste the pull request URL."),
            )
        })?;
    let what = number.map_or_else(
        || {
            let branch = git_diff::current_branch_name(repo_root)
                .unwrap_or_else(|| "the current commit".to_owned());
            format!("a pull request for {branch}")
        },
        |num| format!("pull request #{num}"),
    );
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "gh could not find {what} in {}: {}",
            repo_root.display(),
            stderr.trim()
        )));
    }
    let url = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    github::parse_pr_url(&url).ok_or_else(|| {
        io::Error::other(format!("gh returned an unexpected URL for {what}: '{url}'"))
    })
}

/// Runs `git` with `args`, failing with its first line of stderr.
fn run_git(args: &[&str], what: &str) -> io::Result<()> {
    let out = Command::new("git")
        .args([
            "-c",
            "user.name=uh",
            "-c",
            "user.email=uh@localhost",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "core.autocrlf=false",
        ])
        .args(args)
        .output()?;
    if out.status.success() {
        return Ok(());
    }
    let stderr = String::from_utf8_lossy(&out.stderr);
    Err(io::Error::other(format!(
        "{what} failed: {}",
        stderr.lines().next().unwrap_or("").trim()
    )))
}

/// Records the tree at `work_tree` as a commit in the scratch repository `git_dir`.
fn snapshot_dir(git_dir: &Path, work_tree: &Path, message: &str) -> io::Result<()> {
    let git_dir_arg = format!("--git-dir={}", git_dir.display());
    let work_tree_arg = format!("--work-tree={}", work_tree.display());
    let cwd_arg = work_tree.display().to_string();
    run_git(
        &[
            "-C",
            &cwd_arg,
            &git_dir_arg,
            &work_tree_arg,
            "add",
            "-A",
            ".",
        ],
        &format!("reading {}", work_tree.display()),
    )?;
    run_git(
        &[
            "-C",
            &cwd_arg,
            &git_dir_arg,
            &work_tree_arg,
            "commit",
            "-q",
            "--allow-empty",
            "-m",
            message,
        ],
        &format!("recording {}", work_tree.display()),
    )
}

/// Builds a scratch git repository whose two commits are `base` and `head`, so two
/// directories (or two files) outside git can be reviewed like any other comparison.
///
/// Files ignored by a `.gitignore` inside either directory are left out. Neither directory
/// is written to. The returned workspace is removed when dropped.
///
/// # Errors
///
/// Returns an error when either path cannot be read or `git` fails.
pub(crate) fn prepare_dirs_comparison(
    base: &Path,
    head: &Path,
) -> io::Result<(TempWorkspace, LocalComparison)> {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos());
    let scratch = env::temp_dir().join(format!("uhdiff_dirs_{}_{nanos}", process::id()));
    fs::create_dir_all(&scratch)?;
    let workspace = TempWorkspace {
        path: scratch.clone(),
    };
    let scratch_arg = scratch.display().to_string();
    run_git(
        &["init", "-q", "-b", "compare", &scratch_arg],
        "creating a scratch repository",
    )?;
    let git_dir = scratch.join(".git");

    if base.is_dir() {
        let base_abs = fs::canonicalize(base)?;
        let head_abs = fs::canonicalize(head)?;
        snapshot_dir(&git_dir, &base_abs, "base")?;
        snapshot_dir(&git_dir, &head_abs, "head")?;
        run_git(
            &["-C", &scratch_arg, "reset", "-q", "--hard", "HEAD"],
            "materialising the new side",
        )?;
    } else {
        let name = head
            .file_name()
            .map_or_else(|| "file".into(), OsStr::to_os_string);
        let dest = scratch.join(&name);
        let _: u64 = fs::copy(base, &dest)?;
        snapshot_dir(&git_dir, &scratch, "base")?;
        let _: u64 = fs::copy(head, &dest)?;
        snapshot_dir(&git_dir, &scratch, "head")?;
    }

    let analysis = git_diff::analyze_branch_comparison(&scratch, "HEAD~1", Some("HEAD"))?;
    let spec = format!(
        "--dirs {} {}",
        shell_quote(&base.display().to_string()),
        shell_quote(&head.display().to_string())
    );
    let comparison = LocalComparison {
        repo_root: scratch,
        kind: CompareKind::Dirs,
        base_label: base.display().to_string(),
        head_label: head.display().to_string(),
        diff_base_rev: "HEAD~1".to_owned(),
        head_rev: Some("HEAD".to_owned()),
        include_uncommitted: false,
        spec,
        note: None,
        branch: None,
        analysis,
    };
    Ok((workspace, comparison))
}
