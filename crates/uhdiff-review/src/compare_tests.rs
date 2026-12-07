//! Tests for working out what `uh review` compares, on scratch git repositories.

use core::sync::atomic::{AtomicUsize, Ordering};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs, process};

use crate::compare::{
    CompareKind, LocalComparison, OpenRequest, OpenTarget, Word, WorktreeScope, classify_word,
    prepare_dirs_comparison, resolve, shell_quote,
};
use crate::git_diff;
use crate::github::EMPTY_TREE_SHA;

static NEXT_ID: AtomicUsize = AtomicUsize::new(0);

fn scratch(tag: &str) -> PathBuf {
    let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("uhdiff_compare_{tag}_{}_{id}", process::id()));
    drop(fs::remove_dir_all(&dir));
    fs::create_dir_all(&dir).expect("create scratch dir");
    fs::canonicalize(&dir).expect("canonical scratch dir")
}

fn git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args([
            "-c",
            "user.name=Tester",
            "-c",
            "user.email=tester@example.com",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "tag.gpgsign=false",
            "-c",
            "protocol.file.allow=always",
        ])
        .args(args)
        .output()
        .expect("run git");
    assert!(
        out.status.success(),
        "git {args:?} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
}

fn commit(dir: &Path, file: &str, content: &str, message: &str) -> String {
    let path = dir.join(file);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent");
    }
    fs::write(&path, content).expect("write file");
    drop(git(dir, &["add", "-A"]));
    drop(git(dir, &["commit", "-q", "-m", message]));
    git(dir, &["rev-parse", "HEAD"])
}

/// A repository on `initial_branch` with two commits.
fn repo_on(tag: &str, initial_branch: &str) -> PathBuf {
    let dir = scratch(tag);
    drop(git(&dir, &["init", "-q", "-b", initial_branch]));
    drop(commit(&dir, "a.txt", "one\n", "first"));
    drop(commit(&dir, "a.txt", "one\ntwo\n", "second"));
    dir
}

/// `main` with two commits and a checked-out `feature` branch two commits ahead of it.
fn repo_with_feature(tag: &str) -> PathBuf {
    let dir = repo_on(tag, "main");
    drop(git(&dir, &["checkout", "-q", "-b", "feature"]));
    drop(commit(&dir, "b.txt", "b\n", "add b"));
    drop(commit(&dir, "b.txt", "b\nmore\n", "grow b\n\nBody line."));
    dir
}

fn words(list: &[&str]) -> OpenRequest {
    OpenRequest {
        positionals: list.iter().map(|word| (*word).to_owned()).collect(),
        ..OpenRequest::default()
    }
}

fn local(req: &OpenRequest, cwd: &Path) -> LocalComparison {
    let target = resolve(req, cwd).expect("resolves");
    let OpenTarget::Local(comparison) = target else {
        panic!("expected a local comparison, got {target:?}");
    };
    *comparison
}

fn error(req: &OpenRequest, cwd: &Path) -> String {
    resolve(req, cwd)
        .expect_err("should be rejected")
        .to_string()
}

fn sha(dir: &Path, rev: &str) -> String {
    git(dir, &["rev-parse", rev])
}

#[test]
fn words_are_classified_without_touching_git() {
    assert!(matches!(
        classify_word("https://github.com/o/r/pull/12"),
        Ok(Word::Pr(pr)) if pr.number == 12 && pr.owner == "o"
    ));
    assert!(matches!(
        classify_word("https://github.com/o/r/commit/0123456789abcdef"),
        Ok(Word::RemoteCommit(_))
    ));
    assert!(matches!(classify_word("#12"), Ok(Word::PrNumber(12))));
    assert!(matches!(
        classify_word("o/r#12"),
        Ok(Word::Pr(pr)) if pr.host == "github.com" && pr.repo == "r" && pr.number == 12
    ));
    assert!(matches!(
        classify_word("git.example.com/o/r#7"),
        Ok(Word::Pr(pr)) if pr.host == "git.example.com" && pr.number == 7
    ));
    for path in [".", "..", "./x", "../x", "/abs", "~/code"] {
        assert!(
            matches!(classify_word(path), Ok(Word::ExplicitPath(_))),
            "{path} is a path"
        );
    }
    assert!(matches!(classify_word("main..feature"), Ok(Word::Range(_))));
    assert!(matches!(
        classify_word("main...feature"),
        Ok(Word::Range(_))
    ));
    assert!(matches!(classify_word("main"), Ok(Word::Plain(_))));
    assert!(matches!(classify_word("feature/x"), Ok(Word::Plain(_))));
}

#[test]
fn words_that_cannot_be_read_are_explained() {
    let bad_url = classify_word("https://example.com/whatever").expect_err("unsupported URL");
    assert!(bad_url.to_string().contains("expected a pull request"));
    let bad_number = classify_word("#abc").expect_err("not a number");
    assert!(bad_number.to_string().contains("'#123'"));
}

#[test]
fn spec_line_parses_words_and_flags() {
    let req = OpenRequest::from_spec("main...feature --include-uncommitted").expect("parses");
    assert_eq!(req.positionals, ["main...feature"]);
    assert!(req.include_uncommitted);

    let commit = OpenRequest::from_spec("--commit=abc1234").expect("parses");
    assert_eq!(commit.commit.as_deref(), Some("abc1234"));
    let head_commit = OpenRequest::from_spec("--commit").expect("parses");
    assert_eq!(head_commit.commit.as_deref(), Some(""));
    let pr = OpenRequest::from_spec("--pr").expect("parses");
    assert_eq!(pr.pr.as_deref(), Some(""));
    let staged = OpenRequest::from_spec("  --staged ").expect("parses");
    assert_eq!(staged.scope, Some(WorktreeScope::Staged));
    let range = OpenRequest::from_spec("--base=main --head=feature").expect("parses");
    assert_eq!(
        (range.base.as_deref(), range.head.as_deref()),
        (Some("main"), Some("feature"))
    );

    let unknown = OpenRequest::from_spec("--dirs a b").expect_err("not accepted here");
    assert!(unknown.to_string().contains("unknown option '--dirs'"));
}

#[test]
fn no_arguments_prefers_uncommitted_then_branch_then_last_commit() {
    let dir = repo_with_feature("default");

    // Clean, on a branch ahead of main: what a pull request would show.
    let branch = local(&words(&[]), &dir);
    assert_eq!(branch.kind, CompareKind::MergeBase);
    assert_eq!(
        (branch.base_label.as_str(), branch.head_label.as_str()),
        ("main", "feature")
    );
    assert_eq!(branch.diff_base_rev, sha(&dir, "main"));
    assert_eq!(branch.head_rev.as_deref(), Some("HEAD"));
    assert_eq!(branch.spec, "main...feature");
    let note = branch.note.clone().expect("default is explained");
    assert!(
        note.contains("2 commits") && note.contains("--commit"),
        "{note}"
    );
    assert_eq!(branch.summary(), "Changes on feature since it left main");
    assert_eq!(
        branch.command(),
        format!("uh review {} main...feature", dir.display())
    );
    assert_eq!(
        branch.commit_range(),
        Some((
            Some(sha(&dir, "main").as_str()),
            sha(&dir, "feature").as_str()
        ))
    );

    // Dirty: uncommitted changes win, and the note says the branch is also ahead.
    fs::write(dir.join("b.txt"), "edited\n").expect("edit");
    let dirty = local(&words(&[]), &dir);
    assert_eq!(dirty.kind, CompareKind::Uncommitted);
    assert_eq!(dirty.diff_base_rev, "HEAD");
    assert_eq!(dirty.head_rev, None);
    assert_eq!(dirty.spec, "--uncommitted");
    let dirty_note = dirty.note.clone().expect("default is explained");
    assert!(
        dirty_note.contains("2 commits ahead of main")
            && dirty_note.contains("uh review main --include-uncommitted"),
        "{dirty_note}"
    );
    assert_eq!(dirty.commit_range(), None);

    // Untracked files alone do not count as uncommitted changes.
    drop(git(&dir, &["checkout", "-q", "--", "b.txt"]));
    fs::write(dir.join("untracked.txt"), "new\n").expect("write untracked");
    assert_eq!(local(&words(&[]), &dir).kind, CompareKind::MergeBase);
    assert_eq!(git_diff::untracked_file_count(&dir), 1);

    // On the default branch with nothing ahead: the last commit.
    drop(git(&dir, &["checkout", "-q", "main"]));
    let last = local(&words(&[]), &dir);
    assert_eq!(last.kind, CompareKind::Commit);
    assert_eq!(last.head_rev, Some(sha(&dir, "main")));
    assert_eq!(last.diff_base_rev, sha(&dir, "main~1"));
    assert_eq!(last.note.as_deref(), Some("showing the last commit"));

    drop(fs::remove_dir_all(&dir));
}

#[test]
fn no_arguments_falls_back_to_unpushed_commits_when_no_default_branch_is_behind() {
    let origin = repo_on("upstream_origin", "main");
    let clone_parent = scratch("upstream_clone");
    let clone = clone_parent.join("work");
    drop(git(
        &clone_parent,
        &["clone", "-q", &origin.display().to_string(), "work"],
    ));
    // A branch that tracks a remote branch which is not the default branch.
    drop(git(&origin, &["branch", "topic"]));
    drop(git(&clone, &["fetch", "-q", "origin"]));
    drop(git(&clone, &["checkout", "-q", "--track", "origin/topic"]));
    assert_eq!(
        git_diff::upstream_of_head(&clone).as_deref(),
        Some("origin/topic")
    );
    drop(commit(&clone, "c.txt", "c\n", "unpushed"));

    // origin/main is one commit behind too, and it is the default branch, so it wins.
    let against_default = local(&words(&[]), &clone);
    assert_eq!(against_default.base_label, "origin/main");
    assert_eq!(against_default.kind, CompareKind::MergeBase);

    // Without a default branch to find, the upstream is the base.
    drop(git(
        &clone,
        &["update-ref", "-d", "refs/remotes/origin/main"],
    ));
    drop(git(
        &clone,
        &["symbolic-ref", "-d", "refs/remotes/origin/HEAD"],
    ));
    drop(git(&clone, &["branch", "-q", "-D", "main"]));
    let against_upstream = local(&words(&[]), &clone);
    assert_eq!(against_upstream.base_label, "origin/topic");
    assert_eq!(against_upstream.head_label, "topic");
    assert!(
        against_upstream
            .note
            .as_deref()
            .is_some_and(|note| note.contains("1 commit not yet on origin/topic"))
    );

    drop(fs::remove_dir_all(&origin));
    drop(fs::remove_dir_all(&clone_parent));
}

#[test]
fn a_single_revision_is_a_commit_for_a_sha_and_a_base_for_anything_else() {
    let dir = repo_with_feature("single");
    drop(git(&dir, &["tag", "v1", "main"]));
    let main_sha = sha(&dir, "main");
    let feature_parent = sha(&dir, "feature~1");

    let branch = local(&words(&["main"]), &dir);
    assert_eq!(branch.kind, CompareKind::MergeBase);
    assert_eq!(branch.diff_base_rev, main_sha);
    assert_eq!(branch.head_label, "feature");

    let tag = local(&words(&["v1"]), &dir);
    assert_eq!(
        (tag.kind, tag.base_label.as_str()),
        (CompareKind::MergeBase, "v1")
    );

    let relative = local(&words(&["HEAD~1"]), &dir);
    assert_eq!(relative.kind, CompareKind::MergeBase);
    assert_eq!(relative.diff_base_rev, feature_parent);

    // A bare SHA is that commit against its parent, abbreviated or not.
    for spelled in [
        feature_parent.clone(),
        feature_parent.chars().take(8).collect(),
    ] {
        let one = local(&words(&[&spelled]), &dir);
        assert_eq!(one.kind, CompareKind::Commit, "{spelled}");
        assert_eq!(one.head_rev.as_deref(), Some(feature_parent.as_str()));
        assert_eq!(one.diff_base_rev, main_sha);
        assert_eq!(one.commit_range(), Some((None, feature_parent.as_str())));
        assert!(one.spec.starts_with("--commit="));
        assert!(one.summary().ends_with("compared with its parent"));
    }

    // The old meaning of a SHA, everything since it, is still one spelling away.
    let since = local(&words(&[&format!("{feature_parent}...")]), &dir);
    assert_eq!(since.kind, CompareKind::MergeBase);
    assert_eq!(since.head_rev.as_deref(), Some("HEAD"));
    let via_flag = local(
        &OpenRequest {
            base: Some(feature_parent),
            ..OpenRequest::default()
        },
        &dir,
    );
    assert_eq!(via_flag.kind, CompareKind::MergeBase);

    // A branch whose name looks like a SHA is still a branch.
    drop(git(&dir, &["branch", "deadbeef", "main"]));
    assert_eq!(
        local(&words(&["deadbeef"]), &dir).kind,
        CompareKind::MergeBase
    );

    drop(fs::remove_dir_all(&dir));
}

#[test]
fn ranges_and_two_revisions_choose_merge_base_or_direct() {
    let dir = repo_with_feature("ranges");
    let fork_point = sha(&dir, "main");
    drop(git(&dir, &["checkout", "-q", "main"]));
    let main_tip = commit(&dir, "a.txt", "one\ntwo\nthree\n", "main moves on");
    drop(git(&dir, &["checkout", "-q", "feature"]));

    let three_dot = local(&words(&["main...feature"]), &dir);
    assert_eq!(three_dot.kind, CompareKind::MergeBase);
    assert_eq!(three_dot.diff_base_rev, fork_point);
    assert_eq!(three_dot.head_rev.as_deref(), Some("feature"));
    assert_eq!(
        three_dot.analysis.target_sha.as_deref(),
        Some(main_tip.as_str())
    );

    let two_dot = local(&words(&["main..feature"]), &dir);
    assert_eq!(two_dot.kind, CompareKind::Direct);
    assert_eq!(two_dot.diff_base_rev, "main");
    assert_eq!(
        two_dot.summary(),
        "Everything different between main and feature"
    );

    let two_words = local(&words(&["main", "feature"]), &dir);
    assert_eq!(two_words.kind, CompareKind::MergeBase);
    assert_eq!(two_words.diff_base_rev, fork_point);
    assert_eq!(two_words.spec, "main...feature");

    let open_ended = local(&words(&["main..."]), &dir);
    assert_eq!(open_ended.head_rev.as_deref(), Some("HEAD"));
    assert_eq!(open_ended.head_label, "feature");
    let open_start = local(&words(&["...main"]), &dir);
    assert_eq!(open_start.base_label, "HEAD");
    assert_eq!(open_start.head_rev.as_deref(), Some("main"));

    let flags = local(
        &OpenRequest {
            base: Some("main".to_owned()),
            head: Some("feature".to_owned()),
            ..OpenRequest::default()
        },
        &dir,
    );
    assert_eq!(flags.diff_base_rev, fork_point);
    let head_only = local(
        &OpenRequest {
            head: Some("feature".to_owned()),
            ..OpenRequest::default()
        },
        &dir,
    );
    assert_eq!(
        head_only.base_label, "main",
        "--head alone compares with the default branch"
    );

    assert!(error(&words(&["main..feature", "main"]), &dir).contains("already a range"));
    assert!(error(&words(&["main", "a..b"]), &dir).contains("already a range"));
    assert!(error(&words(&["a", "b", "c", "d"]), &dir).contains("too many arguments"));

    drop(fs::remove_dir_all(&dir));
}

#[test]
fn a_directory_can_come_first_and_the_repository_root_is_found_from_inside_it() {
    let dir = repo_with_feature("dirfirst");
    let elsewhere = scratch("dirfirst_cwd");
    let dir_arg = dir.display().to_string();

    let with_range = local(&words(&[&dir_arg, "main..feature"]), &elsewhere);
    assert_eq!(with_range.kind, CompareKind::Direct);
    assert_eq!(with_range.repo_root, dir);
    let with_rev = local(&words(&[&dir_arg, "main"]), &elsewhere);
    assert_eq!(with_rev.kind, CompareKind::MergeBase);
    let with_two = local(&words(&[&dir_arg, "main", "feature"]), &elsewhere);
    assert_eq!(with_two.spec, "main...feature");
    let alone = local(&words(&[&dir_arg]), &elsewhere);
    assert_eq!(
        alone.kind,
        CompareKind::MergeBase,
        "a directory alone gets the default"
    );

    // A relative directory name, and running from a subdirectory of the repository.
    fs::create_dir_all(dir.join("sub/deeper")).expect("mkdir");
    let from_parent = local(&words(&["sub"]), &dir);
    assert_eq!(from_parent.repo_root, dir);
    let from_inside = local(&words(&["main"]), &dir.join("sub/deeper"));
    assert_eq!(from_inside.repo_root, dir);

    assert!(error(&words(&[&dir_arg, "./sub"]), &elsewhere).contains("--dirs"));
    assert!(
        error(&words(&[&elsewhere.display().to_string(), "main"]), &dir)
            .contains("is not a git repository")
    );
    assert!(error(&words(&["./missing"]), &dir).contains("does not exist"));
    assert!(error(&words(&["main"]), &elsewhere).contains("is not a git repository"));

    drop(fs::remove_dir_all(&dir));
    drop(fs::remove_dir_all(&elsewhere));
}

#[test]
fn a_word_that_reads_two_ways_is_an_error_that_spells_out_both() {
    let dir = repo_with_feature("ambiguous");
    fs::create_dir_all(dir.join("docs")).expect("mkdir");
    drop(git(&dir, &["branch", "docs", "main"]));

    let one = error(&words(&["docs"]), &dir);
    assert!(one.contains("'docs' is ambiguous"), "{one}");
    assert!(
        one.contains("uh review ./docs") && one.contains("uh review docs..."),
        "{one}"
    );
    let two = error(&words(&["docs", "feature"]), &dir);
    assert!(
        two.contains("uh review ./docs feature") && two.contains("uh review docs...feature"),
        "{two}"
    );
    // Each explicit spelling works.
    assert_eq!(local(&words(&["docs..."]), &dir).base_label, "docs");
    assert_eq!(local(&words(&["./docs"]), &dir).repo_root, dir);

    // Bare numbers are pull requests unless something else has that exact name.
    assert!(matches!(
        resolve(&words(&["123"]), &dir),
        Ok(OpenTarget::PullRequestRef {
            number: Some(123),
            repo_root: _
        })
    ));
    assert!(matches!(
        resolve(&words(&["#123"]), &dir),
        Ok(OpenTarget::PullRequestRef {
            number: Some(123),
            repo_root: _
        })
    ));
    assert!(matches!(
        resolve(
            &words(&[&dir.display().to_string(), "#9"]),
            &scratch("ambiguous_cwd")
        ),
        Ok(OpenTarget::PullRequestRef {
            number: Some(9),
            repo_root: _
        })
    ));
    drop(git(&dir, &["tag", "123", "main"]));
    let tagged = error(&words(&["123"]), &dir);
    assert!(
        tagged.contains("uh review '#123'") && tagged.contains("uh review 123..."),
        "{tagged}"
    );
    fs::create_dir_all(dir.join("456")).expect("mkdir");
    let dir_named = error(&words(&["456"]), &dir);
    assert!(
        dir_named.contains("uh review '#456'") && dir_named.contains("uh review ./456"),
        "{dir_named}"
    );

    let unknown = error(&words(&["nosuchbranch"]), &dir);
    assert!(
        unknown.contains("'nosuchbranch' is not a directory, a file, or a revision")
            && unknown.contains("feature"),
        "{unknown}"
    );
    let unknown_in_range = error(&words(&["main..nosuch"]), &dir);
    assert!(
        unknown_in_range.contains("unknown revision 'nosuch'")
            && unknown_in_range.contains("Recent branches:")
            && unknown_in_range.contains("git fetch"),
        "{unknown_in_range}"
    );

    drop(fs::remove_dir_all(&dir));
}

#[test]
fn pull_request_and_patch_forms_resolve_without_network() {
    let dir = repo_with_feature("prforms");
    assert!(matches!(
        resolve(&words(&["https://github.com/o/r/pull/5"]), &dir),
        Ok(OpenTarget::PullRequest(pr)) if pr.number == 5
    ));
    assert!(matches!(
        resolve(&words(&["o/r#5"]), &dir),
        Ok(OpenTarget::PullRequest(pr)) if pr.repo == "r"
    ));
    assert!(matches!(
        resolve(
            &words(&["https://github.com/o/r/commit/0123456789abcdef"]),
            &dir
        ),
        Ok(OpenTarget::RemoteCommit(_))
    ));
    let current_branch_pr = OpenRequest {
        pr: Some(String::new()),
        ..OpenRequest::default()
    };
    assert!(matches!(
        resolve(&current_branch_pr, &dir),
        Ok(OpenTarget::PullRequestRef {
            number: None,
            repo_root: _
        })
    ));
    let numbered = OpenRequest {
        pr: Some("#77".to_owned()),
        ..OpenRequest::default()
    };
    assert!(matches!(
        resolve(&numbered, &dir),
        Ok(OpenTarget::PullRequestRef {
            number: Some(77),
            repo_root: _
        })
    ));
    let slug = OpenRequest {
        pr: Some("o/r#3".to_owned()),
        ..OpenRequest::default()
    };
    assert!(matches!(
        resolve(&slug, &dir),
        Ok(OpenTarget::PullRequest(_))
    ));
    let nonsense = OpenRequest {
        pr: Some("soon".to_owned()),
        ..OpenRequest::default()
    };
    assert!(error(&nonsense, &dir).contains("is not a pull request"));
    assert!(
        error(&words(&["https://github.com/o/r/pull/5", "main"]), &dir)
            .contains("one argument too many")
    );

    fs::write(dir.join("change.patch"), "diff --git a/x b/x\n").expect("write patch");
    assert!(matches!(
        resolve(&words(&["change.patch"]), &dir),
        Ok(OpenTarget::Patch { source, repo_root: _ }) if source.ends_with("change.patch")
    ));
    let via_flag = OpenRequest {
        diff: Some("-".to_owned()),
        ..OpenRequest::default()
    };
    assert!(matches!(
        resolve(&via_flag, &dir),
        Ok(OpenTarget::Patch { source, repo_root: _ }) if source == "-"
    ));

    drop(fs::remove_dir_all(&dir));
}

#[test]
fn working_tree_flags_split_staged_from_unstaged() {
    let dir = repo_with_feature("worktree");
    fs::write(dir.join("a.txt"), "staged edit\n").expect("edit a");
    drop(git(&dir, &["add", "a.txt"]));
    fs::write(dir.join("b.txt"), "unstaged edit\n").expect("edit b");
    let index_tree = git(&dir, &["write-tree"]);
    let scoped = |scope| OpenRequest {
        scope: Some(scope),
        ..OpenRequest::default()
    };

    let staged = local(&scoped(WorktreeScope::Staged), &dir);
    assert_eq!(staged.kind, CompareKind::Staged);
    assert_eq!(staged.diff_base_rev, "HEAD");
    assert_eq!(staged.head_rev.as_deref(), Some(index_tree.as_str()));
    let staged_patch = git_diff::diff_patch(&dir, &["HEAD", &index_tree]).expect("diff");
    assert!(staged_patch.contains("a/a.txt") && !staged_patch.contains("b.txt"));

    let unstaged = local(&scoped(WorktreeScope::Unstaged), &dir);
    assert_eq!(unstaged.kind, CompareKind::Unstaged);
    assert_eq!(unstaged.diff_base_rev, index_tree);
    assert_eq!(unstaged.head_rev, None);
    let unstaged_patch = git_diff::diff_patch(&dir, &[&index_tree]).expect("diff");
    assert!(unstaged_patch.contains("b/b.txt") && !unstaged_patch.contains("a.txt"));

    let both = local(&scoped(WorktreeScope::Uncommitted), &dir);
    assert_eq!(
        (both.kind, both.spec.as_str()),
        (CompareKind::Uncommitted, "--uncommitted")
    );
    assert_eq!(both.branch.as_deref(), Some("feature"));
    assert_eq!(
        both.summary(),
        "Uncommitted changes on feature, staged and unstaged"
    );

    // Branch commits plus uncommitted changes, three ways.
    for req in [
        OpenRequest {
            include_uncommitted: true,
            ..words(&["main"])
        },
        OpenRequest {
            include_uncommitted: true,
            ..OpenRequest::default()
        },
        OpenRequest::from_spec("main...feature --include-uncommitted").expect("parses"),
    ] {
        let everything = local(&req, &dir);
        assert_eq!(everything.kind, CompareKind::MergeBase);
        assert!(everything.include_uncommitted);
        assert_eq!(everything.diff_base_rev, sha(&dir, "main"));
        assert_eq!(everything.head_rev, None, "the head is the working tree");
        assert_eq!(everything.spec, "main...feature --include-uncommitted");
        assert!(everything.summary().ends_with(", plus uncommitted changes"));
    }

    let not_head = error(
        &OpenRequest {
            include_uncommitted: true,
            ..words(&["feature...main"])
        },
        &dir,
    );
    assert!(not_head.contains("'main' is not HEAD"), "{not_head}");

    drop(fs::remove_dir_all(&dir));
}

#[test]
fn contradicting_flags_are_rejected_with_the_two_culprits_named() {
    let dir = repo_with_feature("flags");
    let staged_and_commit = OpenRequest {
        scope: Some(WorktreeScope::Staged),
        commit: Some(String::new()),
        ..OpenRequest::default()
    };
    let message = error(&staged_and_commit, &dir);
    assert!(
        message.contains("--commit") && message.contains("--staged"),
        "{message}"
    );

    let word_and_flag = OpenRequest {
        base: Some("main".to_owned()),
        ..words(&["main..feature"])
    };
    assert!(error(&word_and_flag, &dir).contains("each say what to compare"));
    let word_and_scope = OpenRequest {
        scope: Some(WorktreeScope::Uncommitted),
        ..words(&["main"])
    };
    assert!(error(&word_and_scope, &dir).contains("each say what to compare"));

    let extra_with_commit = OpenRequest {
        commit: Some("HEAD".to_owned()),
        include_uncommitted: true,
        ..OpenRequest::default()
    };
    assert!(error(&extra_with_commit, &dir).contains("--include-uncommitted adds"));
    let extra_with_sha = OpenRequest {
        include_uncommitted: true,
        ..words(&[&sha(&dir, "HEAD")])
    };
    assert!(error(&extra_with_sha, &dir).contains("does not apply to a single commit"));

    let dirs_and_words = OpenRequest {
        dirs: Some(("a".to_owned(), "b".to_owned())),
        ..words(&["main"])
    };
    assert!(error(&dirs_and_words, &dir).contains("--dirs takes its two directories itself"));

    // A directory still combines with any flag.
    let in_dir = OpenRequest {
        commit: Some(String::new()),
        ..words(&[&dir.display().to_string()])
    };
    assert_eq!(
        local(&in_dir, &scratch("flags_cwd")).kind,
        CompareKind::Commit
    );

    drop(fs::remove_dir_all(&dir));
}

#[test]
fn commits_compare_with_the_first_parent_or_an_empty_tree() {
    let dir = repo_with_feature("commits");
    drop(git(&dir, &["checkout", "-q", "main"]));
    drop(commit(&dir, "a.txt", "one\ntwo\nthree\n", "main moves on"));
    drop(git(
        &dir,
        &["merge", "-q", "--no-ff", "-m", "merge feature", "feature"],
    ));
    let merge = sha(&dir, "HEAD");
    let first_parent = sha(&dir, "HEAD^1");

    let head_commit = local(
        &OpenRequest {
            commit: Some(String::new()),
            ..OpenRequest::default()
        },
        &dir,
    );
    assert_eq!(head_commit.head_rev.as_deref(), Some(merge.as_str()));
    assert_eq!(
        head_commit.diff_base_rev, first_parent,
        "a merge compares with its first parent"
    );

    // A branch that merged main in compares from the newest shared commit.
    drop(git(&dir, &["checkout", "-q", "feature"]));
    drop(git(
        &dir,
        &["merge", "-q", "--no-ff", "-m", "sync", "main~1"],
    ));
    let synced = local(&words(&["main~1"]), &dir);
    assert_eq!(synced.diff_base_rev, sha(&dir, "main~1"));

    let root = git(&dir, &["rev-list", "--max-parents=0", "HEAD"]);
    let root_commit = local(
        &OpenRequest {
            commit: Some(root),
            ..OpenRequest::default()
        },
        &dir,
    );
    assert_eq!(root_commit.diff_base_rev, EMPTY_TREE_SHA);
    assert_eq!(root_commit.base_label, "empty");
    assert!(root_commit.summary().contains("empty tree"));

    // A repository whose only commit is the root commit still has a default.
    let single = scratch("commits_single");
    drop(git(&single, &["init", "-q", "-b", "main"]));
    drop(commit(&single, "a.txt", "one\n", "only"));
    let only = local(&words(&[]), &single);
    assert_eq!(
        (only.kind, only.diff_base_rev.as_str()),
        (CompareKind::Commit, EMPTY_TREE_SHA)
    );

    // And one with no commits at all says so.
    let empty = scratch("commits_empty");
    drop(git(&empty, &["init", "-q", "-b", "main"]));
    assert!(error(&words(&[]), &empty).contains("has no commits yet"));

    for path in [dir, single, empty] {
        drop(fs::remove_dir_all(path));
    }
}

#[test]
fn detached_head_and_shallow_clones_resolve_or_explain() {
    let dir = repo_with_feature("detached");
    drop(git(&dir, &["checkout", "-q", "--detach", "feature"]));
    let detached = local(&words(&[]), &dir);
    assert_eq!(detached.kind, CompareKind::MergeBase);
    assert_eq!(
        (detached.base_label.as_str(), detached.head_label.as_str()),
        ("main", "HEAD")
    );
    assert_eq!(detached.branch, None);
    assert_eq!(detached.spec, "main...HEAD");

    let parent = scratch("shallow");
    let url = format!("file://{}", dir.display());
    drop(git(
        &parent,
        &[
            "clone", "-q", "--depth", "1", "--branch", "feature", &url, "shallow",
        ],
    ));
    let shallow = parent.join("shallow");
    assert!(git_diff::is_shallow_repo(&shallow));
    let message = error(&words(&[]), &shallow);
    assert!(
        message.contains("shallow clone") && message.contains("git fetch --deepen=1"),
        "{message}"
    );

    // With both tips present but not their common ancestor, the tips are compared directly.
    drop(git(
        &shallow,
        &[
            "fetch",
            "-q",
            "--depth",
            "1",
            "origin",
            "main:refs/remotes/origin/main",
        ],
    ));
    let tips = local(&words(&["origin/main"]), &shallow);
    assert_eq!(tips.kind, CompareKind::Direct);
    assert!(
        tips.note
            .as_deref()
            .is_some_and(|note| note.contains("shallow clone")),
        "{:?}",
        tips.note
    );

    drop(fs::remove_dir_all(&dir));
    drop(fs::remove_dir_all(&parent));
}

#[test]
fn default_branch_is_found_for_main_master_custom_and_renamed_remotes() {
    let main_repo = repo_on("defbranch_main", "main");
    let found = git_diff::detect_default_branch(&main_repo);
    assert_eq!(
        (found.remote.as_deref(), found.local.as_deref()),
        (None, Some("main"))
    );

    let master_repo = repo_on("defbranch_master", "master");
    assert_eq!(
        git_diff::detect_default_branch(&master_repo).preferred(),
        Some("master")
    );

    // A custom default branch is read from the remote's HEAD.
    let custom_origin = repo_on("defbranch_custom", "release-line");
    let parent = scratch("defbranch_clones");
    drop(git(
        &parent,
        &[
            "clone",
            "-q",
            &custom_origin.display().to_string(),
            "custom",
        ],
    ));
    let custom = parent.join("custom");
    let custom_found = git_diff::detect_default_branch(&custom);
    assert_eq!(custom_found.remote.as_deref(), Some("origin/release-line"));
    assert_eq!(custom_found.local.as_deref(), Some("release-line"));
    assert_eq!(custom_found.preferred(), Some("origin/release-line"));

    // A remote that is not called origin works the same way.
    drop(git(&custom, &["remote", "rename", "origin", "company"]));
    assert_eq!(
        git_diff::detect_default_branch(&custom).remote.as_deref(),
        Some("company/release-line")
    );
    drop(git(&custom, &["checkout", "-q", "-b", "work"]));
    drop(commit(&custom, "w.txt", "w\n", "work"));
    let against_renamed = local(&words(&[]), &custom);
    assert_eq!(against_renamed.base_label, "company/release-line");

    // With no remote HEAD recorded, the usual names are tried on the remote.
    drop(git(
        &custom,
        &["symbolic-ref", "-d", "refs/remotes/company/HEAD"],
    ));
    drop(git(&custom, &["branch", "-q", "-D", "release-line"]));
    assert_eq!(
        git_diff::detect_default_branch(&custom),
        git_diff::DefaultBranch::default()
    );
    drop(git(
        &custom,
        &["update-ref", "refs/remotes/company/master", "HEAD~1"],
    ));
    assert_eq!(
        git_diff::detect_default_branch(&custom).remote.as_deref(),
        Some("company/master")
    );

    // A local-only custom name is found through init.defaultBranch.
    let configured = repo_on("defbranch_configured", "stable");
    drop(git(
        &configured,
        &["config", "init.defaultBranch", "stable"],
    ));
    assert_eq!(
        git_diff::detect_default_branch(&configured)
            .local
            .as_deref(),
        Some("stable")
    );

    for path in [main_repo, master_repo, custom_origin, parent, configured] {
        drop(fs::remove_dir_all(path));
    }
}

#[test]
fn refs_and_commits_are_listed_for_the_dialog() {
    let dir = repo_with_feature("listing");
    drop(git(&dir, &["tag", "v1.0", "main"]));
    fs::write(dir.join("b.txt"), "dirty\n").expect("edit");

    let listing = git_diff::list_refs(&dir.join(".")).expect("lists");
    assert_eq!(listing.repo_path, dir.display().to_string());
    assert_eq!(listing.current_branch.as_deref(), Some("feature"));
    assert_eq!(listing.default_branch.as_deref(), Some("main"));
    assert_eq!(listing.upstream, None);
    assert!(listing.dirty);
    let names: Vec<&str> = listing
        .branches
        .iter()
        .map(|entry| entry.name.as_str())
        .collect();
    assert!(
        names.contains(&"main") && names.contains(&"feature"),
        "{names:?}"
    );
    let feature = listing
        .branches
        .iter()
        .find(|entry| entry.name == "feature")
        .expect("feature listed");
    assert!(feature.current);
    assert_eq!(feature.kind, "branch");
    assert_eq!(feature.subject, "grow b");
    assert!(!feature.short_sha.is_empty() && !feature.relative.is_empty());
    assert_eq!(listing.tags.len(), 1);
    assert_eq!(
        (listing.tags[0].name.as_str(), listing.tags[0].kind.as_str()),
        ("v1.0", "tag")
    );
    assert_eq!(listing.commits.len(), 4);
    assert_eq!(listing.commits[0].subject, "grow b");
    assert_eq!(listing.commits[0].body, "Body line.");
    assert_eq!(listing.commits[0].author, "Tester");
    assert_eq!(listing.commits[3].subject, "first");

    let in_range = git_diff::list_commits(&dir, Some("main"), "feature", 50);
    let subjects: Vec<&str> = in_range
        .iter()
        .map(|entry| entry.subject.as_str())
        .collect();
    assert_eq!(subjects, ["grow b", "add b"]);
    let single = git_diff::list_commits(&dir, None, "main", 50);
    assert_eq!(single.len(), 1);
    assert_eq!(single[0].subject, "second");
    assert_eq!(
        git_diff::list_commits(&dir, Some("--oops"), "feature", 5).len(),
        0
    );

    let not_repo = scratch("listing_plain");
    let failure = git_diff::list_refs(&not_repo).expect_err("not a repository");
    assert!(failure.to_string().contains("is not a git repository"));

    drop(fs::remove_dir_all(&dir));
    drop(fs::remove_dir_all(&not_repo));
}

#[test]
fn two_directories_or_two_files_become_a_comparison() {
    let root = scratch("dirs");
    let old = root.join("old");
    let new = root.join("new");
    for (side, body) in [(&old, "fn a() {}\n"), (&new, "fn a() {}\nfn b() {}\n")] {
        fs::create_dir_all(side.join("src")).expect("mkdir");
        fs::write(side.join("src/lib.rs"), body).expect("write");
    }
    fs::write(old.join("gone.txt"), "bye\n").expect("write");

    let req = OpenRequest {
        dirs: Some((old.display().to_string(), new.display().to_string())),
        ..OpenRequest::default()
    };
    let Ok(OpenTarget::Dirs { base, head }) = resolve(&req, &root) else {
        panic!("expected a directory pair");
    };
    let (workspace, comparison) = prepare_dirs_comparison(&base, &head).expect("prepares");
    assert_eq!(comparison.kind, CompareKind::Dirs);
    let patch = git_diff::diff_patch(&comparison.repo_root, &["HEAD~1", "HEAD"]).expect("diff");
    assert!(
        patch.contains("+fn b() {}") && patch.contains("deleted file mode"),
        "{patch}"
    );
    assert!(
        comparison.repo_root.join("src/lib.rs").is_file(),
        "new side is checked out"
    );
    assert!(!old.join(".git").exists() && !new.join(".git").exists());
    assert!(comparison.spec.starts_with("--dirs "));
    let scratch_repo = comparison.repo_root;
    drop(workspace);
    assert!(!scratch_repo.exists(), "scratch repository is removed");

    let old_file = old.join("src/lib.rs");
    let new_file = new.join("src/lib.rs");
    let (_keep, files) = prepare_dirs_comparison(&old_file, &new_file).expect("prepares files");
    let file_patch = git_diff::diff_patch(&files.repo_root, &["HEAD~1", "HEAD"]).expect("diff");
    assert!(file_patch.contains("b/lib.rs") && file_patch.contains("+fn b() {}"));

    let mixed = OpenRequest {
        dirs: Some((old.display().to_string(), new_file.display().to_string())),
        ..OpenRequest::default()
    };
    assert!(error(&mixed, &root).contains("one of each"));
    let missing = OpenRequest {
        dirs: Some((
            old.display().to_string(),
            root.join("nope").display().to_string(),
        )),
        ..OpenRequest::default()
    };
    assert!(error(&missing, &root).contains("does not exist"));

    drop(fs::remove_dir_all(&root));
}

#[test]
fn commands_are_quoted_for_the_shell() {
    assert_eq!(shell_quote("/tmp/repo"), "/tmp/repo");
    assert_eq!(shell_quote("main...feature"), "main...feature");
    assert_eq!(shell_quote("my repo"), "'my repo'");
    assert_eq!(shell_quote("it's"), "'it'\\''s'");
    assert_eq!(shell_quote(""), "''");
}
