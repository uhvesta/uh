//! Persistent bare git repository cache for GitHub PR reviews and remote explores.
//!
//! Layout under `<cache_root>`:
//! `<cache_root>/<sanitized_host>/<sanitized_owner>/<sanitized_repo>.git`
//! with a sibling advisory lock file `<sanitized_repo>.lock`.

use core::sync::atomic::{AtomicU64, Ordering};
use core::time::Duration;
use std::env;
use std::fs::{self, OpenOptions};
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::thread;
use std::time::{Instant, SystemTime};

/// Environment variable overriding the persistent repository cache root directory.
pub(crate) const ENV_REPO_CACHE_DIR: &str = "UHDIFF_REPO_CACHE_DIR";

/// Default maximum time to wait for a sibling process holding the per-repo lock.
const DEFAULT_LOCK_WAIT: Duration = Duration::from_secs(30);

/// Default age after which an existing lock file is treated as stale and reclaimed.
const DEFAULT_LOCK_STALE: Duration = Duration::from_secs(120);

/// Sleep duration between lock acquisition attempts.
const LOCK_POLL_INTERVAL: Duration = Duration::from_millis(50);

/// Monotonic counter used to generate collision-free staging directory names.
static STAGING_COUNTER: AtomicU64 = AtomicU64::new(0);

/// RAII guard for a per-repository advisory lock file.
///
/// Removes the lock file automatically on drop.
#[derive(Debug)]
pub(crate) struct RepoLockGuard {
    /// Path to the advisory lock file on disk.
    path: PathBuf,
}

impl RepoLockGuard {
    /// Returns the path of the underlying lock file.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "used by callers and unit tests")
    )]
    pub(crate) fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for RepoLockGuard {
    fn drop(&mut self) {
        drop(fs::remove_file(&self.path));
    }
}

/// RAII guard for a detached git worktree checked out from a cached bare repository.
///
/// Unregisters and deletes the worktree on drop while keeping the persistent bare
/// repository intact.
#[derive(Debug)]
pub(crate) struct WorktreeGuard {
    /// Path to the persistent bare repository that owns this worktree.
    bare_dir: PathBuf,
    /// Path to the checked-out temporary worktree directory.
    path: PathBuf,
}

impl WorktreeGuard {
    /// Returns the filesystem path of the checked-out worktree.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "used by callers and unit tests")
    )]
    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    /// Returns the path to the backing bare repository.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "used by callers and unit tests")
    )]
    pub(crate) fn bare_dir(&self) -> &Path {
        &self.bare_dir
    }
}

impl Drop for WorktreeGuard {
    fn drop(&mut self) {
        drop(
            Command::new("git")
                .arg("-C")
                .arg(&self.bare_dir)
                .args(["worktree", "remove", "--force"])
                .arg(&self.path)
                .output(),
        );
        if self.path.exists() {
            drop(fs::remove_dir_all(&self.path));
        }
        drop(
            Command::new("git")
                .arg("-C")
                .arg(&self.bare_dir)
                .args(["worktree", "prune"])
                .output(),
        );
    }
}

/// Resolves the default persistent repository cache root directory.
///
/// Precedence:
/// 1. `$UHDIFF_REPO_CACHE_DIR`
/// 2. `$XDG_CACHE_HOME/uhdiff/repos`
/// 3. `$HOME/.cache/uhdiff/repos`
pub(crate) fn default_cache_root() -> io::Result<PathBuf> {
    if let Some(custom) = env::var_os(ENV_REPO_CACHE_DIR).filter(|val| !val.is_empty()) {
        return Ok(PathBuf::from(custom));
    }
    if let Some(xdg) = env::var_os("XDG_CACHE_HOME").filter(|val| !val.is_empty()) {
        return Ok(PathBuf::from(xdg).join("uhdiff").join("repos"));
    }
    let home = env::var_os("HOME")
        .filter(|val| !val.is_empty())
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "HOME is not set"))?;
    Ok(PathBuf::from(home)
        .join(".cache")
        .join("uhdiff")
        .join("repos"))
}

/// Resolves the effective cache root from an optional explicit override or [`default_cache_root`].
pub(crate) fn resolve_cache_root(override_dir: Option<&Path>) -> io::Result<PathBuf> {
    if let Some(custom) = override_dir {
        return Ok(custom.to_path_buf());
    }
    default_cache_root()
}

/// Computes the canonical bare repository path `<cache_root>/<host>/<owner>/<repo>.git`.
pub(crate) fn bare_repo_path(cache_root: &Path, host: &str, owner: &str, repo: &str) -> PathBuf {
    let clean_host = sanitize_path_component(host);
    let clean_owner = sanitize_path_component(owner);
    let trimmed_repo = repo.trim();
    let repo_trimmed = trimmed_repo.strip_suffix(".git").unwrap_or(trimmed_repo);
    let clean_repo = sanitize_path_component(repo_trimmed);
    cache_root
        .join(clean_host)
        .join(clean_owner)
        .join(format!("{clean_repo}.git"))
}

/// Sanitizes a single path segment so it cannot traverse directories or contain unsafe characters.
fn sanitize_path_component(raw: &str) -> String {
    let sanitized: String = raw
        .trim()
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || matches!(ch, '.' | '-' | '_') {
                ch
            } else {
                '_'
            }
        })
        .collect();
    if sanitized.is_empty() || sanitized == "." || sanitized == ".." {
        return "_".to_owned();
    }
    sanitized
}

/// Acquires the per-repository advisory lock (`<repo>.lock`) for `bare_dir`.
pub(crate) fn acquire_repo_lock(bare_dir: &Path) -> io::Result<RepoLockGuard> {
    acquire_repo_lock_with_timeouts(bare_dir, DEFAULT_LOCK_WAIT, DEFAULT_LOCK_STALE)
}

/// Acquires `<repo>.lock` with explicit wait and stale-lock timeouts.
fn acquire_repo_lock_with_timeouts(
    bare_dir: &Path,
    wait_timeout: Duration,
    stale_after: Duration,
) -> io::Result<RepoLockGuard> {
    if let Some(parent) = bare_dir.parent() {
        fs::create_dir_all(parent)?;
    }
    let lock_path = bare_dir.with_extension("lock");
    let started = Instant::now();

    loop {
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&lock_path)
        {
            Ok(mut file) => {
                drop(writeln!(file, "pid={}", process::id()));
                return Ok(RepoLockGuard { path: lock_path });
            }
            Err(err) if err.kind() == io::ErrorKind::AlreadyExists => {
                if is_lock_stale(&lock_path, stale_after) {
                    drop(fs::remove_file(&lock_path));
                    continue;
                }
                if started.elapsed() >= wait_timeout {
                    return Err(io::Error::new(
                        io::ErrorKind::TimedOut,
                        format!(
                            "timed out waiting for repository cache lock '{}'",
                            lock_path.display()
                        ),
                    ));
                }
                thread::sleep(LOCK_POLL_INTERVAL);
            }
            Err(err) => return Err(err),
        }
    }
}

/// Returns `true` when `lock_path` exists and its modification time is older than `stale_after`.
fn is_lock_stale(lock_path: &Path, stale_after: Duration) -> bool {
    let Ok(meta) = fs::metadata(lock_path) else {
        return false;
    };
    let Ok(modified) = meta.modified() else {
        return false;
    };
    SystemTime::now()
        .duration_since(modified)
        .is_ok_and(|age| age >= stale_after)
}

/// Ensures a persistent bare clone exists for `(host, owner, repo)` under `cache_root`.
///
/// Uses partial clone (`--filter=blob:none`) when supported by the remote and falls back to a
/// standard bare clone otherwise.
#[cfg_attr(not(test), expect(dead_code, reason = "public cache entry point"))]
pub(crate) fn ensure_cached_repo(
    cache_root: &Path,
    clone_url: &str,
    host: &str,
    owner: &str,
    repo: &str,
) -> io::Result<PathBuf> {
    ensure_cached_repo_with_auth(cache_root, clone_url, host, owner, repo, None)
}

/// Ensures a persistent bare clone exists, optionally authenticating HTTPS requests via a bearer
/// token passed through ephemeral git environment configuration (never written to `.git/config`).
pub(crate) fn ensure_cached_repo_with_auth(
    cache_root: &Path,
    clone_url: &str,
    host: &str,
    owner: &str,
    repo: &str,
    bearer_token: Option<&str>,
) -> io::Result<PathBuf> {
    let bare_dir = bare_repo_path(cache_root, host, owner, repo);
    let _lock = acquire_repo_lock(&bare_dir)?;

    if is_valid_bare_repo(&bare_dir) {
        return Ok(bare_dir);
    }
    if bare_dir.exists() {
        fs::remove_dir_all(&bare_dir)?;
    }

    let parent = bare_dir.parent().ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "bare repository path has no parent directory",
        )
    })?;
    fs::create_dir_all(parent)?;

    let seq = STAGING_COUNTER.fetch_add(1, Ordering::Relaxed);
    let file_stem = bare_dir
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("repo.git");
    let staging = parent.join(format!("{file_stem}.tmp.{}.{seq}", process::id()));
    if staging.exists() {
        drop(fs::remove_dir_all(&staging));
    }

    let partial_out = git_command(Some(host), bearer_token)
        .args(["clone", "--bare", "--filter=blob:none", clone_url])
        .arg(&staging)
        .output()?;

    if !partial_out.status.success() {
        drop(fs::remove_dir_all(&staging));
        let full_out = git_command(Some(host), bearer_token)
            .args(["clone", "--bare", clone_url])
            .arg(&staging)
            .output()?;
        if !full_out.status.success() {
            drop(fs::remove_dir_all(&staging));
            let stderr = String::from_utf8_lossy(&full_out.stderr);
            return Err(io::Error::other(format!(
                "git clone --bare '{clone_url}' failed: {stderr}"
            )));
        }
    }

    if let Err(err) = fs::rename(&staging, &bare_dir) {
        drop(fs::remove_dir_all(&staging));
        return Err(err);
    }
    Ok(bare_dir)
}

/// Returns `true` if `bare_dir` looks like an initialized bare git repository.
fn is_valid_bare_repo(bare_dir: &Path) -> bool {
    bare_dir.join("HEAD").is_file() && bare_dir.join("objects").is_dir()
}

/// Returns `true` when `rev` already exists as a local commit object inside `bare_dir`
/// without triggering a lazy promisor fetch.
pub(crate) fn has_commit(bare_dir: &Path, rev: &str) -> bool {
    if rev.is_empty() {
        return false;
    }
    let spec = format!("{rev}^{{commit}}");
    Command::new("git")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_TERMINAL_PROMPT", "0")
        .arg("-C")
        .arg(bare_dir)
        .args(["cat-file", "-e", &spec])
        .output()
        .is_ok_and(|out| out.status.success())
}

/// Fetches only the missing commits/refs from `origin` into `bare_dir`.
///
/// Skips `git fetch` entirely when every requested refspec is a commit SHA already present locally.
#[cfg_attr(not(test), expect(dead_code, reason = "public cache entry point"))]
pub(crate) fn fetch_refs(bare_dir: &Path, refspecs: &[&str]) -> io::Result<()> {
    fetch_refs_with_auth(bare_dir, refspecs, None, None)
}

/// Fetches missing commits/refs from `origin` into `bare_dir`, optionally authenticating HTTPS
/// requests via an ephemeral git environment header.
pub(crate) fn fetch_refs_with_auth(
    bare_dir: &Path,
    refspecs: &[&str],
    host: Option<&str>,
    bearer_token: Option<&str>,
) -> io::Result<()> {
    let initial_missing = filter_missing_refspecs(bare_dir, refspecs);
    if initial_missing.is_empty() {
        return Ok(());
    }

    let _lock = acquire_repo_lock(bare_dir)?;
    let missing = filter_missing_refspecs(bare_dir, &initial_missing);
    if missing.is_empty() {
        return Ok(());
    }

    let mut cmd = git_command(host, bearer_token);
    let _: &mut Command = cmd
        .arg("-C")
        .arg(bare_dir)
        .args(["fetch", "--no-tags", "origin"])
        .args(&missing);
    let out = cmd.output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "git fetch origin {} failed: {stderr}",
            missing.join(" ")
        )));
    }
    Ok(())
}

/// Filters out refspecs that are raw commit SHAs already present in `bare_dir`.
fn filter_missing_refspecs<'spec>(bare_dir: &Path, refspecs: &[&'spec str]) -> Vec<&'spec str> {
    refspecs
        .iter()
        .copied()
        .filter(|spec| {
            if spec.is_empty() {
                return false;
            }
            !(looks_like_sha(spec) && has_commit(bare_dir, spec))
        })
        .collect()
}

/// Checks out `rev` from `bare_dir` into a detached worktree at `dest_dir`.
///
/// The returned [`WorktreeGuard`] removes the worktree on drop while preserving `bare_dir`.
#[cfg_attr(not(test), expect(dead_code, reason = "public cache entry point"))]
pub(crate) fn checkout_worktree(
    bare_dir: &Path,
    rev: &str,
    dest_dir: &Path,
) -> io::Result<WorktreeGuard> {
    checkout_worktree_with_auth(bare_dir, rev, dest_dir, None, None)
}

/// Checks out `rev` into a detached worktree at `dest_dir`, passing optional HTTPS credentials for
/// lazy blob hydration on partial clones.
#[cfg_attr(not(test), expect(dead_code, reason = "public cache entry point"))]
pub(crate) fn checkout_worktree_with_auth(
    bare_dir: &Path,
    rev: &str,
    dest_dir: &Path,
    host: Option<&str>,
    bearer_token: Option<&str>,
) -> io::Result<WorktreeGuard> {
    let _lock = acquire_repo_lock(bare_dir)?;
    if dest_dir.exists() {
        fs::remove_dir_all(dest_dir)?;
    }
    if let Some(parent) = dest_dir.parent() {
        fs::create_dir_all(parent)?;
    }

    let out = git_command(host, bearer_token)
        .arg("-C")
        .arg(bare_dir)
        .args(["worktree", "add", "--detach", "--force"])
        .arg(dest_dir)
        .arg(rev)
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "git worktree add '{rev}' failed: {stderr}"
        )));
    }

    Ok(WorktreeGuard {
        bare_dir: bare_dir.to_path_buf(),
        path: dest_dir.to_path_buf(),
    })
}

/// Performs a fast local shared clone from `bare_dir` into `dest_dir` and checks out `rev`
/// (or `HEAD` when `None`), leaving no worktree metadata in `bare_dir`.
pub(crate) fn clone_shared_checkout(
    bare_dir: &Path,
    rev: Option<&str>,
    dest_dir: &Path,
    host: Option<&str>,
    bearer_token: Option<&str>,
) -> io::Result<()> {
    if dest_dir.exists() {
        fs::remove_dir_all(dest_dir)?;
    }
    if let Some(parent) = dest_dir.parent() {
        fs::create_dir_all(parent)?;
    }

    let clone_out = git_command(host, bearer_token)
        .args(["clone", "--shared", "--no-checkout"])
        .arg(bare_dir)
        .arg(dest_dir)
        .output()?;
    if !clone_out.status.success() {
        let stderr = String::from_utf8_lossy(&clone_out.stderr);
        return Err(io::Error::other(format!(
            "git clone --shared failed: {stderr}"
        )));
    }

    let target = rev.unwrap_or("HEAD");
    let checkout_out = git_command(host, bearer_token)
        .arg("-C")
        .arg(dest_dir)
        .args(["checkout", "--detach", target])
        .output()?;
    if !checkout_out.status.success() {
        let stderr = String::from_utf8_lossy(&checkout_out.stderr);
        return Err(io::Error::other(format!(
            "git checkout '{target}' failed: {stderr}"
        )));
    }
    Ok(())
}

/// Reads a UTF-8 file at `<rev>:<rel_path>` directly from `bare_dir` via `git show`.
///
/// Returns `Ok(None)` when the path does not exist at `rev` or contains non-UTF-8 bytes.
#[cfg_attr(not(test), expect(dead_code, reason = "public cache entry point"))]
pub(crate) fn read_file_at_rev(
    bare_dir: &Path,
    rev: &str,
    rel_path: &str,
) -> io::Result<Option<String>> {
    read_file_at_rev_with_auth(bare_dir, rev, rel_path, None, None)
}

/// Reads a UTF-8 file at `<rev>:<rel_path>` from `bare_dir`, passing optional HTTPS credentials
/// for lazy blob hydration on partial clones.
pub(crate) fn read_file_at_rev_with_auth(
    bare_dir: &Path,
    rev: &str,
    rel_path: &str,
    host: Option<&str>,
    bearer_token: Option<&str>,
) -> io::Result<Option<String>> {
    let spec = format!("{rev}:{rel_path}");
    let out = git_command(host, bearer_token)
        .arg("-C")
        .arg(bare_dir)
        .args(["show", &spec])
        .output()?;
    if !out.status.success() {
        return Ok(None);
    }
    Ok(String::from_utf8(out.stdout).ok())
}

/// Runs `git -C <bare_dir> diff -U3 --no-color <base> <head>`, passing optional HTTPS credentials
/// for lazy blob hydration on partial clones.
pub(crate) fn diff_revs_with_auth(
    bare_dir: &Path,
    base: &str,
    head: &str,
    host: Option<&str>,
    bearer_token: Option<&str>,
) -> io::Result<String> {
    let out = git_command(host, bearer_token)
        .arg("-C")
        .arg(bare_dir)
        .args(["diff", "-U3", "--no-color", base, head])
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "git diff '{base}' '{head}' failed: {stderr}"
        )));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Runs `git -C <bare_dir> diff --name-status -z <base> <head>`, passing optional HTTPS
/// credentials for lazy blob hydration on partial clones.
pub(crate) fn diff_name_status_z_with_auth(
    bare_dir: &Path,
    base: &str,
    head: &str,
    host: Option<&str>,
    bearer_token: Option<&str>,
) -> io::Result<Vec<u8>> {
    let out = git_command(host, bearer_token)
        .arg("-C")
        .arg(bare_dir)
        .args(["diff", "--name-status", "-z", base, head])
        .output()?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(io::Error::other(format!(
            "git diff --name-status '{base}' '{head}' failed: {stderr}"
        )));
    }
    Ok(out.stdout)
}

/// Returns `true` when `rev` looks like a 7..=40-character hexadecimal git object SHA.
fn looks_like_sha(rev: &str) -> bool {
    rev.len() >= 7 && rev.len() <= 40 && rev.bytes().all(|byte| byte.is_ascii_hexdigit())
}

/// Builds a non-interactive `git` command with optional ephemeral HTTPS auth header.
fn git_command(host: Option<&str>, bearer_token: Option<&str>) -> Command {
    let mut cmd = Command::new("git");
    let _: &mut Command = cmd.env("GIT_TERMINAL_PROMPT", "0");
    if let (Some(target_host), Some(token)) = (host, bearer_token)
        && !target_host.is_empty()
        && !token.is_empty()
    {
        let basic_payload = format!("x-access-token:{token}");
        let encoded = encode_base64(basic_payload.as_bytes());
        let _: &mut Command = cmd
            .env("GIT_CONFIG_COUNT", "1")
            .env(
                "GIT_CONFIG_KEY_0",
                format!("http.https://{target_host}/.extraHeader"),
            )
            .env(
                "GIT_CONFIG_VALUE_0",
                format!("AUTHORIZATION: basic {encoded}"),
            );
    }
    cmd
}

/// Standard RFC 4648 base64 encoder without external crate dependencies.
fn encode_base64(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let lookup = |idx: usize| -> char { char::from(TABLE.get(idx).copied().unwrap_or(b'=')) };
    let cap = input
        .len()
        .saturating_add(2)
        .saturating_div(3)
        .saturating_mul(4);
    let mut out = String::with_capacity(cap);
    let (chunks, remainder) = input.as_chunks::<3>();
    for &[first, second, third] in chunks {
        let b0 = usize::from(first);
        let b1 = usize::from(second);
        let b2 = usize::from(third);
        out.push(lookup(b0 >> 2_u32));
        out.push(lookup(((b0 & 0x03) << 4_u32) | (b1 >> 4_u32)));
        out.push(lookup(((b1 & 0x0f) << 2_u32) | (b2 >> 6_u32)));
        out.push(lookup(b2 & 0x3f));
    }
    match *remainder {
        [first] => {
            let b0 = usize::from(first);
            out.push(lookup(b0 >> 2_u32));
            out.push(lookup((b0 & 0x03) << 4_u32));
            out.push('=');
            out.push('=');
        }
        [first, second] => {
            let b0 = usize::from(first);
            let b1 = usize::from(second);
            out.push(lookup(b0 >> 2_u32));
            out.push(lookup(((b0 & 0x03) << 4_u32) | (b1 >> 4_u32)));
            out.push(lookup((b1 & 0x0f) << 2_u32));
            out.push('=');
        }
        _ => {}
    }
    out
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicU64, Ordering};
    use core::time::Duration;
    use std::env;
    use std::fs;
    use std::io;
    use std::path::{Path, PathBuf};
    use std::process::{self, Command};

    use super::{
        acquire_repo_lock, acquire_repo_lock_with_timeouts, bare_repo_path, checkout_worktree,
        encode_base64, ensure_cached_repo, fetch_refs, has_commit, read_file_at_rev,
        resolve_cache_root,
    };

    /// Counter ensuring each test gets a distinct temp directory.
    static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

    /// RAII temporary directory for isolated git tests.
    struct TempTestDir {
        path: PathBuf,
    }

    impl TempTestDir {
        fn new(label: &str) -> Self {
            let seq = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
            let path =
                env::temp_dir().join(format!("uhdiff_repo_cache_{label}_{}_{seq}", process::id()));
            drop(fs::remove_dir_all(&path));
            fs::create_dir_all(&path).expect("create temp test dir");
            Self { path }
        }
    }

    impl Drop for TempTestDir {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.path));
        }
    }

    fn run_git(repo: &Path, args: &[&str]) -> String {
        let out = Command::new("git")
            .arg("-C")
            .arg(repo)
            .args(args)
            .env("GIT_AUTHOR_NAME", "Tester")
            .env("GIT_AUTHOR_EMAIL", "tester@example.test")
            .env("GIT_COMMITTER_NAME", "Tester")
            .env("GIT_COMMITTER_EMAIL", "tester@example.test")
            .output()
            .expect("spawn git");
        assert!(
            out.status.success(),
            "git {} failed: {}",
            args.join(" "),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).trim().to_owned()
    }

    fn init_local_origin(dir: &Path) -> String {
        fs::create_dir_all(dir).expect("create origin dir");
        drop(run_git(dir, &["init", "-b", "main"]));
        let src = dir.join("src");
        fs::create_dir_all(&src).expect("create src dir");
        fs::write(src.join("lib.rs"), "pub fn version() -> u32 { 1 }\n").expect("write lib.rs");
        drop(run_git(dir, &["add", "."]));
        drop(run_git(dir, &["commit", "-m", "initial commit"]));
        run_git(dir, &["rev-parse", "HEAD"])
    }

    #[test]
    fn first_call_creates_bare_clone_and_second_reuses_without_refetch() {
        let tmp = TempTestDir::new("reuse");
        let origin = tmp.path.join("origin");
        let cache_root = tmp.path.join("cache");
        let sha1 = init_local_origin(&origin);
        let clone_url = origin.to_string_lossy().into_owned();

        let bare_first =
            ensure_cached_repo(&cache_root, &clone_url, "git.example.test", "acme", "core")
                .expect("initial bare clone");
        assert_eq!(
            bare_first,
            bare_repo_path(&cache_root, "git.example.test", "acme", "core")
        );
        assert!(bare_first.join("HEAD").is_file());
        assert!(bare_first.join("objects").is_dir());
        assert!(has_commit(&bare_first, &sha1));

        // Remove origin completely to prove both reuse and SHA-present fetch skip network/origin.
        fs::remove_dir_all(&origin).expect("remove local origin");

        let bare_second =
            ensure_cached_repo(&cache_root, &clone_url, "git.example.test", "acme", "core")
                .expect("reuses existing bare clone without touching origin");
        assert_eq!(bare_second, bare_first);

        fetch_refs(&bare_second, &[&sha1]).expect("skips fetch when SHA is already cached");

        let content = read_file_at_rev(&bare_second, &sha1, "src/lib.rs")
            .expect("git show succeeds")
            .expect("file exists at sha1");
        assert_eq!(content, "pub fn version() -> u32 { 1 }\n");
    }

    #[test]
    fn fetches_new_commits_and_checks_out_ephemeral_worktree() {
        let tmp = TempTestDir::new("fetch_and_worktree");
        let origin = tmp.path.join("origin");
        let cache_root = tmp.path.join("cache");
        let sha1 = init_local_origin(&origin);
        let clone_url = origin.to_string_lossy().into_owned();

        let bare_dir =
            ensure_cached_repo(&cache_root, &clone_url, "git.example.test", "team", "app")
                .expect("initial bare clone");
        assert!(has_commit(&bare_dir, &sha1));

        // Advance origin with a new commit.
        fs::write(origin.join("src/lib.rs"), "pub fn version() -> u32 { 2 }\n")
            .expect("update lib.rs");
        drop(run_git(&origin, &["add", "."]));
        drop(run_git(&origin, &["commit", "-m", "bump version"]));
        let sha2 = run_git(&origin, &["rev-parse", "HEAD"]);
        assert_ne!(sha1, sha2);
        assert!(!has_commit(&bare_dir, &sha2));

        // Fetch the updated branch ref into the bare cache.
        fetch_refs(&bare_dir, &["refs/heads/main:refs/heads/main"]).expect("fetch new commit");
        assert!(has_commit(&bare_dir, &sha2));

        // Verify fast git show reads both revisions accurately.
        let v1 = read_file_at_rev(&bare_dir, &sha1, "src/lib.rs")
            .expect("read v1")
            .expect("v1 exists");
        let v2 = read_file_at_rev(&bare_dir, &sha2, "src/lib.rs")
            .expect("read v2")
            .expect("v2 exists");
        assert!(v1.contains('1'));
        assert!(v2.contains('2'));
        assert!(
            read_file_at_rev(&bare_dir, &sha2, "does/not/exist.rs")
                .expect("missing file returns Ok(None)")
                .is_none()
        );

        // Verify worktree checkout and RAII cleanup keep the bare repo intact.
        let wt_dest = tmp.path.join("worktree_v2");
        {
            let guard = checkout_worktree(&bare_dir, &sha2, &wt_dest).expect("checkout worktree");
            assert_eq!(guard.path(), wt_dest.as_path());
            assert_eq!(guard.bare_dir(), bare_dir.as_path());
            let checked_out =
                fs::read_to_string(guard.path().join("src/lib.rs")).expect("read checked out file");
            assert_eq!(checked_out, "pub fn version() -> u32 { 2 }\n");
        }
        assert!(!wt_dest.exists(), "worktree should be removed on drop");
        assert!(
            bare_dir.join("HEAD").is_file(),
            "persistent bare repo must remain intact after worktree drop"
        );
    }

    #[test]
    fn lock_guard_cleans_up_on_drop_and_reclaims_stale_locks() {
        let tmp = TempTestDir::new("locks");
        let bare_dir = bare_repo_path(&tmp.path, "git.example.test", "org", "service");

        let lock_path = {
            let guard = acquire_repo_lock(&bare_dir).expect("acquire initial lock");
            let path = guard.path().to_path_buf();
            assert!(path.is_file(), "lock file exists while guard is alive");

            let second = acquire_repo_lock_with_timeouts(
                &bare_dir,
                Duration::from_millis(80),
                Duration::from_secs(60),
            );
            let err = second.expect_err("concurrent lock should time out");
            assert_eq!(err.kind(), io::ErrorKind::TimedOut);
            path
        };
        assert!(!lock_path.exists(), "lock file must be removed on drop");

        // Simulate a crashed process leaving behind a stale lock file.
        fs::write(&lock_path, "pid=999999\n").expect("seed stale lock");
        let reclaimed =
            acquire_repo_lock_with_timeouts(&bare_dir, Duration::from_secs(1), Duration::ZERO)
                .expect("stale lock should be reclaimed");
        assert!(reclaimed.path().is_file());
        drop(reclaimed);
        assert!(!lock_path.exists());
    }

    #[test]
    fn sanitizes_paths_resolves_override_and_encodes_base64() {
        let root = Path::new("/tmp/cache");
        let path = bare_repo_path(root, "git.example.test:443", "../owner", "repo.git");
        assert_eq!(
            path,
            PathBuf::from("/tmp/cache/git.example.test_443/.._owner/repo.git")
        );

        let traversal = bare_repo_path(root, "..", ".", "app");
        assert_eq!(traversal, PathBuf::from("/tmp/cache/_/_/app.git"));

        let resolved = resolve_cache_root(Some(root)).expect("override resolves");
        assert_eq!(resolved, root);

        assert_eq!(
            encode_base64(b"x-access-token:abc"),
            "eC1hY2Nlc3MtdG9rZW46YWJj"
        );
        assert_eq!(encode_base64(b"a"), "YQ==");
        assert_eq!(encode_base64(b"ab"), "YWI=");
    }
}
