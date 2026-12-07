//! Minimal stdlib HTTP/1.1 server for local browser review & explore UI.

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use core::net::SocketAddr;
use std::collections::HashMap;
use std::io::{self, BufRead as _, BufReader, Read as _, Write as _};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, RwLock};
use std::thread;

use serde::{Deserialize, Serialize};
use uhdiff_ast_diff::{AstDiffOptions, AstDiffResult};

use super::cli::{self, LanguageProvider};
use super::forge::{self, DraftReviewComment, ForgeReviewSubmission, ReviewEvent};
use super::git_diff;
use super::github;
use super::model::{
    DiffHunk, GhAuthState, PeekResponse, RefsResponse, RepoLineLink, RepoSymbolIndex,
    ReviewPayload, StaticExportData,
};
use super::queue::ReviewQueue;
use super::settings::{self, Settings, UiSettings};

/// Request body accepted by `POST /api/queue/add`.
#[derive(Debug, Deserialize)]
pub(crate) struct QueueAddRequest {
    /// Forge pull request URL or GitHub commit URL.
    pub url: Option<String>,
    /// Local repository path (List 2: Local Diffs).
    pub repo: Option<String>,
    /// Target/base branch ref (e.g. `"origin/main"`, `"main"`, `"HEAD"`).
    pub target: Option<String>,
    /// Optional head branch ref (`None` or empty = working tree).
    pub head: Option<String>,
    /// Optional custom display title.
    pub title: Option<String>,
    /// Optional Markdown description body for local diffs.
    pub body: Option<String>,
    /// Optional ephemeral flag for local diffs.
    pub ephemeral: Option<bool>,
}

/// Request body accepted by `POST /api/forge/post-review`.
#[derive(Debug, Deserialize)]
struct ForgePostReviewRequest {
    /// Canonical pull request URL (defaults to active review's `source.pr_url` if omitted).
    pr_url: Option<String>,
    /// Exact `reviewed_head_sha` commit ID to anchor inline comments to.
    commit_id: String,
    /// Review verdict (`COMMENT`, `APPROVE`, `REQUEST_CHANGES`).
    event: ReviewEvent,
    /// Optional top-level summary body.
    #[serde(default)]
    body: String,
    /// Inline draft comments to submit.
    #[serde(default)]
    comments: Vec<DraftReviewComment>,
}

/// Request body accepted by `POST /api/queue/remove` (and fallback for `POST /api/queue/refresh`).
#[derive(Debug, Deserialize)]
struct QueueIdRequest {
    /// Queue entry identifier.
    id: String,
}

/// JSON response for `GET /api/queue/check?id=...`.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct QueueCheckResponse {
    /// Queue entry identifier.
    pub id: String,
    /// Whether the underlying PR or branch has changed since snapshot.
    pub stale: bool,
    /// Snapshot head SHA stored in the queue.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub snapshot_head_sha: Option<String>,
    /// Current head SHA observed on demand.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub current_head_sha: Option<String>,
    /// Whether merge conflicts currently exist against the target branch.
    pub has_conflict: bool,
    /// Conflicting repo-relative file paths when known.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conflicts: Vec<String>,
}

/// JSON response for `POST /api/queue/add`.
#[derive(Debug, Serialize)]
struct QueueAddResponse {
    /// Added or updated queue entry identifier.
    entry_id: String,
    /// Updated 2-list review queue.
    queue: ReviewQueue,
}

/// JSON response for `POST /api/queue/remove`.
#[derive(Debug, Serialize)]
struct QueueRemoveResponse {
    /// Whether an entry was removed.
    removed: bool,
    /// Updated 2-list review queue.
    queue: ReviewQueue,
}

/// Backend hook enabling multi-review queue endpoints in [`serve_with_queue`].
pub(crate) trait QueueService: Send + Sync {
    /// Loads the current 2-list review queue.
    fn load_queue(&self) -> io::Result<ReviewQueue>;
    /// Adds a forge PR or local diff to the queue and returns `(entry_id, updated_queue)`.
    fn add_entry(&self, req: QueueAddRequest) -> io::Result<(String, ReviewQueue)>;
    /// Removes an entry by `id` and returns `(removed, updated_queue)`.
    fn remove_entry(&self, id: &str) -> io::Result<(bool, ReviewQueue)>;
    /// Runs a single cheap on-demand staleness + conflict check for `id` (no polling).
    fn check_entry(&self, id: &str) -> io::Result<QueueCheckResponse>;
    /// Builds a fresh [`ReviewPayload`] and [`RepoSymbolIndex`] for queued entry `id`.
    fn load_review(&self, id: &str) -> io::Result<(ReviewPayload, RepoSymbolIndex)>;
}

/// Backend hook that opens a different comparison in a running server (`POST /api/compare`).
pub(crate) trait CompareService: Sync {
    /// Builds the review named by `spec` (the words `uh review` accepts: a pull request, a
    /// revision, a range, `--uncommitted`, ...) relative to the repository directory `repo`,
    /// reporting coarse progress through `progress`.
    ///
    /// # Errors
    ///
    /// Returns [`io::ErrorKind::InvalidInput`] when `spec` is ambiguous or names nothing, and
    /// other errors when `git`, `gh` or graph extraction fails.
    fn open_spec(
        &self,
        repo: &Path,
        spec: &str,
        progress: &dyn Fn(&str),
    ) -> io::Result<(ReviewPayload, RepoSymbolIndex)>;
}

/// Request body accepted by `POST /api/compare`.
#[derive(Debug, Deserialize)]
struct CompareRequest {
    /// Repository directory (defaults to the active review's repository, else the server's
    /// working directory).
    repo: Option<String>,
    /// What to compare, in the words `uh review` accepts.
    spec: String,
}

/// JSON response for `GET /api/compare/status`.
#[derive(Debug, Serialize)]
struct CompareStatus {
    /// Whether a comparison is being built right now.
    busy: bool,
    /// What the build is doing, in plain words (empty when idle).
    status: String,
}

/// In-memory cached review payload + symbol index for a queued item.
struct CachedReview {
    /// Full review payload.
    payload: ReviewPayload,
    /// Pre-serialized JSON bytes for fast `GET /api/review?id=...` responses.
    json: Arc<[u8]>,
    /// Symbol index for on-demand links/peeks/AST diffs.
    symbol_index: Arc<RepoSymbolIndex>,
}

/// Cache key for `GET /api/ast-diff`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct AstDiffCacheKey {
    /// Repo-relative head file path.
    file: String,
    /// Repo-relative base file path (equals `file` unless moved across files or renamed).
    old_file: String,
    /// 1-based Base scope start line.
    old_start: u32,
    /// 1-based Base scope end line.
    old_end: u32,
    /// 1-based Head scope start line.
    new_start: u32,
    /// 1-based Head scope end line.
    new_end: u32,
    /// Normalized language identifier.
    lang: String,
}

/// Shared server state (review payload, editable settings, response caches, and symbol index).
struct ServerState {
    /// Pre-rendered HTML document served at `/` (re-rendered when the comparison changes).
    html: RwLock<Arc<str>>,
    /// What the comparison being built by `POST /api/compare` is doing (empty when idle).
    compare_status: RwLock<String>,
    /// Held while `POST /api/compare` builds a comparison, so only one runs at a time.
    compare_lock: Mutex<()>,
    /// Active review payload serialized for `/api/review` and `/api/settings`.
    payload: RwLock<ReviewPayload>,
    /// Cached serialized JSON for `GET /api/review` (invalidated on `POST /api/settings` or review switch).
    review_json_cache: RwLock<Option<Arc<[u8]>>>,
    /// Cached serialized JSON responses for `GET /api/links?file=<rel_path>`.
    links_cache: RwLock<HashMap<String, Arc<[u8]>>>,
    /// Cached serialized JSON responses (or `None` for 404) for `GET /api/peek?id=<symbol_id>`.
    peek_cache: RwLock<HashMap<String, Option<Arc<[u8]>>>>,
    /// Cached serialized JSON responses (or `None` for 404) for `GET /api/refs?id=<symbol_id>`.
    refs_cache: RwLock<HashMap<String, Option<Arc<[u8]>>>>,
    /// Cached serialized JSON responses for `GET /api/ast-diff`.
    ast_diff_cache: RwLock<HashMap<AstDiffCacheKey, Arc<[u8]>>>,
    /// Optional explicit settings file override path.
    settings_path: Option<PathBuf>,
    /// Active index of head-revision symbols and line links for on-demand peeks.
    symbol_index: RwLock<Arc<RepoSymbolIndex>>,
    /// Optional provider mapping language IDs to Tree-sitter grammars for AST diff.
    language_provider: Option<LanguageProvider>,
    /// Optional multi-review queue backend (populated by `uhdiff queue`).
    queue_service: Option<Arc<dyn QueueService>>,
    /// In-memory cache of computed reviews keyed by queue entry `id`.
    cached_reviews: RwLock<HashMap<String, CachedReview>>,
}

/// Partial update body accepted by `POST /api/settings`.
#[derive(Debug, Deserialize)]
struct SettingsUpdate {
    /// Preferred `gh` CLI account login.
    default_gh_account: Option<String>,
    /// UI theme (`"light"` or `"dark"`).
    theme: Option<String>,
    /// Persistent review web UI preferences.
    ui_settings: Option<UiSettings>,
}

/// Starts a blocking HTTP/1.1 server on `127.0.0.1:<port>` after calling `on_ready(addr)`.
#[expect(
    clippy::too_many_arguments,
    reason = "server startup wiring passes optional caches, providers, and readiness callback"
)]
pub(crate) fn serve(
    port: u16,
    html: String,
    payload: ReviewPayload,
    settings_path: Option<PathBuf>,
    symbol_index: Option<RepoSymbolIndex>,
    language_provider: Option<LanguageProvider>,
    compare_service: Option<&dyn CompareService>,
    on_ready: impl FnOnce(SocketAddr) -> io::Result<()>,
) -> io::Result<()> {
    serve_with_queue(
        port,
        html,
        payload,
        settings_path,
        symbol_index,
        language_provider,
        None,
        compare_service,
        on_ready,
    )
}

/// Starts a blocking HTTP/1.1 server with an optional [`QueueService`] backend for multi-review mode.
#[expect(
    clippy::too_many_arguments,
    reason = "server startup wiring passes optional caches, providers, and readiness callback"
)]
pub(crate) fn serve_with_queue(
    port: u16,
    html: String,
    payload: ReviewPayload,
    settings_path: Option<PathBuf>,
    symbol_index: Option<RepoSymbolIndex>,
    language_provider: Option<LanguageProvider>,
    queue_service: Option<Arc<dyn QueueService>>,
    compare_service: Option<&dyn CompareService>,
    on_ready: impl FnOnce(SocketAddr) -> io::Result<()>,
) -> io::Result<()> {
    let listener = TcpListener::bind(("127.0.0.1", port))?;
    let addr = listener.local_addr()?;
    on_ready(addr)?;

    let shared = ServerState {
        html: RwLock::new(Arc::from(html)),
        compare_status: RwLock::new(String::new()),
        compare_lock: Mutex::new(()),
        payload: RwLock::new(payload),
        review_json_cache: RwLock::new(None),
        links_cache: RwLock::new(HashMap::new()),
        peek_cache: RwLock::new(HashMap::new()),
        refs_cache: RwLock::new(HashMap::new()),
        ast_diff_cache: RwLock::new(HashMap::new()),
        settings_path,
        symbol_index: RwLock::new(Arc::new(symbol_index.unwrap_or_default())),
        language_provider,
        queue_service,
        cached_reviews: RwLock::new(HashMap::new()),
    };
    let state = &shared;

    thread::scope(|scope| {
        for stream_res in listener.incoming() {
            let Ok(stream) = stream_res else {
                continue;
            };
            drop(stream.set_nodelay(true));
            drop(scope.spawn(move || {
                drop(handle_connection(stream, state, compare_service));
            }));
        }
    });
    Ok(())
}

/// Parses one HTTP request and writes a `Connection: close` response.
fn handle_connection(
    mut stream: TcpStream,
    state: &ServerState,
    compare_service: Option<&dyn CompareService>,
) -> io::Result<()> {
    let reader_stream = stream.try_clone()?;
    let mut reader = BufReader::new(reader_stream);

    let mut request_line = String::new();
    let read_bytes = reader.read_line(&mut request_line)?;
    if read_bytes == 0 {
        return Ok(());
    }
    let mut req_parts = request_line.split_whitespace();
    let method = req_parts.next().unwrap_or("");
    let raw_target = req_parts.next().unwrap_or("/");
    let (path, query) = raw_target
        .split_once('?')
        .map_or((raw_target, ""), |(req_path, req_query)| {
            (req_path, req_query)
        });

    let mut content_length: usize = 0;
    let mut header_line = String::new();
    loop {
        header_line.clear();
        let line_len = reader.read_line(&mut header_line)?;
        if line_len == 0 || header_line == "\r\n" || header_line == "\n" {
            break;
        }
        if let Some((name, val)) = header_line.split_once(':')
            && name.trim().eq_ignore_ascii_case("content-length")
        {
            content_length = val.trim().parse::<usize>().unwrap_or(0);
        }
    }

    let mut body = vec![0_u8; content_length.min(1024 * 1024)];
    if !body.is_empty() {
        reader.read_exact(&mut body)?;
    }

    match (method, path) {
        ("GET", "/" | "/index.html") => {
            let html = {
                let guard = state
                    .html
                    .read()
                    .map_err(|_poison| io::Error::other("lock poisoned"))?;
                Arc::clone(&guard)
            };
            write_response(
                &mut stream,
                "200 OK",
                "text/html; charset=utf-8",
                html.as_bytes(),
            )
        }
        ("GET", "/api/git/refs") => handle_git_refs_get(&mut stream, state, query),
        ("POST", "/api/compare") => handle_compare_post(&mut stream, state, compare_service, &body),
        ("GET", "/api/compare/status") => handle_compare_status_get(&mut stream, state),
        ("GET", "/api/review") => handle_review_get(&mut stream, state, query),
        ("GET", "/api/queue") => handle_queue_get(&mut stream, state),
        ("POST", "/api/queue/add") => handle_queue_add(&mut stream, state, &body),
        ("POST", "/api/queue/remove") => handle_queue_remove(&mut stream, state, &body),
        ("GET", "/api/queue/check") => handle_queue_check(&mut stream, state, query),
        ("POST", "/api/queue/refresh") => handle_queue_refresh(&mut stream, state, query, &body),
        ("POST", "/api/forge/post-review") => handle_forge_post_review(&mut stream, state, &body),
        ("GET", "/api/settings") => {
            let gh_auth = {
                let guard = state
                    .payload
                    .read()
                    .map_err(|_poison| io::Error::other("lock poisoned"))?;
                guard.gh_auth.clone()
            };
            let json = serde_json::to_vec(&gh_auth).map_err(io::Error::other)?;
            write_response(
                &mut stream,
                "200 OK",
                "application/json; charset=utf-8",
                &json,
            )
        }
        ("POST", "/api/settings") => handle_settings_post(&mut stream, state, &body),
        ("GET", "/api/links") => handle_links_get(&mut stream, state, query),
        ("GET", "/api/peek") => handle_peek_get(&mut stream, state, query),
        ("GET", "/api/refs") => handle_refs_get(&mut stream, state, query),
        ("GET", "/api/ast-diff") => handle_ast_diff_get(&mut stream, state, query),
        ("GET", "/favicon.ico") => write_response(&mut stream, "204 No Content", "text/plain", b""),
        _ => write_response(
            &mut stream,
            "404 Not Found",
            "text/plain; charset=utf-8",
            b"Not Found\n",
        ),
    }
}

/// Activates a loaded review payload and symbol index, clearing per-review derived caches.
fn activate_review(
    state: &ServerState,
    payload: ReviewPayload,
    json: Arc<[u8]>,
    symbol_index: Arc<RepoSymbolIndex>,
) -> io::Result<()> {
    {
        let mut guard = state
            .payload
            .write()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        *guard = payload;
    }
    {
        let mut sym_guard = state
            .symbol_index
            .write()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        *sym_guard = symbol_index;
    }
    if let Ok(mut cache) = state.review_json_cache.write() {
        *cache = Some(json);
    }
    if let Ok(mut cache) = state.links_cache.write() {
        cache.clear();
    }
    if let Ok(mut cache) = state.peek_cache.write() {
        cache.clear();
    }
    if let Ok(mut cache) = state.refs_cache.write() {
        cache.clear();
    }
    if let Ok(mut cache) = state.ast_diff_cache.write() {
        cache.clear();
    }
    Ok(())
}

/// Picks the repository directory for a git request: the `repo` given, else the active
/// review's repository, else the server's working directory.
fn request_repo_dir(state: &ServerState, repo: Option<&str>) -> PathBuf {
    if let Some(given) = repo.map(str::trim).filter(|val| !val.is_empty()) {
        return PathBuf::from(given);
    }
    state
        .payload
        .read()
        .ok()
        .and_then(|guard| guard.source.repo_path.clone())
        .map_or_else(|| PathBuf::from("."), PathBuf::from)
}

/// Serves `GET /api/git/refs[?repo=<dir>]`: branches, tags and recent commits to compare.
fn handle_git_refs_get(stream: &mut TcpStream, state: &ServerState, query: &str) -> io::Result<()> {
    let repo = request_repo_dir(state, query_param(query, "repo").as_deref());
    if !repo.is_dir() {
        return write_json_error(
            stream,
            "400 Bad Request",
            &format!("{} is not a directory", repo.display()),
        );
    }
    match git_diff::list_refs(&repo) {
        Ok(listing) => {
            let json = serde_json::to_vec(&listing).map_err(io::Error::other)?;
            write_response(stream, "200 OK", "application/json; charset=utf-8", &json)
        }
        Err(err) => write_json_error(stream, "400 Bad Request", &err.to_string()),
    }
}

/// Serves `GET /api/compare/status`: whether a comparison is loading and what it is doing.
fn handle_compare_status_get(stream: &mut TcpStream, state: &ServerState) -> io::Result<()> {
    let status = state
        .compare_status
        .read()
        .map_or_else(|_poison| String::new(), |guard| guard.clone());
    let body = CompareStatus {
        busy: !status.is_empty(),
        status,
    };
    let json = serde_json::to_vec(&body).map_err(io::Error::other)?;
    write_response(stream, "200 OK", "application/json; charset=utf-8", &json)
}

/// Records what the comparison being built is doing, for `GET /api/compare/status`.
fn set_compare_status(state: &ServerState, status: &str) {
    if let Ok(mut guard) = state.compare_status.write() {
        status.clone_into(&mut guard);
    }
}

/// Serves `POST /api/compare`: builds another comparison and makes it the active review,
/// without restarting the server.
fn handle_compare_post(
    stream: &mut TcpStream,
    state: &ServerState,
    compare_service: Option<&dyn CompareService>,
    body: &[u8],
) -> io::Result<()> {
    let Some(service) = compare_service else {
        return write_json_error(
            stream,
            "501 Not Implemented",
            "this page cannot open another comparison: start it with `uh review` or `uh queue`",
        );
    };
    let Ok(request) = serde_json::from_slice::<CompareRequest>(body) else {
        return write_json_error(
            stream,
            "400 Bad Request",
            "invalid JSON: expected {\"spec\": \"<what to compare>\", \"repo\": \"<dir>\"}",
        );
    };
    let repo = request_repo_dir(state, request.repo.as_deref());
    if !repo.is_dir() {
        return write_json_error(
            stream,
            "400 Bad Request",
            &format!("{} is not a directory", repo.display()),
        );
    }
    let Ok(_running) = state.compare_lock.try_lock() else {
        return write_json_error(
            stream,
            "409 Conflict",
            "another comparison is still loading; wait for it to finish",
        );
    };

    set_compare_status(state, "Starting");
    let built = service.open_spec(&repo, request.spec.trim(), &|status| {
        set_compare_status(state, status);
    });
    let (mut payload, symbol_index) = match built {
        Ok(loaded) => loaded,
        Err(err) => {
            set_compare_status(state, "");
            let kind = err.kind();
            let status = if kind == io::ErrorKind::InvalidInput {
                "400 Bad Request"
            } else if kind == io::ErrorKind::NotFound {
                "404 Not Found"
            } else {
                "500 Internal Server Error"
            };
            return write_json_error(stream, status, &err.to_string());
        }
    };

    set_compare_status(state, "Preparing the page");
    {
        let guard = state
            .payload
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        payload.ui_settings.clone_from(&guard.ui_settings);
        payload.gh_auth.theme.clone_from(&guard.gh_auth.theme);
    }
    let finished = finish_compare(state, payload, symbol_index);
    set_compare_status(state, "");
    let json = finished?;
    write_response(
        stream,
        "200 OK",
        "application/json; charset=utf-8",
        json.as_ref(),
    )
}

/// Makes `payload` the active review and, outside queue mode, re-renders the page so a
/// reload shows the new comparison. Returns the serialized payload.
fn finish_compare(
    state: &ServerState,
    payload: ReviewPayload,
    symbol_index: RepoSymbolIndex,
) -> io::Result<Arc<[u8]>> {
    let json: Arc<[u8]> = Arc::from(serde_json::to_vec(&payload).map_err(io::Error::other)?);
    if state.queue_service.is_none() {
        let html = cli::render_html(&payload)?;
        let mut guard = state
            .html
            .write()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        *guard = Arc::from(html);
    }
    activate_review(state, payload, Arc::clone(&json), Arc::new(symbol_index))?;
    Ok(json)
}

/// Writes a JSON error response with the given HTTP status line.
fn write_json_error(stream: &mut TcpStream, status: &str, msg: &str) -> io::Result<()> {
    let body = serde_json::json!({ "error": msg });
    let bytes = serde_json::to_vec(&body).map_err(io::Error::other)?;
    write_response(stream, status, "application/json; charset=utf-8", &bytes)
}

/// Serves `GET /api/review` (active payload) or `GET /api/review?id=<queue_id>` (cached multi-review).
fn handle_review_get(stream: &mut TcpStream, state: &ServerState, query: &str) -> io::Result<()> {
    if let Some(entry_id) = query_param(query, "id").filter(|val| !val.is_empty()) {
        return handle_review_by_id(stream, state, &entry_id, false);
    }
    if let Ok(cache) = state.review_json_cache.read()
        && let Some(cached) = cache.as_ref()
    {
        return write_response(
            stream,
            "200 OK",
            "application/json; charset=utf-8",
            cached.as_ref(),
        );
    }
    let json: Arc<[u8]> = {
        let guard = state
            .payload
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        Arc::from(serde_json::to_vec(&*guard).map_err(io::Error::other)?)
    };
    if let Ok(mut cache) = state.review_json_cache.write() {
        *cache = Some(Arc::clone(&json));
    }
    write_response(
        stream,
        "200 OK",
        "application/json; charset=utf-8",
        json.as_ref(),
    )
}

/// Loads (or refreshes) a queued review by `entry_id`, caching it in memory and activating it.
fn handle_review_by_id(
    stream: &mut TcpStream,
    state: &ServerState,
    entry_id: &str,
    force_refresh: bool,
) -> io::Result<()> {
    let Some(queue_svc) = state.queue_service.as_ref() else {
        return write_json_error(
            stream,
            "501 Not Implemented",
            "review queue is only available under `uhdiff queue`",
        );
    };

    if !force_refresh
        && let Ok(cache) = state.cached_reviews.read()
        && let Some(hit) = cache.get(entry_id)
    {
        let payload = hit.payload.clone();
        let json = Arc::clone(&hit.json);
        let sym = Arc::clone(&hit.symbol_index);
        drop(cache);
        activate_review(state, payload, Arc::clone(&json), sym)?;
        return write_response(
            stream,
            "200 OK",
            "application/json; charset=utf-8",
            json.as_ref(),
        );
    }

    let (payload, symbol_index) = match queue_svc.load_review(entry_id) {
        Ok(loaded) => loaded,
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            return write_json_error(stream, "404 Not Found", &err.to_string());
        }
        Err(err) => {
            return write_json_error(stream, "500 Internal Server Error", &err.to_string());
        }
    };
    let json: Arc<[u8]> = Arc::from(serde_json::to_vec(&payload).map_err(io::Error::other)?);
    let sym_arc = Arc::new(symbol_index);
    if let Ok(mut cache) = state.cached_reviews.write() {
        drop(cache.insert(
            entry_id.to_owned(),
            CachedReview {
                payload: payload.clone(),
                json: Arc::clone(&json),
                symbol_index: Arc::clone(&sym_arc),
            },
        ));
    }
    activate_review(state, payload, Arc::clone(&json), sym_arc)?;
    write_response(
        stream,
        "200 OK",
        "application/json; charset=utf-8",
        json.as_ref(),
    )
}

/// Serves `GET /api/queue`.
fn handle_queue_get(stream: &mut TcpStream, state: &ServerState) -> io::Result<()> {
    let Some(queue_svc) = state.queue_service.as_ref() else {
        return write_json_error(
            stream,
            "501 Not Implemented",
            "review queue is only available under `uhdiff queue`",
        );
    };
    let queue = match queue_svc.load_queue() {
        Ok(loaded) => loaded,
        Err(err) => {
            return write_json_error(stream, "500 Internal Server Error", &err.to_string());
        }
    };
    let json = serde_json::to_vec(&queue).map_err(io::Error::other)?;
    write_response(stream, "200 OK", "application/json; charset=utf-8", &json)
}

/// Serves `POST /api/queue/add`.
fn handle_queue_add(stream: &mut TcpStream, state: &ServerState, body: &[u8]) -> io::Result<()> {
    let Some(queue_svc) = state.queue_service.as_ref() else {
        return write_json_error(
            stream,
            "501 Not Implemented",
            "review queue is only available under `uhdiff queue`",
        );
    };
    let Ok(req) = serde_json::from_slice::<QueueAddRequest>(body) else {
        return write_json_error(stream, "400 Bad Request", "invalid JSON request body");
    };
    let (entry_id, queue) = match queue_svc.add_entry(req) {
        Ok(res) => res,
        Err(err) if err.kind() == io::ErrorKind::InvalidInput => {
            return write_json_error(stream, "400 Bad Request", &err.to_string());
        }
        Err(err) => {
            return write_json_error(stream, "500 Internal Server Error", &err.to_string());
        }
    };
    if let Ok(mut cache) = state.cached_reviews.write() {
        drop(cache.remove(&entry_id));
    }
    let resp = QueueAddResponse { entry_id, queue };
    let json = serde_json::to_vec(&resp).map_err(io::Error::other)?;
    write_response(stream, "200 OK", "application/json; charset=utf-8", &json)
}

/// Serves `POST /api/queue/remove`.
fn handle_queue_remove(stream: &mut TcpStream, state: &ServerState, body: &[u8]) -> io::Result<()> {
    let Some(queue_svc) = state.queue_service.as_ref() else {
        return write_json_error(
            stream,
            "501 Not Implemented",
            "review queue is only available under `uhdiff queue`",
        );
    };
    let Ok(req) = serde_json::from_slice::<QueueIdRequest>(body) else {
        return write_json_error(stream, "400 Bad Request", "invalid JSON request body");
    };
    if req.id.trim().is_empty() {
        return write_json_error(stream, "400 Bad Request", "missing id");
    }
    let (removed, queue) = match queue_svc.remove_entry(&req.id) {
        Ok(res) => res,
        Err(err) => {
            return write_json_error(stream, "500 Internal Server Error", &err.to_string());
        }
    };
    if let Ok(mut cache) = state.cached_reviews.write() {
        drop(cache.remove(&req.id));
    }
    let resp = QueueRemoveResponse { removed, queue };
    let json = serde_json::to_vec(&resp).map_err(io::Error::other)?;
    write_response(stream, "200 OK", "application/json; charset=utf-8", &json)
}

/// Serves `GET /api/queue/check?id=...` (cheap on-demand staleness check, no polling).
fn handle_queue_check(stream: &mut TcpStream, state: &ServerState, query: &str) -> io::Result<()> {
    let Some(queue_svc) = state.queue_service.as_ref() else {
        return write_json_error(
            stream,
            "501 Not Implemented",
            "review queue is only available under `uhdiff queue`",
        );
    };
    let Some(entry_id) = query_param(query, "id").filter(|val| !val.is_empty()) else {
        return write_json_error(stream, "400 Bad Request", "missing id parameter");
    };
    let check = match queue_svc.check_entry(&entry_id) {
        Ok(res) => res,
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            return write_json_error(stream, "404 Not Found", &err.to_string());
        }
        Err(err) => {
            return write_json_error(stream, "500 Internal Server Error", &err.to_string());
        }
    };
    let json = serde_json::to_vec(&check).map_err(io::Error::other)?;
    write_response(stream, "200 OK", "application/json; charset=utf-8", &json)
}

/// Serves `POST /api/queue/refresh?id=...` (manual refresh on user click).
fn handle_queue_refresh(
    stream: &mut TcpStream,
    state: &ServerState,
    query: &str,
    body: &[u8],
) -> io::Result<()> {
    let entry_id = query_param(query, "id")
        .filter(|val| !val.is_empty())
        .or_else(|| {
            serde_json::from_slice::<QueueIdRequest>(body)
                .ok()
                .map(|req| req.id)
                .filter(|val| !val.is_empty())
        });
    let Some(id) = entry_id else {
        return write_json_error(stream, "400 Bad Request", "missing id parameter");
    };
    handle_review_by_id(stream, state, &id, true)
}

/// Serves `POST /api/forge/post-review`, delegating to [`forge::CodeForge::post_review`] with
/// explicit `commit_id` (`reviewed_head_sha`) anchoring.
fn handle_forge_post_review(
    stream: &mut TcpStream,
    state: &ServerState,
    body: &[u8],
) -> io::Result<()> {
    let Ok(req) = serde_json::from_slice::<ForgePostReviewRequest>(body) else {
        return write_json_error(stream, "400 Bad Request", "invalid JSON request body");
    };
    let (active_pr_url, used_account, default_account) = {
        let guard = state
            .payload
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        (
            guard.source.pr_url.clone(),
            guard.gh_auth.used_account.clone(),
            guard.gh_auth.default_account.clone(),
        )
    };
    let pr_url = req
        .pr_url
        .as_deref()
        .map(str::trim)
        .filter(|val| !val.is_empty())
        .map(str::to_owned)
        .or(active_pr_url);
    let Some(raw_url) = pr_url else {
        return write_json_error(
            stream,
            "400 Bad Request",
            "missing pull request URL for forge review submission",
        );
    };
    let Some(coord) = forge::parse_any_pr_url(&raw_url) else {
        return write_json_error(
            stream,
            "400 Bad Request",
            &format!("unsupported pull request URL: {raw_url}"),
        );
    };
    let gh_auth = github::detect_gh_auth(
        Some(&coord.host),
        default_account.as_deref(),
        used_account.as_deref(),
        None,
        state.settings_path.as_deref(),
    );
    let account = github::select_gh_account(
        used_account.as_deref(),
        default_account.as_deref(),
        gh_auth.active_account.as_deref(),
        &gh_auth.accounts,
    )
    .map(str::to_owned);
    let submission = ForgeReviewSubmission {
        commit_id: req.commit_id,
        event: req.event,
        body: req.body,
        comments: req.comments,
    };
    let forge_impl = forge::forge_for_kind(coord.forge);
    match forge_impl.post_review(&coord, &submission, account.as_deref()) {
        Ok(result) => {
            let json = serde_json::to_vec(&result).map_err(io::Error::other)?;
            write_response(stream, "200 OK", "application/json; charset=utf-8", &json)
        }
        Err(err) => write_json_error(stream, "502 Bad Gateway", &err.to_string()),
    }
}

/// Persists updated `default_gh_account` / `theme` from `POST /api/settings` to disk and memory.
fn handle_settings_post(
    stream: &mut TcpStream,
    state: &ServerState,
    body: &[u8],
) -> io::Result<()> {
    let Ok(update) = serde_json::from_slice::<SettingsUpdate>(body) else {
        return write_response(
            stream,
            "400 Bad Request",
            "application/json; charset=utf-8",
            br#"{"error":"invalid JSON"}"#,
        );
    };

    let resolved = settings::resolve_settings_path(state.settings_path.as_deref())?;
    let mut current = settings::load_settings(&resolved).unwrap_or_else(|_err| Settings::default());
    if let Some(account) = update.default_gh_account {
        current.default_gh_account = if account.is_empty() {
            None
        } else {
            Some(account)
        };
    }
    if let Some(theme) = update.theme {
        current.theme = if theme.is_empty() { None } else { Some(theme) };
    }
    if let Some(ui_update) = update.ui_settings {
        current.ui.merge_from(ui_update);
    }
    settings::save_settings(&resolved, &current)?;

    let updated_auth: GhAuthState = {
        let mut guard = state
            .payload
            .write()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        guard
            .gh_auth
            .default_account
            .clone_from(&current.default_gh_account);
        guard.gh_auth.theme.clone_from(&current.theme);
        guard.ui_settings.clone_from(&current.ui);
        guard.gh_auth.clone()
    };
    if let Ok(mut cache) = state.review_json_cache.write() {
        *cache = None;
    }
    let json = serde_json::to_vec(&updated_auth).map_err(io::Error::other)?;
    write_response(stream, "200 OK", "application/json; charset=utf-8", &json)
}

/// Serves `GET /api/links?file=<url-encoded rel_path>` with thread-safe response caching.
fn handle_links_get(stream: &mut TcpStream, state: &ServerState, query: &str) -> io::Result<()> {
    let Some(file) = query_param(query, "file").filter(|val| !val.is_empty()) else {
        return write_response(
            stream,
            "400 Bad Request",
            "application/json; charset=utf-8",
            br#"{"error":"missing file parameter"}"#,
        );
    };
    if let Ok(cache) = state.links_cache.read()
        && let Some(cached) = cache.get(&file)
    {
        return write_response(
            stream,
            "200 OK",
            "application/json; charset=utf-8",
            cached.as_ref(),
        );
    }
    let response = {
        let sym_guard = state
            .symbol_index
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        sym_guard.links_for_file(&file)
    };
    let json: Arc<[u8]> = Arc::from(serde_json::to_vec(&response).map_err(io::Error::other)?);
    if let Ok(mut cache) = state.links_cache.write() {
        drop(cache.insert(file, Arc::clone(&json)));
    }
    write_response(
        stream,
        "200 OK",
        "application/json; charset=utf-8",
        json.as_ref(),
    )
}

/// Serves `GET /api/peek?id=<url-encoded symbol_id>` with thread-safe response caching.
fn handle_peek_get(stream: &mut TcpStream, state: &ServerState, query: &str) -> io::Result<()> {
    let Some(symbol_id) = query_param(query, "id").filter(|val| !val.is_empty()) else {
        return write_response(
            stream,
            "400 Bad Request",
            "application/json; charset=utf-8",
            br#"{"error":"missing id parameter"}"#,
        );
    };
    if let Ok(cache) = state.peek_cache.read()
        && let Some(cached) = cache.get(&symbol_id)
    {
        return match cached {
            Some(bytes) => write_response(
                stream,
                "200 OK",
                "application/json; charset=utf-8",
                bytes.as_ref(),
            ),
            None => write_response(
                stream,
                "404 Not Found",
                "application/json; charset=utf-8",
                br#"{"error":"symbol not found"}"#,
            ),
        };
    }
    let peek_opt = {
        let sym_guard = state
            .symbol_index
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        sym_guard.peek_symbol(&symbol_id)
    };
    let Some(response) = peek_opt else {
        if let Ok(mut cache) = state.peek_cache.write() {
            drop(cache.insert(symbol_id, None));
        }
        return write_response(
            stream,
            "404 Not Found",
            "application/json; charset=utf-8",
            br#"{"error":"symbol not found"}"#,
        );
    };
    let json: Arc<[u8]> = Arc::from(serde_json::to_vec(&response).map_err(io::Error::other)?);
    if let Ok(mut cache) = state.peek_cache.write() {
        drop(cache.insert(symbol_id, Some(Arc::clone(&json))));
    }
    write_response(
        stream,
        "200 OK",
        "application/json; charset=utf-8",
        json.as_ref(),
    )
}

/// Serves `GET /api/refs?id=<url-encoded symbol_id>` with thread-safe response caching.
fn handle_refs_get(stream: &mut TcpStream, state: &ServerState, query: &str) -> io::Result<()> {
    let Some(symbol_id) = query_param(query, "id").filter(|val| !val.is_empty()) else {
        return write_response(
            stream,
            "400 Bad Request",
            "application/json; charset=utf-8",
            br#"{"error":"missing id parameter"}"#,
        );
    };
    if let Ok(cache) = state.refs_cache.read()
        && let Some(cached) = cache.get(&symbol_id)
    {
        return match cached {
            Some(bytes) => write_response(
                stream,
                "200 OK",
                "application/json; charset=utf-8",
                bytes.as_ref(),
            ),
            None => write_response(
                stream,
                "404 Not Found",
                "application/json; charset=utf-8",
                br#"{"error":"symbol not found"}"#,
            ),
        };
    }
    let refs_opt = {
        let sym_guard = state
            .symbol_index
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        sym_guard.peek_references(&symbol_id)
    };
    let Some(response) = refs_opt else {
        if let Ok(mut cache) = state.refs_cache.write() {
            drop(cache.insert(symbol_id, None));
        }
        return write_response(
            stream,
            "404 Not Found",
            "application/json; charset=utf-8",
            br#"{"error":"symbol not found"}"#,
        );
    };
    let json: Arc<[u8]> = Arc::from(serde_json::to_vec(&response).map_err(io::Error::other)?);
    if let Ok(mut cache) = state.refs_cache.write() {
        drop(cache.insert(symbol_id, Some(Arc::clone(&json))));
    }
    write_response(
        stream,
        "200 OK",
        "application/json; charset=utf-8",
        json.as_ref(),
    )
}

/// Serves `GET /api/ast-diff` with lazy structural AST diff computation and thread-safe caching.
///
/// Accepts either `symbol_id=<id>` or explicit `file`, `old_start`, `old_end`, `new_start`,
/// `new_end`, and optional `lang`.
fn handle_ast_diff_get(stream: &mut TcpStream, state: &ServerState, query: &str) -> io::Result<()> {
    let Some(req) = resolve_ast_diff_request(state, query)? else {
        return write_response(
            stream,
            "400 Bad Request",
            "application/json; charset=utf-8",
            br#"{"error":"missing file or line range parameters"}"#,
        );
    };

    if let Ok(cache) = state.ast_diff_cache.read()
        && let Some(cached) = cache.get(&req)
    {
        return write_response(
            stream,
            "200 OK",
            "application/json; charset=utf-8",
            cached.as_ref(),
        );
    }

    let result = compute_ast_diff(state, &req)?;
    let json: Arc<[u8]> = Arc::from(serde_json::to_vec(&result).map_err(io::Error::other)?);
    if let Ok(mut cache) = state.ast_diff_cache.write() {
        drop(cache.insert(req, Arc::clone(&json)));
    }
    write_response(
        stream,
        "200 OK",
        "application/json; charset=utf-8",
        json.as_ref(),
    )
}

/// Resolves query parameters for `GET /api/ast-diff` into a normalized [`AstDiffCacheKey`].
fn resolve_ast_diff_request(
    state: &ServerState,
    query: &str,
) -> io::Result<Option<AstDiffCacheKey>> {
    if let Some(symbol_id) = query_param(query, "symbol_id").filter(|val| !val.is_empty()) {
        let guard = state
            .payload
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        let found = guard
            .functions_dag
            .nodes
            .iter()
            .chain(guard.types_dag.nodes.iter())
            .find(|node| node.id == symbol_id)
            .map(|node| {
                let old_file = node.old_file.clone().unwrap_or_else(|| node.file.clone());
                let old_start = node.old_start_line.unwrap_or(node.start_line);
                let old_end = node.old_end_line.unwrap_or(node.end_line);
                (
                    node.file.clone(),
                    old_file,
                    old_start,
                    old_end,
                    node.start_line,
                    node.end_line,
                    node.language.clone(),
                )
            });
        drop(guard);
        let Some((file, old_file, old_start, old_end, new_start, new_end, lang)) = found else {
            return Ok(None);
        };
        if old_start == 0 || old_end < old_start || new_start == 0 || new_end < new_start {
            return Ok(None);
        }
        return Ok(Some(AstDiffCacheKey {
            file,
            old_file,
            old_start,
            old_end,
            new_start,
            new_end,
            lang,
        }));
    }

    let Some(file) = query_param(query, "file").filter(|val| !val.is_empty()) else {
        return Ok(None);
    };
    let old_file = query_param(query, "old_file")
        .filter(|val| !val.is_empty())
        .unwrap_or_else(|| file.clone());
    let Some(old_start) = query_param(query, "old_start").and_then(|val| val.parse::<u32>().ok())
    else {
        return Ok(None);
    };
    let Some(old_end) = query_param(query, "old_end").and_then(|val| val.parse::<u32>().ok())
    else {
        return Ok(None);
    };
    let Some(new_start) = query_param(query, "new_start").and_then(|val| val.parse::<u32>().ok())
    else {
        return Ok(None);
    };
    let Some(new_end) = query_param(query, "new_end").and_then(|val| val.parse::<u32>().ok())
    else {
        return Ok(None);
    };
    if old_start == 0 || old_end < old_start || new_start == 0 || new_end < new_start {
        return Ok(None);
    }

    let lang = if let Some(explicit) = query_param(query, "lang").filter(|val| !val.is_empty()) {
        explicit
    } else {
        let guard = state
            .payload
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        let found_lang = guard
            .files
            .iter()
            .find(|entry| entry.path == file)
            .map_or_default(|entry| entry.language.clone());
        drop(guard);
        found_lang
    };

    Ok(Some(AstDiffCacheKey {
        file,
        old_file,
        old_start,
        old_end,
        new_start,
        new_end,
        lang,
    }))
}

/// Precomputes all clickable links, remote symbol peeks, and scoped AST diffs for a
/// self-contained `--dump-html` export so the static UI never needs to call `/api/*`.
pub(crate) fn build_static_export_data(
    payload: &ReviewPayload,
    symbol_index: Option<&RepoSymbolIndex>,
    language_provider: Option<&LanguageProvider>,
) -> StaticExportData {
    let (links, peeks, refs) = symbol_index.map_or_else(
        || (BTreeMap::new(), BTreeMap::new(), BTreeMap::new()),
        |sym_idx| collect_static_links_and_peeks(payload, sym_idx),
    );
    let ast_diffs = language_provider.map_or_else(BTreeMap::new, |provider| {
        collect_static_ast_diffs(payload, symbol_index, provider)
    });

    StaticExportData {
        links,
        peeks,
        refs,
        ast_diffs,
    }
}

/// Precomputed `/api/links`, `/api/peek`, and `/api/refs` maps for static HTML exports.
type StaticLinksPeeksRefs = (
    BTreeMap<String, Vec<RepoLineLink>>,
    BTreeMap<String, PeekResponse>,
    BTreeMap<String, RefsResponse>,
);

/// Collects precomputed `/api/links`, `/api/peek`, and `/api/refs` maps for all touched files and
/// visible/remote symbols.
fn collect_static_links_and_peeks(
    payload: &ReviewPayload,
    sym_idx: &RepoSymbolIndex,
) -> StaticLinksPeeksRefs {
    let mut links: BTreeMap<String, Vec<RepoLineLink>> = BTreeMap::new();
    let mut peeks: BTreeMap<String, PeekResponse> = BTreeMap::new();
    let mut refs: BTreeMap<String, RefsResponse> = BTreeMap::new();

    let mut files: BTreeSet<&str> = BTreeSet::new();
    for file in &payload.files {
        let _: bool = files.insert(file.path.as_str());
    }
    for node in payload
        .functions_dag
        .nodes
        .iter()
        .chain(payload.types_dag.nodes.iter())
    {
        if !node.file.is_empty() {
            let _: bool = files.insert(node.file.as_str());
        }
    }

    let existing_flow: BTreeSet<&str> = payload
        .functions_dag
        .nodes
        .iter()
        .map(|node| node.id.as_str())
        .collect();
    let existing_types: BTreeSet<&str> = payload
        .types_dag
        .nodes
        .iter()
        .map(|node| node.id.as_str())
        .collect();

    let mut remote_ids: BTreeSet<String> = BTreeSet::new();
    for file_path in files {
        let resp = sym_idx.links_for_file(file_path);
        if !resp.links.is_empty() {
            for link in &resp.links {
                let in_dag = if link.lens == "structure" {
                    existing_types.contains(link.target_id.as_str())
                } else {
                    existing_flow.contains(link.target_id.as_str())
                };
                if !in_dag {
                    let _: bool = remote_ids.insert(link.target_id.clone());
                }
            }
            drop(links.insert(file_path.to_owned(), resp.links));
        }
    }
    for edge in payload
        .functions_dag
        .edges
        .iter()
        .chain(payload.types_dag.edges.iter())
    {
        if !existing_flow.contains(edge.to.as_str()) && !existing_types.contains(edge.to.as_str()) {
            let _: bool = remote_ids.insert(edge.to.clone());
        }
    }
    for sym_id in &remote_ids {
        if let Some(peek) = sym_idx.peek_symbol(sym_id) {
            drop(peeks.insert(sym_id.clone(), peek));
        }
    }
    let mut ref_targets: BTreeSet<&str> = BTreeSet::new();
    for id in existing_flow
        .iter()
        .chain(existing_types.iter())
        .copied()
        .chain(remote_ids.iter().map(String::as_str))
    {
        let _: bool = ref_targets.insert(id);
    }
    for sym_id in ref_targets {
        if let Some(ref_resp) = sym_idx.peek_references(sym_id) {
            drop(refs.insert(sym_id.to_owned(), ref_resp));
        }
    }
    (links, peeks, refs)
}

/// Precomputes scoped AST diffs for every modified/moved node in the diff DAGs.
fn collect_static_ast_diffs(
    payload: &ReviewPayload,
    symbol_index: Option<&RepoSymbolIndex>,
    provider: &LanguageProvider,
) -> BTreeMap<String, AstDiffResult> {
    let mut ast_diffs: BTreeMap<String, AstDiffResult> = BTreeMap::new();
    let empty_index = RepoSymbolIndex::default();
    let sym_ref = symbol_index.unwrap_or(&empty_index);
    for node in payload
        .functions_dag
        .nodes
        .iter()
        .chain(payload.types_dag.nodes.iter())
    {
        if node.file.is_empty() || matches!(node.status.as_str(), "added" | "removed" | "unchanged")
        {
            continue;
        }
        let old_start = node.old_start_line.unwrap_or(node.start_line);
        let old_end = node.old_end_line.unwrap_or(node.end_line);
        let new_start = node.start_line;
        let new_end = node.end_line;
        if old_start == 0 || old_end < old_start || new_start == 0 || new_end < new_start {
            continue;
        }
        let old_file = node.old_file.as_deref().unwrap_or(node.file.as_str());
        let lang = node.language.as_str();
        let key = format!(
            "{}|{old_file}|{old_start}:{old_end}|{new_start}:{new_end}|{lang}",
            node.file
        );
        if ast_diffs.contains_key(&key) {
            continue;
        }
        let Some(ts_lang) = provider(lang) else {
            continue;
        };
        let Some(head_all) = resolve_head_lines(payload, sym_ref, &node.file) else {
            continue;
        };
        let base_head_hint = (old_file == node.file).then_some(head_all.as_slice());
        let Some(base_all) = resolve_base_lines(payload, sym_ref, old_file, base_head_hint) else {
            continue;
        };
        let base_slice = slice_line_range(&base_all, old_start, old_end);
        let head_slice = slice_line_range(&head_all, new_start, new_end);
        if base_slice.is_empty() && head_slice.is_empty() {
            continue;
        }
        let opts = AstDiffOptions::with_line_offsets(old_start, new_start);
        let result = uhdiff_ast_diff::diff_scope(&base_slice, &head_slice, &ts_lang, opts);
        drop(ast_diffs.insert(key, result));
    }
    ast_diffs
}

/// Computes the scoped structural AST diff for `req` using `seated-tree` via `uhdiff-ast-diff`.
fn compute_ast_diff(state: &ServerState, req: &AstDiffCacheKey) -> io::Result<AstDiffResult> {
    let Some(provider) = state.language_provider.as_ref() else {
        return Ok(AstDiffResult::fallback("unsupported_language", 0));
    };
    let Some(ts_lang) = provider(req.lang.as_str()) else {
        return Ok(AstDiffResult::fallback("unsupported_language", 0));
    };

    let (base_lines, head_lines) = {
        let guard = state
            .payload
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        let sym_guard = state
            .symbol_index
            .read()
            .map_err(|_poison| io::Error::other("lock poisoned"))?;
        let head = resolve_head_lines(&guard, &sym_guard, &req.file);
        let base_head_hint = if req.old_file == req.file {
            head.as_deref()
        } else {
            None
        };
        let base = resolve_base_lines(&guard, &sym_guard, &req.old_file, base_head_hint);
        drop(sym_guard);
        drop(guard);
        (base, head)
    };

    let (Some(base_all), Some(head_all)) = (base_lines, head_lines) else {
        return Ok(AstDiffResult::fallback("source_unavailable", 0));
    };
    let base_slice = slice_line_range(&base_all, req.old_start, req.old_end);
    let head_slice = slice_line_range(&head_all, req.new_start, req.new_end);
    if base_slice.is_empty() && head_slice.is_empty() {
        return Ok(AstDiffResult::fallback("empty_scope", 0));
    }

    let opts = AstDiffOptions::with_line_offsets(req.old_start, req.new_start);
    Ok(uhdiff_ast_diff::diff_scope(
        &base_slice,
        &head_slice,
        &ts_lang,
        opts,
    ))
}

/// Resolves full Head-side source lines for `file`.
fn resolve_head_lines(
    payload: &ReviewPayload,
    symbol_index: &RepoSymbolIndex,
    file: &str,
) -> Option<Vec<String>> {
    if let Some(entry) = payload.files.iter().find(|entry| entry.path == file)
        && let Some(lines) = entry.new_lines.as_ref()
    {
        return Some(lines.clone());
    }
    if let Some(lines) = payload.source_cache.get(file) {
        return Some(lines.clone());
    }
    symbol_index
        .read_file_text_arc(file)
        .map(|text| text.lines().map(str::to_owned).collect())
}

/// Resolves full Base-side source lines for `file` from cache, hunk reconstruction, or `git show`.
fn resolve_base_lines(
    payload: &ReviewPayload,
    symbol_index: &RepoSymbolIndex,
    file: &str,
    head_lines: Option<&[String]>,
) -> Option<Vec<String>> {
    let file_entry = payload.files.iter().find(|entry| entry.path == file);
    let base_path = file_entry
        .and_then(|entry| entry.old_path.as_deref())
        .unwrap_or(file);

    if let Some(lines) = payload.base_source_cache.get(base_path) {
        return Some(lines.clone());
    }
    if let (Some(entry), Some(head)) = (file_entry, head_lines)
        && !entry.hunks.is_empty()
    {
        return Some(reconstruct_base_lines(head, &entry.hunks));
    }
    if let (Some(root), Some(base_ref)) = (
        symbol_index.repo_root.as_deref(),
        payload.source.base_ref.as_deref(),
    ) && !base_ref.is_empty()
        && base_ref != "patch"
    {
        let spec = format!("{base_ref}:{base_path}");
        if let Ok(out) = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["show", &spec])
            .output()
            && out.status.success()
        {
            let text = String::from_utf8_lossy(&out.stdout);
            return Some(text.lines().map(str::to_owned).collect());
        }
    }
    None
}

/// Deterministically reconstructs Base-side file lines from Head-side lines and unified diff hunks.
fn reconstruct_base_lines(head_lines: &[String], hunks: &[DiffHunk]) -> Vec<String> {
    let mut base = Vec::with_capacity(head_lines.len());
    let mut head_cursor: usize = 0;

    for hunk in hunks {
        let target_head_idx = if hunk.new_count == 0 {
            usize::try_from(hunk.new_start).unwrap_or(0)
        } else {
            usize::try_from(hunk.new_start.saturating_sub(1)).unwrap_or(0)
        };
        if target_head_idx > head_cursor {
            let copy_end = target_head_idx.min(head_lines.len());
            if let Some(unchanged) = head_lines.get(head_cursor..copy_end) {
                base.extend(unchanged.iter().cloned());
            }
            head_cursor = copy_end;
        }
        for line in &hunk.lines {
            match line.kind.as_str() {
                "context" => {
                    base.push(line.text.clone());
                    head_cursor = head_cursor.saturating_add(1);
                }
                "del" => {
                    base.push(line.text.clone());
                }
                "add" => {
                    head_cursor = head_cursor.saturating_add(1);
                }
                _ => {}
            }
        }
    }

    if let Some(tail) = head_lines.get(head_cursor..) {
        base.extend(tail.iter().cloned());
    }
    base
}

/// Joins 1-based inclusive `[start_line..=end_line]` from `lines` with `"\n"`.
fn slice_line_range(lines: &[String], start_line: u32, end_line: u32) -> String {
    if lines.is_empty() || start_line == 0 || end_line < start_line {
        return String::new();
    }
    let start_idx = usize::try_from(start_line.saturating_sub(1))
        .unwrap_or(0)
        .min(lines.len());
    let end_idx = usize::try_from(end_line)
        .unwrap_or(lines.len())
        .min(lines.len());
    let Some(slice) = lines.get(start_idx..end_idx) else {
        return String::new();
    };
    slice.join("\n")
}

/// Extracts and percent-decodes a single query string parameter by `key`.
fn query_param(query: &str, key: &str) -> Option<String> {
    for pair in query.split('&') {
        if pair.is_empty() {
            continue;
        }
        let (raw_key, raw_val) = pair.split_once('=').unwrap_or((pair, ""));
        if percent_decode(raw_key).as_deref() == Some(key) {
            return percent_decode(raw_val);
        }
    }
    None
}

/// Decodes a URL-encoded query component (`%XX` hex escapes and `+` spaces) into UTF-8.
fn percent_decode(input: &str) -> Option<String> {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut idx = 0_usize;
    while let Some(&byte) = bytes.get(idx) {
        if byte == b'%' {
            let hi = hex_nibble(*bytes.get(idx.saturating_add(1))?)?;
            let lo = hex_nibble(*bytes.get(idx.saturating_add(2))?)?;
            out.push(hi.saturating_mul(16_u8) | lo);
            idx = idx.saturating_add(3);
        } else if byte == b'+' {
            out.push(b' ');
            idx = idx.saturating_add(1);
        } else {
            out.push(byte);
            idx = idx.saturating_add(1);
        }
    }
    String::from_utf8(out).ok()
}

/// Converts an ASCII hex digit into its `0..=15` value.
const fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => Some(byte.saturating_sub(b'0')),
        b'a'..=b'f' => Some(byte.saturating_sub(b'a').saturating_add(10_u8)),
        b'A'..=b'F' => Some(byte.saturating_sub(b'A').saturating_add(10_u8)),
        _ => None,
    }
}

/// Writes one `Connection: close` HTTP/1.1 response.
fn write_response(
    stream: &mut TcpStream,
    status: &str,
    content_type: &str,
    body: &[u8],
) -> io::Result<()> {
    let header = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n\r\n",
        body.len()
    );
    stream.write_all(header.as_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use std::io::{self, Read as _, Write as _};
    use std::net::TcpStream;
    use std::path::{Path, PathBuf};
    use std::process::{self, Command};
    use std::sync::mpsc;
    use std::thread;
    use std::{env, fs};

    use serde_json::Value;

    use super::{CompareService, percent_decode, query_param, serve};
    use crate::cli::render_html;
    use crate::model::{
        GhAuthState, LayerDag, REVIEW_SCHEMA_VERSION, RepoLineLink, RepoReference, RepoSymbol,
        RepoSymbolIndex, ReviewPayload, ReviewSource,
    };

    #[test]
    fn percent_decode_and_query_param_handle_encoded_paths() {
        assert_eq!(
            percent_decode("src%2Flib.rs%3A%3Afoo"),
            Some("src/lib.rs::foo".to_owned())
        );
        assert_eq!(
            query_param("a=1&file=src%2Fapp.rs&b=2", "file"),
            Some("src/app.rs".to_owned())
        );
        assert_eq!(query_param("a=1", "missing"), None);
    }

    #[test]
    #[expect(clippy::too_many_lines, reason = "end-to-end HTTP server fixture")]
    fn server_serves_links_and_peek_endpoints() {
        let mut index = RepoSymbolIndex::default();
        drop(index.file_contents.insert(
            "src/util.rs".to_owned(),
            "pub struct Helper {\n    pub n: i32,\n}\n\npub fn compute(h: &Helper) -> i32 {\n    h.n + 1\n}\n"
                .to_owned(),
        ));
        let sym_id = "src/util.rs::compute".to_owned();
        drop(index.symbols.insert(
            sym_id.clone(),
            RepoSymbol {
                id: sym_id.clone(),
                name: "compute".to_owned(),
                qualified_name: "src/util.rs::compute".to_owned(),
                kind: "callable".to_owned(),
                lens: "flow".to_owned(),
                file: "src/util.rs".to_owned(),
                start_line: 5,
                end_line: 7,
            },
        ));
        drop(index.links_by_file.insert(
            "src/main.rs".to_owned(),
            vec![RepoLineLink {
                line: 2,
                token: "compute".to_owned(),
                target_id: sym_id.clone(),
                lens: "flow".to_owned(),
                kind: "callable".to_owned(),
                qualified_name: "src/util.rs::compute".to_owned(),
                file: "src/util.rs".to_owned(),
                start_line: 5,
                end_line: 7,
            }],
        ));
        drop(index.refs_by_target.insert(
            sym_id,
            vec![RepoReference {
                from_id: "src/main.rs::run".to_owned(),
                from_name: "run".to_owned(),
                from_qualified_name: "src/main.rs::run".to_owned(),
                lens: "flow".to_owned(),
                dispatch: "direct".to_owned(),
                file: "src/main.rs".to_owned(),
                line: 2,
                snippet: String::new(),
            }],
        ));

        let payload = ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "git".to_owned(),
                title: "test".to_owned(),
                repo: "repo".to_owned(),
                ..ReviewSource::default()
            },
            gh_auth: GhAuthState::default(),
            ui_settings: super::UiSettings::default(),
            queue: None,
            files: Vec::new(),
            functions_dag: LayerDag::default(),
            types_dag: LayerDag::default(),
            source_cache: BTreeMap::new(),
            base_source_cache: BTreeMap::new(),
            static_data: None,
        };

        let (tx, rx) = mpsc::channel();
        drop(thread::spawn(move || {
            let on_ready = |addr| {
                tx.send(addr).expect("send addr");
                Ok(())
            };
            drop(serve(
                0,
                "<!DOCTYPE html>".to_owned(),
                payload,
                None,
                Some(index),
                None,
                None,
                on_ready,
            ));
        }));
        let addr = rx.recv().expect("recv addr");

        let fetch = |req: &str| -> String {
            let mut stream = TcpStream::connect(addr).expect("connect");
            stream.write_all(req.as_bytes()).expect("write");
            let mut resp = String::new();
            let _: usize = stream.read_to_string(&mut resp).expect("read");
            resp
        };

        let links_resp =
            fetch("GET /api/links?file=src%2Fmain.rs HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(links_resp.starts_with("HTTP/1.1 200 OK"));
        let links_body = links_resp.split_once("\r\n\r\n").expect("http split").1;
        let links_json: Value = serde_json::from_str(links_body).expect("links json");
        assert_eq!(links_json["file"], "src/main.rs");
        assert_eq!(links_json["links"][0]["token"], "compute");

        let peek_resp = fetch(
            "GET /api/peek?id=src%2Futil.rs%3A%3Acompute HTTP/1.1\r\nHost: localhost\r\n\r\n",
        );
        assert!(peek_resp.starts_with("HTTP/1.1 200 OK"));
        let peek_body = peek_resp.split_once("\r\n\r\n").expect("http split").1;
        let peek_json: Value = serde_json::from_str(peek_body).expect("peek json");
        assert_eq!(peek_json["node"]["name"], "compute");
        assert_eq!(peek_json["node"]["status"], "unchanged");
        assert_eq!(peek_json["lines"][0]["new_line"], 5_i32);
        assert!(
            peek_json["lines"][1]["text"]
                .as_str()
                .is_some_and(|txt| txt.contains("h.n + 1"))
        );

        let missing_resp =
            fetch("GET /api/peek?id=nonexistent HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(missing_resp.starts_with("HTTP/1.1 404 Not Found"));

        let refs_resp = fetch(
            "GET /api/refs?id=src%2Futil.rs%3A%3Acompute HTTP/1.1\r\nHost: localhost\r\n\r\n",
        );
        assert!(refs_resp.starts_with("HTTP/1.1 200 OK"));
        let refs_body = refs_resp.split_once("\r\n\r\n").expect("http split").1;
        let refs_json: Value = serde_json::from_str(refs_body).expect("refs json");
        assert_eq!(refs_json["target_name"], "compute");
        assert_eq!(refs_json["total"], 1_i32);
        assert_eq!(refs_json["references"][0]["from_name"], "run");
        assert_eq!(refs_json["references"][0]["file"], "src/main.rs");

        let missing_refs_resp =
            fetch("GET /api/refs?id=nonexistent HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(missing_refs_resp.starts_with("HTTP/1.1 404 Not Found"));
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end HTTP test verifying /api/ast-diff with seated-tree and fallback"
    )]
    fn server_serves_ast_diff_endpoint_with_caching_and_fallback() {
        use alloc::collections::BTreeMap;
        use alloc::sync::Arc;

        use crate::cli::LanguageProvider;
        use crate::model::{DiffHunk, DiffLine, ReviewFile};

        let head_lines = vec![
            "fn compute(val: i32) -> i32 {".to_owned(),
            "    if val > 0 {".to_owned(),
            "        val + 1".to_owned(),
            "    } else {".to_owned(),
            "        0".to_owned(),
            "    }".to_owned(),
            "}".to_owned(),
        ];
        let base_lines = vec![
            "fn compute(val: i32) -> i32 {".to_owned(),
            "    val + 1".to_owned(),
            "}".to_owned(),
        ];
        let mut base_cache = BTreeMap::new();
        drop(base_cache.insert("src/calc.rs".to_owned(), base_lines));

        let file = ReviewFile {
            path: "src/calc.rs".to_owned(),
            old_path: None,
            change: "modified".to_owned(),
            language: "rust".to_owned(),
            is_test: false,
            is_generated: false,
            added: 5,
            removed: 1,
            binary: false,
            old_mode: None,
            new_mode: None,
            hunks: vec![DiffHunk {
                header: "@@ -1,3 +1,7 @@".to_owned(),
                old_start: 1,
                old_count: 3,
                new_start: 1,
                new_count: 7,
                lines: vec![
                    DiffLine {
                        kind: "context".to_owned(),
                        old_line: Some(1),
                        new_line: Some(1),
                        text: "fn compute(val: i32) -> i32 {".to_owned(),
                    },
                    DiffLine {
                        kind: "del".to_owned(),
                        old_line: Some(2),
                        new_line: None,
                        text: "    val + 1".to_owned(),
                    },
                    DiffLine {
                        kind: "add".to_owned(),
                        old_line: None,
                        new_line: Some(2),
                        text: "    if val > 0 {".to_owned(),
                    },
                    DiffLine {
                        kind: "add".to_owned(),
                        old_line: None,
                        new_line: Some(3),
                        text: "        val + 1".to_owned(),
                    },
                    DiffLine {
                        kind: "add".to_owned(),
                        old_line: None,
                        new_line: Some(4),
                        text: "    } else {".to_owned(),
                    },
                    DiffLine {
                        kind: "add".to_owned(),
                        old_line: None,
                        new_line: Some(5),
                        text: "        0".to_owned(),
                    },
                    DiffLine {
                        kind: "add".to_owned(),
                        old_line: None,
                        new_line: Some(6),
                        text: "    }".to_owned(),
                    },
                    DiffLine {
                        kind: "context".to_owned(),
                        old_line: Some(3),
                        new_line: Some(7),
                        text: "}".to_owned(),
                    },
                ],
            }],
            new_lines: Some(head_lines),
        };

        let payload = ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "git".to_owned(),
                title: "test".to_owned(),
                repo: "repo".to_owned(),
                ..ReviewSource::default()
            },
            gh_auth: GhAuthState::default(),
            ui_settings: super::UiSettings::default(),
            queue: None,
            files: vec![file],
            functions_dag: LayerDag::default(),
            types_dag: LayerDag::default(),
            source_cache: BTreeMap::new(),
            base_source_cache: base_cache,
            static_data: None,
        };

        let provider: LanguageProvider =
            Arc::new(|lang: &str| (lang == "rust").then(uhdiff_rust::language));

        let (tx, rx) = mpsc::channel();
        drop(thread::spawn(move || {
            let on_ready = |addr| {
                tx.send(addr).expect("send addr");
                Ok(())
            };
            drop(serve(
                0,
                "<!DOCTYPE html>".to_owned(),
                payload,
                None,
                None,
                Some(provider),
                None,
                on_ready,
            ));
        }));
        let addr = rx.recv().expect("recv addr");

        let fetch = |req: &str| -> String {
            let mut stream = TcpStream::connect(addr).expect("connect");
            stream.write_all(req.as_bytes()).expect("write");
            let mut resp = String::new();
            let _: usize = stream.read_to_string(&mut resp).expect("read");
            resp
        };

        let ast_req = "GET /api/ast-diff?file=src%2Fcalc.rs&old_start=1&old_end=3&new_start=1&new_end=7&lang=rust HTTP/1.1\r\nHost: localhost\r\n\r\n";
        let resp = fetch(ast_req);
        assert!(resp.starts_with("HTTP/1.1 200 OK"));
        let body = resp.split_once("\r\n\r\n").expect("http split").1;
        let json: Value = serde_json::from_str(body).expect("ast diff json");
        assert_eq!(json["fallback"], false);
        assert_eq!(json["base_spans"].as_array().map(Vec::len), Some(0));
        assert!(
            json["head_spans"]
                .as_array()
                .is_some_and(|spans| !spans.is_empty()),
            "expected added wrapper spans: {json}"
        );
        // Second request hits cache and returns identical payload.
        let cached_resp = fetch(ast_req);
        let cached_body = cached_resp.split_once("\r\n\r\n").expect("http split").1;
        assert_eq!(body, cached_body);

        // Unsupported language returns clean fallback=true.
        let fallback_resp = fetch(
            "GET /api/ast-diff?file=src%2Fcalc.rs&old_start=1&old_end=3&new_start=1&new_end=7&lang=proto HTTP/1.1\r\nHost: localhost\r\n\r\n",
        );
        assert!(fallback_resp.starts_with("HTTP/1.1 200 OK"));
        let fallback_body = fallback_resp.split_once("\r\n\r\n").expect("http split").1;
        let fallback_json: Value = serde_json::from_str(fallback_body).expect("fallback json");
        assert_eq!(fallback_json["fallback"], true);
        assert_eq!(fallback_json["fallback_reason"], "unsupported_language");
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "end-to-end HTTP round-trip test for /api/queue, /api/queue/add, check, refresh, remove, and /api/review?id="
    )]
    fn server_serves_queue_endpoints_round_trip() {
        use alloc::collections::BTreeMap;
        use alloc::sync::Arc;
        use std::io;
        use std::sync::Mutex;

        use super::{QueueAddRequest, QueueCheckResponse, QueueService, serve_with_queue};
        use crate::queue::{LocalDiffEntry, QueueStats, ReviewQueue};

        struct MockQueueService {
            queue: Mutex<ReviewQueue>,
        }

        impl QueueService for MockQueueService {
            fn load_queue(&self) -> io::Result<ReviewQueue> {
                Ok(self
                    .queue
                    .lock()
                    .map_err(|_poison| io::Error::other("lock poisoned"))?
                    .clone())
            }

            fn add_entry(&self, req: QueueAddRequest) -> io::Result<(String, ReviewQueue)> {
                let mut guard = self
                    .queue
                    .lock()
                    .map_err(|_poison| io::Error::other("lock poisoned"))?;
                let id = "local:/tmp/synth::main::feat".to_owned();
                guard.upsert_local(LocalDiffEntry {
                    id: id.clone(),
                    title: req.title.unwrap_or_else(|| "Synthetic branch".to_owned()),
                    description_md: req.body.unwrap_or_default(),
                    ephemeral: req.ephemeral.unwrap_or(false),
                    repo_name: "synth".to_owned(),
                    repo_path: req.repo.unwrap_or_else(|| "/tmp/synth".to_owned()),
                    url: None,
                    author: None,
                    target_ref: req.target.unwrap_or_else(|| "main".to_owned()),
                    head_ref: req.head.or_else(|| Some("feat".to_owned())),
                    merge_base_sha: Some("1111111".to_owned()),
                    head_sha: Some("2222222".to_owned()),
                    has_conflict: false,
                    conflicts: Vec::new(),
                    stats: QueueStats {
                        files_changed: 1,
                        lines_added: 5,
                        lines_removed: 2,
                        symbols_changed: 1,
                        symbols_moved: 0,
                    },
                    added_at: 1,
                    updated_at: 1,
                });
                Ok((id, guard.clone()))
            }

            fn remove_entry(&self, id: &str) -> io::Result<(bool, ReviewQueue)> {
                let mut guard = self
                    .queue
                    .lock()
                    .map_err(|_poison| io::Error::other("lock poisoned"))?;
                let removed = guard.remove(id);
                Ok((removed, guard.clone()))
            }

            fn check_entry(&self, id: &str) -> io::Result<QueueCheckResponse> {
                Ok(QueueCheckResponse {
                    id: id.to_owned(),
                    stale: true,
                    snapshot_head_sha: Some("2222222".to_owned()),
                    current_head_sha: Some("3333333".to_owned()),
                    has_conflict: false,
                    conflicts: Vec::new(),
                })
            }

            fn load_review(&self, id: &str) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
                let payload = ReviewPayload {
                    schema_version: REVIEW_SCHEMA_VERSION,
                    mode: "diff".to_owned(),
                    source: ReviewSource {
                        kind: "git".to_owned(),
                        title: "Synthetic branch".to_owned(),
                        repo: "synth".to_owned(),
                        queue_id: Some(id.to_owned()),
                        base_ref: Some("main".to_owned()),
                        head_ref: Some("feat".to_owned()),
                        head_sha: Some("3333333".to_owned()),
                        description_md: Some("## Notes\nReady for review".to_owned()),
                        ..ReviewSource::default()
                    },
                    gh_auth: GhAuthState::default(),
                    ui_settings: super::UiSettings::default(),
                    queue: None,
                    files: Vec::new(),
                    functions_dag: LayerDag::default(),
                    types_dag: LayerDag::default(),
                    source_cache: BTreeMap::new(),
                    base_source_cache: BTreeMap::new(),
                    static_data: None,
                };
                Ok((payload, RepoSymbolIndex::default()))
            }
        }

        let home_payload = ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "home".to_owned(),
            source: ReviewSource {
                kind: "home".to_owned(),
                title: "Review Queue".to_owned(),
                repo: "uhdiff".to_owned(),
                ..ReviewSource::default()
            },
            gh_auth: GhAuthState::default(),
            ui_settings: super::UiSettings::default(),
            queue: Some(ReviewQueue::new()),
            files: Vec::new(),
            functions_dag: LayerDag::default(),
            types_dag: LayerDag::default(),
            source_cache: BTreeMap::new(),
            base_source_cache: BTreeMap::new(),
            static_data: None,
        };
        let svc: Arc<dyn QueueService> = Arc::new(MockQueueService {
            queue: Mutex::new(ReviewQueue::new()),
        });

        let (tx, rx) = mpsc::channel();
        drop(thread::spawn(move || {
            let on_ready = |addr| {
                tx.send(addr).expect("send addr");
                Ok(())
            };
            drop(serve_with_queue(
                0,
                "<!DOCTYPE html>".to_owned(),
                home_payload,
                None,
                None,
                None,
                Some(svc),
                None,
                on_ready,
            ));
        }));
        let addr = rx.recv().expect("recv addr");

        let fetch = |req: &str| -> String {
            let mut stream = TcpStream::connect(addr).expect("connect");
            stream.write_all(req.as_bytes()).expect("write");
            let mut resp = String::new();
            let _: usize = stream.read_to_string(&mut resp).expect("read");
            resp
        };

        // 1. GET /api/queue starts empty.
        let r1 = fetch("GET /api/queue HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(r1.starts_with("HTTP/1.1 200 OK"));
        let q1: Value =
            serde_json::from_str(r1.split_once("\r\n\r\n").expect("split").1).expect("queue json");
        assert_eq!(q1["pull_requests"].as_array().map(Vec::len), Some(0));
        assert_eq!(q1["local_diffs"].as_array().map(Vec::len), Some(0));

        // 2. POST /api/queue/add registers local diff with title, body, ephemeral.
        let add_body = r###"{"repo":"/tmp/synth","target":"main","head":"feat","title":"Draft A","body":"## Summary","ephemeral":true}"###;
        let add_req = format!(
            "POST /api/queue/add HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{add_body}",
            add_body.len()
        );
        let r2 = fetch(&add_req);
        assert!(r2.starts_with("HTTP/1.1 200 OK"));
        let add_json: Value =
            serde_json::from_str(r2.split_once("\r\n\r\n").expect("split").1).expect("add json");
        assert_eq!(add_json["entry_id"], "local:/tmp/synth::main::feat");
        assert_eq!(
            add_json["queue"]["local_diffs"].as_array().map(Vec::len),
            Some(1)
        );
        assert_eq!(add_json["queue"]["local_diffs"][0]["ephemeral"], true);

        // 3. GET /api/queue/check?id=... reports staleness.
        let r3 = fetch(
            "GET /api/queue/check?id=local%3A%2Ftmp%2Fsynth%3A%3Amain%3A%3Afeat HTTP/1.1\r\nHost: localhost\r\n\r\n",
        );
        assert!(r3.starts_with("HTTP/1.1 200 OK"));
        let chk: Value =
            serde_json::from_str(r3.split_once("\r\n\r\n").expect("split").1).expect("check json");
        assert_eq!(chk["stale"], true);
        assert_eq!(chk["current_head_sha"], "3333333");

        // 4. GET /api/review?id=... loads payload with description_md.
        let r4 = fetch(
            "GET /api/review?id=local%3A%2Ftmp%2Fsynth%3A%3Amain%3A%3Afeat HTTP/1.1\r\nHost: localhost\r\n\r\n",
        );
        assert!(r4.starts_with("HTTP/1.1 200 OK"));
        let rev: Value =
            serde_json::from_str(r4.split_once("\r\n\r\n").expect("split").1).expect("rev json");
        assert_eq!(rev["source"]["head_sha"], "3333333");
        assert_eq!(
            rev["source"]["description_md"],
            "## Notes\nReady for review"
        );

        // 5. POST /api/queue/remove removes entry cleanly.
        let rm_body = r#"{"id":"local:/tmp/synth::main::feat"}"#;
        let rm_req = format!(
            "POST /api/queue/remove HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{rm_body}",
            rm_body.len()
        );
        let r5 = fetch(&rm_req);
        assert!(r5.starts_with("HTTP/1.1 200 OK"));
        let rm_json: Value =
            serde_json::from_str(r5.split_once("\r\n\r\n").expect("split").1).expect("rm json");
        assert_eq!(rm_json["removed"], true);
        assert_eq!(
            rm_json["queue"]["local_diffs"].as_array().map(Vec::len),
            Some(0)
        );
    }

    fn titled_payload(title: &str, repo_path: Option<String>) -> ReviewPayload {
        ReviewPayload {
            schema_version: REVIEW_SCHEMA_VERSION,
            mode: "diff".to_owned(),
            source: ReviewSource {
                kind: "git".to_owned(),
                title: title.to_owned(),
                repo: "scratch".to_owned(),
                repo_path,
                ..ReviewSource::default()
            },
            gh_auth: GhAuthState::default(),
            ui_settings: super::UiSettings::default(),
            queue: None,
            files: Vec::new(),
            functions_dag: LayerDag::default(),
            types_dag: LayerDag::default(),
            source_cache: BTreeMap::new(),
            base_source_cache: BTreeMap::new(),
            static_data: None,
        }
    }

    /// Opens any spec as a payload titled after it, except the two it is told to refuse.
    struct EchoCompare;

    impl CompareService for EchoCompare {
        fn open_spec(
            &self,
            repo: &Path,
            spec: &str,
            progress: &dyn Fn(&str),
        ) -> io::Result<(ReviewPayload, RepoSymbolIndex)> {
            progress("Reading the diff");
            if spec == "nonsense" {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "'nonsense' is not a revision",
                ));
            }
            if spec == "#404" {
                return Err(io::Error::new(
                    io::ErrorKind::NotFound,
                    "no pull request #404",
                ));
            }
            Ok((
                titled_payload(&format!("opened {spec}"), Some(repo.display().to_string())),
                RepoSymbolIndex::default(),
            ))
        }
    }

    fn post_json(path: &str, body: &str) -> String {
        format!(
            "POST {path} HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
            body.len()
        )
    }

    fn json_body(resp: &str) -> Value {
        serde_json::from_str(resp.split_once("\r\n\r\n").expect("split").1).expect("json body")
    }

    fn scratch_repo_with_two_branches() -> PathBuf {
        let repo = env::temp_dir().join(format!("uhdiff_compare_srv_{}", process::id()));
        drop(fs::remove_dir_all(&repo));
        fs::create_dir_all(&repo).expect("create repo dir");
        let git = |args: &[&str]| {
            let out = Command::new("git")
                .arg("-C")
                .arg(&repo)
                .args(["-c", "user.name=Tester", "-c", "user.email=t@example.com"])
                .args(args)
                .output()
                .expect("spawn git");
            assert!(out.status.success(), "git {args:?} failed");
        };
        git(&["init", "-q", "-b", "main"]);
        fs::write(repo.join("a.txt"), "one\n").expect("write file");
        git(&["add", "-A"]);
        git(&["commit", "-q", "-m", "first"]);
        git(&["branch", "feature"]);
        repo
    }

    #[test]
    fn server_opens_another_comparison_and_explains_what_it_cannot_open() {
        let repo = scratch_repo_with_two_branches();
        let repo_dir = repo.display().to_string();

        let start = |with_service: bool, repo_path: Option<String>| {
            let (tx, rx) = mpsc::channel();
            drop(thread::spawn(move || {
                let payload = titled_payload("started", repo_path);
                let html = render_html(&payload).expect("render html");
                let service: &dyn CompareService = &EchoCompare;
                let compare = with_service.then_some(service);
                drop(serve(0, html, payload, None, None, None, compare, |addr| {
                    tx.send(addr).expect("send addr");
                    Ok(())
                }));
            }));
            let addr = rx.recv().expect("recv addr");
            move |req: &str| -> String {
                let mut stream = TcpStream::connect(addr).expect("connect");
                stream.write_all(req.as_bytes()).expect("write");
                let mut resp = String::new();
                let _: usize = stream.read_to_string(&mut resp).expect("read");
                resp
            }
        };

        // A page served without a compare service (explore, static tests) says so.
        let plain = start(false, None);
        let unsupported = plain(&post_json("/api/compare", r#"{"spec":"main...feature"}"#));
        assert!(unsupported.starts_with("HTTP/1.1 501"));
        assert!(
            json_body(&unsupported)["error"]
                .as_str()
                .is_some_and(|msg| msg.contains("uh review"))
        );

        let fetch = start(true, Some(repo_dir.clone()));
        let idle = fetch("GET /api/compare/status HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert_eq!(json_body(&idle)["busy"], false);

        // Branches for the dialog come from the review's own repository by default.
        let refs = fetch("GET /api/git/refs HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(refs.starts_with("HTTP/1.1 200 OK"));
        let listing = json_body(&refs);
        assert_eq!(listing["current_branch"], "main");
        let names: Vec<&str> = listing["branches"]
            .as_array()
            .expect("branches")
            .iter()
            .filter_map(|branch| branch["name"].as_str())
            .collect();
        assert!(names.contains(&"main") && names.contains(&"feature"));
        let no_repo =
            fetch("GET /api/git/refs?repo=%2Fno%2Fsuch%2Fdir HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(no_repo.starts_with("HTTP/1.1 400"));

        // Requests that cannot be opened keep the current review and say why.
        let not_json = fetch(&post_json("/api/compare", "spec=main"));
        assert!(not_json.starts_with("HTTP/1.1 400"));
        let bad_dir = fetch(&post_json(
            "/api/compare",
            r#"{"spec":"main","repo":"/no/such/dir"}"#,
        ));
        assert!(bad_dir.starts_with("HTTP/1.1 400"));
        assert!(
            json_body(&bad_dir)["error"]
                .as_str()
                .is_some_and(|msg| msg.contains("is not a directory"))
        );
        let bad_spec = fetch(&post_json("/api/compare", r#"{"spec":"nonsense"}"#));
        assert!(bad_spec.starts_with("HTTP/1.1 400"));
        assert_eq!(
            json_body(&bad_spec)["error"],
            "'nonsense' is not a revision"
        );
        let missing = fetch(&post_json("/api/compare", r##"{"spec":"#404"}"##));
        assert!(missing.starts_with("HTTP/1.1 404"));
        let still = fetch("GET /api/review HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert_eq!(json_body(&still)["source"]["title"], "started");

        // A good request replaces the review: the response, `/api/review` and the page.
        let opened = fetch(&post_json("/api/compare", r#"{"spec":" main...feature "}"#));
        assert!(opened.starts_with("HTTP/1.1 200 OK"));
        assert_eq!(
            json_body(&opened)["source"]["title"],
            "opened main...feature"
        );
        assert_eq!(json_body(&opened)["source"]["repo_path"], repo_dir.as_str());
        let now = fetch("GET /api/review HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert_eq!(json_body(&now)["source"]["title"], "opened main...feature");
        let page = fetch("GET / HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert!(page.contains("opened main...feature"));
        let done = fetch("GET /api/compare/status HTTP/1.1\r\nHost: localhost\r\n\r\n");
        assert_eq!(json_body(&done)["busy"], false);

        drop(fs::remove_dir_all(&repo));
    }
}
