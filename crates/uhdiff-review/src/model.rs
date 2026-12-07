//! Serializable JSON payload types consumed by the inline review & explore web UI.

use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::RwLock;

use serde::Serialize;

use super::git_diff::CommitInfo;
use super::queue::ReviewQueue;
use super::settings::UiSettings;

/// Schema version of [`ReviewPayload`].
pub(crate) const REVIEW_SCHEMA_VERSION: u32 = 1;

/// Top-level payload embedded in the review HTML and served by `/api/review`.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct ReviewPayload {
    /// Payload schema version.
    pub schema_version: u32,
    /// `"home"` (review queue home page), `"diff"` (git range / PR review), or `"explore"` (whole codebase explorer).
    pub mode: String,
    /// Provenance metadata (repo, branch/revision range, or GitHub PR).
    pub source: ReviewSource,
    /// Detected GitHub CLI accounts and saved settings metadata.
    pub gh_auth: GhAuthState,
    /// Persistent review web UI preferences loaded from `~/.config/uhdiff/config.toml`.
    #[serde(default, skip_serializing_if = "UiSettings::is_empty")]
    pub ui_settings: UiSettings,
    /// Optional embedded 2-list review queue snapshot when launched via `uhdiff queue`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub queue: Option<ReviewQueue>,
    /// Changed (diff mode) or indexed (explore mode) files with inline hunks/lines.
    pub files: Vec<ReviewFile>,
    /// Function/callable call DAG.
    pub functions_dag: LayerDag,
    /// Companion type/schema dependency DAG.
    pub types_dag: LayerDag,
    /// Source lines for unchanged bridge files not listed in `files`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub source_cache: BTreeMap<String, Vec<String>>,
    /// Old-side source lines for removed files/functions when needed for inline peeks.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub base_source_cache: BTreeMap<String, Vec<String>>,
    /// Embedded static links, peeks, and AST diffs for self-contained `--dump-html` exports.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub static_data: Option<StaticExportData>,
}

/// Precomputed API responses embedded into `--dump-html` exports so the static UI
/// works completely offline with zero `/api/*` requests.
#[derive(Debug, Clone, Default, Serialize)]
pub(crate) struct StaticExportData {
    /// Precomputed `/api/links` lists keyed by repo-relative file path.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub links: BTreeMap<String, Vec<RepoLineLink>>,
    /// Precomputed `/api/peek` responses keyed by symbol ID.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub peeks: BTreeMap<String, PeekResponse>,
    /// Precomputed `/api/refs` responses keyed by target symbol ID.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub refs: BTreeMap<String, RefsResponse>,
    /// Precomputed `/api/ast-diff` responses keyed by `file|old_file|oldStart:oldEnd|newStart:newEnd|lang`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub ast_diffs: BTreeMap<String, uhdiff_ast_diff::AstDiffResult>,
}

/// Source description for the header bar and PR Overview.
#[derive(Debug, Clone, Default, Serialize)]
pub(crate) struct ReviewSource {
    /// `"home"`, `"git"`, `"patch"`, `"github_pr"`, `"github_commit"`, or `"explore"`.
    pub kind: String,
    /// Display title.
    pub title: String,
    /// Repository display name or `owner/repo`.
    pub repo: String,
    /// Queue entry identifier when opened from `uhdiff queue`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub queue_id: Option<String>,
    /// Base ref/commit label (`None` in explore mode).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub base_ref: Option<String>,
    /// Head ref/commit label (`None` in explore mode).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub head_ref: Option<String>,
    /// Merge-base commit SHA (`git merge-base <target> <head>`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub merge_base_sha: Option<String>,
    /// Snapshot base commit SHA.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_sha: Option<String>,
    /// Snapshot head commit SHA.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub head_sha: Option<String>,
    /// GitHub pull request number when reviewing a PR.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pr_number: Option<u64>,
    /// GitHub pull request URL when reviewing a PR.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub pr_url: Option<String>,
    /// PR state (`"OPEN"`, `"CLOSED"`, `"MERGED"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pr_state: Option<String>,
    /// PR author login when available.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub author: Option<String>,
    /// Markdown PR description body when available.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub description_md: Option<String>,
    /// Labels attached to the PR.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub labels: Vec<String>,
    /// Conflicting file paths detected against the target branch.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub conflicts: Vec<String>,
    /// Whether this PR or local branch has merge conflicts against `base_ref`.
    #[serde(default)]
    pub has_conflict: bool,
    /// Local repository path on disk (for local diffs).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repo_path: Option<String>,
    /// What is being compared, in plain words, with the command that reproduces it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compare: Option<CompareInfo>,
    /// Commits in the comparison, newest first (local revision comparisons only).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub commits: Vec<CommitInfo>,
}

/// Plain description of a comparison for the header, the Overview and the Open / Compare dialog.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub(crate) struct CompareInfo {
    /// `"merge-base"`, `"direct"`, `"commit"`, `"uncommitted"`, `"staged"`, `"unstaged"`,
    /// `"patch"`, `"dirs"`, `"pr"` or `"remote-commit"`.
    pub kind: String,
    /// One sentence saying what the diff shows.
    pub summary: String,
    /// Whether uncommitted changes are included on top of the head revision.
    #[serde(default, skip_serializing_if = "core::ops::Not::not")]
    pub include_uncommitted: bool,
    /// Shell command that reopens this comparison (`None` when it cannot be reproduced,
    /// such as a patch read from stdin).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub command: Option<String>,
    /// Specification accepted by `POST /api/compare` to reopen this comparison.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spec: Option<String>,
    /// Checked-out branch when the comparison was made (local comparisons).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub branch: Option<String>,
    /// Untracked files left out of an uncommitted-changes comparison.
    #[serde(default, skip_serializing_if = "is_zero_usize")]
    pub untracked: usize,
}

/// Serde predicate that skips serializing a zero count.
#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde skip_serializing_if requires &usize"
)]
const fn is_zero_usize(value: &usize) -> bool {
    *value == 0
}

/// GitHub CLI account status and saved settings embedded for the Settings modal.
#[derive(Debug, Clone, Default, Serialize)]
pub(crate) struct GhAuthState {
    /// All authenticated `gh` accounts detected locally.
    pub accounts: Vec<GhAccountInfo>,
    /// Currently active `gh` CLI account on the target host.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub active_account: Option<String>,
    /// Saved default account from `~/.config/uhdiff/config.toml`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub default_account: Option<String>,
    /// Account actually used for this PR fetch.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub used_account: Option<String>,
    /// Saved theme preference (`"light"`, `"dark"`, or `"auto"`).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub theme: Option<String>,
    /// Resolved settings file path shown in the UI modal.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub settings_path: Option<String>,
}

/// One authenticated `gh` CLI account entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub(crate) struct GhAccountInfo {
    /// GitHub hostname (e.g. `"github.com"`).
    pub host: String,
    /// Account username (`login`).
    pub login: String,
    /// Whether `gh` marks this account active for `host`.
    pub active: bool,
    /// Token scopes reported by `gh auth status`.
    pub scopes: String,
}

/// One file in the `Files` rail and source/diff cache.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct ReviewFile {
    /// Repo-relative slash-normalized path.
    pub path: String,
    /// Previous path when renamed.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old_path: Option<String>,
    /// `"added"`, `"modified"`, `"removed"`, `"renamed"`, or `"unchanged"`.
    pub change: String,
    /// Language ID (`"rust"`, `"go"`, `"python"`, etc.).
    pub language: String,
    /// Whether the file is classified as a test file.
    pub is_test: bool,
    /// Whether the file looks generated.
    pub is_generated: bool,
    /// Added line count.
    pub added: u32,
    /// Removed line count.
    pub removed: u32,
    /// Whether the file is binary.
    pub binary: bool,
    /// Old file mode (`100644`) when the patch records a mode change.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub old_mode: Option<String>,
    /// New file mode (`100755`) when the patch records a mode change.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub new_mode: Option<String>,
    /// Unified diff hunks.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hunks: Vec<DiffHunk>,
    /// Full new-side lines (for whole-function view, bridges, and explore mode).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new_lines: Option<Vec<String>>,
}

/// A single unified diff hunk.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct DiffHunk {
    /// Raw `@@ -a,b +c,d @@ ...` hunk header.
    pub header: String,
    /// Old-side start line.
    pub old_start: u32,
    /// Old-side line count.
    pub old_count: u32,
    /// New-side start line.
    pub new_start: u32,
    /// New-side line count.
    pub new_count: u32,
    /// Lines belonging to this hunk.
    pub lines: Vec<DiffLine>,
}

/// A single line inside a [`DiffHunk`].
#[derive(Debug, Clone, Serialize)]
pub(crate) struct DiffLine {
    /// `"context"`, `"add"`, or `"del"`.
    pub kind: String,
    /// 1-based old line number (`None` for added lines).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old_line: Option<u32>,
    /// 1-based new line number (`None` for removed lines).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new_line: Option<u32>,
    /// Line text without the leading diff sign or trailing newline.
    pub text: String,
}

/// One graph layer (`functions_dag` or `types_dag`).
#[derive(Debug, Clone, Default, Serialize)]
pub(crate) struct LayerDag {
    /// Condensed nodes in the layer.
    pub nodes: Vec<ReviewDagNode>,
    /// Directed edges (including synthesized bridge edges).
    pub edges: Vec<ReviewDagEdge>,
    /// External boundaries.
    pub external_boundaries: Vec<ReviewExternal>,
    /// Intra-SCC member edges.
    pub intra_scc_edges: Vec<ReviewDagEdge>,
}

/// One node in [`LayerDag`].
#[derive(Debug, Clone, Serialize)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "serialized JSON view model for independent UI node flags"
)]
pub(crate) struct ReviewDagNode {
    /// Stable node identifier.
    pub id: String,
    /// `"callable"`, `"declaration"`, `"recursive_group"`, or `"type"`.
    pub kind: String,
    /// Specific type kind (`"struct"`, `"interface"`, etc.) when applicable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub type_kind: Option<String>,
    /// Short symbol name.
    pub name: String,
    /// Qualified display name.
    pub qualified_name: String,
    /// Declaring file relative path.
    pub file: String,
    /// Previous declaring file relative path when moved across files or renamed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub old_file: Option<String>,
    /// Language ID.
    pub language: String,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 1-based old start line (used for removed/modified alignment).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old_start_line: Option<u32>,
    /// 1-based old end line.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old_end_line: Option<u32>,
    /// Bottom-up topological layer.
    pub topo_layer: u32,
    /// Whether this symbol is test code.
    pub is_test: bool,
    /// Whether this node is a synthetic initializer that stands for top-level (module or
    /// class) code rather than a declared function (omitted if `false`).
    #[serde(skip_serializing_if = "core::ops::Not::not")]
    pub is_initializer: bool,
    /// Whether this symbol's file is generated.
    pub is_generated: bool,
    /// Whether this symbol changed in the active diff.
    pub changed: bool,
    /// Whether this symbol genuinely moved (cross-file move or same-file reorder relative to
    /// siblings), as opposed to merely shifting line numbers due to edits earlier in the file.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub moved: bool,
    /// `"added"`, `"modified"`, `"removed"`, `"moved"`, or `"unchanged"`.
    pub status: String,
    /// SCC members (non-empty for `"recursive_group"`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub members: Vec<ReviewMember>,
    /// External boundaries referenced by this node.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub externals: Vec<ReviewExternal>,
    /// Unresolved internal calls falling inside this node's span.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unresolved_calls: Vec<ReviewUnresolved>,
    /// Concise signature text (parameters and return types, or type header) when available.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature: Option<String>,
    /// Diff of struct/class/interface fields, embeds, or implements (populated for type nodes).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub internal_fields: Vec<ReviewMemberDiff>,
    /// Ordered outgoing calls (internal edges, externals, and unresolved) inside this node.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub internal_calls: Vec<ReviewInternalCall>,
    /// Inline LSP-style diff inlays for lines whose resolved call target or owner type changed
    /// between Base and Head (opt-in in the review UI).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inlay_diffs: Vec<ReviewInlayDiff>,
}

/// One inline LSP-style diff inlay (`: -Old +New` or `-> -Old +New`) attached to a token on a line.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub(crate) struct ReviewInlayDiff {
    /// 1-based head line number where the inlay attaches.
    pub line: u32,
    /// Callee or receiver identifier token on `line` to attach the inlay after.
    pub token: String,
    /// `"type"` (renders `: -Old +New`) or `"call"` (renders `→ -Old +New`).
    pub kind: String,
    /// Base-side resolved symbol or type label.
    pub old_label: String,
    /// Head-side resolved symbol or type label.
    pub new_label: String,
    /// Canonical node ID of the new target/type so clicking the inlay peeks it inline.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_id: Option<String>,
    /// Lens (`"flow"` or `"structure"`) for `target_id`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target_lens: Option<String>,
    /// Placement anchor relative to `token`: `"before_dot"`, `"after_binding"`, `"after_field"`,
    /// or `None` (default: right after `token`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub anchor: Option<String>,
}

/// One field, embedded type, or implemented interface entry on a type node.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct ReviewMemberDiff {
    /// Field name (or embedded/implemented type name).
    pub name: String,
    /// Field type expression (or target type name).
    pub type_name: String,
    /// Relationship kind (`"field"`, `"embeds"`, `"implements"`, `"type_alias"`).
    pub kind: String,
    /// 1-based line number in head (`None` if removed).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<u32>,
    /// 1-based line number in base (`None` if added).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old_line: Option<u32>,
    /// `"added"`, `"removed"`, `"modified"`, or `"preserved"`.
    pub status: String,
}

/// One outgoing call entry (internal, external, or unresolved) inside a callable node.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct ReviewInternalCall {
    /// 1-based line number in head (`None` if removed).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub line: Option<u32>,
    /// 1-based line number in base (`None` if added).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old_line: Option<u32>,
    /// Target node ID or external boundary ID (`None` for unresolved calls).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_id: Option<String>,
    /// Human-readable target symbol/expression name.
    pub target_name: String,
    /// Dispatch kind (`"direct"`, `"dynamic_dispatch"`, `"external"`, `"unresolved"`, etc.).
    pub dispatch: String,
    /// `"added"`, `"removed"`, or `"preserved"`.
    pub status: String,
    /// `"certain"` or `"possible"`.
    pub confidence: String,
    /// Reason when `confidence == "possible"` or unresolved.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

/// Member detail inside a recursive SCC group node.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct ReviewMember {
    /// Qualified member identifier.
    pub id: String,
    /// Short member name.
    pub name: String,
    /// Qualified member name.
    pub qualified_name: String,
    /// Declaring file path.
    pub file: String,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// Whether this member changed.
    pub changed: bool,
}

/// External dependency / stdlib reference attached to a node.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct ReviewExternal {
    /// External boundary ID.
    pub id: String,
    /// `"stdlib"`, `"dependency"`, `"interface"`, or `"generated"`.
    pub kind: String,
    /// Origin module/package.
    pub origin: String,
    /// Target symbol expression.
    pub target: String,
}

/// Unresolved internal call site inside a node's span.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct ReviewUnresolved {
    /// 1-based line number.
    pub line: u32,
    /// Call expression text.
    pub expression: String,
    /// Failure reason.
    pub reason: String,
}

/// Directed edge in [`LayerDag`].
#[derive(Debug, Clone, Serialize)]
pub(crate) struct ReviewDagEdge {
    /// Source node ID.
    pub from: String,
    /// Target node ID.
    pub to: String,
    /// Dispatch / relationship kind.
    pub dispatch: String,
    /// Edge diff status (`"added"`, `"removed"`, or `"preserved"`).
    #[serde(default)]
    pub status: String,
    /// 1-based call/reference line numbers in `from`'s head-revision file.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub call_lines: Vec<u32>,
    /// 1-based call/reference line numbers in `from`'s base-revision file.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub old_call_lines: Vec<u32>,
    /// `"certain"` or `"possible"`.
    pub confidence: String,
    /// Reason when `confidence == "possible"`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// Calling member inside an SCC.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub from_member: Option<String>,
    /// Target member inside an SCC.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub to_member: Option<String>,
    /// Intermediate unchanged bridge node IDs for `dispatch == "bridge"`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bridge_hops: Vec<String>,
}

/// One indexed repository symbol (callable or type) for on-demand click-to-peek.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct RepoSymbol {
    /// Stable node identifier.
    pub id: String,
    /// Short symbol name.
    pub name: String,
    /// Qualified display name.
    pub qualified_name: String,
    /// Symbol kind (`"callable"`, `"declaration"`, `"recursive_group"`, `"struct"`, `"trait"`, etc.).
    pub kind: String,
    /// Graph lens (`"flow"` or `"structure"`).
    pub lens: String,
    /// Declaring repo-relative file path.
    pub file: String,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
}

/// One clickable symbol link on a specific 1-based line of a file.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct RepoLineLink {
    /// 1-based line number in the file.
    pub line: u32,
    /// Identifier token to underline on `line`.
    pub token: String,
    /// Target symbol ID in [`RepoSymbolIndex::symbols`].
    pub target_id: String,
    /// Graph lens (`"flow"` or `"structure"`).
    pub lens: String,
    /// Target symbol kind.
    pub kind: String,
    /// Qualified display name of the target symbol.
    pub qualified_name: String,
    /// Declaring file path of the target symbol.
    pub file: String,
    /// 1-based start line of the target symbol.
    pub start_line: u32,
    /// 1-based end line of the target symbol.
    pub end_line: u32,
}

/// JSON response for `GET /api/links?file=<rel_path>`.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct LinksResponse {
    /// Requested repo-relative file path.
    pub file: String,
    /// Deduplicated clickable symbol links for lines in `file`.
    pub links: Vec<RepoLineLink>,
}

/// Node metadata returned inside [`PeekResponse`].
#[derive(Debug, Clone, Serialize)]
pub(crate) struct PeekNode {
    /// Stable symbol ID.
    pub id: String,
    /// Short symbol name.
    pub name: String,
    /// Qualified display name.
    pub qualified_name: String,
    /// Symbol kind.
    pub kind: String,
    /// Declaring file path.
    pub file: String,
    /// 1-based start line.
    pub start_line: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// Status label (`"unchanged"` for on-demand repo peeks).
    pub status: String,
    /// Whether this symbol changed in the active diff (`false` for repo peeks).
    pub changed: bool,
}

/// JSON response for `GET /api/peek?id=<symbol_id>`.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct PeekResponse {
    /// Target symbol metadata.
    pub node: PeekNode,
    /// Graph lens (`"flow"` or `"structure"`).
    pub lens: String,
    /// Context lines covering `[start_line..=end_line]`.
    pub lines: Vec<DiffLine>,
}

/// One incoming reference (caller or type-usage site) to a repository symbol.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub(crate) struct RepoReference {
    /// Referencing symbol ID (caller function/method or referencing type).
    pub from_id: String,
    /// Short display name of the referencing symbol.
    pub from_name: String,
    /// Qualified display name of the referencing symbol.
    pub from_qualified_name: String,
    /// Graph lens of the referencing symbol (`"flow"` or `"structure"`).
    pub lens: String,
    /// Edge dispatch / relationship kind (`"direct"`, `"dynamic_dispatch"`, `"function_ref"`, etc.).
    pub dispatch: String,
    /// Declaring file path of the referencing symbol.
    pub file: String,
    /// 1-based line number of the reference site.
    pub line: u32,
    /// Trimmed source snippet of the referencing line.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub snippet: String,
}

/// JSON response for `GET /api/refs?id=<symbol_id>`.
#[derive(Debug, Clone, Serialize)]
pub(crate) struct RefsResponse {
    /// Target symbol ID.
    pub target_id: String,
    /// Target symbol short name.
    pub target_name: String,
    /// Total incoming references across the repository.
    pub total: usize,
    /// Sorted, deduplicated references (capped for UI responsiveness).
    pub references: Vec<RepoReference>,
}

/// Read-only index of all head-revision repository symbols and line links for on-demand peeks.
#[derive(Debug, Default)]
pub(crate) struct RepoSymbolIndex {
    /// Optional local repository root for on-demand file reads and `git show`.
    pub repo_root: Option<PathBuf>,
    /// Optional git revision for reading head-side files via `git show <rev>:<file>`.
    pub head_ref: Option<String>,
    /// Preloaded file contents fallback (e.g. PR head files).
    pub file_contents: HashMap<String, String>,
    /// Thread-safe on-demand file contents cache avoiding repeated `git show` / disk reads.
    pub file_text_cache: RwLock<HashMap<String, Option<Arc<str>>>>,
    /// Every indexed symbol in full `head_dag` calls + types, keyed by node ID.
    pub symbols: HashMap<String, RepoSymbol>,
    /// Edge-derived clickable links keyed by caller/source `file`.
    pub links_by_file: HashMap<String, Vec<RepoLineLink>>,
    /// Incoming references keyed by target symbol ID across full `head_dag` calls + types.
    pub refs_by_target: HashMap<String, Vec<RepoReference>>,
    /// All indexed repo type symbol IDs keyed by short type name (for identifier matching).
    pub types_by_short_name: HashMap<String, Vec<String>>,
}
