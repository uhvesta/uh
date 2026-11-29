//! Abstract code-hosting forge trait (`CodeForge`) and GitHub implementation.
//!
//! Designed so additional forges (GitLab, Gerrit, Bitbucket, etc.) can be added by
//! implementing [`CodeForge`] and registering a [`ForgeKind`] variant.

use core::fmt;
use std::io::{self, Write as _};
use std::process::{Command, Stdio};

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::github;

/// Supported code-hosting forge backend.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum ForgeKind {
    /// GitHub (`github.com` and GitHub Enterprise hosts via `gh`).
    GitHub,
}

impl ForgeKind {
    /// Returns the canonical lowercase identifier for this forge.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::GitHub => "github",
        }
    }
}

/// Parsed forge-agnostic pull/merge request coordinates.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PrCoordinate {
    /// Forge backend that owns this URL.
    pub forge: ForgeKind,
    /// Hostname (e.g. `"github.com"`).
    pub host: String,
    /// Repository owner/namespace.
    pub owner: String,
    /// Repository name.
    pub repo: String,
    /// Pull request / change number.
    pub number: u64,
    /// Canonical web URL.
    pub url: String,
}

impl PrCoordinate {
    /// Returns the `owner/repo` slug.
    pub(crate) fn repo_slug(&self) -> String {
        format!("{}/{}", self.owner, self.repo)
    }

    /// Returns a deterministic queue entry identifier for this pull request.
    pub(crate) fn queue_id(&self) -> String {
        format!(
            "pr:{}:{}/{}/{}#{}",
            self.forge.as_str(),
            self.host,
            self.owner,
            self.repo,
            self.number
        )
    }
}

/// Forge-neutral pull request metadata surfaced on the Review Home Page and PR Overview.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct PrMetadata {
    /// Hosting forge kind.
    pub forge: ForgeKind,
    /// `owner/repo` slug.
    pub repo: String,
    /// Pull request number.
    pub pr_number: u64,
    /// Canonical web URL.
    pub url: String,
    /// Pull request title.
    pub title: String,
    /// Markdown description body.
    pub description_md: String,
    /// Author username.
    pub author: String,
    /// Pull request state (`"OPEN"`, `"CLOSED"`, `"MERGED"`, etc.).
    pub state: String,
    /// Label names attached to the pull request.
    pub labels: Vec<String>,
    /// Target/base branch ref name.
    pub base_ref: String,
    /// Source/head branch ref name.
    pub head_ref: String,
    /// Base commit SHA.
    pub base_sha: String,
    /// Head commit SHA.
    pub head_sha: String,
    /// Raw mergeability status reported by the forge.
    pub mergeable: String,
    /// Whether the forge reports merge conflicts against `base_ref`.
    pub has_conflict: bool,
}

/// Review verdict action when posting a review to a forge.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub(crate) enum ReviewEvent {
    /// General review comment without explicit approval or rejection.
    Comment,
    /// Approve the pull request.
    Approve,
    /// Request changes before merging.
    RequestChanges,
}

impl ReviewEvent {
    /// Returns the uppercase forge event string.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Comment => "COMMENT",
            Self::Approve => "APPROVE",
            Self::RequestChanges => "REQUEST_CHANGES",
        }
    }
}

/// One inline draft review comment anchored to a specific file, line, and side.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct DraftReviewComment {
    /// Repo-relative file path.
    pub file: String,
    /// 1-based line number on `side`.
    pub line: u32,
    /// Diff side (`"RIGHT"` for head/added/context, `"LEFT"` for base/deleted).
    #[serde(default = "default_comment_side")]
    pub side: String,
    /// Optional enclosing symbol display name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub symbol: Option<String>,
    /// Optional source line text quoted for Markdown export.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub code_line: Option<String>,
    /// Comment body text.
    pub body: String,
}

/// Default diff side for [`DraftReviewComment`].
fn default_comment_side() -> String {
    "RIGHT".to_owned()
}

/// Forge-neutral review submission payload anchored to `commit_id` (`reviewed_head_sha`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct ForgeReviewSubmission {
    /// Exact head commit SHA that was reviewed (anchored so later pushes never shift lines).
    pub commit_id: String,
    /// Review verdict (`COMMENT`, `APPROVE`, `REQUEST_CHANGES`).
    pub event: ReviewEvent,
    /// Optional top-level review summary body.
    #[serde(default)]
    pub body: String,
    /// Inline line-anchored review comments.
    #[serde(default)]
    pub comments: Vec<DraftReviewComment>,
}

/// Result returned after posting a review to a forge.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub(crate) struct ForgeReviewResult {
    /// Canonical web URL of the created review when returned by the forge.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub review_url: Option<String>,
    /// Number of inline comments submitted.
    pub posted_comments: usize,
    /// Commit SHA the review was anchored to.
    pub commit_id: String,
}

/// Abstract interface for a pull/merge request hosting forge.
pub(crate) trait CodeForge: fmt::Debug + Send + Sync {
    /// Returns the [`ForgeKind`] handled by this implementation.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "forge discriminator for multi-forge dispatch")
    )]
    fn kind(&self) -> ForgeKind;

    /// Parses a pull/merge request URL handled by this forge, returning `None` if unrecognized.
    fn parse_pr_url(&self, raw_url: &str) -> Option<PrCoordinate>;

    /// Fetches full PR metadata (description, labels, SHAs, mergeability) for `pr`.
    fn fetch_pr_metadata(
        &self,
        pr: &PrCoordinate,
        account_login: Option<&str>,
    ) -> io::Result<PrMetadata>;

    /// Performs a cheap head-SHA lookup for manual-refresh staleness checks.
    fn fetch_head_sha(&self, pr: &PrCoordinate, account_login: Option<&str>) -> io::Result<String>;

    /// Posts a review with inline comments anchored to `submission.commit_id`.
    fn post_review(
        &self,
        pr: &PrCoordinate,
        submission: &ForgeReviewSubmission,
        account_login: Option<&str>,
    ) -> io::Result<ForgeReviewResult>;
}

/// Constructs the GitHub Pull Request Reviews REST API JSON body, explicitly anchoring
/// `commit_id` to `submission.commit_id` (`reviewed_head_sha`).
pub(crate) fn build_github_review_payload(submission: &ForgeReviewSubmission) -> Value {
    let comments: Vec<Value> = submission
        .comments
        .iter()
        .filter(|comment| !comment.body.trim().is_empty() && comment.line > 0)
        .map(|comment| {
            let side = if comment.side.eq_ignore_ascii_case("LEFT") {
                "LEFT"
            } else {
                "RIGHT"
            };
            json!({
                "path": comment.file,
                "line": comment.line,
                "side": side,
                "body": comment.body,
            })
        })
        .collect();
    let mut obj = serde_json::Map::new();
    if !submission.commit_id.trim().is_empty() {
        drop(obj.insert(
            "commit_id".to_owned(),
            Value::String(submission.commit_id.clone()),
        ));
    }
    drop(obj.insert(
        "event".to_owned(),
        Value::String(submission.event.as_str().to_owned()),
    ));
    if !submission.body.trim().is_empty() {
        drop(obj.insert("body".to_owned(), Value::String(submission.body.clone())));
    }
    if !comments.is_empty() {
        drop(obj.insert("comments".to_owned(), Value::Array(comments)));
    }
    Value::Object(obj)
}

/// Formats draft review comments into clean Markdown ready to paste into an agent prompt or chat.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "shared canonical Markdown formatter verified by unit tests alongside UI export"
    )
)]
pub(crate) fn format_comments_as_markdown(
    comments: &[DraftReviewComment],
    commit_sha: Option<&str>,
) -> String {
    let mut out = String::new();
    if let Some(sha) = commit_sha.filter(|val| !val.trim().is_empty()) {
        let short = sha.get(..7).unwrap_or(sha);
        out.push_str("_Anchored to commit `");
        out.push_str(short);
        out.push_str("`_\n\n");
    }
    for (idx, comment) in comments.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        out.push_str("### ");
        out.push_str(&comment.file);
        out.push_str(":L");
        out.push_str(&comment.line.to_string());
        if let Some(sym) = comment
            .symbol
            .as_deref()
            .filter(|val| !val.trim().is_empty())
        {
            out.push_str(" (");
            out.push_str(sym);
            out.push(')');
        }
        out.push('\n');
        if let Some(code) = comment
            .code_line
            .as_deref()
            .filter(|val| !val.trim().is_empty())
        {
            out.push_str("> `");
            out.push_str(code.trim());
            out.push_str("`\n\n");
        }
        out.push_str(comment.body.trim());
        out.push('\n');
    }
    out
}

/// GitHub implementation of [`CodeForge`] backed by the `gh` CLI.
#[derive(Debug, Default, Clone, Copy)]
pub(crate) struct GitHubForge;

/// Minimal `gh pr view --json ...` metadata payload.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct GhMetadataJson {
    /// Pull request number.
    number: u64,
    /// Pull request title.
    #[serde(default)]
    title: String,
    /// Markdown description body.
    #[serde(default)]
    body: String,
    /// Canonical web URL.
    #[serde(default)]
    url: String,
    /// State (`"OPEN"`, `"CLOSED"`, `"MERGED"`).
    #[serde(default)]
    state: String,
    /// Attached labels.
    #[serde(default)]
    labels: Vec<GhLabelJson>,
    /// Base branch name.
    #[serde(default)]
    base_ref_name: String,
    /// Head branch name.
    #[serde(default)]
    head_ref_name: String,
    /// Base commit SHA.
    #[serde(default)]
    base_ref_oid: String,
    /// Head commit SHA.
    #[serde(default)]
    head_ref_oid: String,
    /// Mergeability status (`"MERGEABLE"`, `"CONFLICTING"`, `"UNKNOWN"`).
    #[serde(default)]
    mergeable: String,
    /// Author descriptor.
    #[serde(default)]
    author: Option<GhAuthorJson>,
}

/// Author sub-object in `gh pr view`.
#[derive(Debug, Deserialize)]
struct GhAuthorJson {
    /// Account username.
    #[serde(default)]
    login: String,
}

/// Label sub-object in `gh pr view`.
#[derive(Debug, Deserialize)]
struct GhLabelJson {
    /// Label text.
    #[serde(default)]
    name: String,
}

/// Minimal `gh pr view --json headRefOid` response.
#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase")]
struct GhHeadShaJson {
    /// Current head commit SHA.
    #[serde(default)]
    head_ref_oid: String,
}

impl CodeForge for GitHubForge {
    fn kind(&self) -> ForgeKind {
        ForgeKind::GitHub
    }

    fn parse_pr_url(&self, raw_url: &str) -> Option<PrCoordinate> {
        let parsed = github::parse_pr_url(raw_url)?;
        if parsed.host.is_empty() || parsed.owner.is_empty() || parsed.repo.is_empty() {
            return None;
        }
        let canonical = format!(
            "https://{}/{}/{}/pull/{}",
            parsed.host, parsed.owner, parsed.repo, parsed.number
        );
        Some(PrCoordinate {
            forge: ForgeKind::GitHub,
            host: parsed.host,
            owner: parsed.owner,
            repo: parsed.repo,
            number: parsed.number,
            url: canonical,
        })
    }

    fn fetch_pr_metadata(
        &self,
        pr: &PrCoordinate,
        account_login: Option<&str>,
    ) -> io::Result<PrMetadata> {
        let token = match account_login {
            Some(login) => Some(github::resolve_gh_token(&pr.host, login)?),
            None => None,
        };
        let repo_arg = github_repo_arg(pr);
        let num_str = pr.number.to_string();
        let out = github::run_gh(
            &[
                "pr",
                "view",
                &num_str,
                "-R",
                &repo_arg,
                "--json",
                "number,title,body,url,state,labels,baseRefName,headRefName,baseRefOid,headRefOid,mergeable,author",
            ],
            &pr.host,
            token.as_deref(),
        )?;
        let parsed: GhMetadataJson = serde_json::from_slice(&out.stdout).map_err(|err| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("bad gh pr view metadata JSON: {err}"),
            )
        })?;
        let has_conflict = parsed.mergeable.eq_ignore_ascii_case("CONFLICTING");
        let labels = parsed
            .labels
            .into_iter()
            .map(|label| label.name)
            .filter(|name| !name.is_empty())
            .collect();
        let url = if parsed.url.is_empty() {
            pr.url.clone()
        } else {
            parsed.url
        };
        Ok(PrMetadata {
            forge: ForgeKind::GitHub,
            repo: pr.repo_slug(),
            pr_number: parsed.number,
            url,
            title: parsed.title,
            description_md: parsed.body,
            author: parsed.author.map_or_else(String::new, |val| val.login),
            state: parsed.state,
            labels,
            base_ref: parsed.base_ref_name,
            head_ref: parsed.head_ref_name,
            base_sha: parsed.base_ref_oid,
            head_sha: parsed.head_ref_oid,
            mergeable: parsed.mergeable,
            has_conflict,
        })
    }

    fn fetch_head_sha(&self, pr: &PrCoordinate, account_login: Option<&str>) -> io::Result<String> {
        let token = match account_login {
            Some(login) => Some(github::resolve_gh_token(&pr.host, login)?),
            None => None,
        };
        let repo_arg = github_repo_arg(pr);
        let num_str = pr.number.to_string();
        let out = github::run_gh(
            &[
                "pr",
                "view",
                &num_str,
                "-R",
                &repo_arg,
                "--json",
                "headRefOid",
            ],
            &pr.host,
            token.as_deref(),
        )?;
        let parsed: GhHeadShaJson = serde_json::from_slice(&out.stdout).map_err(|err| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("bad gh pr view headRefOid JSON: {err}"),
            )
        })?;
        Ok(parsed.head_ref_oid)
    }

    fn post_review(
        &self,
        pr: &PrCoordinate,
        submission: &ForgeReviewSubmission,
        account_login: Option<&str>,
    ) -> io::Result<ForgeReviewResult> {
        let token = match account_login {
            Some(login) => Some(github::resolve_gh_token(&pr.host, login)?),
            None => None,
        };
        let payload = build_github_review_payload(submission);
        let payload_bytes = serde_json::to_vec(&payload).map_err(io::Error::other)?;
        let endpoint = format!("repos/{}/{}/pulls/{}/reviews", pr.owner, pr.repo, pr.number);

        let mut cmd = Command::new("gh");
        let _: &mut Command = cmd
            .args(["api", &endpoint, "--method", "POST", "--input", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if pr.host == "github.com" {
            if let Some(tok) = token.as_deref() {
                let _: &mut Command = cmd.env("GH_TOKEN", tok);
            }
        } else {
            let _: &mut Command = cmd.env("GH_HOST", &pr.host);
            if let Some(tok) = token.as_deref() {
                let _: &mut Command = cmd.env("GH_ENTERPRISE_TOKEN", tok);
            }
        }
        let mut child = cmd.spawn()?;
        if let Some(mut stdin) = child.stdin.take() {
            stdin.write_all(&payload_bytes)?;
        }
        let output = child.wait_with_output()?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(io::Error::other(format!(
                "gh api {endpoint} failed: {stderr}"
            )));
        }
        let review_url = serde_json::from_slice::<Value>(&output.stdout)
            .ok()
            .and_then(|val| {
                val.get("html_url")
                    .and_then(Value::as_str)
                    .map(str::to_owned)
            });
        Ok(ForgeReviewResult {
            review_url,
            posted_comments: submission.comments.len(),
            commit_id: submission.commit_id.clone(),
        })
    }
}

/// Formats `-R` repository specifier for `gh` (`owner/repo` or `host/owner/repo`).
fn github_repo_arg(pr: &PrCoordinate) -> String {
    if pr.host == "github.com" {
        pr.repo_slug()
    } else {
        format!("{}/{}/{}", pr.host, pr.owner, pr.repo)
    }
}

/// Static singleton for [`GitHubForge`].
static GITHUB_FORGE: GitHubForge = GitHubForge;

/// Returns the [`CodeForge`] implementation for `kind`.
pub(crate) fn forge_for_kind(kind: ForgeKind) -> &'static dyn CodeForge {
    match kind {
        ForgeKind::GitHub => &GITHUB_FORGE,
    }
}

/// Attempts to parse `raw_url` against all registered [`CodeForge`] backends.
pub(crate) fn parse_any_pr_url(raw_url: &str) -> Option<PrCoordinate> {
    GITHUB_FORGE.parse_pr_url(raw_url)
}

#[cfg(test)]
mod tests {
    use super::{
        CodeForge as _, DraftReviewComment, ForgeKind, ForgeReviewSubmission, GitHubForge,
        ReviewEvent, build_github_review_payload, format_comments_as_markdown, parse_any_pr_url,
    };

    #[test]
    fn parses_github_pr_urls_and_rejects_unknown_urls() {
        let forge = GitHubForge;
        assert_eq!(forge.kind(), ForgeKind::GitHub);

        let standard = forge
            .parse_pr_url("https://github.com/acme-org/widget-core/pull/128/files?w=1")
            .expect("standard GitHub PR URL");
        assert_eq!(standard.forge, ForgeKind::GitHub);
        assert_eq!(standard.host, "github.com");
        assert_eq!(standard.owner, "acme-org");
        assert_eq!(standard.repo, "widget-core");
        assert_eq!(standard.number, 128);
        assert_eq!(
            standard.url,
            "https://github.com/acme-org/widget-core/pull/128"
        );
        assert_eq!(
            standard.queue_id(),
            "pr:github:github.com/acme-org/widget-core#128"
        );

        let enterprise = parse_any_pr_url("https://git.corp.example/platform/service/pull/77")
            .expect("enterprise PR URL");
        assert_eq!(enterprise.host, "git.corp.example");
        assert_eq!(enterprise.repo_slug(), "platform/service");
        assert_eq!(enterprise.number, 77);

        // Non-PR URLs and unknown formats must be rejected cleanly.
        assert!(parse_any_pr_url("https://github.com/acme-org/widget-core/issues/128").is_none());
        assert!(parse_any_pr_url("https://github.com/acme-org/widget-core").is_none());
        assert!(parse_any_pr_url("https://example.invalid/not-a-pr").is_none());
        assert!(parse_any_pr_url("ftp://github.com/acme-org/widget-core/pull/128").is_none());
        assert!(parse_any_pr_url("./local/repo").is_none());
        assert!(parse_any_pr_url("").is_none());
    }

    #[test]
    fn formats_comments_as_markdown_and_builds_anchored_github_review_payload() {
        let comments = vec![
            DraftReviewComment {
                file: "src/router.rs".to_owned(),
                line: 42,
                side: "RIGHT".to_owned(),
                symbol: Some("dispatch_request".to_owned()),
                code_line: Some("    let timeout = cfg.retry_ms;".to_owned()),
                body: "Guard against zero timeout before multiplying.".to_owned(),
            },
            DraftReviewComment {
                file: "src/config.rs".to_owned(),
                line: 17,
                side: "LEFT".to_owned(),
                symbol: None,
                code_line: None,
                body: "Keep old default documented in changelog.".to_owned(),
            },
        ];

        let md = format_comments_as_markdown(&comments, Some("abcdef1234567890"));
        assert!(md.contains("_Anchored to commit `abcdef1`_"));
        assert!(md.contains("### src/router.rs:L42 (dispatch_request)"));
        assert!(md.contains("> `let timeout = cfg.retry_ms;`"));
        assert!(md.contains("Guard against zero timeout before multiplying."));
        assert!(md.contains("### src/config.rs:L17"));

        let submission = ForgeReviewSubmission {
            commit_id: "abcdef1234567890".to_owned(),
            event: ReviewEvent::RequestChanges,
            body: "Two small fixes before merge.".to_owned(),
            comments,
        };
        let payload = build_github_review_payload(&submission);
        assert_eq!(payload["commit_id"], "abcdef1234567890");
        assert_eq!(payload["event"], "REQUEST_CHANGES");
        assert_eq!(payload["body"], "Two small fixes before merge.");
        let arr = payload["comments"].as_array().expect("comments array");
        assert_eq!(arr.len(), 2);
        assert_eq!(arr[0]["path"], "src/router.rs");
        assert_eq!(arr[0]["line"], 42_i32);
        assert_eq!(arr[0]["side"], "RIGHT");
        assert_eq!(arr[1]["path"], "src/config.rs");
        assert_eq!(arr[1]["line"], 17_i32);
        assert_eq!(arr[1]["side"], "LEFT");
    }
}
