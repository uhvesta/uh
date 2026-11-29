//! Scoped structural AST diff powered by [`seated_tree`] and on-demand Dijkstra graph search.
//!
//! Given Base and Head source slices for a matched scope (function, method, closure, or type
//! declaration) and its [`tree_sitter::Language`], this crate parses both sides using
//! [`seated_tree::SeatedParser`], lowers each syntax tree into a compact whitespace-invariant
//! structural tree of atoms and delimited lists, and computes a minimum-cost structural edit
//! path with a strict vertex budget fallback.

extern crate alloc;

mod dijkstra;
mod syntax;

use alloc::string::String;
use alloc::vec::Vec;

use seated_tree::SeatedParser;
use serde::Serialize;
use tree_sitter::Language;

use crate::syntax::SyntaxArena;

/// Default maximum number of graph states popped before falling back to line diff.
pub const DEFAULT_VERTEX_BUDGET: usize = 500_000;

/// Options controlling structural AST diff execution.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[expect(
    clippy::exhaustive_structs,
    reason = "plain configuration struct with Default impl"
)]
pub struct AstDiffOptions {
    /// Maximum number of search states to pop before returning `fallback = true`.
    pub vertex_budget: usize,
    /// 1-based starting line number of the Base slice in its source file.
    pub base_line_offset: u32,
    /// 1-based starting line number of the Head slice in its source file.
    pub head_line_offset: u32,
}

impl Default for AstDiffOptions {
    fn default() -> Self {
        Self {
            vertex_budget: DEFAULT_VERTEX_BUDGET,
            base_line_offset: 1,
            head_line_offset: 1,
        }
    }
}

impl AstDiffOptions {
    /// Creates options with explicit 1-based file-relative starting line offsets.
    #[must_use]
    pub const fn with_line_offsets(base_line_offset: u32, head_line_offset: u32) -> Self {
        Self {
            vertex_budget: DEFAULT_VERTEX_BUDGET,
            base_line_offset: if base_line_offset == 0 {
                1
            } else {
                base_line_offset
            },
            head_line_offset: if head_line_offset == 0 {
                1
            } else {
                head_line_offset
            },
        }
    }

    /// Overrides the maximum search state budget.
    #[must_use]
    pub const fn with_vertex_budget(mut self, vertex_budget: usize) -> Self {
        self.vertex_budget = vertex_budget;
        self
    }
}

/// Classification of a highlighted structural AST token change.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
#[expect(
    clippy::exhaustive_enums,
    reason = "closed set of structural token diff kinds"
)]
pub enum AstChangeKind {
    /// Token exists only on the Base side (deleted).
    Removed,
    /// Token exists only on the Head side (inserted).
    Added,
    /// Token was replaced by another token at an aligned position.
    Replaced,
}

/// One highlighted token span in 1-based line and 1-based UTF-16 column coordinates.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[expect(
    clippy::exhaustive_structs,
    reason = "serializable JSON DTO for AST token highlights"
)]
pub struct AstSpan {
    /// 1-based file-relative start line.
    pub start_line: u32,
    /// 1-based start column (inclusive, UTF-16 code units).
    pub start_col: u32,
    /// 1-based file-relative end line.
    pub end_line: u32,
    /// 1-based end column (exclusive, UTF-16 code units).
    pub end_col: u32,
    /// 1-based scope-relative start line.
    pub scope_start_line: u32,
    /// 1-based scope-relative end line.
    pub scope_end_line: u32,
    /// Structural change kind (`added`, `removed`, or `replaced`).
    pub kind: AstChangeKind,
}

/// Serializable result of a scoped structural AST diff.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[expect(
    clippy::exhaustive_structs,
    reason = "serializable JSON DTO returned by diff_scope and /api/ast-diff"
)]
pub struct AstDiffResult {
    /// Changed token spans on the Base (old) side, sorted by position.
    pub base_spans: Vec<AstSpan>,
    /// Changed token spans on the Head (new) side, sorted by position.
    pub head_spans: Vec<AstSpan>,
    /// Pairs of `(base_line, head_line)` (1-based file-relative) containing unchanged matched tokens.
    pub aligned_lines: Vec<(u32, u32)>,
    /// `true` if parsing failed or the vertex budget was exceeded.
    pub fallback: bool,
    /// Optional machine-readable reason when `fallback` is `true`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fallback_reason: Option<String>,
    /// Number of graph states popped during search.
    pub states_popped: usize,
}

impl AstDiffResult {
    /// Creates a clean fallback result signaling the caller to use standard line diff.
    #[must_use]
    pub fn fallback(reason: &str, states_popped: usize) -> Self {
        Self {
            base_spans: Vec::new(),
            head_spans: Vec::new(),
            aligned_lines: Vec::new(),
            fallback: true,
            fallback_reason: Some(String::from(reason)),
            states_popped,
        }
    }
}

/// Synthetic class wrapper prefix used when a standalone member snippet fails to parse cleanly
/// at top level (e.g. a bare Java method outside its enclosing class declaration).
const CLASS_WRAP_PREFIX: &str = "class __scope__ {\n";
/// Synthetic class wrapper suffix paired with [`CLASS_WRAP_PREFIX`].
const CLASS_WRAP_SUFFIX: &str = "\n}\n";

/// Parses `source` into a [`SyntaxArena`], retrying inside a synthetic `class __scope__ { ... }`
/// wrapper if the raw top-level parse contains syntax errors.
///
/// The wrapped parse is accepted only when it succeeds with zero syntax errors; wrapper tokens
/// are excluded via [`SyntaxArena::from_seated_tree_window`] so all byte spans and line numbers
/// remain exact relative to `source`.
fn parse_scope_arena<'src>(
    parser: &mut SeatedParser,
    source: &'src str,
) -> Option<SyntaxArena<'src>> {
    let (raw_has_error, raw_arena) = parser
        .parse_with(source, |tree| {
            let has_error = tree.root_node().has_error();
            let arena = SyntaxArena::from_seated_tree(source, tree);
            (has_error, arena)
        })
        .ok()?;

    if !raw_has_error {
        return Some(raw_arena);
    }

    let mut wrapped = String::with_capacity(
        CLASS_WRAP_PREFIX
            .len()
            .saturating_add(source.len())
            .saturating_add(CLASS_WRAP_SUFFIX.len()),
    );
    wrapped.push_str(CLASS_WRAP_PREFIX);
    wrapped.push_str(source);
    wrapped.push_str(CLASS_WRAP_SUFFIX);

    if let Ok(Some(clean_arena)) = parser.parse_with(&wrapped, |tree| {
        if tree.root_node().has_error() {
            None
        } else {
            Some(SyntaxArena::from_seated_tree_window(
                source,
                tree,
                CLASS_WRAP_PREFIX.len(),
            ))
        }
    }) {
        return Some(clean_arena);
    }

    Some(raw_arena)
}

/// Computes a structural AST diff between `base_source` and `head_source` using `seated-tree`.
///
/// If parsing fails on either side or the vertex budget in `options` is exceeded, this function
/// never panics and returns an [`AstDiffResult`] with `fallback: true`.
#[must_use]
pub fn diff_scope(
    base_source: &str,
    head_source: &str,
    language: &Language,
    options: AstDiffOptions,
) -> AstDiffResult {
    let Ok(mut parser) = SeatedParser::new(language) else {
        return AstDiffResult::fallback("language_version_mismatch", 0);
    };
    let Some(left_arena) = parse_scope_arena(&mut parser, base_source) else {
        return AstDiffResult::fallback("parse_failed", 0);
    };
    let Some(right_arena) = parse_scope_arena(&mut parser, head_source) else {
        return AstDiffResult::fallback("parse_failed", 0);
    };

    dijkstra::run_search(&left_arena, &right_arena, options)
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use alloc::vec::Vec;
    use core::fmt::Write as _;

    use tree_sitter::Language;

    use super::{AstChangeKind, AstDiffOptions, AstSpan, diff_scope};

    fn rust_lang() -> Language {
        tree_sitter_rust::LANGUAGE.into()
    }

    fn java_lang() -> Language {
        tree_sitter_java::LANGUAGE.into()
    }

    fn span_texts<'src>(source: &'src str, spans: &[AstSpan]) -> Vec<&'src str> {
        let lines: Vec<&'src str> = source.lines().collect();
        spans
            .iter()
            .filter_map(|span| {
                let line_idx = usize::try_from(span.scope_start_line.saturating_sub(1)).ok()?;
                let line = lines.get(line_idx)?;
                let start = usize::try_from(span.start_col.saturating_sub(1)).ok()?;
                let end = usize::try_from(span.end_col.saturating_sub(1)).ok()?;
                line.get(start..end)
            })
            .collect()
    }

    #[test]
    fn formatting_and_line_wrapping_are_zero_change() {
        let base = "fn compute(alpha: i32, beta: i32) -> i32 {\n    let sum = alpha + beta;\n    sum * 2\n}\n";
        let head = "\
fn compute(
    alpha: i32,
    beta: i32,
) -> i32 {
        let   sum   =
            alpha
            + beta;
    sum * 2
}
";
        let result = diff_scope(
            base,
            head,
            &rust_lang(),
            AstDiffOptions::with_line_offsets(10, 20),
        );
        assert!(!result.fallback, "should not fallback: {result:?}");
        // Only the optional trailing comma after `beta: i32` may appear on head;
        // verify zero changes when punctuation is identical!
        let head_no_trailing_comma = "\
fn compute(
    alpha: i32,
    beta: i32
) -> i32 {
        let   sum   =
            alpha
            + beta;
    sum * 2
}
";
        let exact = diff_scope(
            base,
            head_no_trailing_comma,
            &rust_lang(),
            AstDiffOptions::with_line_offsets(10, 20),
        );
        assert!(!exact.fallback);
        assert!(
            exact.base_spans.is_empty(),
            "expected zero base spans, got {:?}",
            exact.base_spans
        );
        assert!(
            exact.head_spans.is_empty(),
            "expected zero head spans, got {:?}",
            exact.head_spans
        );
        assert!(
            exact.aligned_lines.contains(&(10, 20)),
            "expected file-relative aligned line (10, 20), got {:?}",
            exact.aligned_lines
        );
    }

    #[test]
    fn wrapping_block_inside_if_highlights_only_wrapper() {
        let base = "\
fn process(flag: bool, item: i32) -> i32 {
    let scaled = item * 3;
    helper(scaled)
}
";
        let head = "\
fn process(flag: bool, item: i32) -> i32 {
    if flag {
        let scaled = item * 3;
        helper(scaled)
    }
}
";
        let result = diff_scope(base, head, &rust_lang(), AstDiffOptions::default());
        assert!(!result.fallback);
        assert!(
            result.base_spans.is_empty(),
            "wrapping should not mark any base tokens removed: {:?}",
            span_texts(base, &result.base_spans)
        );
        let added = span_texts(head, &result.head_spans);
        assert_eq!(added, vec!["if", "flag", "{", "}"]);
        assert!(
            result
                .head_spans
                .iter()
                .all(|span| span.kind == AstChangeKind::Added)
        );
    }

    #[test]
    fn identifier_and_literal_replacement_highlights_only_changed_tokens() {
        let base =
            "fn compute(val: i32) -> i32 {\n    let out = old_helper(val) + 10;\n    out\n}\n";
        let head =
            "fn compute(val: i32) -> i32 {\n    let out = new_helper(val) + 42;\n    out\n}\n";
        let result = diff_scope(
            base,
            head,
            &rust_lang(),
            AstDiffOptions::with_line_offsets(100, 100),
        );
        assert!(!result.fallback);
        assert_eq!(
            span_texts(base, &result.base_spans),
            vec!["old_helper", "10"]
        );
        assert_eq!(
            span_texts(head, &result.head_spans),
            vec!["new_helper", "42"]
        );
        assert!(
            result
                .base_spans
                .iter()
                .all(|span| span.kind == AstChangeKind::Replaced && span.start_line == 101)
        );
        assert!(
            result
                .head_spans
                .iter()
                .all(|span| span.kind == AstChangeKind::Replaced && span.start_line == 101)
        );
    }

    #[test]
    fn added_and_removed_struct_field_and_function_param_highlight_cleanly() {
        let base = "struct Widget {\n    width: u32,\n    height: u32,\n}\n";
        let head = "struct Widget {\n    width: u32,\n    depth: u32,\n    height: u32,\n}\n";
        let result = diff_scope(base, head, &rust_lang(), AstDiffOptions::default());
        assert!(!result.fallback);
        assert_eq!(result.base_spans, Vec::new());
        let added = span_texts(head, &result.head_spans);
        assert!(added.contains(&"depth"), "expected depth in {added:?}");
        assert!(added.contains(&"u32"), "expected u32 in {added:?}");

        let fn_base = "fn build(first: i32, legacy: bool, second: i32) -> i32 { first + second }\n";
        let fn_head = "fn build(first: i32, second: i32) -> i32 { first + second }\n";
        let fn_res = diff_scope(fn_base, fn_head, &rust_lang(), AstDiffOptions::default());
        assert!(!fn_res.fallback);
        assert_eq!(fn_res.head_spans, Vec::new());
        let removed = span_texts(fn_base, &fn_res.base_spans);
        assert!(
            removed.contains(&"legacy"),
            "expected legacy in {removed:?}"
        );
        assert!(removed.contains(&"bool"), "expected bool in {removed:?}");
    }

    #[test]
    fn huge_synthetic_input_triggers_budget_fallback_cleanly() {
        let mut base = String::from("fn massive() {\n");
        let mut head = String::from("fn massive() {\n");
        for idx in 0_u32..120_u32 {
            writeln!(
                base,
                "    let a_{idx} = compute_alpha({idx}, {});",
                idx.saturating_mul(2)
            )
            .expect("write to String");
            writeln!(
                head,
                "    let b_{idx} = compute_beta({}, {idx});",
                idx.saturating_add(7)
            )
            .expect("write to String");
        }
        base.push_str("}\n");
        head.push_str("}\n");

        let result = diff_scope(
            &base,
            &head,
            &rust_lang(),
            AstDiffOptions::default().with_vertex_budget(500),
        );
        assert!(result.fallback, "expected budget fallback");
        assert_eq!(result.fallback_reason.as_deref(), Some("budget_exceeded"));
        assert_eq!(result.base_spans, Vec::new());
        assert_eq!(result.head_spans, Vec::new());
        assert!(result.states_popped > 500);
    }

    #[test]
    fn standalone_java_method_with_three_edits_avoids_fallback() {
        let base = "\
    private void verifyTask(String key, long timeoutMs) {
        final Entry entry = registry.find(key);
        if (entry == null) {
            return;
        }
        final Status status = entry.getStatus();
        final boolean ready = validator.check(status, timeoutMs);
        if (!ready) {
            scheduler.retry(key, timeoutMs);
        }
        metrics.record(key, status);
    }";
        let head = "\
    private void verifyTask(String key, long timeoutMs) throws CustomException {
        final Entry entry = registry.find(key);
        if (entry == null) {
            return;
        }
        final Status status = entry.getStatus();
        final boolean ready = validator.check(() -> status, timeoutMs);
        if (!ready) {
            scheduler.retry(key, Clock.now());
        }
        metrics.record(key, status);
    }";

        let result = diff_scope(
            base,
            head,
            &java_lang(),
            AstDiffOptions::with_line_offsets(687, 765),
        );
        assert!(
            !result.fallback,
            "expected structural diff without fallback, got fallback_reason={:?}, states_popped={}",
            result.fallback_reason, result.states_popped
        );
        assert!(
            result.states_popped < 5_000,
            "expected low states_popped (< 5000), got {}",
            result.states_popped
        );
        let removed = span_texts(base, &result.base_spans);
        let added = span_texts(head, &result.head_spans);
        assert_eq!(removed, vec!["timeoutMs"]);
        assert_eq!(
            added,
            vec![
                "throws",
                "CustomException",
                "(",
                ")",
                "->",
                "Clock",
                ".",
                "now",
                "(",
                ")"
            ]
        );
        // Verify wrapper-stripped line numbers remain exact (no +1 line shift).
        assert!(
            result
                .head_spans
                .iter()
                .any(|span| span.start_line == 765 && span.scope_start_line == 1),
            "expected throws clause on file line 765 / scope line 1: {:?}",
            result.head_spans
        );
        assert!(
            result
                .base_spans
                .iter()
                .all(|span| span.start_line == 695 && span.scope_start_line == 9),
            "expected replaced timeoutMs on file line 695 / scope line 9: {:?}",
            result.base_spans
        );
        assert!(
            result.aligned_lines.contains(&(687, 765))
                && result.aligned_lines.contains(&(688, 766))
                && result.aligned_lines.contains(&(697, 775)),
            "expected aligned file-relative lines without wrapper shift, got {:?}",
            result.aligned_lines
        );
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "synthetic 70-line Java method fixture with four spread-out edits"
    )]
    fn seventy_line_java_method_with_four_spread_edits_stays_fast_without_fallback() {
        let base = "\
    public DispatchOutcome executePipeline(RequestEnvelope envelope, ExecutionPolicy policy) {
        if (envelope == null) {
            return DispatchOutcome.rejected(\"missing_envelope\");
        }
        final String tenantId = envelope.getTenantId();
        final String correlationId = envelope.getCorrelationId();
        if (tenantId == null || tenantId.isEmpty()) {
            auditLog.warn(\"missing tenant for {}\", correlationId);
            return DispatchOutcome.rejected(\"missing_tenant\");
        }
        final EndpointConfig endpoint = configStore.lookup(tenantId);
        if (endpoint == null || !endpoint.isEnabled()) {
            metrics.increment(\"dispatch.disabled\", tenantId);
            return DispatchOutcome.rejected(\"endpoint_disabled\");
        }
        final long startNanos = clock.nanoTime();
        final int maxAttempts = Math.max(1, policy.getMaxAttempts());
        final long baseBackoffMs = policy.getInitialBackoffMs();
        int attempt = 0;
        Throwable lastFailure = null;
        while (attempt < maxAttempts) {
            attempt = attempt + 1;
            try {
                final PayloadFrame frame = serializer.encode(envelope.getPayload(), endpoint.getFormat());
                final Headers headers = headerBuilder.create(tenantId, correlationId, attempt);
                final TransportResult raw = transport.send(endpoint.getAddress(), headers, frame);
                if (raw.isSuccess()) {
                    final long elapsedMs = clock.elapsedMillis(startNanos);
                    metrics.recordLatency(\"dispatch.ok\", tenantId, elapsedMs);
                    metrics.increment(\"dispatch.attempts\", attempt);
                    auditLog.debug(\"delivered {} on attempt {}\", correlationId, attempt);
                    return DispatchOutcome.accepted(raw.getReceiptId(), elapsedMs);
                }
                if (raw.isPermanentRejection()) {
                    metrics.increment(\"dispatch.permanent_reject\", tenantId);
                    auditLog.warn(\"permanent rejection for {}: {}\", correlationId, raw.getReason());
                    return DispatchOutcome.rejected(raw.getReason());
                }
                lastFailure = new TransientFailure(raw.getStatusCode(), raw.getReason());
            } catch (TransportException err) {
                lastFailure = err;
                if (err instanceof RetryableFailure) {
                    final long delayMs = backoffCalculator.compute(baseBackoffMs, attempt);
                    metrics.increment(\"dispatch.retryable\", tenantId);
                    auditLog.info(\"retrying {} after {}ms\", correlationId, delayMs);
                    sleeper.sleepQuietly(delayMs);
                    continue;
                }
                metrics.increment(\"dispatch.non_retryable\", tenantId);
                auditLog.error(\"aborting {} due to transport error\", correlationId, err);
                break;
            } catch (SerializationException err) {
                metrics.increment(\"dispatch.serialization_error\", tenantId);
                auditLog.error(\"failed to encode payload for {}\", correlationId, err);
                return DispatchOutcome.failed(\"serialization_error\", err);
            }
            final long fallbackDelayMs = backoffCalculator.compute(baseBackoffMs, attempt);
            if (fallbackDelayMs > 0L) {
                sleeper.sleepQuietly(fallbackDelayMs);
            }
        }
        final long totalElapsedMs = clock.elapsedMillis(startNanos);
        metrics.recordLatency(\"dispatch.exhausted\", tenantId, totalElapsedMs);
        auditLog.error(\"exhausted {} attempts for {}\", attempt, correlationId);
        if (lastFailure != null) {
            return DispatchOutcome.failed(\"attempts_exhausted\", lastFailure);
        }
        return DispatchOutcome.failed(\"unknown_failure\", null);
    }";

        let head = "\
    public DispatchOutcome executePipeline(RequestEnvelope envelope, ExecutionPolicy policy) {
        if (envelope == null) {
            return DispatchOutcome.rejected(\"missing_envelope\");
        }
        final String tenantId = envelope.getTenantId();
        final String correlationId = envelope.getCorrelationId();
        if (tenantId == null || tenantId.isEmpty()) {
            auditLog.warn(\"missing tenant for {}\", correlationId);
            return DispatchOutcome.rejected(\"missing_tenant\");
        }
        final EndpointConfig endpoint = configStore.lookup(tenantId);
        if (endpoint == null || !endpoint.isEnabled()) {
            metrics.increment(\"dispatch.disabled\", tenantId);
            return DispatchOutcome.rejected(\"endpoint_disabled\");
        }
        final long startNanos = clock.nanoTime();
        final int maxAttempts = Math.max(1, policy.getMaxAttempts());
        final long baseBackoffMs = policy.getInitialBackoffMs();
        int attempt = 0;
        Throwable lastFailure = null;
        while (attempt < maxAttempts) {
            attempt = attempt + 1;
            try {
                final String targetAddress = endpoint.getAddress();
                final PayloadFrame frame = serializer.encode(envelope.getPayload(), endpoint.getFormat());
                final Headers headers = headerBuilder.create(tenantId, correlationId, attempt);
                final TransportResult raw = transport.send(targetAddress, headers, frame);
                if (raw.isSuccess()) {
                    final long elapsedMs = clock.elapsedMillis(startNanos);
                    metrics.recordLatency(\"dispatch.ok\", tenantId, elapsedMs);
                    metrics.increment(\"dispatch.attempts\", attempt);
                    auditLog.debug(\"delivered {} on attempt {}\", correlationId, attempt);
                    return DispatchOutcome.accepted(raw.getReceiptId(), elapsedMs);
                }
                if (raw.isPermanentRejection()) {
                    metrics.increment(\"dispatch.permanent_reject\", tenantId);
                    auditLog.warn(\"permanent rejection for {}: {}\", correlationId, raw.getReason());
                    return DispatchOutcome.rejected(raw.getReason());
                }
                lastFailure = new TransientFailure(raw.getStatusCode(), raw.getReason());
            } catch (TransportException err) {
                lastFailure = err;
                if (err instanceof RetryableFailure retryable) {
                    final long delayMs = backoffCalculator.compute(baseBackoffMs, retryable.getSuggestedDelayMs());
                    metrics.increment(\"dispatch.retryable\", tenantId);
                    auditLog.info(\"retrying {} after {}ms\", correlationId, delayMs);
                    sleeper.sleepQuietly(delayMs);
                    continue;
                }
                metrics.increment(\"dispatch.non_retryable\", tenantId);
                auditLog.error(\"aborting {} due to transport error\", correlationId, err);
                break;
            } catch (SerializationException | IllegalArgumentException err) {
                metrics.increment(\"dispatch.serialization_error\", tenantId);
                auditLog.error(\"failed to encode payload for {}\", correlationId, err);
                return DispatchOutcome.failed(\"serialization_error\", err);
            }
            final long fallbackDelayMs = backoffCalculator.compute(baseBackoffMs, attempt);
            if (fallbackDelayMs > 0L) {
                sleeper.sleepQuietly(fallbackDelayMs);
            }
        }
        final long totalElapsedMs = clock.elapsedMillis(startNanos);
        metrics.recordLatency(\"dispatch.exhausted\", tenantId, totalElapsedMs);
        auditLog.error(\"exhausted {} attempts for {}\", attempt, correlationId);
        if (lastFailure != null) {
            return DispatchOutcome.failed(\"attempts_exhausted\", lastFailure, totalElapsedMs);
        }
        return DispatchOutcome.failed(\"unknown_failure\", null);
    }";

        let result = diff_scope(
            base,
            head,
            &java_lang(),
            AstDiffOptions::with_line_offsets(100, 100),
        );
        assert!(
            !result.fallback,
            "expected structural diff without fallback, got fallback_reason={:?}, states_popped={}",
            result.fallback_reason, result.states_popped
        );
        assert!(
            result.states_popped < 5_000,
            "expected states_popped < 5000, got {}",
            result.states_popped
        );
        let added = span_texts(head, &result.head_spans);
        assert!(
            added.contains(&"targetAddress"),
            "expected targetAddress in {added:?}"
        );
        assert!(
            added.contains(&"retryable"),
            "expected retryable in {added:?}"
        );
        assert!(
            added.contains(&"IllegalArgumentException"),
            "expected IllegalArgumentException in {added:?}"
        );
        assert!(
            added.contains(&"totalElapsedMs"),
            "expected totalElapsedMs in {added:?}"
        );
    }
}
