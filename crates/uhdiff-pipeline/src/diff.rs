//! Git diff parsing, historical tree extraction, changed-node marking, and `--bridges` slicing.

use alloc::borrow::Cow;
use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use core::fmt;
use std::io::{self, BufRead as _, BufReader, BufWriter, Read as _, Write as _};
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use crate::pipeline;
use uhdiff_hir::edge::DispatchKind;
use uhdiff_hir::language::Registry;
use uhdiff_hir::parse::discover::WorkspaceMeta;
use uhdiff_index::ExtractedFile;
use uhdiff_report::{Dag, DagEdge, DagNode};

/// Persistent `git cat-file --batch` worker process for reading blobs without per-file `fork+exec`.
pub struct GitCatFileBatch {
    /// Running `git cat-file --batch` child process.
    child: Child,
    /// Buffered stdin pipe for writing object specs (`<oid>` or `<rev>:<path>`).
    stdin: Option<BufWriter<ChildStdin>>,
    /// Buffered stdout pipe for reading `<oid> <type> <size>\n<bytes>\n` responses.
    stdout: BufReader<ChildStdout>,
    /// Reusable line buffer for reading response headers.
    header_buf: String,
}

impl fmt::Debug for GitCatFileBatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GitCatFileBatch").finish_non_exhaustive()
    }
}

impl Drop for GitCatFileBatch {
    fn drop(&mut self) {
        // Close stdin first so `git cat-file --batch` observes EOF and exits cleanly.
        drop(self.stdin.take());
        drop(self.child.wait());
    }
}

impl GitCatFileBatch {
    /// Spawns a persistent `git -C <root> cat-file --batch` process.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if spawning `git` fails or stdio pipes cannot be attached.
    pub fn spawn(root: &Path) -> io::Result<Self> {
        let mut child = Command::new("git")
            .arg("-C")
            .arg(root)
            .args(["cat-file", "--batch"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| io::Error::other("git cat-file --batch missing stdin pipe"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| io::Error::other("git cat-file --batch missing stdout pipe"))?;
        Ok(Self {
            child,
            stdin: Some(BufWriter::new(stdin)),
            stdout: BufReader::new(stdout),
            header_buf: String::new(),
        })
    }

    /// Reads the raw bytes of a single git blob identified by `spec` (`<oid>` or `<rev>:<path>`).
    ///
    /// Returns `Ok(None)` if the object is missing, not a `blob`, or larger than `max_bytes`.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if writing to or reading from the `git cat-file` pipes fails.
    pub fn read_blob_bytes(
        &mut self,
        spec: &str,
        max_bytes: Option<u64>,
    ) -> io::Result<Option<Vec<u8>>> {
        if spec.is_empty() || spec.contains(['\n', '\r']) {
            return Ok(None);
        }
        let Some(stdin) = self.stdin.as_mut() else {
            return Ok(None);
        };
        writeln!(stdin, "{spec}")?;
        stdin.flush()?;

        self.header_buf.clear();
        let bytes_read = self.stdout.read_line(&mut self.header_buf)?;
        if bytes_read == 0 {
            return Ok(None);
        }
        let header = self.header_buf.trim_end_matches(['\r', '\n']);
        let mut parts = header.split_ascii_whitespace();
        let (Some(oid), Some(kind), Some(size_str), None) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            return Ok(None);
        };
        if !oid.bytes().all(|byte| byte.is_ascii_hexdigit())
            || !matches!(kind, "blob" | "tree" | "commit" | "tag")
        {
            return Ok(None);
        }
        let Ok(size) = size_str.parse::<u64>() else {
            return Ok(None);
        };

        let too_large = max_bytes.is_some_and(|limit| size > limit);
        if kind != "blob" || too_large {
            let _: u64 = io::copy(
                &mut self.stdout.by_ref().take(size.saturating_add(1)),
                &mut io::sink(),
            )?;
            return Ok(None);
        }

        let Ok(len) = usize::try_from(size) else {
            let _: u64 = io::copy(
                &mut self.stdout.by_ref().take(size.saturating_add(1)),
                &mut io::sink(),
            )?;
            return Ok(None);
        };
        let mut buf = vec![0_u8; len];
        self.stdout.read_exact(&mut buf)?;
        let mut trailing_newline = [0_u8; 1];
        self.stdout.read_exact(&mut trailing_newline)?;
        Ok(Some(buf))
    }

    /// Reads a git blob identified by `spec` as a UTF-8 string (lossily replacing invalid bytes).
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if writing to or reading from the `git cat-file` pipes fails.
    pub fn read_blob_lossy(
        &mut self,
        spec: &str,
        max_bytes: Option<u64>,
    ) -> io::Result<Option<String>> {
        let Some(bytes) = self.read_blob_bytes(spec, max_bytes)? else {
            return Ok(None);
        };
        let text = String::from_utf8(bytes)
            .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned());
        Ok(Some(text))
    }

    /// Reads `<rev>:<rel_path>` from the batch process as a UTF-8 string (lossy on invalid UTF-8).
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if writing to or reading from the `git cat-file` pipes fails.
    pub fn read_rev_path_lossy(
        &mut self,
        rev: &str,
        rel_path: &str,
        max_bytes: Option<u64>,
    ) -> io::Result<Option<String>> {
        let spec = format!("{rev}:{rel_path}");
        self.read_blob_lossy(&spec, max_bytes)
    }
}

/// A single matching rule for selective bridge filtering (`--bridge-include` / `--bridge-exclude`).
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum BridgeRule {
    /// Matches any bridge where `from_lang == lang || to_lang == lang`.
    Lang(String),
    /// Matches any bridge between two languages in either direction.
    Pair(String, String),
    /// Matches same-language bridges (`from_lang == to_lang`).
    Same,
    /// Matches cross-language bridges (`from_lang != to_lang`).
    Cross,
}

impl BridgeRule {
    /// Parses a bridge rule specification (`"<lang>"`, `"<lang_a>:<lang_b>"`, `"same"`, `"cross"`).
    ///
    /// # Errors
    ///
    /// Returns an error description if `raw` is empty or has a malformed `a:b` pair.
    pub fn parse(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim().to_ascii_lowercase();
        if trimmed.is_empty() {
            return Err("bridge rule cannot be empty".to_owned());
        }
        if trimmed == "same" {
            return Ok(Self::Same);
        }
        if trimmed == "cross" {
            return Ok(Self::Cross);
        }
        if let Some((left, right)) = trimmed.split_once(':') {
            if right.contains(':') {
                return Err(format!("invalid bridge pair rule '{raw}': too many ':'"));
            }
            let first = normalize_lang_id(left);
            let second = normalize_lang_id(right);
            if first.is_empty() || second.is_empty() {
                return Err(format!(
                    "invalid bridge pair rule '{raw}': both languages must be non-empty"
                ));
            }
            return Ok(Self::Pair(first, second));
        }
        Ok(Self::Lang(normalize_lang_id(&trimmed)))
    }

    /// Returns `true` when this rule matches an edge from `from_lang` to `to_lang`.
    #[must_use]
    pub fn matches(&self, from_lang: &str, to_lang: &str) -> bool {
        match self {
            Self::Lang(lang) => from_lang == lang || to_lang == lang,
            Self::Pair(first, second) => {
                (from_lang == first && to_lang == second)
                    || (from_lang == second && to_lang == first)
            }
            Self::Same => !from_lang.is_empty() && from_lang == to_lang,
            Self::Cross => !from_lang.is_empty() && !to_lang.is_empty() && from_lang != to_lang,
        }
    }
}

/// Selective include/exclude filter for synthesized `Bridge` edges and excluded cross-language
/// direct edges.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct BridgeFilter {
    /// If non-empty, a bridge `(from_lang, to_lang)` is kept only if it matches at least one rule.
    pub include: Vec<BridgeRule>,
    /// Any bridge (or direct cross-language edge) matching any rule here is dropped.
    pub exclude: Vec<BridgeRule>,
}

impl BridgeFilter {
    /// Creates an empty [`BridgeFilter`] that allows all bridges.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            include: Vec::new(),
            exclude: Vec::new(),
        }
    }
    /// Returns `true` when both `include` and `exclude` are empty (default, keep all bridges).
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.include.is_empty() && self.exclude.is_empty()
    }

    /// Returns `true` when a bridge between `from_lang` and `to_lang` is kept by this filter.
    #[must_use]
    pub fn allows(&self, from_lang: &str, to_lang: &str) -> bool {
        if !self.include.is_empty()
            && !self
                .include
                .iter()
                .any(|rule| rule.matches(from_lang, to_lang))
        {
            return false;
        }
        !self.is_excluded(from_lang, to_lang)
    }

    /// Returns `true` when `(from_lang, to_lang)` matches at least one `exclude` rule.
    #[must_use]
    pub fn is_excluded(&self, from_lang: &str, to_lang: &str) -> bool {
        self.exclude
            .iter()
            .any(|rule| rule.matches(from_lang, to_lang))
    }

    /// Parses raw include/exclude rule strings into a [`BridgeFilter`].
    ///
    /// # Errors
    ///
    /// Returns an error description if any rule string is invalid.
    pub fn from_specs(include: &[String], exclude: &[String]) -> Result<Self, String> {
        let mut inc = Vec::with_capacity(include.len());
        for spec in include {
            inc.push(BridgeRule::parse(spec)?);
        }
        let mut exc = Vec::with_capacity(exclude.len());
        for spec in exclude {
            exc.push(BridgeRule::parse(spec)?);
        }
        Ok(Self {
            include: inc,
            exclude: exc,
        })
    }
}

/// Normalizes common language aliases to canonical adapter IDs.
fn normalize_lang_id(raw: &str) -> String {
    match raw.trim() {
        "rs" => "rust".to_owned(),
        "py" => "python".to_owned(),
        "typescript" => "ts".to_owned(),
        "javascript" => "js".to_owned(),
        "c++" | "cc" | "cxx" => "cpp".to_owned(),
        "bazel" | "bzl" => "starlark".to_owned(),
        "protobuf" => "proto".to_owned(),
        other => other.to_owned(),
    }
}

/// Position inside the hunk currently being read by [`parse_unified_patch`].
#[derive(Debug, Clone, Copy)]
struct HunkCursor {
    /// Old-side lines still expected in this hunk (`-` and context lines).
    old_left: u32,
    /// New-side lines still expected in this hunk (`+` and context lines).
    new_left: u32,
    /// 1-based new-side line number the next `+` or context line has.
    next_new: u32,
    /// Whether a run of deleted lines has been read that no added line has replaced yet.
    pending_deletion: bool,
    /// Whether the header's counts are used up and body-like lines are still being read (a
    /// hand-written patch whose counts are too small).
    overflow: bool,
}

impl HunkCursor {
    /// Whether every line announced by the hunk header has been read.
    const fn is_done(self) -> bool {
        self.old_left == 0 && self.new_left == 0
    }

    /// Ends a run of deleted lines that no added line replaced: a pure deletion is recorded at
    /// the new-side line just before it (nothing when it is at the top of the file).
    fn flush_deletion(&mut self, file: Option<&str>, changed: &mut BTreeMap<String, Vec<u32>>) {
        if !self.pending_deletion {
            return;
        }
        self.pending_deletion = false;
        let before = self.next_new.saturating_sub(1);
        if before >= 1
            && let Some(path) = file
        {
            changed.entry(path.to_owned()).or_default().push(before);
        }
    }
}

/// Parses a unified diff (with any context size, e.g. `-U0` or default `-U3`)
/// into `rel_path -> sorted changed new-side 1-based line numbers`.
///
/// Every hunk is read by the line counts in its `@@ -a,b +c,d @@` header, so body lines whose
/// content starts with `-- ` or `++ ` are never mistaken for file headers. An added line is
/// recorded at its own new-side line; deleted lines followed by added lines are replaced by
/// them and add nothing more. A pure deletion (deleted lines followed by a context line or the
/// end of the hunk) is recorded at the new-side line just before the deletion point, whatever
/// the context size: the head callable that still contains that line held the deleted lines (a
/// deletion inside a body, or of a body's last lines). A callable that merely starts on the
/// line after a deletion is not marked by it, and a deletion at the very top of a file marks
/// nothing. When a hand-written hunk holds more lines than its header counts, the extra lines
/// that look like hunk lines (and are not `--- `/`+++ `/`@@ ` headers) are still read.
///
/// File paths come from the `+++` header: a C-quoted path (`"b/caf\303\251.py"`, as git prints
/// non-ASCII and special names) is unquoted, a `<TAB>timestamp` suffix (GNU `diff -u`, `hg`,
/// `svn`) is cut, and one `b/` prefix is stripped. ANSI color escapes are ignored.
#[must_use]
pub fn parse_unified_patch(patch: &str) -> BTreeMap<String, Vec<u32>> {
    let mut changed: BTreeMap<String, Vec<u32>> = BTreeMap::new();
    let mut current_file: Option<String> = None;
    let mut hunk: Option<HunkCursor> = None;

    for raw_line in patch.lines() {
        let stripped = strip_ansi_escapes(raw_line);
        let line = stripped.as_ref();

        if let Some(mut cursor) = hunk {
            if cursor.overflow && !is_overflow_body_line(line) {
                cursor.flush_deletion(current_file.as_deref(), &mut changed);
                hunk = None;
                parse_header_line(line, &mut current_file, &mut hunk);
                continue;
            }
            // Some tools drop the leading space of an empty context line.
            let marker = line.as_bytes().first().copied().unwrap_or(b' ');
            match marker {
                b' ' => {
                    cursor.flush_deletion(current_file.as_deref(), &mut changed);
                    cursor.old_left = cursor.old_left.saturating_sub(1);
                    cursor.new_left = cursor.new_left.saturating_sub(1);
                    cursor.next_new = cursor.next_new.saturating_add(1);
                }
                b'+' => {
                    cursor.pending_deletion = false;
                    if let Some(path) = current_file.as_deref() {
                        changed
                            .entry(path.to_owned())
                            .or_default()
                            .push(cursor.next_new);
                    }
                    cursor.new_left = cursor.new_left.saturating_sub(1);
                    cursor.next_new = cursor.next_new.saturating_add(1);
                }
                b'-' => {
                    cursor.pending_deletion = true;
                    cursor.old_left = cursor.old_left.saturating_sub(1);
                }
                b'\\' => {
                    // `\ No newline at end of file`: not a content line.
                }
                _ => {
                    // A malformed or truncated hunk: fall back to header parsing.
                    cursor.flush_deletion(current_file.as_deref(), &mut changed);
                    hunk = None;
                    parse_header_line(line, &mut current_file, &mut hunk);
                    continue;
                }
            }
            if cursor.is_done() && !cursor.overflow {
                // Keep reading body-like lines past the counts; a deletion is flushed by the
                // next context or header line.
                cursor.overflow = true;
            }
            hunk = Some(cursor);
            continue;
        }

        parse_header_line(line, &mut current_file, &mut hunk);
    }
    if let Some(mut cursor) = hunk {
        cursor.flush_deletion(current_file.as_deref(), &mut changed);
    }

    for lines in changed.values_mut() {
        lines.sort_unstable();
        lines.dedup();
    }
    changed
}

/// Whether `line`, read after a hunk's counts are used up, still looks like a hunk line.
fn is_overflow_body_line(line: &str) -> bool {
    match line.as_bytes().first() {
        Some(b' ' | b'\\') => true,
        // `-- ` alone is the signature separator `git format-patch` ends a mail with.
        Some(b'-') => !line.starts_with("--- ") && line != "-- ",
        Some(b'+') => !line.starts_with("+++ "),
        _ => false,
    }
}

/// Interprets one line outside a hunk: a `+++` new-file header or an `@@` hunk header.
fn parse_header_line(line: &str, current_file: &mut Option<String>, hunk: &mut Option<HunkCursor>) {
    if line.starts_with("diff ") {
        *current_file = None;
        return;
    }
    if let Some(rest) = line.strip_prefix("+++ ") {
        *current_file = parse_patch_path(rest);
        return;
    }
    if line.starts_with("@@ ") {
        *hunk = parse_hunk_header(line).filter(|cursor| !cursor.is_done());
    }
}

/// Removes ANSI SGR escape sequences (`ESC [ ... m`) from `line`, borrowing when there are none.
fn strip_ansi_escapes(line: &str) -> Cow<'_, str> {
    if !line.contains('\u{1b}') {
        return Cow::Borrowed(line);
    }
    let mut out = String::with_capacity(line.len());
    let mut chars = line.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\u{1b}' && chars.peek() == Some(&'[') {
            let _: Option<char> = chars.next();
            for next in chars.by_ref() {
                if next.is_ascii_alphabetic() {
                    break;
                }
            }
            continue;
        }
        out.push(ch);
    }
    Cow::Owned(out)
}

/// Parses the path of a `+++ <path>` header (`None` for `/dev/null`).
fn parse_patch_path(rest: &str) -> Option<String> {
    let raw = rest.trim_end_matches('\r');
    let path = if raw.starts_with('"') {
        unquote_c_path(raw)?
    } else {
        // `+++ path<TAB>timestamp` (GNU diff, hg, svn): the path ends at the first TAB.
        raw.split_once('\t')
            .map_or(raw, |(path, _)| path)
            .trim_end()
            .to_owned()
    };
    if path == "/dev/null" || path.is_empty() {
        return None;
    }
    Some(
        path.strip_prefix("b/")
            .map_or_else(|| path.clone(), str::to_owned),
    )
}

/// Decodes a git C-style quoted path (`"..."` with `\ooo` octal bytes, `\"`, `\\`, `\t`, `\n`
/// and friends), ignoring anything after the closing quote.
fn unquote_c_path(quoted: &str) -> Option<String> {
    let body = quoted.strip_prefix('"')?;
    let mut bytes: Vec<u8> = Vec::with_capacity(body.len());
    let mut iter = body.bytes();
    while let Some(byte) = iter.next() {
        match byte {
            b'"' => return Some(String::from_utf8_lossy(&bytes).into_owned()),
            b'\\' => {
                let escaped = iter.next()?;
                let decoded = match escaped {
                    b'a' => 0x07,
                    b'b' => 0x08,
                    b'f' => 0x0c,
                    b'n' => b'\n',
                    b'r' => b'\r',
                    b't' => b'\t',
                    b'v' => 0x0b,
                    b'0'..=b'7' => {
                        let mut value = u32::from(escaped.wrapping_sub(b'0'));
                        for _ in 0_u8..2 {
                            let digit = iter.next()?;
                            if !(b'0'..=b'7').contains(&digit) {
                                return None;
                            }
                            value = value
                                .saturating_mul(8)
                                .saturating_add(u32::from(digit.wrapping_sub(b'0')));
                        }
                        u8::try_from(value).ok()?
                    }
                    other => other,
                };
                bytes.push(decoded);
            }
            other => bytes.push(other),
        }
    }
    None
}

/// Runs `git -C <root> diff -U0 <base> <head>` and returns the raw patch text.
///
/// The output is made independent of user configuration: no color, no external diff driver
/// or textconv, fixed `a/` / `b/` prefixes, rename detection on, and paths relative to `root`
/// (so a `root` below the repository top level matches node file paths).
///
/// # Errors
///
/// Returns [`io::Error`] if `git` fails to execute or returns a non-zero status.
pub fn git_patch(root: &Path, base: &str, head: &str) -> io::Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args([
            "-c",
            "core.quotePath=true",
            "-c",
            "diff.noprefix=false",
            "-c",
            "diff.mnemonicPrefix=false",
            "diff",
            "--no-color",
            "--no-ext-diff",
            "--no-textconv",
            "--relative",
            "--find-renames",
            "--src-prefix=a/",
            "--dst-prefix=b/",
            "-U0",
            base,
            head,
            "--",
        ])
        .output()?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(io::Error::other(format!("git diff failed: {stderr}")));
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Extracts all supported source files and workspace manifests directly from a git revision
/// (`git ls-tree -r -z` + parallel `git cat-file --batch`), completely ignoring any dirty
/// working-tree files.
///
/// # Errors
///
/// Returns [`io::Error`] if `git ls-tree` fails.
pub fn extract_from_git_rev(
    root: &Path,
    rev: &str,
    registry: &Registry,
    include_tests: bool,
) -> io::Result<(Vec<ExtractedFile>, WorkspaceMeta)> {
    pipeline::extract_from_git_rev_parallel(root, rev, registry, include_tests)
}

/// Marks changed nodes on `dag` and, when `bridges` is `true`, slices the DAG to changed
/// nodes while synthesizing `Bridge` edges across unchanged intermediates.
pub fn apply_diff_to_dag(dag: &mut Dag, changed_lines: &BTreeMap<String, Vec<u32>>, bridges: bool) {
    apply_diff_to_dag_with_filter(dag, changed_lines, bridges, None, &BridgeFilter::default());
}

/// Marks changed nodes on `dag` and, when `bridges` is `true`, slices the DAG to changed
/// nodes while synthesizing `Bridge` edges filtered by `filter`.
///
/// Uses `registry` to map each node's file path to its canonical language adapter ID when
/// `filter` is non-empty. Also drops direct cross-language edges whose endpoints match
/// `filter.exclude`.
pub fn apply_diff_to_dag_with_filter(
    dag: &mut Dag,
    changed_lines: &BTreeMap<String, Vec<u32>>,
    bridges: bool,
    registry: Option<&Registry>,
    filter: &BridgeFilter,
) {
    apply_diff_to_dag_with_code(dag, changed_lines, bridges, registry, filter, None);
}

/// [`apply_diff_to_dag_with_filter`], told more about the touched files ([`SourceDetail`]).
///
/// A line between two functions then does not mark the file's initializer, and a comment
/// directly above a declaration marks it ([`changed_node_flags_with_code`]).
pub fn apply_diff_to_dag_with_code(
    dag: &mut Dag,
    changed_lines: &BTreeMap<String, Vec<u32>>,
    bridges: bool,
    registry: Option<&Registry>,
    filter: &BridgeFilter,
    code: Option<&SourceDetail>,
) {
    let mut changed_ids: BTreeSet<String> = BTreeSet::new();

    let flags = changed_node_flags_with_code(dag, changed_lines, code);
    for (node, is_changed) in dag.nodes.iter_mut().zip(flags) {
        node.changed = is_changed;
        if is_changed {
            let _: bool = changed_ids.insert(node.id.clone());
        }
    }

    if !bridges {
        return;
    }

    let lang_by_id: BTreeMap<String, &str> = if !filter.is_empty()
        && let Some(reg) = registry
    {
        dag.nodes
            .iter()
            .filter_map(|node| {
                reg.adapter_for(Path::new(&node.file))
                    .map(|adapter| (node.id.clone(), adapter.id()))
            })
            .collect()
    } else {
        BTreeMap::new()
    };

    let bridge_pairs = synthesize_bridge_pairs(&dag.edges, &changed_ids);

    // Filter nodes, edges, and intra-SCC edges down to the changed slice + synthesized Bridge edges.
    dag.nodes.retain(|node| changed_ids.contains(&node.id));
    let retained_members: BTreeSet<String> = dag
        .nodes
        .iter()
        .flat_map(|node| node.members.iter().cloned())
        .collect();
    dag.edges.retain(|edge| {
        if !changed_ids.contains(&edge.from) || !changed_ids.contains(&edge.to) {
            return false;
        }
        if !filter.exclude.is_empty()
            && let (Some(&from_lang), Some(&to_lang)) =
                (lang_by_id.get(&edge.from), lang_by_id.get(&edge.to))
            && from_lang != to_lang
            && filter.is_excluded(from_lang, to_lang)
        {
            return false;
        }
        true
    });
    dag.intra_scc_edges.retain(|edge| {
        retained_members.contains(&edge.from) && retained_members.contains(&edge.to)
    });
    dag.external_boundaries.clear();

    for ((from, to), (from_member, to_member)) in bridge_pairs {
        if !filter.is_empty() {
            let from_lang = lang_by_id.get(&from).copied().unwrap_or("");
            let to_lang = lang_by_id.get(&to).copied().unwrap_or("");
            if !filter.allows(from_lang, to_lang) {
                continue;
            }
        }
        let mut bridge = DagEdge::new(from, to, DispatchKind::Bridge, Vec::new());
        bridge.from_member = from_member;
        bridge.to_member = to_member;
        dag.edges.push(bridge);
    }
    dag.edges.sort_by(|left, right| {
        left.from
            .cmp(&right.from)
            .then_with(|| left.to.cmp(&right.to))
            .then_with(|| left.dispatch.cmp(&right.dispatch))
    });

    recompute_sliced_layers(dag);
    dag.stats.edges = dag.edges.len();
}

/// One located callable behind a DAG node: `(file, start_line, end_line, is_initializer)`.
type LocatedSpan<'dag> = (&'dag str, u32, u32, bool);

/// The callables a node stands for, each with its own location: a recursive group's members
/// ([`uhdiff_report::DagNode::member_spans`]), otherwise the node itself.
fn node_spans(node: &DagNode) -> Vec<LocatedSpan<'_>> {
    if node.member_spans.is_empty() {
        return vec![(
            node.file.as_str(),
            node.start_line,
            node.end_line,
            node.is_initializer,
        )];
    }
    node.member_spans
        .iter()
        .map(|member| {
            (
                member.file.as_str(),
                member.start_line,
                member.end_line,
                member.is_initializer,
            )
        })
        .collect()
}

/// Computes `changed` for every node of `dag`, in node order.
///
/// A node is changed when a changed line falls inside any callable it stands for (every member
/// of a recursive group counts). An initializer callable's span runs from its first to its
/// last initialization statement and so covers unrelated functions in between: a line marks
/// it only when no non-initializer callable of the same file contains that line.
#[must_use]
pub fn changed_node_flags(dag: &Dag, changed_lines: &BTreeMap<String, Vec<u32>>) -> Vec<bool> {
    changed_node_flags_with_code(dag, changed_lines, None)
}

/// The initializers of one file by their span `(start_line, end_line)`, each with the line
/// range of every one of its call sites.
type InitializerSites = BTreeMap<(u32, u32), Vec<(u32, u32)>>;

/// Where the code of each initializer callable is: the lines of its own call sites and
/// function references, which is all an initializer is made of
/// ([`uhdiff_hir::hir::Callable::is_initializer`]).
///
/// An initializer's span runs from its first statement to its last and so covers the
/// functions written in between and the gaps around them. With this, a changed line marks an
/// initializer only when it is in a stretch of the initializer's own code: a run of lines
/// between two neighbouring functions (or an end of the span) that holds at least one of its
/// call sites. A comment or a blank line between two functions, in a stretch that holds
/// none, marks nothing.
#[derive(Debug, Clone, Default)]
#[non_exhaustive]
pub struct InitializerCode {
    /// Per file and per initializer span `(start_line, end_line)`: the line range of each of
    /// its call sites.
    by_file: BTreeMap<String, InitializerSites>,
}

impl InitializerCode {
    /// Reads the initializers of `files` and the lines of their call sites.
    #[must_use]
    pub fn from_files<'file, I>(files: I) -> Self
    where
        I: IntoIterator<Item = &'file ExtractedFile>,
    {
        let mut by_file: BTreeMap<String, InitializerSites> = BTreeMap::new();
        for file in files {
            let mut of_file = InitializerSites::new();
            for (idx, callable) in file.hir.callables.iter().enumerate() {
                if !callable.is_initializer {
                    continue;
                }
                let sites = of_file
                    .entry((callable.span.start_line, callable.span.end_line))
                    .or_default();
                sites.extend(
                    file.hir
                        .calls
                        .iter()
                        .filter(|site| site.enclosing_callable == Some(idx))
                        .map(|site| (site.span.start_line, site.span.end_line)),
                );
            }
            if !of_file.is_empty() {
                drop(by_file.insert(file.rel_path.clone(), of_file));
            }
        }
        Self { by_file }
    }

    /// One initializer of `file` spanning `span`, with the line ranges of its call sites.
    #[cfg(test)]
    fn of(file: &str, span: (u32, u32), sites: &[(u32, u32)]) -> Self {
        let mut of_file = BTreeMap::new();
        drop(of_file.insert(span, sites.to_vec()));
        let mut by_file = BTreeMap::new();
        drop(by_file.insert(file.to_owned(), of_file));
        Self { by_file }
    }

    /// The call-site line ranges of the initializer of `file` spanning `start..=end`, or
    /// `None` when nothing is known about it (it then counts as code throughout).
    fn sites(&self, file: &str, start: u32, end: u32) -> Option<&[(u32, u32)]> {
        self.by_file
            .get(file)?
            .get(&(start, end))
            .map(Vec::as_slice)
    }
}

/// What marking a diff needs to know about the touched files beyond the spans of the nodes.
///
/// - Where the code of each initializer is ([`InitializerCode`]).
/// - Where the comment directly above each declaration starts. A declaration's span starts
///   at its first attribute, annotation, decorator or keyword in every language; the comment
///   block right above that line (`//`, `///`, `/* .. */`, `/** .. */`, `#`), with no blank
///   line in between, documents the declaration and is part of it for a diff, in every
///   language alike. A changed comment line marks the declaration under it.
#[derive(Debug, Clone, Default)]
pub struct SourceDetail {
    /// The code of the initializers.
    initializers: InitializerCode,
    /// Per file: the start line of a declaration, and the first line of the comment block
    /// directly above it (only declarations that have one).
    doc_starts: BTreeMap<String, BTreeMap<u32, u32>>,
}

impl From<InitializerCode> for SourceDetail {
    fn from(initializers: InitializerCode) -> Self {
        Self {
            initializers,
            doc_starts: BTreeMap::new(),
        }
    }
}

impl SourceDetail {
    /// Reads what a diff needs from `files` (the extracted files a diff touches).
    /// `source_of` gives the text of a file by its path, or `None` when it cannot be read:
    /// its declarations then have no comment lines.
    #[must_use]
    pub fn from_files<F>(files: &[&ExtractedFile], mut source_of: F) -> Self
    where
        F: FnMut(&str) -> Option<String>,
    {
        let mut doc_starts: BTreeMap<String, BTreeMap<u32, u32>> = BTreeMap::new();
        for file in files {
            let Some(source) = source_of(&file.rel_path) else {
                continue;
            };
            let lines: Vec<&str> = source.lines().collect();
            // `#` starts a comment or an attribute, except where it starts a preprocessor
            // directive.
            let hash_comments = !matches!(file.language_id, "c" | "cpp");
            let declared = file
                .hir
                .callables
                .iter()
                .filter(|callable| !callable.is_initializer)
                .map(|callable| callable.span.start_line)
                .chain(file.hir.types.iter().map(|decl| decl.span.start_line));
            let mut of_file: BTreeMap<u32, u32> = BTreeMap::new();
            for start in declared {
                let doc_start = leading_comment_start(&lines, start, hash_comments);
                if doc_start < start {
                    let _: Option<u32> = of_file.insert(start, doc_start);
                }
            }
            if !of_file.is_empty() {
                drop(doc_starts.insert(file.rel_path.clone(), of_file));
            }
        }
        Self {
            initializers: InitializerCode::from_files(files.iter().copied()),
            doc_starts,
        }
    }

    /// The line a declaration of `file` starting at `start` begins at for a diff: the first
    /// line of the comment block directly above it, or `start` itself.
    fn declaration_start(&self, file: &str, start: u32) -> u32 {
        self.doc_starts
            .get(file)
            .and_then(|of_file| of_file.get(&start))
            .copied()
            .unwrap_or(start)
    }
}

/// The first line (1-based) of the comment block that ends on the line right above
/// `start`, or `start` when that line is no comment. A blank line ends the block.
/// `hash_comments` says whether `#` starts a comment line.
fn leading_comment_start(lines: &[&str], start: u32, hash_comments: bool) -> u32 {
    let text_of = |line: u32| {
        usize::try_from(line)
            .ok()
            .and_then(|number| number.checked_sub(1))
            .and_then(|at| lines.get(at))
            .map(|text| text.trim())
    };
    let mut first = start;
    let mut line = start;
    // Inside a `/* .. */` block whose opening line is still above.
    let mut in_block = false;
    while line > 1 {
        line = line.saturating_sub(1);
        let Some(text) = text_of(line) else { break };
        if in_block {
            if text.starts_with("/*") {
                in_block = false;
                first = line;
            } else if text.contains("/*") {
                // The block opens after code on that line: not a comment of its own.
                break;
            } else {
                // A line of the block.
            }
        } else if text.starts_with("//")
            || (hash_comments && text.starts_with('#'))
            || (text.starts_with("/*") && text.ends_with("*/"))
        {
            first = line;
        } else if text.ends_with("*/") && !text.contains("/*") {
            in_block = true;
        } else {
            break;
        }
    }
    first
}

/// [`changed_node_flags`], told more about the touched files ([`SourceDetail`]).
///
/// That is where the code of each initializer is (see [`InitializerCode`] for what then
/// counts as a change to one) and which comment lines belong to the declaration under them.
/// Without it (`None`, or for a file it does not know) every line of an initializer's span
/// outside the other callables counts, and a declaration starts at its span.
#[must_use]
pub fn changed_node_flags_with_code(
    dag: &Dag,
    changed_lines: &BTreeMap<String, Vec<u32>>,
    detail: Option<&SourceDetail>,
) -> Vec<bool> {
    let code = detail.map(|known| &known.initializers);
    let spans: Vec<Vec<LocatedSpan<'_>>> = dag
        .nodes
        .iter()
        .map(|node| {
            let mut located = node_spans(node);
            if let Some(known) = detail {
                for (file, start, _, is_init) in &mut located {
                    if !*is_init {
                        *start = known.declaration_start(file, *start);
                    }
                }
            }
            located
        })
        .collect();
    let mut plain_by_file: BTreeMap<&str, Vec<(u32, u32)>> = BTreeMap::new();
    for &(file, start, end, is_init) in spans.iter().flatten() {
        if !is_init && changed_lines.contains_key(file) {
            plain_by_file.entry(file).or_default().push((start, end));
        }
    }
    // Whether `line`, inside the initializer of `file` spanning `start..=end`, is the
    // initializer's own code.
    let marks_initializer = |file: &str, start: u32, end: u32, line: u32| {
        let plain = plain_by_file.get(file).map_or(&[][..], Vec::as_slice);
        if plain.iter().any(|&(from, to)| from <= line && line <= to) {
            return false;
        }
        let Some(sites) = code.and_then(|known| known.sites(file, start, end)) else {
            return true;
        };
        // The stretch of lines around `line` up to the nearest function on either side.
        let stretch_start = plain
            .iter()
            .filter(|&&(_, to)| to < line)
            .map(|&(_, to)| to.saturating_add(1))
            .fold(start, u32::max);
        let stretch_end = plain
            .iter()
            .filter(|&&(from, _)| from > line)
            .map(|&(from, _)| from.saturating_sub(1))
            .fold(end, u32::min);
        sites
            .iter()
            .any(|&(from, to)| from <= stretch_end && stretch_start <= to)
    };
    spans
        .iter()
        .map(|node_spans| {
            node_spans.iter().any(|&(file, start, end, is_init)| {
                changed_lines.get(file).is_some_and(|lines| {
                    lines.iter().any(|&line| {
                        start <= line
                            && line <= end
                            && (!is_init || marks_initializer(file, start, end, line))
                    })
                })
            })
        })
        .collect()
}

/// The members a bridge leaves and enters: `(from_member, to_member)`, each `None` unless that
/// end of the bridge is a recursive group.
type BridgeMembers = (Option<String>, Option<String>);

/// Synthesizes `(from, to)` bridge pairs between changed nodes reachable through at least one
/// unchanged intermediate node (excluding pairs already linked by a direct changed-to-changed edge).
///
/// Each pair comes with the members of its ends, as a direct edge states them: the member of
/// a `from` group that makes the first call of the path, and the member of a `to` group that
/// the last call of the path reaches. Of several paths between one pair, the first one found
/// breadth-first over the edges in their order decides (a shortest one), so the answer is the
/// same on every run.
fn synthesize_bridge_pairs(
    edges: &[DagEdge],
    changed_ids: &BTreeSet<String>,
) -> BTreeMap<(String, String), BridgeMembers> {
    let mut adj: BTreeMap<&str, Vec<&DagEdge>> = BTreeMap::new();
    let mut direct_changed_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    for edge in edges {
        adj.entry(edge.from.as_str()).or_default().push(edge);
        if changed_ids.contains(&edge.from) && changed_ids.contains(&edge.to) {
            let _: bool = direct_changed_pairs.insert((edge.from.clone(), edge.to.clone()));
        }
    }

    let mut bridge_pairs: BTreeMap<(String, String), BridgeMembers> = BTreeMap::new();
    for start in changed_ids {
        let mut visited: BTreeSet<&str> = BTreeSet::new();
        // An unchanged node reached from `start`, with the member of `start` whose call began
        // the path to it.
        let mut queue: VecDeque<(&str, Option<&str>)> = VecDeque::new();
        if let Some(first_hops) = adj.get(start.as_str()) {
            for first_hop in first_hops {
                let next = first_hop.to.as_str();
                if !changed_ids.contains(next) && visited.insert(next) {
                    queue.push_back((next, first_hop.from_member.as_deref()));
                }
            }
        }

        while let Some((curr, from_member)) = queue.pop_front() {
            if let Some(hops) = adj.get(curr) {
                for hop in hops {
                    let next = hop.to.as_str();
                    if next == start.as_str() {
                        continue;
                    }
                    if changed_ids.contains(next) {
                        let pair = (start.clone(), next.to_owned());
                        if !direct_changed_pairs.contains(&pair) {
                            let _: &mut BridgeMembers =
                                bridge_pairs.entry(pair).or_insert_with(|| {
                                    (from_member.map(str::to_owned), hop.to_member.clone())
                                });
                        }
                        continue;
                    }
                    if visited.insert(next) {
                        queue.push_back((next, from_member));
                    }
                }
            }
        }
    }
    bridge_pairs
}

/// Recomputes bottom-up `topo_layer` on a sliced DAG with the same rule as the full graph.
///
/// The full graph's layers order every edge downwards except a `non_virtual` call that closes
/// an override cycle (`Sub.m` calling `super.m()`), which points up or sideways. The slice
/// keeps that order: an edge (kept or bridged) counts for layering only when it points down
/// in the full graph's layers, so the counted edges form a DAG and every node's layer is
/// `1 + max(layer of a counted callee)`, `0` without one. An edge that does not count (the
/// cycle-closing super call, or a bridge synthesized across one) is the only kind of edge
/// whose `from` layer is not above its `to` layer.
fn recompute_sliced_layers(dag: &mut Dag) {
    let full_layer: BTreeMap<&str, u32> = dag
        .nodes
        .iter()
        .map(|node| (node.id.as_str(), node.topo_layer))
        .collect();
    let mut callees: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for edge in &dag.edges {
        if let (Some(&from_full), Some(&to_full)) = (
            full_layer.get(edge.from.as_str()),
            full_layer.get(edge.to.as_str()),
        ) && from_full > to_full
        {
            callees
                .entry(edge.from.as_str())
                .or_default()
                .push(edge.to.as_str());
        }
    }

    // Counted edges strictly decrease the full layer: visiting nodes by ascending full layer
    // visits every counted callee before its callers.
    let mut order: Vec<(u32, &str)> = full_layer.iter().map(|(&id, &layer)| (layer, id)).collect();
    order.sort_unstable();
    let mut layer_by_id: BTreeMap<&str, u32> = BTreeMap::new();
    for &(_, id) in &order {
        let layer = callees.get(id).map_or(0, |targets| {
            targets
                .iter()
                .map(|target| {
                    layer_by_id
                        .get(target)
                        .copied()
                        .unwrap_or(0)
                        .saturating_add(1)
                })
                .max()
                .unwrap_or(0)
        });
        let _: Option<u32> = layer_by_id.insert(id, layer);
    }
    let new_layers: Vec<u32> = dag
        .nodes
        .iter()
        .map(|node| layer_by_id.get(node.id.as_str()).copied().unwrap_or(0))
        .collect();
    for (node, layer) in dag.nodes.iter_mut().zip(new_layers) {
        node.topo_layer = layer;
    }
}

/// Parses a hunk header `@@ -a[,b] +c[,d] @@` into a [`HunkCursor`] (a missing count is `1`).
///
/// A new-side count of `0` means `c` names the line *before* the (pure deletion) hunk.
fn parse_hunk_header(header: &str) -> Option<HunkCursor> {
    let mut tokens = header.strip_prefix("@@ ")?.split_whitespace();
    let old_token = tokens.next()?.strip_prefix('-')?;
    let new_token = tokens.next()?.strip_prefix('+')?;
    let parse_range = |token: &str| -> Option<(u32, u32)> {
        match token.split_once(',') {
            Some((start, count)) => Some((start.parse().ok()?, count.parse().ok()?)),
            None => Some((token.parse().ok()?, 1)),
        }
    };
    let (_, old_count) = parse_range(old_token)?;
    let (new_start, new_count) = parse_range(new_token)?;
    let next_new = if new_count == 0 {
        new_start.saturating_add(1)
    } else {
        new_start.max(1)
    };
    Some(HunkCursor {
        old_left: old_count,
        new_left: new_count,
        next_new,
        pending_deletion: false,
        overflow: false,
    })
}

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use std::path::Path;
    use std::process::{self, Command};
    use std::{env, fs};

    use uhdiff_hir::edge::DispatchKind;
    use uhdiff_hir::hir;
    use uhdiff_hir::language::{Adapter, Registry};
    use uhdiff_hir::parse::treesitter::ParseError;
    use uhdiff_report::{Dag, DagEdge, DagNode, DagNodeKind};

    use super::{
        BridgeFilter, BridgeRule, GitCatFileBatch, InitializerCode, SourceDetail,
        apply_diff_to_dag, apply_diff_to_dag_with_filter, changed_node_flags,
        changed_node_flags_with_code, leading_comment_start, parse_unified_patch,
    };
    use uhdiff_report::DagMember;

    /// `(file, lines)` pairs of a parsed patch, for compact assertions.
    fn parsed(patch: &str) -> Vec<(String, Vec<u32>)> {
        parse_unified_patch(patch).into_iter().collect()
    }

    fn one(file: &str, lines: &[u32]) -> Vec<(String, Vec<u32>)> {
        vec![(file.to_owned(), lines.to_vec())]
    }

    #[test]
    fn a_deletion_is_anchored_to_the_line_before_it_at_any_context_size() {
        // `b()` loses its last line `log(x)` (old line 7); new-side `x = 1` is line 6.
        let u0 = "diff --git a/m.py b/m.py\n--- a/m.py\n+++ b/m.py\n@@ -7 +6,0 @@ def b():\n-    log(x)\n";
        let u3 = concat!(
            "diff --git a/m.py b/m.py\n--- a/m.py\n+++ b/m.py\n",
            "@@ -4,7 +4,6 @@ def a():\n \n def b():\n     x = 1\n-    log(x)\n \n \n def c():\n",
        );
        assert_eq!(parsed(u0), one("m.py", &[6]));
        assert_eq!(parsed(u3), one("m.py", &[6]));
    }

    #[test]
    fn a_deleted_function_marks_neither_neighbour() {
        let u3 = concat!(
            "--- a/m.py\n+++ b/m.py\n",
            "@@ -2,10 +2,5 @@ def a():\n     return 1\n \n \n",
            "-def b():\n-    x = 1\n-    log(x)\n-\n-\n def c():\n     return 3\n",
        );
        // Anchored at new line 4 (the blank line before `def c():` at line 5).
        assert_eq!(parsed(u3), one("m.py", &[4]));
        let mut dag = Dag {
            nodes: vec![
                DagNode {
                    start_line: 1,
                    end_line: 2,
                    ..make_node("m.py::a", "m.py")
                },
                DagNode {
                    start_line: 5,
                    end_line: 6,
                    ..make_node("m.py::c", "m.py")
                },
            ],
            ..Dag::default()
        };
        apply_diff_to_dag(&mut dag, &parse_unified_patch(u3), false);
        assert!(
            dag.nodes.iter().all(|node| !node.changed),
            "{:?}",
            dag.nodes
        );
    }

    #[test]
    fn hunk_body_lines_starting_with_dashes_or_pluses_are_not_file_headers() {
        let patch = concat!(
            "--- a/q.py\n+++ b/q.py\n",
            "@@ -2,6 +2,6 @@ def query():\n     return \"\"\"\n---- fetch users\n+-- load users\n",
            "     select 1\n \"\"\"\n \n-def other(): return 1\n+def other(): return 2\n",
            "+++ not a header\n",
        );
        // The trailing `+++` line is outside the hunk (its counts are used up) and is a header
        // for a file that has no hunks; the hunk's own lines all count, and each deletion is
        // replaced by the addition after it.
        assert_eq!(parsed(patch), one("q.py", &[3, 7]));
        // A hand-written hunk whose counts are too small still has its extra lines read; a
        // `format-patch` signature after a correct hunk is not one of them.
        let undercounted = "--- a/m.py\n+++ b/m.py\n@@ -1,1 +1,1 @@\n-a\n+b\n c\n-d\n+e\n";
        assert_eq!(parsed(undercounted), one("m.py", &[1, 3]));
        let signed = "--- a/m.py\n+++ b/m.py\n@@ -1,2 +1,2 @@\n-a\n+b\n c\n-- \n2.45.0\n";
        assert_eq!(parsed(signed), one("m.py", &[1]));
        let patch_plus = "--- a/q.py\n+++ b/q.py\n@@ -1,0 +1,2 @@\n+++ x\n+-- y\n";
        assert_eq!(parsed(patch_plus), one("q.py", &[1, 2]));
    }

    #[test]
    fn quoted_tab_suffixed_and_colored_paths_are_parsed() {
        let quoted =
            "--- \"a/caf\\303\\251.py\"\n+++ \"b/caf\\303\\251.py\"\n@@ -1 +1 @@\n-a\n+b\n";
        assert_eq!(parsed(quoted), one("caf\u{e9}.py", &[1]));
        let escaped = "+++ \"b/q\\\"uote.py\"\n@@ -1 +1 @@\n-a\n+b\n";
        assert_eq!(parsed(escaped), one("q\"uote.py", &[1]));
        let tabbed = "--- old/m.py\t2024-01-01 00:00:00\n+++ m.py\t2024-01-02 00:00:00\n@@ -2 +2 @@\n-a\n+b\n";
        assert_eq!(parsed(tabbed), one("m.py", &[2]));
        let spaced = "+++ b/sub dir/sp ace.py\n@@ -1 +1 @@\n-a\n+b\n";
        assert_eq!(parsed(spaced), one("sub dir/sp ace.py", &[1]));
        let colored = concat!(
            "\u{1b}[1mdiff --git a/m.py b/m.py\u{1b}[m\n\u{1b}[1m--- a/m.py\u{1b}[m\n",
            "\u{1b}[1m+++ b/m.py\u{1b}[m\n\u{1b}[36m@@ -3 +3 @@\u{1b}[m\n",
            "\u{1b}[31m-a\u{1b}[m\n\u{1b}[32m+b\u{1b}[m\n",
        );
        assert_eq!(parsed(colored), one("m.py", &[3]));
    }

    fn group_node() -> DagNode {
        DagNode {
            kind: DagNodeKind::RecursiveGroup,
            start_line: 4,
            end_line: 7,
            members: vec!["a.py::omega".to_owned(), "z.py::zeta".to_owned()],
            member_spans: vec![
                DagMember {
                    id: "a.py::omega".to_owned(),
                    kind: DagNodeKind::Callable,
                    file: "a.py".to_owned(),
                    start_line: 4,
                    end_line: 7,
                    is_initializer: false,
                    type_kind: None,
                },
                DagMember {
                    id: "z.py::zeta".to_owned(),
                    kind: DagNodeKind::Callable,
                    file: "z.py".to_owned(),
                    start_line: 12,
                    end_line: 14,
                    is_initializer: false,
                    type_kind: None,
                },
            ],
            ..make_node("scc::a.py::omega", "a.py")
        }
    }

    #[test]
    fn a_change_to_any_member_marks_its_recursive_group() {
        let dag = Dag {
            nodes: vec![group_node()],
            ..Dag::default()
        };
        let mut changed = BTreeMap::new();
        drop(changed.insert("z.py".to_owned(), vec![13]));
        assert_eq!(changed_node_flags(&dag, &changed), vec![true]);
        // A line of the representative's file outside every member is not a change to it.
        let mut elsewhere = BTreeMap::new();
        drop(elsewhere.insert("a.py".to_owned(), vec![9]));
        drop(elsewhere.insert("z.py".to_owned(), vec![4]));
        assert_eq!(changed_node_flags(&dag, &elsewhere), vec![false]);
    }

    #[test]
    fn an_initializer_is_changed_only_by_lines_outside_other_callables() {
        let init = DagNode {
            start_line: 1,
            end_line: 20,
            is_initializer: true,
            ..make_node("m.py::module_init", "m.py")
        };
        let func = DagNode {
            start_line: 5,
            end_line: 8,
            ..make_node("m.py::f", "m.py")
        };
        let dag = Dag {
            nodes: vec![init, func],
            ..Dag::default()
        };
        let mut inside_f = BTreeMap::new();
        drop(inside_f.insert("m.py".to_owned(), vec![6]));
        assert_eq!(changed_node_flags(&dag, &inside_f), vec![false, true]);
        let mut top_level = BTreeMap::new();
        drop(top_level.insert("m.py".to_owned(), vec![12]));
        assert_eq!(changed_node_flags(&dag, &top_level), vec![true, false]);
    }

    /// PIPE3-8. `m.py`: a class-body call on line 11, `meth` on 13-14, `ping` on 17-18, a
    /// comment on 21, `pong` on 23-24 and a module-level call on 27, so the initializer
    /// spans 10-27 and its code is the stretches 10-12 and 25-27.
    #[test]
    fn a_line_between_two_functions_is_no_change_to_the_initializer() {
        let node = |id: &str, start_line: u32, end_line: u32| DagNode {
            start_line,
            end_line,
            ..make_node(id, "m.py")
        };
        let dag = Dag {
            nodes: vec![
                DagNode {
                    is_initializer: true,
                    ..node("m.py::module-init", 10, 27)
                },
                node("m.py::K.meth", 13, 14),
                node("m.py::ping", 17, 18),
                node("m.py::pong", 23, 24),
            ],
            ..Dag::default()
        };
        let code = SourceDetail::from(InitializerCode::of("m.py", (10, 27), &[(11, 11), (27, 27)]));
        let changed = |line: u32, known: Option<&SourceDetail>| {
            let mut lines = BTreeMap::new();
            drop(lines.insert("m.py".to_owned(), vec![line]));
            changed_node_flags_with_code(&dag, &lines, known)
        };
        // The comment between `ping` and `pong`, and the blank lines around it: nothing.
        for gap in [15, 16, 19, 20, 21, 22] {
            assert_eq!(
                changed(gap, Some(&code)),
                vec![false; 4],
                "line {gap} is in no statement of the initializer"
            );
        }
        // Its own statements, and the lines of the stretch they are in.
        for own in [10, 11, 12, 25, 26, 27] {
            assert_eq!(
                changed(own, Some(&code)),
                vec![true, false, false, false],
                "line {own}"
            );
        }
        // A line of a function marks the function only.
        assert_eq!(changed(17, Some(&code)), vec![false, false, true, false]);
        // Told nothing about the initializer, every line outside the functions counts.
        assert_eq!(changed(21, None), vec![true, false, false, false]);
        let other = SourceDetail::from(InitializerCode::of("n.py", (10, 27), &[(11, 11)]));
        assert_eq!(
            changed(21, Some(&other)),
            vec![true, false, false, false],
            "an initializer the table does not know is code throughout"
        );
    }

    /// PIPE3-8. The comment block directly above a declaration is found the same way in
    /// every language; a blank line, or code, ends it.
    #[test]
    fn the_comment_directly_above_a_declaration_is_found() {
        let go = ["package m", "", "// F does.", "// More.", "func F() {}"];
        assert_eq!(leading_comment_start(&go, 5, true), 3);
        let java = [
            "class A {",
            "    /**",
            "     * Doc.",
            "     */",
            "    @Deprecated",
            "    int f() {}",
        ];
        assert_eq!(leading_comment_start(&java, 5, true), 2);
        let one_line_block = ["int x;", "/* doc */", "void f() {}"];
        assert_eq!(leading_comment_start(&one_line_block, 3, true), 2);
        let python = ["x = 1", "", "# about f", "@cache", "def f():"];
        assert_eq!(leading_comment_start(&python, 4, true), 3);
        let detached = ["// a note", "", "func F() {}"];
        assert_eq!(leading_comment_start(&detached, 3, true), 3);
        let code_above = ["var x = 1", "func F() {}"];
        assert_eq!(leading_comment_start(&code_above, 2, true), 2);
        let trailing_block = ["int x; /* starts here", "   ends here */", "void f() {}"];
        assert_eq!(leading_comment_start(&trailing_block, 3, true), 3);
        let directive = ["#define N 1", "void f() {}"];
        assert_eq!(leading_comment_start(&directive, 2, false), 2);
        assert_eq!(leading_comment_start(&directive, 1, true), 1);
    }

    /// PIPE3-7. `a -> b -> scc(c, d)`: with `a` and the group changed, the bridge from `a`
    /// names the member the path enters the group at, and a bridge out of a group names
    /// the member whose call starts the path.
    #[test]
    fn a_bridge_names_the_group_member_it_enters_and_leaves() {
        let group = |id: &str, members: [&str; 2]| DagNode {
            kind: DagNodeKind::RecursiveGroup,
            members: members.iter().map(|&member| member.to_owned()).collect(),
            member_spans: members
                .iter()
                .zip([(30_u32, 31_u32), (40, 41)])
                .map(|(&member, (start_line, end_line))| DagMember {
                    id: member.to_owned(),
                    kind: DagNodeKind::Callable,
                    file: "m.py".to_owned(),
                    start_line,
                    end_line,
                    is_initializer: false,
                    type_kind: None,
                })
                .collect(),
            start_line: 30,
            end_line: 31,
            ..make_node(id, "m.py")
        };
        let plain = |id: &str, start_line: u32| DagNode {
            start_line,
            end_line: start_line.saturating_add(1),
            ..make_node(id, "m.py")
        };
        let edge = |from: &str, to: &str, from_member: Option<&str>, to_member: Option<&str>| {
            let mut made = DagEdge::new(
                from.to_owned(),
                to.to_owned(),
                DispatchKind::Direct,
                vec![1],
            );
            made.from_member = from_member.map(str::to_owned);
            made.to_member = to_member.map(str::to_owned);
            made
        };
        let mut dag = Dag {
            nodes: vec![
                plain("m.py::a", 1),
                plain("m.py::b", 10),
                group("scc::m.py::c", ["m.py::c", "m.py::d"]),
                plain("m.py::e", 50),
                plain("m.py::f", 60),
            ],
            edges: vec![
                edge("m.py::a", "m.py::b", None, None),
                edge("m.py::b", "scc::m.py::c", None, Some("m.py::d")),
                edge("scc::m.py::c", "m.py::e", Some("m.py::c"), None),
                edge("m.py::e", "m.py::f", None, None),
            ],
            ..Dag::default()
        };
        let mut lines = BTreeMap::new();
        // `a`, the group (through its member `d`) and `f`; `b` and `e` are untouched.
        drop(lines.insert("m.py".to_owned(), vec![1, 40, 60]));
        apply_diff_to_dag(&mut dag, &lines, true);
        let bridges: Vec<(&str, &str, Option<&str>, Option<&str>)> = dag
            .edges
            .iter()
            .filter(|bridge| bridge.dispatch == DispatchKind::Bridge)
            .map(|bridge| {
                (
                    bridge.from.as_str(),
                    bridge.to.as_str(),
                    bridge.from_member.as_deref(),
                    bridge.to_member.as_deref(),
                )
            })
            .collect();
        assert_eq!(
            bridges,
            vec![
                // No bridge from `a` to `f`: the way there goes through the changed group.
                ("m.py::a", "scc::m.py::c", None, Some("m.py::d")),
                ("scc::m.py::c", "m.py::f", Some("m.py::c"), None),
            ]
        );
    }

    #[test]
    fn sliced_layers_keep_the_super_call_exemption() {
        // `Base.save` (L1) overrides to `Child.save` (L0); `Child.save` calls `super().save()`.
        let mut dag = Dag {
            nodes: vec![
                DagNode {
                    topo_layer: 1,
                    ..make_node("m.py::Base.save", "m.py")
                },
                DagNode {
                    topo_layer: 0,
                    start_line: 20,
                    end_line: 30,
                    ..make_node("m.py::Child.save", "m.py")
                },
            ],
            edges: vec![
                DagEdge::new(
                    "m.py::Base.save".to_owned(),
                    "m.py::Child.save".to_owned(),
                    DispatchKind::Override,
                    vec![20],
                ),
                DagEdge::new(
                    "m.py::Child.save".to_owned(),
                    "m.py::Base.save".to_owned(),
                    DispatchKind::NonVirtual,
                    vec![21],
                ),
            ],
            ..Dag::default()
        };
        let mut changed = BTreeMap::new();
        drop(changed.insert("m.py".to_owned(), vec![2, 22]));
        apply_diff_to_dag(&mut dag, &changed, true);
        let layers: Vec<(&str, u32)> = dag
            .nodes
            .iter()
            .map(|node| (node.id.as_str(), node.topo_layer))
            .collect();
        assert_eq!(
            layers,
            vec![("m.py::Base.save", 1), ("m.py::Child.save", 0)]
        );
    }

    /// Minimal language adapter stub matching a single extension or exact filename.
    #[derive(Debug)]
    struct ExtAdapter {
        id: &'static str,
        suffix: &'static str,
    }

    #[expect(
        clippy::missing_trait_methods,
        reason = "minimal stub adapter for bridge filter unit tests"
    )]
    impl Adapter for ExtAdapter {
        fn id(&self) -> &'static str {
            self.id
        }

        fn matches_path(&self, path: &Path) -> bool {
            path.to_str().is_some_and(|raw| raw.ends_with(self.suffix))
        }

        fn is_test_path(&self, _path: &Path) -> bool {
            false
        }

        fn is_stdlib_import(&self, _import_path: &str) -> bool {
            false
        }

        fn is_builtin(&self, _name: &str) -> bool {
            false
        }

        fn extract(&self, _source: &str) -> Result<hir::File, ParseError> {
            Ok(hir::File::default())
        }
    }

    fn stub_registry() -> Registry {
        let mut reg = Registry::new();
        reg.register(ExtAdapter {
            id: "starlark",
            suffix: "BUILD.bzl",
        });
        reg.register(ExtAdapter {
            id: "rust",
            suffix: ".rs",
        });
        reg.register(ExtAdapter {
            id: "proto",
            suffix: ".proto",
        });
        reg
    }

    fn make_node(id: &str, file: &str) -> DagNode {
        DagNode {
            id: id.to_owned(),
            kind: DagNodeKind::Callable,
            name: id.to_owned(),
            qualified_name: id.to_owned(),
            file: file.to_owned(),
            start_line: 1,
            end_line: 10,
            is_test: false,
            changed: false,
            members: vec![id.to_owned()],
            topo_layer: 0,
            is_initializer: false,
            member_spans: Vec::new(),
            type_kind: None,
        }
    }

    #[test]
    fn bridge_filter_parsing_and_matching() {
        let default_filter = BridgeFilter::default();
        assert!(default_filter.is_empty());
        assert!(default_filter.allows("starlark", "rust"));
        assert!(default_filter.allows("rust", "proto"));
        assert!(default_filter.allows("rust", "rust"));

        let exclude_starlark = BridgeFilter::from_specs(&[], &["starlark".to_owned()])
            .expect("valid exclude starlark");
        assert!(!exclude_starlark.allows("starlark", "rust"));
        assert!(!exclude_starlark.allows("rust", "starlark"));
        assert!(!exclude_starlark.allows("starlark", "starlark"));
        assert!(exclude_starlark.allows("rust", "proto"));
        assert!(exclude_starlark.allows("rust", "rust"));

        let include_pair = BridgeFilter::from_specs(&["rust:proto".to_owned()], &[])
            .expect("valid include rust:proto");
        assert!(include_pair.allows("rust", "proto"));
        assert!(include_pair.allows("proto", "rust"));
        assert!(!include_pair.allows("rust", "rust"));
        assert!(!include_pair.allows("starlark", "rust"));

        let cross_no_starlark =
            BridgeFilter::from_specs(&["cross".to_owned()], &["bzl".to_owned()])
                .expect("valid cross minus bzl alias");
        assert!(cross_no_starlark.allows("rust", "proto"));
        assert!(!cross_no_starlark.allows("rust", "rust"));
        assert!(!cross_no_starlark.allows("starlark", "rust"));

        let same_only =
            BridgeFilter::from_specs(&["same".to_owned()], &[]).expect("valid same rule");
        assert!(same_only.allows("rust", "rust"));
        assert!(!same_only.allows("rust", "proto"));

        drop(BridgeRule::parse("").expect_err("empty rule must fail"));
        drop(BridgeRule::parse("rust:").expect_err("missing right side must fail"));
        drop(BridgeRule::parse(":proto").expect_err("missing left side must fail"));
        drop(BridgeRule::parse("rust:proto:go").expect_err("extra colon must fail"));
    }

    fn sample_polyglot_dag() -> Dag {
        Dag {
            nodes: vec![
                make_node("bzl_rule", "pkg/BUILD.bzl"),
                make_node("bzl_mid", "pkg/mid/BUILD.bzl"),
                make_node("rs_entry", "src/entry.rs"),
                make_node("rs_mid", "src/mid.rs"),
                make_node("rs_leaf", "src/leaf.rs"),
                make_node("proto_msg", "api/schema.proto"),
            ],
            edges: vec![
                // Direct cross-language starlark -> rust edge between changed nodes.
                DagEdge::new(
                    "bzl_rule".to_owned(),
                    "rs_entry".to_owned(),
                    DispatchKind::Direct,
                    Vec::new(),
                ),
                // Indirect starlark -> rust bridge via unchanged bzl_mid.
                DagEdge::new(
                    "bzl_rule".to_owned(),
                    "bzl_mid".to_owned(),
                    DispatchKind::Direct,
                    Vec::new(),
                ),
                DagEdge::new(
                    "bzl_mid".to_owned(),
                    "rs_leaf".to_owned(),
                    DispatchKind::Direct,
                    Vec::new(),
                ),
                // Indirect rust -> proto bridge via unchanged rs_mid.
                DagEdge::new(
                    "rs_entry".to_owned(),
                    "rs_mid".to_owned(),
                    DispatchKind::Direct,
                    Vec::new(),
                ),
                DagEdge::new(
                    "rs_mid".to_owned(),
                    "proto_msg".to_owned(),
                    DispatchKind::Direct,
                    Vec::new(),
                ),
                // Direct same-language rust -> rust edge between changed nodes.
                DagEdge::new(
                    "rs_entry".to_owned(),
                    "rs_leaf".to_owned(),
                    DispatchKind::Direct,
                    Vec::new(),
                ),
            ],
            ..Dag::default()
        }
    }

    #[test]
    fn apply_diff_with_bridge_filter_excludes_starlark_and_keeps_rust_proto() {
        let registry = stub_registry();

        let mut changed = BTreeMap::new();
        drop(changed.insert("pkg/BUILD.bzl".to_owned(), vec![2]));
        drop(changed.insert("src/entry.rs".to_owned(), vec![2]));
        drop(changed.insert("src/leaf.rs".to_owned(), vec![2]));
        drop(changed.insert("api/schema.proto".to_owned(), vec![2]));

        // Case 1: exclude starlark -> drops starlark->rs_leaf bridge AND direct bzl_rule->rs_entry,
        // keeps rs_entry->proto_msg bridge and direct rs_entry->rs_leaf.
        let mut dag_no_starlark = sample_polyglot_dag();
        let exclude_starlark =
            BridgeFilter::from_specs(&[], &["starlark".to_owned()]).expect("valid filter");
        apply_diff_to_dag_with_filter(
            &mut dag_no_starlark,
            &changed,
            true,
            Some(&registry),
            &exclude_starlark,
        );
        assert!(
            !dag_no_starlark
                .edges
                .iter()
                .any(|edge| edge.from == "bzl_rule"),
            "all starlark->source edges and bridges should be dropped: {:?}",
            dag_no_starlark.edges
        );
        assert!(
            dag_no_starlark.edges.iter().any(|edge| {
                edge.from == "rs_entry"
                    && edge.to == "proto_msg"
                    && edge.dispatch == DispatchKind::Bridge
            }),
            "rust->proto bridge must be preserved"
        );
        assert!(
            dag_no_starlark.edges.iter().any(|edge| {
                edge.from == "rs_entry"
                    && edge.to == "rs_leaf"
                    && edge.dispatch == DispatchKind::Direct
            }),
            "direct rust->rust edge must be preserved"
        );

        // Case 2: include rust:proto -> keeps only rust:proto bridge (drops starlark->rs_leaf bridge).
        let mut dag_only_rust_proto = sample_polyglot_dag();
        let include_pair =
            BridgeFilter::from_specs(&["rust:proto".to_owned()], &[]).expect("valid filter");
        apply_diff_to_dag_with_filter(
            &mut dag_only_rust_proto,
            &changed,
            true,
            Some(&registry),
            &include_pair,
        );
        let bridge_edges: Vec<(&str, &str)> = dag_only_rust_proto
            .edges
            .iter()
            .filter(|edge| edge.dispatch == DispatchKind::Bridge)
            .map(|edge| (edge.from.as_str(), edge.to.as_str()))
            .collect();
        assert_eq!(bridge_edges, vec![("rs_entry", "proto_msg")]);
    }

    #[test]
    fn git_cat_file_batch_matches_git_show_and_keeps_stream_sync() {
        let tmp = env::temp_dir().join(format!("uhdiff_cat_file_batch_{}", process::id()));
        drop(fs::remove_dir_all(&tmp));
        fs::create_dir_all(tmp.join("sub dir")).expect("create subdir");

        let run_git = |args: &[&str]| {
            let out = Command::new("git")
                .arg("-C")
                .arg(&tmp)
                .args(args)
                .env("GIT_AUTHOR_NAME", "Tester")
                .env("GIT_AUTHOR_EMAIL", "tester@example.test")
                .env("GIT_COMMITTER_NAME", "Tester")
                .env("GIT_COMMITTER_EMAIL", "tester@example.test")
                .output()
                .expect("run git");
            assert!(
                out.status.success(),
                "git {} failed: {}",
                args.join(" "),
                String::from_utf8_lossy(&out.stderr)
            );
            out.stdout
        };

        drop(run_git(&["init", "-b", "main"]));
        let files = [
            ("alpha.rs", "pub fn alpha() -> u32 { 42 }\n"),
            ("empty.txt", ""),
            (
                "sub dir/with spaces.rs",
                "fn spaced() { let s = \"hi\"; }\n",
            ),
            ("large.txt", "0123456789abcdef0123456789abcdef"),
        ];
        for (rel, content) in files {
            fs::write(tmp.join(rel), content).expect("write test file");
        }
        drop(run_git(&["add", "."]));
        drop(run_git(&["commit", "-m", "init"]));

        let mut batch = GitCatFileBatch::spawn(&tmp).expect("spawn cat-file batch");

        // Missing object must return Ok(None) without desynchronizing the stream.
        assert_eq!(
            batch
                .read_rev_path_lossy("HEAD", "does/not/exist.rs", None)
                .expect("missing lookup"),
            None
        );

        // Non-blob object (commit) must be drained and return Ok(None).
        assert_eq!(
            batch.read_blob_lossy("HEAD", None).expect("commit lookup"),
            None
        );

        // Oversized blob must be drained and return Ok(None).
        assert_eq!(
            batch
                .read_rev_path_lossy("HEAD", "large.txt", Some(8))
                .expect("oversized lookup"),
            None
        );

        // Every real file must match `git show HEAD:<path>` byte-for-byte.
        for (rel, expected) in files {
            let spec = format!("HEAD:{rel}");
            let show_bytes = run_git(&["show", &spec]);
            let show_str = String::from_utf8_lossy(&show_bytes).into_owned();
            let batch_str = batch
                .read_rev_path_lossy("HEAD", rel, None)
                .expect("batch lookup")
                .expect("file exists");
            assert_eq!(batch_str, expected);
            assert_eq!(batch_str, show_str);
        }

        drop(batch);
        drop(fs::remove_dir_all(&tmp));
    }
}
