//! Git diff parsing, historical tree extraction, changed-node marking, and `--bridges` slicing.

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
use uhdiff_report::{Dag, DagEdge};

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

/// Parses a unified diff (with any context size, e.g. `-U0` or default `-U3`)
/// into `rel_path -> sorted changed new-side 1-based line numbers`.
#[must_use]
pub fn parse_unified_patch(patch: &str) -> BTreeMap<String, Vec<u32>> {
    let mut changed: BTreeMap<String, Vec<u32>> = BTreeMap::new();
    let mut current_file: Option<String> = None;
    let mut new_line: Option<u32> = None;

    for line in patch.lines() {
        if line.starts_with("--- ") {
            new_line = None;
            continue;
        }
        if let Some(rest) = line.strip_prefix("+++ ") {
            let trimmed = rest.trim();
            if trimmed == "/dev/null" {
                current_file = None;
            } else {
                let rel_path = trimmed.strip_prefix("b/").unwrap_or(trimmed);
                current_file = Some(rel_path.to_owned());
            }
            new_line = None;
            continue;
        }

        if line.starts_with("@@ ") {
            new_line = parse_hunk_new_start(line);
            continue;
        }

        let (Some(rel_path), Some(cur_line)) = (current_file.as_deref(), new_line) else {
            continue;
        };

        if line.starts_with('+') {
            changed
                .entry(rel_path.to_owned())
                .or_default()
                .push(cur_line);
            new_line = Some(cur_line.saturating_add(1));
        } else if line.starts_with('-') {
            changed
                .entry(rel_path.to_owned())
                .or_default()
                .push(cur_line.max(1));
        } else if line.starts_with(' ') {
            new_line = Some(cur_line.saturating_add(1));
        } else if line.starts_with('\\') {
            // `\ No newline at end of file` — keep current line counter.
        } else {
            new_line = None;
        }
    }

    for lines in changed.values_mut() {
        lines.sort_unstable();
        lines.dedup();
    }
    changed
}

/// Runs `git -C <root> diff -U0 <base> <head>` and returns the raw patch text.
///
/// # Errors
///
/// Returns [`io::Error`] if `git` fails to execute or returns a non-zero status.
pub fn git_patch(root: &Path, base: &str, head: &str) -> io::Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["diff", "-U0", base, head])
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
    let mut changed_ids: BTreeSet<String> = BTreeSet::new();

    for node in &mut dag.nodes {
        let is_changed = changed_lines.get(&node.file).is_some_and(|lines| {
            lines
                .iter()
                .any(|&line| line >= node.start_line && line <= node.end_line)
        });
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

    for (from, to) in bridge_pairs {
        if !filter.is_empty() {
            let from_lang = lang_by_id.get(&from).copied().unwrap_or("");
            let to_lang = lang_by_id.get(&to).copied().unwrap_or("");
            if !filter.allows(from_lang, to_lang) {
                continue;
            }
        }
        dag.edges
            .push(DagEdge::new(from, to, DispatchKind::Bridge, Vec::new()));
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

/// Synthesizes `(from, to)` bridge pairs between changed nodes reachable through at least one
/// unchanged intermediate node (excluding pairs already linked by a direct changed-to-changed edge).
fn synthesize_bridge_pairs(
    edges: &[DagEdge],
    changed_ids: &BTreeSet<String>,
) -> BTreeSet<(String, String)> {
    let mut adj: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut direct_changed_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    for edge in edges {
        adj.entry(edge.from.as_str())
            .or_default()
            .push(edge.to.as_str());
        if changed_ids.contains(&edge.from) && changed_ids.contains(&edge.to) {
            let _: bool = direct_changed_pairs.insert((edge.from.clone(), edge.to.clone()));
        }
    }

    let mut bridge_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    for start in changed_ids {
        let mut visited: BTreeSet<&str> = BTreeSet::new();
        let mut queue: VecDeque<(&str, bool)> = VecDeque::new();
        if let Some(neighbors) = adj.get(start.as_str()) {
            for &next in neighbors {
                let via_unchanged = !changed_ids.contains(next);
                if via_unchanged && visited.insert(next) {
                    queue.push_back((next, true));
                }
            }
        }

        while let Some((curr, via_unchanged)) = queue.pop_front() {
            if let Some(neighbors) = adj.get(curr) {
                for &next in neighbors {
                    if next == start.as_str() {
                        continue;
                    }
                    if changed_ids.contains(next) {
                        if via_unchanged
                            && !direct_changed_pairs.contains(&(start.clone(), next.to_owned()))
                        {
                            let _: bool = bridge_pairs.insert((start.clone(), next.to_owned()));
                        }
                        continue;
                    }
                    if visited.insert(next) {
                        queue.push_back((next, true));
                    }
                }
            }
        }
    }
    bridge_pairs
}

/// Recomputes bottom-up `topo_layer` on a sliced DAG so `caller.layer > callee.layer` holds.
fn recompute_sliced_layers(dag: &mut Dag) {
    let mut layer_by_id: BTreeMap<String, u32> = dag
        .nodes
        .iter()
        .map(|node| (node.id.clone(), 0_u32))
        .collect();

    let max_passes = dag.nodes.len().max(1);
    for _ in 0..max_passes {
        let mut updated = false;
        for edge in &dag.edges {
            let to_layer = layer_by_id.get(&edge.to).copied().unwrap_or(0);
            let min_from = to_layer.saturating_add(1);
            if let Some(from_layer) = layer_by_id.get_mut(&edge.from)
                && *from_layer < min_from
            {
                *from_layer = min_from;
                updated = true;
            }
        }
        if !updated {
            break;
        }
    }

    for node in &mut dag.nodes {
        node.topo_layer = layer_by_id.get(&node.id).copied().unwrap_or(0);
    }
}

/// Extracts the new-side starting line number from a unified diff hunk header `@@ -a,b +c,d @@`.
fn parse_hunk_new_start(header: &str) -> Option<u32> {
    let plus_pos = header.find('+')?;
    let rest = header.get(plus_pos.saturating_add(1)..)?;
    let token = rest.split_whitespace().next()?;
    let start_str = token.split_once(',').map_or(token, |(start, _)| start);
    start_str.parse::<u32>().ok().map(|start| start.max(1))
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

    use super::{BridgeFilter, BridgeRule, GitCatFileBatch, apply_diff_to_dag_with_filter};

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
