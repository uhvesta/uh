//! Unified diff parser and language/scope file classification helpers.

use core::mem;
use std::path::Path;

use uhdiff_hir::language::Registry;

use super::model::{DiffHunk, DiffLine, ReviewFile};

/// Parses a unified diff (`git diff -U3` or `gh pr diff`) into structured [`ReviewFile`] entries.
pub(crate) fn parse_unified_diff(patch: &str, registry: &Registry) -> Vec<ReviewFile> {
    let mut files: Vec<ReviewFile> = Vec::new();
    let mut builder = FileBuilder::default();

    for line in patch.lines() {
        if let Some(rest) = line.strip_prefix("diff --git ") {
            builder.flush(&mut files, registry);
            builder = FileBuilder::from_git_header(rest);
            continue;
        }
        builder.process_line(line);
    }

    builder.flush(&mut files, registry);
    files
}

/// File-level change status tracked during patch streaming.
#[derive(Clone, Copy, Default)]
enum FileChange {
    /// Newly added file.
    Added,
    /// Existing file modified in place.
    #[default]
    Modified,
    /// Deleted file.
    Removed,
    /// Renamed file.
    Renamed,
}

impl FileChange {
    /// Returns the wire string expected by the UI payload.
    const fn as_str(self) -> &'static str {
        match self {
            Self::Added => "added",
            Self::Modified => "modified",
            Self::Removed => "removed",
            Self::Renamed => "renamed",
        }
    }
}

/// Accumulator for one file while streaming a unified patch.
#[derive(Default)]
struct FileBuilder {
    /// New-side (or surviving) repo-relative path.
    path: Option<String>,
    /// Previous path if renamed.
    old_path: Option<String>,
    /// File modification status.
    change: FileChange,
    /// Added line count.
    added: u32,
    /// Removed line count.
    removed: u32,
    /// Whether git marked the file as binary.
    binary: bool,
    /// Old file mode from an `old mode` header line.
    old_mode: Option<String>,
    /// New file mode from a `new mode` header line.
    new_mode: Option<String>,
    /// Completed hunks for the current file.
    hunks: Vec<DiffHunk>,
    /// Hunk currently accumulating lines.
    current_hunk: Option<DiffHunk>,
    /// Next expected 1-based line number on the old side.
    cur_old: u32,
    /// Next expected 1-based line number on the new side.
    cur_new: u32,
}

impl FileBuilder {
    /// Initializes a builder from the `<a/... b/...>` slice of a `diff --git` line.
    fn from_git_header(rest: &str) -> Self {
        let mut out = Self {
            change: FileChange::Modified,
            ..Self::default()
        };
        if let Some((left, right)) = rest.split_once(" b/") {
            let old_rel = left.strip_prefix("a/").unwrap_or(left).trim();
            let new_rel = right.trim();
            out.old_path = Some(old_rel.to_owned());
            out.path = Some(new_rel.to_owned());
        }
        out
    }

    /// Dispatches one line belonging to the current file section.
    fn process_line(&mut self, line: &str) {
        if let Some(old_path) = line.strip_prefix("rename from ") {
            self.old_path = Some(old_path.trim().to_owned());
            self.change = FileChange::Renamed;
            return;
        }
        if let Some(new_path) = line.strip_prefix("rename to ") {
            self.path = Some(new_path.trim().to_owned());
            self.change = FileChange::Renamed;
            return;
        }
        if let Some(mode) = line.strip_prefix("old mode ") {
            self.old_mode = Some(mode.trim().to_owned());
            return;
        }
        if let Some(mode) = line.strip_prefix("new mode ") {
            self.new_mode = Some(mode.trim().to_owned());
            return;
        }
        if line.starts_with("new file mode ") {
            self.change = FileChange::Added;
            return;
        }
        if line.starts_with("deleted file mode ") {
            self.change = FileChange::Removed;
            return;
        }
        if line.starts_with("Binary files ") || line == "GIT binary patch" {
            self.binary = true;
            return;
        }
        if let Some(old_raw) = line.strip_prefix("--- ") {
            self.apply_old_header(old_raw.trim());
            return;
        }
        if let Some(new_raw) = line.strip_prefix("+++ ") {
            self.apply_new_header(new_raw.trim());
            return;
        }
        if line.starts_with("@@ ") {
            if let Some(hunk) = parse_hunk_header(line) {
                self.push_hunk(hunk);
            }
            return;
        }
        if line.starts_with('\\') {
            return;
        }
        self.push_hunk_line(line);
    }

    /// Processes a `--- <path>` header line.
    fn apply_old_header(&mut self, trimmed: &str) {
        if trimmed == "/dev/null" {
            self.change = FileChange::Added;
            return;
        }
        let rel = trimmed.strip_prefix("a/").unwrap_or(trimmed);
        if self.old_path.is_none() {
            self.old_path = Some(rel.to_owned());
        }
        if self.path.is_none() {
            self.path = Some(rel.to_owned());
        }
    }

    /// Processes a `+++ <path>` header line.
    fn apply_new_header(&mut self, trimmed: &str) {
        if trimmed == "/dev/null" {
            self.change = FileChange::Removed;
            return;
        }
        let rel = trimmed.strip_prefix("b/").unwrap_or(trimmed);
        self.path = Some(rel.to_owned());
    }

    /// Starts a new hunk, finalizing any open hunk first.
    fn push_hunk(&mut self, hunk: DiffHunk) {
        if let Some(prev) = self.current_hunk.take() {
            self.hunks.push(prev);
        }
        self.cur_old = hunk.old_start;
        self.cur_new = hunk.new_start;
        self.current_hunk = Some(hunk);
    }

    /// Appends one `+`, `-`, or context line into the active hunk.
    fn push_hunk_line(&mut self, line: &str) {
        let Some(hunk) = self.current_hunk.as_mut() else {
            return;
        };
        if let Some(text) = line.strip_prefix('+') {
            let new_ln = self.cur_new;
            self.cur_new = self.cur_new.saturating_add(1);
            self.added = self.added.saturating_add(1);
            hunk.lines.push(DiffLine {
                kind: "add".to_owned(),
                old_line: None,
                new_line: Some(new_ln),
                text: text.to_owned(),
            });
            return;
        }
        if let Some(text) = line.strip_prefix('-') {
            let old_ln = self.cur_old;
            self.cur_old = self.cur_old.saturating_add(1);
            self.removed = self.removed.saturating_add(1);
            hunk.lines.push(DiffLine {
                kind: "del".to_owned(),
                old_line: Some(old_ln),
                new_line: None,
                text: text.to_owned(),
            });
            return;
        }
        if let Some(text) = line.strip_prefix(' ') {
            let old_ln = self.cur_old;
            let new_ln = self.cur_new;
            self.cur_old = self.cur_old.saturating_add(1);
            self.cur_new = self.cur_new.saturating_add(1);
            hunk.lines.push(DiffLine {
                kind: "context".to_owned(),
                old_line: Some(old_ln),
                new_line: Some(new_ln),
                text: text.to_owned(),
            });
        }
    }

    /// Finalizes the buffered file into `out`.
    fn flush(&mut self, out: &mut Vec<ReviewFile>, registry: &Registry) {
        if let Some(last) = self.current_hunk.take() {
            self.hunks.push(last);
        }
        let Some(path) = self.path.take() else {
            return;
        };
        let old_path = self.old_path.take().filter(|old| *old != path);
        let (language, is_test) = classify_path(&path, registry);
        let is_generated = is_generated_path(&path);
        out.push(ReviewFile {
            path,
            old_path,
            change: self.change.as_str().to_owned(),
            language,
            is_test,
            is_generated,
            added: self.added,
            removed: self.removed,
            binary: self.binary,
            old_mode: self.old_mode.take(),
            new_mode: self.new_mode.take(),
            hunks: mem::take(&mut self.hunks),
            new_lines: None,
        });
    }
}

/// Parses `@@ -old_start[,old_count] +new_start[,new_count] @@ ...`.
fn parse_hunk_header(header: &str) -> Option<DiffHunk> {
    let rest = header.strip_prefix("@@ ")?;
    let end_marker = rest.find(" @@")?;
    let range_part = rest.get(..end_marker)?;
    let (old_tok, new_tok) = range_part.split_once(' ')?;
    let (old_start, old_count) = parse_range(old_tok.strip_prefix('-')?)?;
    let (new_start, new_count) = parse_range(new_tok.strip_prefix('+')?)?;
    Some(DiffHunk {
        header: header.to_owned(),
        old_start,
        old_count,
        new_start,
        new_count,
        lines: Vec::new(),
    })
}

/// Parses `start[,count]` where omitted count defaults to `1`.
fn parse_range(tok: &str) -> Option<(u32, u32)> {
    if let Some((start_s, count_s)) = tok.split_once(',') {
        let start = start_s.parse::<u32>().ok()?;
        let count = count_s.parse::<u32>().ok()?;
        Some((start, count))
    } else {
        let start = tok.parse::<u32>().ok()?;
        Some((start, 1))
    }
}

/// Determines `(language_id, is_test)` using [`Registry`] first, then filename/extension fallback.
pub(crate) fn classify_path(rel_path: &str, registry: &Registry) -> (String, bool) {
    let path = Path::new(rel_path);
    if let Some(adapter) = registry.adapter_for(path) {
        return (adapter.id().to_owned(), adapter.is_test_path(path));
    }
    let name = path
        .file_name()
        .and_then(|val| val.to_str())
        .unwrap_or_default()
        .to_ascii_lowercase();
    let ext = path
        .extension()
        .and_then(|val| val.to_str())
        .unwrap_or_default()
        .to_ascii_lowercase();

    let lang = if name == "build" || name == "build.bazel" || name == "module.bazel" {
        "starlark"
    } else {
        match ext.as_str() {
            "sql" => "sql",
            "md" | "markdown" => "markdown",
            "toml" => "toml",
            "yaml" | "yml" => "yaml",
            "json" => "json",
            "sh" | "bash" | "zsh" => "shell",
            _ => "other",
        }
    };
    let lower = rel_path.to_ascii_lowercase();
    let is_test = lower.contains("/tests/")
        || lower.contains("/test/")
        || name.ends_with("_test.sql")
        || name.starts_with("test_");
    (lang.to_owned(), is_test)
}

/// Heuristic generated-file check for common lockfiles and codegen outputs.
pub(crate) fn is_generated_path(rel_path: &str) -> bool {
    let lower = rel_path.to_ascii_lowercase();
    lower.ends_with(".pb.go")
        || lower.ends_with(".pb.rs")
        || lower.ends_with("_pb2.py")
        || lower.ends_with(".gen.ts")
        || lower.ends_with(".generated.swift")
        || lower.ends_with("cargo.lock")
        || lower.ends_with("package-lock.json")
        || lower.ends_with("go.sum")
}

#[cfg(test)]
mod tests {
    use uhdiff_go::GoAdapter;
    use uhdiff_hir::language::Registry;
    use uhdiff_rust::RustAdapter;

    use super::parse_unified_diff;

    #[test]
    fn parses_added_modified_and_deleted_hunks() {
        let mut registry = Registry::new();
        registry.register(RustAdapter::default());
        registry.register(GoAdapter::default());

        let patch = "\
diff --git a/src/lib.rs b/src/lib.rs
index 111..222 100644
--- a/src/lib.rs
+++ b/src/lib.rs
@@ -1,3 +1,4 @@ fn run()
 fn run() {
-    old_call();
+    new_call();
+    extra();
 }
diff --git a/pkg/foo_test.go b/pkg/foo_test.go
new file mode 100644
--- /dev/null
+++ b/pkg/foo_test.go
@@ -0,0 +1,2 @@
+package pkg
+func TestFoo(t *testing.T) {}
";
        let files = parse_unified_diff(patch, &registry);
        assert_eq!(files.len(), 2);
        assert_eq!(files[0].path, "src/lib.rs");
        assert_eq!(files[0].language, "rust");
        assert!(!files[0].is_test);
        assert_eq!(files[0].added, 2);
        assert_eq!(files[0].removed, 1);
        assert_eq!(files[0].hunks[0].lines.len(), 5);

        assert_eq!(files[1].path, "pkg/foo_test.go");
        assert_eq!(files[1].change, "added");
        assert_eq!(files[1].language, "go");
        assert!(files[1].is_test);
    }
}
