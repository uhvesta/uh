//! Deterministic repository file discovery and lightweight workspace manifest parsing.

#![expect(
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use alloc::collections::BTreeMap;
use core::iter;
use core::num::NonZeroUsize;
use std::fs;
use std::io;
use std::panic;
use std::path::{Path, PathBuf};
use std::sync::{Condvar, Mutex, PoisonError};
use std::thread;

use crate::language::Registry;

/// Directory names always skipped during recursive repository discovery.
const IGNORED_DIRS: &[&str] = &[
    ".git",
    ".hg",
    ".svn",
    ".zig-cache",
    "node_modules",
    "target",
    "vendor",
    "zig-out",
    "zig-pkg",
];

/// A single source file discovered under the workspace root.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DiscoveredFile {
    /// Absolute or root-joined path on disk.
    pub abs_path: PathBuf,
    /// Slash-normalized path relative to the workspace root (e.g. `"cmd/main.go"`).
    pub rel_path: String,
    /// Matched language adapter id (e.g. `"go"`).
    pub language_id: &'static str,
    /// Whether the file itself is classified as a test file.
    pub is_test: bool,
    /// File size in bytes on disk, captured during discovery to avoid a second `stat` pass.
    pub size: u64,
}

/// Workspace-level metadata gathered from manifests (`go.mod`, `Cargo.toml`, etc.).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WorkspaceMeta {
    /// Go module prefixes parsed from `go.mod` files (e.g. `"example.com/app"`).
    pub go_modules: Vec<String>,
    /// The workspace's own Bazel module name from the root `MODULE.bazel`
    /// (`module(name = "...")`), so `@<name>//pkg:file` labels resolve internally.
    pub bazel_module_name: Option<String>,
    /// Workspace package names mapped to their repo-relative package directory (`""` for the
    /// root): Cargo `[package] name` (with `-` spelled `_`, as Rust paths name it) -> crate dir.
    /// A `use <name>::...` of a workspace package is internal.
    pub packages: BTreeMap<String, String>,
    /// Custom library root file declared by `Cargo.toml` `[lib] path = "..."`, mapped from
    /// crate name (`-` spelled `_`) to repo-relative file path
    /// (e.g. `"starlark_fmt_lib"` -> `"tools/starlark_fmt/lib/lib.rs"`).
    pub package_lib_paths: BTreeMap<String, String>,
    /// Dependency crate renames declared by `Cargo.toml` (`alias = { package = "target", ... }`),
    /// mapped from `(package_dir, alias_crate_name)` to `target_crate_name` (both with `-`
    /// spelled `_`). `package_dir == ""` also covers `[workspace.dependencies]`.
    pub package_aliases: BTreeMap<(String, String), String>,
}

impl WorkspaceMeta {
    /// Records crate names, custom `[lib] path`, and dependency crate renames from one
    /// `Cargo.toml` located in repo-relative directory `rel_dir` (`""` for workspace root).
    pub fn record_cargo_toml(&mut self, rel_dir: &str, content: &str) {
        let crate_names = parse_cargo_crate_names(content);
        let lib_path = parse_cargo_lib_path(content).map(|raw| {
            let trimmed = raw.trim().trim_start_matches("./").replace('\\', "/");
            if rel_dir.is_empty() {
                trimmed
            } else {
                format!("{rel_dir}/{trimmed}")
            }
        });
        for crate_name in crate_names {
            let key = crate_name.replace('-', "_");
            drop(self.packages.insert(key.clone(), rel_dir.to_owned()));
            if let Some(path) = &lib_path {
                drop(self.package_lib_paths.insert(key, path.clone()));
            }
        }
        for (alias, target) in parse_cargo_dep_aliases(content) {
            drop(
                self.package_aliases
                    .insert((rel_dir.to_owned(), alias), target),
            );
        }
    }
}

/// Result of discovering a workspace root.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DiscoveryResult {
    /// Deterministically sorted list of discovered source files.
    pub files: Vec<DiscoveredFile>,
    /// Workspace manifest metadata.
    pub meta: WorkspaceMeta,
}

/// Immutable traversal parameters shared across directory-walking workers.
#[derive(Clone, Copy)]
struct WalkContext<'ctx> {
    /// Workspace root path.
    root: &'ctx Path,
    /// Registered language adapters used to filter source files.
    registry: &'ctx Registry,
    /// Whether test files should be included in the discovery result.
    include_tests: bool,
}

/// Per-worker discovery results accumulated without locking, merged deterministically at the end.
#[derive(Default)]
struct WorkerBatch {
    /// Discovered source files.
    files: Vec<DiscoveredFile>,
    /// Discovered `go.mod` module paths.
    go_modules: Vec<String>,
    /// Root `MODULE.bazel` module name (only set when scanning `root`).
    bazel_module_name: Option<String>,
    /// Discovered `Cargo.toml` `(rel_dir, content)` pairs, sorted by `rel_dir` before recording.
    cargo_tomls: Vec<(String, String)>,
}

/// Shared work-queue state for parallel directory traversal.
struct WorkQueue {
    /// Directories waiting to be scanned.
    pending: Vec<PathBuf>,
    /// Number of workers currently scanning a directory.
    active: usize,
}

/// Walks `root` recursively, returning a deterministically sorted list of supported
/// source files and parsed workspace manifests.
///
/// # Errors
///
/// Returns [`io::Error`] if `root` cannot be read as a directory.
pub fn files(root: &Path, registry: &Registry, include_tests: bool) -> io::Result<DiscoveryResult> {
    if !root.is_dir() {
        return Err(io::Error::new(
            io::ErrorKind::NotFound,
            format!("not a directory: '{}'", root.display()),
        ));
    }

    let ctx = WalkContext {
        root,
        registry,
        include_tests,
    };
    let mut root_batch = WorkerBatch::default();
    let mut initial_subdirs = Vec::new();
    scan_dir(ctx, root, true, &mut root_batch, &mut initial_subdirs)?;

    let workers = thread::available_parallelism().map_or(1, NonZeroUsize::get);

    // If the workspace has a single top-level directory (e.g. `src/`), expand it serially once so
    // tiny repos finish with zero thread spawns while deep single-root repos fan out immediately.
    if workers > 1
        && initial_subdirs.len() == 1
        && let Some(only_dir) = initial_subdirs.pop()
        && scan_dir(ctx, &only_dir, false, &mut root_batch, &mut initial_subdirs).is_err()
    {
        // Ignore unreadable subdirectories, matching recursive traversal semantics.
    }

    let mut batches = if initial_subdirs.is_empty() || workers <= 1 {
        walk_serial(ctx, initial_subdirs, &mut root_batch);
        Vec::new()
    } else {
        walk_parallel(ctx, initial_subdirs, workers)
    };

    let mut total_files = root_batch.files.len();
    let mut total_go_modules = root_batch.go_modules.len();
    let mut total_cargo_tomls = root_batch.cargo_tomls.len();
    for batch in &batches {
        total_files = total_files.saturating_add(batch.files.len());
        total_go_modules = total_go_modules.saturating_add(batch.go_modules.len());
        total_cargo_tomls = total_cargo_tomls.saturating_add(batch.cargo_tomls.len());
    }

    let mut all_files = Vec::with_capacity(total_files);
    let mut all_go_modules = Vec::with_capacity(total_go_modules);
    let mut all_cargo_tomls = Vec::with_capacity(total_cargo_tomls);
    let bazel_module_name = root_batch.bazel_module_name;

    all_files.append(&mut root_batch.files);
    all_go_modules.append(&mut root_batch.go_modules);
    all_cargo_tomls.append(&mut root_batch.cargo_tomls);
    for batch in &mut batches {
        all_files.append(&mut batch.files);
        all_go_modules.append(&mut batch.go_modules);
        all_cargo_tomls.append(&mut batch.cargo_tomls);
    }

    all_files.sort_unstable_by(|left, right| left.rel_path.cmp(&right.rel_path));
    all_go_modules.sort();
    all_go_modules.dedup();
    all_cargo_tomls.sort_unstable_by(|(left_dir, _), (right_dir, _)| left_dir.cmp(right_dir));

    let mut meta = WorkspaceMeta {
        go_modules: all_go_modules,
        bazel_module_name,
        ..WorkspaceMeta::default()
    };
    for (rel_dir, content) in all_cargo_tomls {
        meta.record_cargo_toml(&rel_dir, &content);
    }

    Ok(DiscoveryResult {
        files: all_files,
        meta,
    })
}

/// Walks all remaining subdirectories serially on the calling thread.
fn walk_serial(ctx: WalkContext<'_>, mut stack: Vec<PathBuf>, out: &mut WorkerBatch) {
    while let Some(dir) = stack.pop() {
        if scan_dir(ctx, &dir, false, out, &mut stack).is_err() {
            // Ignore unreadable subdirectories.
        }
    }
}

/// Walks all remaining subdirectories in parallel using `workers` threads (including the caller).
fn walk_parallel(
    ctx: WalkContext<'_>,
    initial_subdirs: Vec<PathBuf>,
    workers: usize,
) -> Vec<WorkerBatch> {
    let queue = Mutex::new(WorkQueue {
        pending: initial_subdirs,
        active: 0,
    });
    let condvar = Condvar::new();
    let spawned = workers.saturating_sub(1);

    thread::scope(|scope| {
        let handles: Vec<_> =
            iter::repeat_with(|| scope.spawn(|| run_worker(ctx, &queue, &condvar)))
                .take(spawned)
                .collect();
        let caller_batch = run_worker(ctx, &queue, &condvar);
        let mut batches = Vec::with_capacity(workers);
        batches.push(caller_batch);
        for handle in handles {
            let batch = handle
                .join()
                .unwrap_or_else(|payload| panic::resume_unwind(payload));
            batches.push(batch);
        }
        batches
    })
}

/// Worker loop that pulls subdirectories from `queue` until all work is complete.
fn run_worker(ctx: WalkContext<'_>, queue: &Mutex<WorkQueue>, condvar: &Condvar) -> WorkerBatch {
    let mut local = WorkerBatch::default();
    let mut local_subdirs: Vec<PathBuf> = Vec::new();
    let mut current_dir: Option<PathBuf> = None;

    loop {
        let dir = if let Some(next_dir) = current_dir.take() {
            next_dir
        } else {
            let mut state = queue.lock().unwrap_or_else(PoisonError::into_inner);
            loop {
                if let Some(next_dir) = state.pending.pop() {
                    state.active = state.active.saturating_add(1);
                    drop(state);
                    break next_dir;
                }
                if state.active == 0 {
                    drop(state);
                    condvar.notify_all();
                    return local;
                }
                state = condvar.wait(state).unwrap_or_else(PoisonError::into_inner);
            }
        };

        if scan_dir(ctx, &dir, false, &mut local, &mut local_subdirs).is_err() {
            // Ignore unreadable subdirectories.
        }

        // Fast path: descending a single-child directory chain needs zero locking.
        if local_subdirs.len() == 1 {
            current_dir = local_subdirs.pop();
            continue;
        }

        if let Some(next_dir) = local_subdirs.pop() {
            // Keep one subdirectory locally (staying active) and publish the rest.
            current_dir = Some(next_dir);
            let pushed = local_subdirs.len();
            let mut state = queue.lock().unwrap_or_else(PoisonError::into_inner);
            state.pending.append(&mut local_subdirs);
            drop(state);
            if pushed == 1 {
                condvar.notify_one();
            } else {
                condvar.notify_all();
            }
        } else {
            // Leaf directory: finish this unit and immediately claim the next pending dir if any.
            let mut state = queue.lock().unwrap_or_else(PoisonError::into_inner);
            state.active = state.active.saturating_sub(1);
            if let Some(next_dir) = state.pending.pop() {
                state.active = state.active.saturating_add(1);
                drop(state);
                current_dir = Some(next_dir);
            } else if state.active == 0 {
                drop(state);
                condvar.notify_all();
                return local;
            } else {
                drop(state);
            }
        }
    }
}

/// Scans a single directory (non-recursively), appending matching files and manifests to `out`
/// and non-ignored child directories to `subdirs`.
fn scan_dir(
    ctx: WalkContext<'_>,
    dir: &Path,
    is_root: bool,
    out: &mut WorkerBatch,
    subdirs: &mut Vec<PathBuf>,
) -> io::Result<()> {
    for entry_res in fs::read_dir(dir)? {
        let Ok(entry) = entry_res else {
            continue;
        };
        let path = entry.path();
        let Ok(file_type) = entry.file_type() else {
            continue;
        };

        #[expect(
            clippy::if_then_some_else_none,
            reason = "uses `continue` to skip broken or non-file symlinks"
        )]
        let symlink_size = if file_type.is_symlink() {
            // Follow file symlinks (e.g. Bazel runfiles), but skip directory symlinks to avoid cycles.
            let Ok(meta) = fs::metadata(&path) else {
                continue;
            };
            if !meta.is_file() {
                continue;
            }
            Some(meta.len())
        } else {
            None
        };

        let name = entry.file_name();
        let name_str = name.to_string_lossy();

        if file_type.is_dir() {
            if is_ignored_dir(&name_str, dir, ctx.root) {
                continue;
            }
            subdirs.push(path);
            continue;
        }

        if name_str == "MODULE.bazel" && is_root {
            if let Ok(content) = fs::read_to_string(&path) {
                out.bazel_module_name = parse_bazel_module_name(&content);
            }
            continue;
        }

        if name_str == "Cargo.toml" {
            if let Ok(content) = fs::read_to_string(&path) {
                let rel_dir = dir
                    .strip_prefix(ctx.root)
                    .unwrap_or(dir)
                    .to_string_lossy()
                    .replace('\\', "/");
                out.cargo_tomls.push((rel_dir, content));
            }
            continue;
        }

        if name_str == "go.mod" {
            if let Ok(content) = fs::read_to_string(&path)
                && let Some(module_path) = parse_go_mod_module(&content)
            {
                out.go_modules.push(module_path);
            }
            continue;
        }

        let Some(adapter) = ctx.registry.adapter_for(&path) else {
            continue;
        };
        let is_test = adapter.is_test_path(&path);
        if is_test && !ctx.include_tests {
            continue;
        }

        let size = if let Some(len) = symlink_size {
            len
        } else {
            let Ok(meta) = entry.metadata() else {
                continue;
            };
            meta.len()
        };

        let rel_path = path
            .strip_prefix(ctx.root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");

        out.files.push(DiscoveredFile {
            abs_path: path,
            rel_path,
            language_id: adapter.id(),
            is_test,
            size,
        });
    }

    Ok(())
}

/// Returns `true` if a directory name should be skipped during traversal.
///
/// A `"target"` directory nested under a `src/` source tree (e.g. Rust `src/target/` for
/// `mod target;`) is a source module rather than a Cargo/Maven build output directory.
fn is_ignored_dir(name: &str, parent_dir: &Path, root: &Path) -> bool {
    if name == "target"
        && parent_dir
            .strip_prefix(root)
            .is_ok_and(|rel| rel.components().any(|comp| comp.as_os_str() == "src"))
    {
        return false;
    }
    IGNORED_DIRS.contains(&name) || name.starts_with("bazel-")
}

/// Extracts the `module <path>` directive from a `go.mod` file.
#[must_use]
pub fn parse_go_mod_module(content: &str) -> Option<String> {
    for line in content.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("module ") {
            let module = rest.split("//").next().unwrap_or(rest).trim();
            let cleaned = module.trim_matches('"');
            if !cleaned.is_empty() {
                return Some(cleaned.to_owned());
            }
        }
    }
    None
}

/// Extracts the `name` of a `Cargo.toml` `[package]` section.
#[must_use]
pub fn parse_cargo_package_name(content: &str) -> Option<String> {
    parse_cargo_crate_names(content).into_iter().next()
}

/// Extracts the first single- or double-quoted string literal from a TOML value expression,
/// ignoring any trailing inline `# comment`.
fn parse_toml_string(raw: &str) -> Option<&str> {
    let trimmed = raw.trim_start();
    let quote = trimmed
        .chars()
        .next()
        .filter(|ch| *ch == '"' || *ch == '\'')?;
    let inner = trimmed.get(1..)?;
    let end = inner.find(quote)?;
    let value = inner.get(..end)?;
    (!value.is_empty()).then_some(value)
}

/// Extracts crate names from `[package]` and `[lib]` sections of a `Cargo.toml`
/// (e.g. `crates/my_lib-core/Cargo.toml` with `[package] name = "my_lib-core"` and
/// `[lib] name = "my_lib"`).
#[must_use]
pub fn parse_cargo_crate_names(content: &str) -> Vec<String> {
    let mut section = "";
    let mut names = Vec::new();
    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            section = trimmed.split('#').next().unwrap_or(trimmed).trim();
            continue;
        }
        if matches!(section, "[package]" | "[lib]")
            && let Some((key, value)) = trimmed.split_once('=')
            && key.trim() == "name"
            && let Some(name) = parse_toml_string(value)
            && !names.iter().any(|seen| seen == name)
        {
            names.push(name.to_owned());
        }
    }
    names
}

/// Extracts the custom library root `path = "..."` from the `[lib]` section of a `Cargo.toml`
/// (e.g. `path = "lib/lib.rs"`).
#[must_use]
pub fn parse_cargo_lib_path(content: &str) -> Option<String> {
    let mut section = "";
    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            section = trimmed.split('#').next().unwrap_or(trimmed).trim();
            continue;
        }
        if section == "[lib]"
            && let Some((key, value)) = trimmed.split_once('=')
            && key.trim() == "path"
            && let Some(path) = parse_toml_string(value)
        {
            return Some(path.to_owned());
        }
    }
    None
}

/// Returns whether a TOML table header is a Cargo dependencies table
/// (`[dependencies]`, `[dev-dependencies]`, `[build-dependencies]`,
/// `[workspace.dependencies]`, or `[target.<...>.(dev-|build-)?dependencies]`).
fn is_cargo_deps_section(section: &str) -> bool {
    let Some(inner) = section
        .strip_prefix('[')
        .and_then(|rest| rest.strip_suffix(']'))
    else {
        return false;
    };
    let header = inner.trim();
    matches!(
        header,
        "dependencies" | "dev-dependencies" | "build-dependencies" | "workspace.dependencies"
    ) || (header.starts_with("target.")
        && (header.ends_with(".dependencies")
            || header.ends_with(".dev-dependencies")
            || header.ends_with(".build-dependencies")))
}

/// If `section` is a per-dependency table header (`[dependencies.foo]`,
/// `[workspace.dependencies.foo]`, `[target.<...>.dependencies.foo]`), returns `"foo"`.
fn cargo_dep_table_alias(section: &str) -> Option<&str> {
    let inner = section.strip_prefix('[')?.strip_suffix(']')?.trim();
    let (prefix, alias) = inner.rsplit_once('.')?;
    let trimmed_alias = alias.trim().trim_matches(['"', '\'']);
    if trimmed_alias.is_empty() {
        return None;
    }
    let parent = format!("[{prefix}]");
    is_cargo_deps_section(&parent).then_some(trimmed_alias)
}

/// Extracts `package = "..."` from an inline TOML table `{ ..., package = "bar", ... }`.
fn parse_inline_table_package(value: &str) -> Option<&str> {
    let raw_body = value.trim().strip_prefix('{')?;
    let body = raw_body
        .split_once('}')
        .map_or(raw_body, |(inner, _)| inner);
    for entry in body.split(',') {
        let Some((key, val)) = entry.split_once('=') else {
            continue;
        };
        if key.trim() == "package" {
            return parse_toml_string(val);
        }
    }
    None
}

/// Extracts dependency crate renames from a `Cargo.toml`.
///
/// Recognizes `alias = { package = "target", ... }`, `alias.package = "target"`, and
/// `[dependencies.alias]\npackage = "target"`, returning `(alias, target)` pairs normalized
/// with `-` spelled `_`.
#[must_use]
pub fn parse_cargo_dep_aliases(content: &str) -> Vec<(String, String)> {
    let mut section = "";
    let mut aliases = Vec::new();
    for line in content.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') {
            section = trimmed.split('#').next().unwrap_or(trimmed).trim();
            continue;
        }
        let Some((raw_key, raw_value)) = trimmed.split_once('=') else {
            continue;
        };
        let key = raw_key.trim();
        if is_cargo_deps_section(section) {
            let parsed = key.strip_suffix(".package").map_or_else(
                || parse_inline_table_package(raw_value).map(|target| (key, target)),
                |alias| parse_toml_string(raw_value).map(|target| (alias.trim(), target)),
            );
            if let Some((raw_alias, target)) = parsed {
                let alias = raw_alias.trim_matches(['"', '\'']).replace('-', "_");
                let target_norm = target.replace('-', "_");
                if !alias.is_empty()
                    && !target_norm.is_empty()
                    && alias != target_norm
                    && !aliases.iter().any(|(seen, _)| seen == &alias)
                {
                    aliases.push((alias, target_norm));
                }
            }
        } else if key == "package"
            && let Some(raw_alias) = cargo_dep_table_alias(section)
            && let Some(target) = parse_toml_string(raw_value)
        {
            let alias = raw_alias.replace('-', "_");
            let target_norm = target.replace('-', "_");
            if !alias.is_empty()
                && !target_norm.is_empty()
                && alias != target_norm
                && !aliases.iter().any(|(seen, _)| seen == &alias)
            {
                aliases.push((alias, target_norm));
            }
        } else {
            // Non-dependency section or non-`package` key.
        }
    }
    aliases
}

/// Extracts `name` from the `module(name = "...")` call of a `MODULE.bazel` file.
#[must_use]
pub fn parse_bazel_module_name(content: &str) -> Option<String> {
    let start = content.find("module(")?;
    let tail = content.get(start..)?;
    let body = tail.get(..tail.find(')')?)?;
    let after_key = body.split_once("name")?.1.trim_start();
    let value = after_key.strip_prefix('=')?.trim_start();
    let quote = value
        .chars()
        .next()
        .filter(|ch| *ch == '"' || *ch == '\'')?;
    let inner = value.get(1..)?;
    let name = inner.get(..inner.find(quote)?)?;
    (!name.is_empty()).then(|| name.to_owned())
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::{env, fs, io, process};

    use super::{
        WorkspaceMeta, files, parse_bazel_module_name, parse_cargo_crate_names,
        parse_cargo_dep_aliases, parse_cargo_lib_path, parse_go_mod_module,
    };
    use crate::hir;
    use crate::language::{Adapter, Registry};
    use crate::parse::treesitter::ParseError;

    struct StubAdapter;

    #[expect(
        clippy::missing_trait_methods,
        reason = "test stub relies on default Adapter hooks"
    )]
    impl Adapter for StubAdapter {
        fn id(&self) -> &'static str {
            "stub"
        }

        fn matches_path(&self, path: &Path) -> bool {
            path.extension().and_then(|ext| ext.to_str()) == Some("stub")
        }

        fn is_test_path(&self, path: &Path) -> bool {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.ends_with("_test.stub"))
        }

        fn extract(&self, _source: &str) -> Result<hir::File, ParseError> {
            Ok(hir::File::default())
        }

        fn is_stdlib_import(&self, _import_path: &str) -> bool {
            false
        }

        fn is_builtin(&self, _name: &str) -> bool {
            false
        }
    }

    #[test]
    #[expect(
        clippy::panic_in_result_fn,
        reason = "unit test propagates fixture I/O errors via `?` and verifies with `assert_eq!`"
    )]
    fn parallel_discovery_is_deterministic_and_captures_sizes_and_manifests() -> io::Result<()> {
        let base = env::temp_dir().join(format!("uhdiff_discover_parallel_{}", process::id()));
        if base.exists() {
            drop(fs::remove_dir_all(&base));
        }
        fs::create_dir_all(base.join("alpha/nested"))?;
        fs::create_dir_all(base.join("beta/sub"))?;
        fs::create_dir_all(base.join("gamma"))?;
        fs::create_dir_all(base.join("target/debug"))?;
        fs::create_dir_all(base.join("bazel-out/bin"))?;

        fs::write(base.join("MODULE.bazel"), "module(name = \"demo\")\n")?;
        fs::write(base.join("alpha/go.mod"), "module example.com/alpha\n")?;
        fs::write(
            base.join("beta/Cargo.toml"),
            "[package]\nname = \"beta-pkg\"\n",
        )?;
        fs::write(base.join("alpha/nested/a.stub"), "12345")?;
        fs::write(base.join("beta/sub/b.stub"), "1234567890")?;
        fs::write(base.join("gamma/c_test.stub"), "123")?;
        fs::write(base.join("target/debug/ignored.stub"), "nope")?;
        fs::write(base.join("bazel-out/bin/ignored.stub"), "nope")?;

        let mut registry = Registry::new();
        registry.register(StubAdapter);

        let first = files(&base, &registry, true);
        let second = files(&base, &registry, true);
        let without_tests = files(&base, &registry, false);

        drop(fs::remove_dir_all(&base));

        let first_res = first?;
        let second_res = second?;
        let no_tests_res = without_tests?;

        assert_eq!(first_res, second_res);
        let summary: Vec<(&str, u64, bool)> = first_res
            .files
            .iter()
            .map(|file| (file.rel_path.as_str(), file.size, file.is_test))
            .collect();
        assert_eq!(
            summary,
            [
                ("alpha/nested/a.stub", 5, false),
                ("beta/sub/b.stub", 10, false),
                ("gamma/c_test.stub", 3, true),
            ]
        );
        assert_eq!(no_tests_res.files.len(), 2);
        assert_eq!(first_res.meta.bazel_module_name.as_deref(), Some("demo"));
        assert_eq!(first_res.meta.go_modules, ["example.com/alpha"]);
        assert_eq!(
            first_res.meta.packages.get("beta_pkg").map(String::as_str),
            Some("beta")
        );
        Ok(())
    }

    #[test]
    fn parses_cargo_package_and_lib_names() {
        let toml = concat!(
            "[package]\n",
            "name = \"my_lib-core\" # inline comment\n",
            "version = \"0.8.3\"\n\n",
            "[lib]\n",
            "name = \"my_lib\"\n",
            "path = \"lib/lib.rs\" # custom root\n\n",
            "[[bin]]\n",
            "name = \"ignored-bin\"\n",
        );
        assert_eq!(parse_cargo_crate_names(toml), ["my_lib-core", "my_lib"]);
        assert_eq!(parse_cargo_lib_path(toml).as_deref(), Some("lib/lib.rs"));
    }

    #[test]
    fn parses_cargo_dep_aliases_and_records_meta() {
        let toml = concat!(
            "[package]\n",
            "name = \"my-tool\"\n\n",
            "[lib]\n",
            "path = \"./lib/entry.rs\"\n\n",
            "[dependencies]\n",
            "fmt-alias = { package = \"fmt-core\", path = \"../fmt-core\" }\n",
            "plain = \"1.0\"\n",
            "same-name = { package = \"same_name\", version = \"1\" }\n",
            "dotted-alias.package = \"dotted-real\"\n\n",
            "[target.'cfg(unix)'.dependencies]\n",
            "unix_alias = { package = \"unix-real\", workspace = true }\n\n",
            "[dependencies.table-alias]\n",
            "package = \"table-real\"\n",
            "version = \"0.1\"\n",
        );
        assert_eq!(
            parse_cargo_dep_aliases(toml),
            [
                ("fmt_alias".to_owned(), "fmt_core".to_owned()),
                ("dotted_alias".to_owned(), "dotted_real".to_owned()),
                ("unix_alias".to_owned(), "unix_real".to_owned()),
                ("table_alias".to_owned(), "table_real".to_owned()),
            ]
        );
        let mut meta = WorkspaceMeta::default();
        meta.record_cargo_toml("tools/my_tool", toml);
        assert_eq!(
            meta.packages.get("my_tool").map(String::as_str),
            Some("tools/my_tool")
        );
        assert_eq!(
            meta.package_lib_paths.get("my_tool").map(String::as_str),
            Some("tools/my_tool/lib/entry.rs")
        );
        assert_eq!(
            meta.package_aliases
                .get(&("tools/my_tool".to_owned(), "fmt_alias".to_owned()))
                .map(String::as_str),
            Some("fmt_core")
        );
    }

    #[test]
    fn parses_go_mod_and_bazel_module_names() {
        let go_mod = "module github.com/example/my-storage // comment\n\ngo 1.24\n";
        assert_eq!(
            parse_go_mod_module(go_mod).as_deref(),
            Some("github.com/example/my-storage")
        );
        let bazel = "module(\n    name = \"uhdiff\",\n    version = \"0.1.0\",\n)\n";
        assert_eq!(parse_bazel_module_name(bazel).as_deref(), Some("uhdiff"));
    }
}
