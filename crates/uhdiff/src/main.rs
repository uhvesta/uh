//! The `uhdiff` command line.

extern crate alloc;

mod format;
mod install;

use alloc::sync::Arc;
use core::mem;
use std::fs;
use std::io::{self, Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::{Parser as _, Subcommand, ValueEnum};
use uhdiff_cpp::CppAdapter;
use uhdiff_go::GoAdapter;
use uhdiff_hir::hir;
use uhdiff_hir::language::Registry;
use uhdiff_hir::parse::discover::SkippedSource;
use uhdiff_hir::progress::Phase;
use uhdiff_java::JavaAdapter;
use uhdiff_pipeline::BridgeFilter;
use uhdiff_pipeline::cache::ParseCacheConfig;
use uhdiff_pipeline::pipeline::{self, BoundaryMode, DagLayer, DagOptions, DiffInput};
use uhdiff_proto::ProtoAdapter;
use uhdiff_python::PythonAdapter;
use uhdiff_review::{cli as review_cli, config, progress, queue_cli};
use uhdiff_rust::RustAdapter;
use uhdiff_starlark::StarlarkAdapter;
use uhdiff_swift::SwiftAdapter;
use uhdiff_ts::{TsAdapter, TsxAdapter};
use uhdiff_zig::ZigAdapter;

/// Global memory allocator for reduced allocation overhead across graph passes.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Command-line arguments.
#[derive(Debug, clap::Parser)]
#[command(name = "uh", version, about)]
struct Cli {
    /// The subcommand to run.
    #[command(subcommand)]
    command: Command,
}

/// The subcommands.
#[derive(Debug, Subcommand)]
enum Command {
    /// Print build information.
    Info,
    /// Parse a single source file and print its extracted HIR.
    Parse {
        /// Path to the source file to parse (`.go`, `.rs`, `.py`, `.java`, `.ts`, `.tsx`, `.cpp`, `.bzl`, `.proto`, etc.).
        path: PathBuf,
        /// Output format (`text` or `pretty-json`).
        #[arg(long, value_enum, default_value_t = OutputFormat::Text)]
        format: OutputFormat,
        /// Shorthand for `--format pretty-json`.
        #[arg(long)]
        pretty_json: bool,
    },
    /// Build a condensed, topologically layered static call/type/diff graph for a directory.
    Graph(GraphArgs),
    /// Serve an interactive inline DAG diff review web UI for a git range, GitHub PR, or GitHub commit.
    Review(review_cli::ReviewArgs),
    /// Manage the persistent 2-list review queue and open the Review Home Page web UI.
    Queue(queue_cli::QueueArgs),
    /// Explore a repository's files, call DAG, and type DAG in the web UI with no diff.
    #[command(alias = "view")]
    Explore(review_cli::ExploreArgs),
    /// Read or update global `uhdiff` configuration (`~/.config/uhdiff/config.toml`).
    Config(config::ConfigArgs),
    /// Install `uhdiff` agent skills/plugins for Claude Code, Codex, Antigravity, `OpenCode`, and Copilot.
    Install(install::InstallArgs),
}

/// CLI value enum for `--progress`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum ProgressArg {
    /// Animate on interactive stderr terminals; stay silent when piped.
    Auto,
    /// Always render animated progress on stderr.
    Always,
    /// Print plain phase lines on stderr.
    Plain,
    /// Disable progress output.
    Off,
}

impl ProgressArg {
    /// Converts the CLI value into a [`progress::ProgressMode`].
    const fn into_mode(self) -> progress::ProgressMode {
        match self {
            Self::Auto => progress::ProgressMode::Auto,
            Self::Always => progress::ProgressMode::Always,
            Self::Plain => progress::ProgressMode::Plain,
            Self::Off => progress::ProgressMode::Off,
        }
    }
}

/// CLI arguments for `uh graph`.
#[derive(Debug, clap::Args)]
#[expect(clippy::struct_excessive_bools, reason = "clap CLI flags")]
struct GraphArgs {
    /// Root directory of the repository to analyze.
    path: PathBuf,
    /// Output format (`text`, `json`, `pretty-json`, or `bin`).
    #[arg(long, value_enum)]
    format: Option<DagOutputFormat>,
    /// Output compact JSON.
    #[arg(long)]
    json: bool,
    /// Output pretty-printed JSON.
    #[arg(long)]
    pretty_json: bool,
    /// Output compact `.uhdm` flat binary DAG (shorthand for `--format bin`).
    #[arg(long)]
    binary: bool,
    /// Graph layer (`calls`, `types`, or `both`).
    #[arg(long, value_enum, default_value_t = LayerArg::Calls)]
    layer: LayerArg,
    /// External boundary visibility (`all`, `third-party`, or `none`).
    #[arg(long, value_enum, default_value_t = BoundaryArg::All)]
    boundaries: BoundaryArg,
    /// Exclude test files and inline test callables (tests are included by default).
    #[arg(long)]
    exclude_tests: bool,
    /// Base git revision for diff mode (`--base <rev> --head <rev>`).
    #[arg(long)]
    base: Option<String>,
    /// Head git revision for diff mode (defaults to `"HEAD"` when `--base` is set).
    #[arg(long)]
    head: Option<String>,
    /// Unified diff patch path, or `"-"` to read from stdin.
    #[arg(long)]
    diff: Option<String>,
    /// Slice the DAG to changed nodes and synthesize `Bridge` edges across unchanged intermediates.
    #[arg(long)]
    bridges: bool,
    /// Only keep `Bridge` edges matching these rules (comma-separated or repeatable: `<lang>`, `<lang_a>:<lang_b>`, `same`, `cross`). Implies `--bridges`.
    #[arg(long, value_delimiter = ',')]
    bridge_include: Vec<String>,
    /// Drop `Bridge` (and direct cross-language) edges matching these rules (comma-separated or repeatable: `<lang>`, `<lang_a>:<lang_b>`, `same`, `cross`).
    #[arg(long, value_delimiter = ',')]
    bridge_exclude: Vec<String>,
    /// Exit non-zero if any internal call remains unresolved.
    #[arg(long)]
    strict: bool,
    /// Enable the on-disk incremental cache (enabled by default via config).
    #[arg(long)]
    cache: bool,
    /// Disable the on-disk incremental cache for this run.
    #[arg(long, conflicts_with_all = ["cache", "cache_dir"])]
    no_cache: bool,
    /// Directory for the on-disk incremental cache (implicitly enables caching).
    #[arg(long)]
    cache_dir: Option<PathBuf>,
    /// Always verify file content hashes on cache lookup instead of trusting `(mtime, size)`.
    #[arg(long)]
    cache_verify_hash: bool,
    /// Terminal progress output mode on stderr (`auto`, `always`, `plain`, or `off`).
    #[arg(long, value_enum)]
    progress: Option<ProgressArg>,
}

/// Supported CLI output formats for `uhdiff parse`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum OutputFormat {
    /// Human-readable text summary.
    Text,
    /// Pretty-printed JSON output.
    PrettyJson,
}

/// Supported CLI output formats for `uh graph`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum DagOutputFormat {
    /// Human-readable text summary.
    Text,
    /// Compact JSON output.
    Json,
    /// Pretty-printed JSON output.
    PrettyJson,
    /// Compact `.uhdm` flat binary DAG output.
    Bin,
}

impl GraphArgs {
    /// Resolves the effective output format from `--format`, `--binary`, `--pretty-json`, and `--json`.
    const fn effective_format(&self) -> DagOutputFormat {
        if let Some(fmt) = self.format {
            return fmt;
        }
        if self.binary {
            DagOutputFormat::Bin
        } else if self.pretty_json {
            DagOutputFormat::PrettyJson
        } else if self.json {
            DagOutputFormat::Json
        } else {
            DagOutputFormat::Text
        }
    }
}

/// CLI value enum for `--layer`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum LayerArg {
    /// Call graph only.
    Calls,
    /// Type/schema graph only.
    Types,
    /// Call graph + companion type graph.
    Both,
}

/// CLI value enum for `--boundaries`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
enum BoundaryArg {
    /// Include stdlib and third-party boundaries.
    All,
    /// Include third-party boundaries only.
    ThirdParty,
    /// Omit all external boundaries.
    None,
}

/// Capacity of the stdout buffer: the locked stdout is line-buffered, and compact JSON is one
/// long line written in many small pieces.
const STDOUT_BUFFER: usize = 512 * 1024;

fn main() -> ExitCode {
    let mut out = io::BufWriter::with_capacity(STDOUT_BUFFER, io::stdout().lock());
    let result = run(Cli::parse(), &mut out);
    // Flush before reporting an error so stdout is complete ahead of the stderr message.
    let flushed = out.flush();
    match result.and(flushed) {
        Ok(()) => ExitCode::SUCCESS,
        // A closed pipe (`uhdiff info | head -0`) is not a failure.
        Err(err) if err.kind() == io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
        Err(err) => {
            drop(writeln!(io::stderr(), "uhdiff: {err}"));
            ExitCode::FAILURE
        }
    }
}

/// Builds the full multi-language [`Registry`] with all supported adapters.
fn build_registry() -> Registry {
    let mut registry = Registry::new();
    registry.register(GoAdapter::default());
    registry.register(RustAdapter::default());
    registry.register(PythonAdapter::default());
    registry.register(JavaAdapter::default());
    registry.register(TsAdapter::default());
    registry.register(TsxAdapter::default());
    registry.register(TsAdapter::javascript());
    registry.register(TsxAdapter::javascript());
    registry.register(CppAdapter::default());
    registry.register(StarlarkAdapter::default());
    registry.register(ProtoAdapter::default());
    registry.register(SwiftAdapter::default());
    registry.register(ZigAdapter::default());
    registry
}

/// Builds the Tree-sitter grammar provider used by opt-in scoped structural AST diff.
fn build_language_provider() -> review_cli::LanguageProvider {
    Arc::new(|lang: &str| match lang {
        "rust" => Some(uhdiff_rust::language()),
        "go" => Some(uhdiff_go::language()),
        "python" => Some(uhdiff_python::language()),
        "java" => Some(uhdiff_java::language()),
        "cpp" | "c" => Some(uhdiff_cpp::language()),
        "typescript" | "ts" | "javascript" | "js" => Some(uhdiff_ts::language_typescript()),
        "tsx" | "jsx" => Some(uhdiff_ts::language_tsx()),
        "swift" => Some(uhdiff_swift::language()),
        "zig" => Some(uhdiff_zig::language()),
        "starlark" => Some(uhdiff_starlark::language()),
        _ => None,
    })
}

/// Runs the subcommand chosen on the command line.
fn run(cli: Cli, out: &mut impl io::Write) -> io::Result<()> {
    match cli.command {
        Command::Info => writeln!(
            out,
            "tree-sitter ABI {}",
            uhdiff_hir::tree_sitter_abi_version()
        ),
        Command::Parse {
            path,
            format,
            pretty_json,
        } => {
            let effective = if pretty_json {
                OutputFormat::PrettyJson
            } else {
                format
            };
            run_parse(&path, effective, out)
        }
        Command::Graph(args) => run_graph(&args, out),
        Command::Review(args) => {
            let registry = build_registry();
            review_cli::run_review_with_languages(
                &args,
                &registry,
                Some(build_language_provider()),
                out,
            )
        }
        Command::Queue(args) => {
            let registry = Arc::new(build_registry());
            queue_cli::run_queue_with_languages(
                &args,
                registry,
                Some(build_language_provider()),
                out,
            )
        }
        Command::Explore(args) => {
            let registry = build_registry();
            review_cli::run_explore(&args, &registry, out)
        }
        Command::Config(args) => config::run_config(&args.action, args.config.as_deref(), out),
        Command::Install(args) => install::run_install(&args, out),
    }
}

/// Resolves the effective progress mode from an optional CLI flag and global config.
fn resolve_progress_mode(
    cli: Option<ProgressArg>,
    cfg: &config::GlobalConfig,
) -> progress::ProgressMode {
    if let Some(arg) = cli {
        return arg.into_mode();
    }
    if cfg.progress == Some(false) {
        progress::ProgressMode::Off
    } else {
        progress::ProgressMode::Auto
    }
}

/// Builds [`DagOptions`] from CLI arguments and global configuration.
fn build_dag_options(
    args: &GraphArgs,
    global_cfg: &config::GlobalConfig,
) -> io::Result<DagOptions> {
    let diff_input = if let Some(diff_src) = args.diff.as_deref() {
        let patch = if diff_src == "-" {
            let mut buf = String::new();
            let _: usize = io::stdin().read_to_string(&mut buf)?;
            buf
        } else {
            fs::read_to_string(diff_src)?
        };
        Some(DiffInput::Patch(patch))
    } else if let Some(base) = args.base.as_deref() {
        let head = args.head.clone().unwrap_or_else(|| "HEAD".to_owned());
        Some(DiffInput::GitRange {
            base: base.to_owned(),
            head,
        })
    } else {
        None
    };

    let mut options = DagOptions::new(!args.exclude_tests);
    options.layer = match args.layer {
        LayerArg::Calls => DagLayer::Calls,
        LayerArg::Types => DagLayer::Types,
        LayerArg::Both => DagLayer::Both,
    };
    options.boundaries = match args.boundaries {
        BoundaryArg::All => BoundaryMode::All,
        BoundaryArg::ThirdParty => BoundaryMode::ThirdParty,
        BoundaryArg::None => BoundaryMode::None,
    };
    let bridge_filter = BridgeFilter::from_specs(&args.bridge_include, &args.bridge_exclude)
        .map_err(|msg| io::Error::new(io::ErrorKind::InvalidInput, msg))?;
    options.diff = diff_input;
    options.bridges = args.bridges || !bridge_filter.include.is_empty();
    options.bridge_filter = bridge_filter;

    let cache_enabled = !args.no_cache
        && (args.cache || args.cache_dir.is_some() || global_cfg.parse_cache_enabled);
    if cache_enabled {
        let dir = if let Some(dir) = args.cache_dir.clone() {
            dir
        } else {
            config::default_parse_cache_dir(global_cfg)?
        };
        options.cache =
            Some(ParseCacheConfig::new(dir).with_verify_content_hash(args.cache_verify_hash));
    }
    Ok(options)
}

/// Builds a multi-file DAG and writes it in the requested format.
fn run_graph(args: &GraphArgs, out: &mut impl io::Write) -> io::Result<()> {
    let global_cfg = config::resolve_config_path(None)
        .and_then(|path| config::load_config(&path))
        .unwrap_or_default();
    let mut bar = progress::ProgressBar::start(resolve_progress_mode(args.progress, &global_cfg));
    bar.state().set_phase(Phase::Discovering);

    let registry = build_registry();
    let options = build_dag_options(args, &global_cfg)?;
    bar.state().set_phase(Phase::Extracting);

    let output_format = args.effective_format();

    if output_format == DagOutputFormat::Bin && options.diff.is_none() {
        bar.state().set_phase(Phase::Serializing);
        let summary = pipeline::build_and_write_binary_dag(&args.path, &registry, &options, out)?;
        let flush_res = out.flush();
        bar.finish();
        flush_res?;
        return graph_verdict(args.strict, summary.unresolved, &summary.skipped_files);
    }

    if matches!(
        output_format,
        DagOutputFormat::Json | DagOutputFormat::PrettyJson
    ) && options.diff.is_none()
    {
        let (write_res, flush_res, unresolved, skipped) =
            pipeline::build_and_visit_borrowed_dag(&args.path, &registry, &options, |report| {
                bar.state().set_phase(Phase::Serializing);
                let write_res = if output_format == DagOutputFormat::PrettyJson {
                    format::pretty_json::write_pretty(report, out)
                } else {
                    report.write_compact_json(out).and_then(|()| writeln!(out))
                };
                let flush_res = out.flush();
                (
                    write_res,
                    flush_res,
                    report.unresolved_internal.len(),
                    report.skipped_files.to_vec(),
                )
            })?;

        bar.finish();
        write_res?;
        flush_res?;
        return graph_verdict(args.strict, unresolved, &skipped);
    }

    let mut report = pipeline::build_dag(&args.path, &registry, &options)?;
    bar.state().set_phase(Phase::Serializing);

    let write_res = match output_format {
        DagOutputFormat::PrettyJson => format::pretty_json::write_pretty(&report, out),
        DagOutputFormat::Json => format::pretty_json::write_compact(&report, out),
        DagOutputFormat::Bin => report.write_binary(out),
        DagOutputFormat::Text => format::text::write_dag(&report, out),
    };
    let flush_res = out.flush();
    bar.finish();

    let unresolved = report.unresolved_internal.len();
    let skipped = mem::take(&mut report.skipped_files);

    #[expect(
        clippy::mem_forget,
        reason = "process exits immediately; skip ~94ms serial drop glue on large graphs"
    )]
    mem::forget(report);

    write_res?;
    flush_res?;
    graph_verdict(args.strict, unresolved, &skipped)
}

/// Most skipped files the warning names before it says how many more there are.
const SKIPPED_WARNING_NAMES: usize = 5;

/// What `uh graph` says after writing a graph, whatever the format: a warning on stderr when
/// source files are missing from it (unreadable, too large, binary, unparsable), and the
/// `--strict` verdict, which fails on unresolved internal calls and on skipped files alike:
/// either way the graph is known to be incomplete.
fn graph_verdict(strict: bool, unresolved: usize, skipped: &[SkippedSource]) -> io::Result<()> {
    if !skipped.is_empty() {
        let mut names = String::new();
        for file in skipped.iter().take(SKIPPED_WARNING_NAMES) {
            if !names.is_empty() {
                names.push_str(", ");
            }
            names.push_str(&file.rel_path);
            names.push_str(" (");
            names.push_str(file.reason);
            names.push(')');
        }
        let more = skipped.len().saturating_sub(SKIPPED_WARNING_NAMES);
        if more > 0 {
            names.push_str(", and ");
            names.push_str(&more.to_string());
            names.push_str(" more");
        }
        drop(writeln!(
            io::stderr(),
            "uh: warning: {} source file(s) skipped, the graph does not cover them: {names}",
            skipped.len()
        ));
    }
    if !strict || (unresolved == 0 && skipped.is_empty()) {
        return Ok(());
    }
    let mut failures = Vec::new();
    if unresolved > 0 {
        failures.push(format!("{unresolved} unresolved internal call(s)"));
    }
    if !skipped.is_empty() {
        failures.push(format!("{} skipped source file(s)", skipped.len()));
    }
    Err(io::Error::other(format!(
        "strict mode failed: {}",
        failures.join(", ")
    )))
}

/// Parses a single source file via [`Registry`] and writes its HIR in the chosen format.
fn run_parse(path: &Path, output_format: OutputFormat, out: &mut impl io::Write) -> io::Result<()> {
    let source = fs::read_to_string(path)?;
    let hir = extract_by_path(path, &source)?;

    match output_format {
        OutputFormat::Text => format::text::write_file(path, &hir, out),
        OutputFormat::PrettyJson => format::pretty_json::write_pretty(&hir, out),
    }
}

/// Dispatches one explicitly named file to the [`uhdiff_hir::language::Adapter`] that owns
/// its file name or extension, wherever it lives (see
/// [`uhdiff_hir::language::Registry::adapter_for_file`]).
fn extract_by_path(path: &Path, source: &str) -> io::Result<hir::File> {
    let registry = build_registry();
    let adapter = registry.adapter_for_file(path).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("unsupported file type: '{}'", path.display()),
        )
    })?;
    adapter.extract(source).map_err(io::Error::other)
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::{env, fs, io, process};

    use clap::CommandFactory as _;

    use super::{extract_by_path, format};

    #[test]
    fn cli_is_well_formed() {
        super::Cli::command().debug_assert();
    }

    #[test]
    fn info_prints_the_abi_version() {
        let mut out = Vec::new();
        super::run(
            super::Cli {
                command: super::Command::Info,
            },
            &mut out,
        )
        .expect("writing to a Vec cannot fail");
        assert!(
            out.starts_with(b"tree-sitter ABI "),
            "unexpected output: {}",
            String::from_utf8_lossy(&out)
        );
    }

    /// The `uh graph --json` output for `root`, through the on-disk cache in `cache` if given.
    fn graph_json(root: &Path, cache: Option<&Path>) -> String {
        let mut options = super::DagOptions::new(false);
        if let Some(dir) = cache {
            options = options.with_cache(
                super::ParseCacheConfig::new(dir.to_path_buf()).with_verify_content_hash(true),
            );
        }
        let registry = super::build_registry();
        let (json, _stats) = super::pipeline::build_and_visit_borrowed_dag_with_cache(
            root,
            &registry,
            &options,
            None,
            |dag| serde_json::to_string(dag).expect("serializable DAG"),
        )
        .expect("graph builds");
        json
    }

    /// An `override` edge's line is the overridden declaration's first line. An incremental
    /// cached run after an edit to the file declaring both refreshes it from the declaration,
    /// as a fresh run computes it, not from the override.
    #[test]
    fn incremental_cached_graph_keeps_override_lines_of_a_fresh_run() {
        let root = env::temp_dir().join(format!("uhdiff_inc_override_{}", process::id()));
        let cache = env::temp_dir().join(format!("uhdiff_inc_override_cache_{}", process::id()));
        drop(fs::remove_dir_all(&root));
        drop(fs::remove_dir_all(&cache));
        fs::create_dir_all(&root).expect("temp dir");
        let file = root.join("Shapes.java");
        let source = "package shapes;\n\ninterface Shape {\n    int area();\n}\n\n\
            class Square implements Shape {\n    public int area() {\n        return 4;\n    }\n}\n";
        fs::write(&file, source).expect("write");
        let cold = graph_json(&root, Some(&cache));
        assert_eq!(cold, graph_json(&root, None));
        assert!(
            cold.contains(r#""dispatch":"override","call_lines":[4]"#),
            "{cold}"
        );

        // Shift the override down a line; the declaration stays on line 4.
        fs::write(&file, source.replace("class Square", "\nclass Square")).expect("write");
        let fresh = graph_json(&root, None);
        assert!(
            fresh.contains(r#""dispatch":"override","call_lines":[4]"#),
            "{fresh}"
        );
        assert_eq!(graph_json(&root, Some(&cache)), fresh);

        drop(fs::remove_dir_all(&root));
        drop(fs::remove_dir_all(&cache));
    }

    /// A scratch workspace and a scratch cache directory, both removed on drop. Every graph
    /// taken through [`Self::checked`] is asserted to be what an uncached run prints: the
    /// property the cache has to keep whatever happened to the workspace, the cache
    /// directory or the flags before.
    struct Scratch {
        /// The workspace.
        root: PathBuf,
        /// The cache directory.
        cache: PathBuf,
    }

    impl Scratch {
        fn new(name: &str) -> Self {
            let root = env::temp_dir().join(format!("uhdiff_{name}_{}", process::id()));
            let cache = env::temp_dir().join(format!("uhdiff_{name}_cache_{}", process::id()));
            drop(fs::remove_dir_all(&root));
            drop(fs::remove_dir_all(&cache));
            fs::create_dir_all(&root).expect("temp dir");
            Self { root, cache }
        }

        fn write(&self, rel: &str, content: impl AsRef<[u8]>) {
            let path = self.root.join(rel);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent).expect("parent dir");
            }
            fs::write(path, content).expect("write");
        }

        /// The JSON of one run with `options`, through the cache when `cached`. A diff run
        /// goes through the owned graph and the others through the borrowed one, as the
        /// command line does.
        fn run(&self, flags: &super::DagOptions, cached: bool) -> String {
            let options = if cached {
                flags
                    .clone()
                    .with_cache(super::ParseCacheConfig::new(self.cache.clone()))
            } else {
                flags.clone()
            };
            let registry = super::build_registry();
            if options.diff.is_some() {
                let dag = super::pipeline::build_dag(&self.root, &registry, &options)
                    .expect("graph builds");
                return serde_json::to_string(&dag).expect("serializable DAG");
            }
            let (json, _stats) = super::pipeline::build_and_visit_borrowed_dag_with_cache(
                &self.root,
                &registry,
                &options,
                None,
                |dag| serde_json::to_string(dag).expect("serializable DAG"),
            )
            .expect("graph builds");
            json
        }

        /// The cached graph, after asserting that an uncached run prints the same bytes.
        fn checked(&self, options: &super::DagOptions, context: &str) -> String {
            let cached = self.run(options, true);
            let fresh = self.run(options, false);
            assert!(
                cached == fresh,
                "{context}: the cached graph is not the uncached one\n\
                 cached: {cached}\nfresh:  {fresh}\noptions: {options:?}"
            );
            cached
        }

        /// Every file of the cache directory, in a fixed order.
        fn cache_files(&self) -> Vec<PathBuf> {
            let mut found = Vec::new();
            let mut dirs = vec![self.cache.clone()];
            while let Some(dir) = dirs.pop() {
                for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
                    let path = entry.path();
                    if path.is_dir() {
                        dirs.push(path);
                    } else {
                        found.push(path);
                    }
                }
            }
            found.sort();
            found
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            drop(fs::remove_dir_all(&self.root));
            drop(fs::remove_dir_all(&self.cache));
        }
    }

    /// The flags of a run: layer, boundaries and whether tests are in the graph.
    fn flags(
        layer: super::DagLayer,
        boundaries: super::BoundaryMode,
        include_tests: bool,
    ) -> super::DagOptions {
        let mut options = super::DagOptions::new(include_tests);
        options.layer = layer;
        options.boundaries = boundaries;
        options
    }

    /// The call graph with every boundary and tests.
    fn calls() -> super::DagOptions {
        flags(super::DagLayer::Calls, super::BoundaryMode::All, true)
    }

    /// `options` as a diff run over a patch that adds one line at each `(file, line)`.
    fn with_patch(
        mut options: super::DagOptions,
        touched: &[(&str, u32)],
        bridges: bool,
    ) -> super::DagOptions {
        let hunks: Vec<String> = touched
            .iter()
            .map(|(file, line)| {
                format!("--- a/{file}\n+++ b/{file}\n@@ -{line},0 +{line},1 @@\n+x\n")
            })
            .collect();
        options.diff = Some(super::DiffInput::Patch(hunks.concat()));
        options.bridges = bridges;
        options
    }

    /// The ids of the nodes a diff run marked changed.
    fn changed_ids(json: &str) -> Vec<String> {
        let dag: serde_json::Value = serde_json::from_str(json).expect("valid JSON");
        dag["nodes"]
            .as_array()
            .expect("nodes")
            .iter()
            .filter(|node| node["changed"] == true)
            .map(|node| node["id"].as_str().expect("id").to_owned())
            .collect()
    }

    const TYPES_AND_CALLS: &str = "class Greeter:\n    def greet(self):\n        return helper()\n\n\n\
        def helper():\n    return 1\n";

    /// PIPE3-1, PIPE3-2. A run of one layer after an edit leaves nothing of the older state
    /// for a later run of another layer to pick up.
    #[test]
    fn a_run_of_one_layer_leaves_nothing_stale_for_another() {
        let work = Scratch::new("layers");
        let of_layer = |wanted| flags(wanted, super::BoundaryMode::All, true);
        let order = [
            super::DagLayer::Types,
            super::DagLayer::Calls,
            super::DagLayer::Both,
            super::DagLayer::Calls,
            super::DagLayer::Types,
        ];
        work.write("m.py", TYPES_AND_CALLS);
        for first in order {
            drop(work.checked(&of_layer(first), "cold"));
        }
        for (round, pair) in order.windows(2).enumerate() {
            let [first, second] = pair else { continue };
            // A new function, a renamed type and a renamed callee: every layer changes.
            let edited = TYPES_AND_CALLS
                .replace("Greeter", &format!("Greeter{round}"))
                .replace("helper", &format!("helper{round}"));
            work.write(
                "m.py",
                format!("{edited}\n\ndef extra{round}():\n    return 2\n"),
            );
            drop(work.checked(&of_layer(*first), "first layer after the edit"));
            let graph = work.checked(&of_layer(*second), "second layer after the edit");
            assert!(graph.contains(&format!("Greeter{round}")), "{graph}");
            drop(work.checked(&of_layer(super::DagLayer::Both), "both layers"));
        }
    }

    /// PIPE3-4. A renamed file is seen under every flag combination that had a warm graph.
    #[test]
    fn a_renamed_file_is_seen_under_every_flag() {
        let work = Scratch::new("rename");
        let modes = [
            flags(super::DagLayer::Calls, super::BoundaryMode::All, true),
            flags(
                super::DagLayer::Calls,
                super::BoundaryMode::ThirdParty,
                true,
            ),
            flags(super::DagLayer::Calls, super::BoundaryMode::None, true),
            flags(super::DagLayer::Both, super::BoundaryMode::None, false),
            flags(super::DagLayer::Types, super::BoundaryMode::All, true),
        ];
        work.write("a.py", "import os\n\n\ndef f():\n    return os.getcwd()\n");
        work.write("c.py", "from a import f\n\n\ndef g():\n    return f()\n");
        for mode in &modes {
            drop(work.checked(mode, "cold"));
            drop(work.checked(mode, "warm"));
        }
        fs::rename(work.root.join("a.py"), work.root.join("b.py")).expect("rename");
        for mode in &modes {
            let renamed = work.checked(mode, "after the rename");
            assert!(!renamed.contains("a.py::f"), "{renamed}");
        }
        assert!(work.checked(&calls(), "warm again").contains("b.py::f"));
    }

    /// PIPE3-6. A symlink to a file is a source file under the link's path and an edit to
    /// its target is seen; a symlink to a directory is not followed.
    #[cfg(unix)]
    #[test]
    fn a_symlinked_file_is_indexed_and_its_target_is_watched() {
        use std::os::unix::fs::symlink;

        let work = Scratch::new("symlink");
        work.write("real/impl.py", "def f():\n    return 1\n");
        work.write("pkg/user.py", "def g():\n    return 2\n");
        symlink("../real/impl.py", work.root.join("pkg/link.py")).expect("file symlink");
        symlink("real", work.root.join("mirror")).expect("dir symlink");
        let cold = work.checked(&calls(), "cold");
        assert!(cold.contains("pkg/link.py::f"), "{cold}");
        assert!(!cold.contains("mirror/"), "{cold}");
        drop(work.checked(&calls(), "warm"));

        work.write(
            "real/impl.py",
            "def f():\n    return 1\n\n\ndef added():\n    return f()\n",
        );
        let edited = work.checked(&calls(), "after an edit to the target");
        assert!(edited.contains("pkg/link.py::added"), "{edited}");

        fs::remove_file(work.root.join("pkg/link.py")).expect("remove link");
        symlink("user.py", work.root.join("pkg/link.py")).expect("retarget");
        let retargeted = work.checked(&calls(), "after the link is pointed elsewhere");
        assert!(retargeted.contains("pkg/link.py::g"), "{retargeted}");
        assert!(!retargeted.contains("pkg/link.py::f"), "{retargeted}");
    }

    /// PIPE3-9. A cache file with one byte changed, cut short or emptied is rebuilt, never
    /// read: whichever file it is, the next run prints what an uncached run prints.
    #[test]
    fn a_damaged_cache_file_never_changes_the_graph() {
        let work = Scratch::new("damage");
        work.write("m.py", TYPES_AND_CALLS);
        work.write(
            "n.py",
            "from m import helper\n\n\ndef caller():\n    return helper()\n",
        );
        let modes = [
            calls(),
            flags(super::DagLayer::Types, super::BoundaryMode::All, true),
            flags(super::DagLayer::Both, super::BoundaryMode::None, true),
        ];
        let warm = |context: &str| {
            for mode in &modes {
                drop(work.checked(mode, context));
            }
        };
        warm("cold");
        warm("warm");
        let count = work.cache_files().len();
        assert!(count >= 4, "the cache holds several files: {count}");
        for (nth, damage) in (0..count).zip(["flip", "truncate", "empty"].iter().cycle()) {
            let files = work.cache_files();
            let Some(path) = files.get(nth) else { break };
            let mut bytes = fs::read(path).expect("read cache file");
            let middle = bytes.len().checked_div(2).unwrap_or(0);
            match *damage {
                "flip" => {
                    if let Some(byte) = bytes.get_mut(middle) {
                        *byte ^= 0x40;
                    }
                }
                "truncate" => bytes.truncate(middle),
                _ => bytes.clear(),
            }
            fs::write(path, bytes).expect("damage cache file");
            warm(&format!("after {damage} of {}", path.display()));
        }
    }

    /// PIPE3-R1. A boundary has one `origin` and one `kind`, whichever file the walk reads
    /// first: the same two files under swapped names give the same boundaries.
    #[test]
    fn a_boundary_origin_does_not_depend_on_file_names() {
        let variable = "package p\n\nimport \"time\"\n\nvar epoch = time.Unix(0, 0).UTC()\n";
        let function =
            "package p\n\nimport \"time\"\n\nfunc F(t time.Time) time.Time { return t.UTC() }\n";
        let boundaries = |first: &str, second: &str, name: &str| {
            let work = Scratch::new(name);
            work.write("go.mod", "module x\n\ngo 1.21\n");
            work.write("a.go", first);
            work.write("b.go", second);
            let json = work.checked(&calls(), name);
            let dag: serde_json::Value = serde_json::from_str(&json).expect("valid JSON");
            dag["external_boundaries"].clone()
        };
        let one = boundaries(variable, function, "origin_ab");
        let other = boundaries(function, variable, "origin_ba");
        assert_eq!(one, other);
        let utc = one
            .as_array()
            .expect("boundaries")
            .iter()
            .find(|boundary| boundary["id"] == "ext::time.Time.UTC")
            .expect("the method boundary");
        assert_eq!(utc["origin"], "time", "{utc}");
    }

    /// PIPE3-3. A source file the graph cannot hold is listed with the reason, a call into
    /// it is unresolved and names it (never a dependency), and a file that is not UTF-8 is
    /// decoded and indexed. Cached runs say the same.
    #[test]
    fn a_skipped_source_file_is_listed_and_calls_into_it_are_unresolved() {
        let work = Scratch::new("skipped");
        work.write(
            "app.py",
            "from gen.big import make\n\n\ndef run():\n    return make()\n",
        );
        work.write("gen/big.py", b"def make():\n    return 1\n\x00\n");
        work.write("latin.py", b"# caf\xe9\ndef ok():\n    return 1\n");
        let modes = [
            calls(),
            flags(super::DagLayer::Types, super::BoundaryMode::All, true),
            flags(super::DagLayer::Both, super::BoundaryMode::ThirdParty, true),
        ];
        let listed = r#""skipped_files":[{"file":"gen/big.py","reason":"binary content"}]"#;
        for round in ["cold", "warm"] {
            for mode in &modes {
                let json = work.checked(mode, round);
                assert!(json.contains(listed), "{round}: {json}");
                assert!(json.contains(r#""skipped_files":1}"#), "{round}: {json}");
            }
        }
        let graph = work.checked(&calls(), "warm");
        assert!(graph.contains("latin.py::ok"), "{graph}");
        assert!(!graph.contains("ext::gen"), "{graph}");
        assert!(
            graph.contains("target file skipped (binary content): gen/big.py"),
            "{graph}"
        );

        // An edit elsewhere (the incremental path) keeps the list; fixing the file ends it.
        work.write("latin.py", b"# caf\xe9\ndef ok():\n    return 2\n");
        assert!(work.checked(&calls(), "after an edit").contains(listed));
        work.write("gen/big.py", "def make():\n    return 1\n");
        let fixed = work.checked(&calls(), "after the fix");
        assert!(!fixed.contains("skipped_files"), "{fixed}");
        assert!(fixed.contains(r#""to":"gen/big.py::make""#), "{fixed}");
    }

    /// PIPE3-5. With tests excluded, a production call into test code is a call the graph
    /// cannot follow: unresolved, in every language, never a dependency boundary. The flag
    /// can be switched on one cache.
    #[test]
    fn a_call_into_excluded_test_code_is_unresolved_not_a_dependency() {
        let work = Scratch::new("exclude_tests");
        work.write(
            "app/views.py",
            "from tests.helpers import make\n\n\ndef view():\n    return make()\n",
        );
        work.write("tests/helpers.py", "def make():\n    return 1\n");
        work.write(
            "tests/test_v.py",
            "from tests.helpers import make\n\n\ndef test_v():\n    assert make()\n",
        );
        work.write("go/go.mod", "module x\n\ngo 1.21\n");
        work.write(
            "go/p/p.go",
            "package p\n\nfunc Prod() int { return helper() }\n",
        );
        work.write(
            "go/p/h_test.go",
            "package p\n\nfunc helper() int { return 1 }\n",
        );
        let with_tests = calls();
        let without_tests = flags(super::DagLayer::Calls, super::BoundaryMode::All, false);
        for round in ["cold", "warm"] {
            let excluded = work.checked(&without_tests, round);
            let dag: serde_json::Value = serde_json::from_str(&excluded).expect("valid JSON");
            assert!(!excluded.contains("ext::tests"), "{round}: {excluded}");
            assert!(!excluded.contains("ext::helper"), "{round}: {excluded}");
            assert!(!excluded.contains("h_test.go::"), "{round}: {excluded}");
            assert!(
                !excluded.contains("tests/helpers.py::"),
                "{round}: {excluded}"
            );
            let unresolved: Vec<&str> = dag["unresolved_internal"]
                .as_array()
                .expect("unresolved")
                .iter()
                .filter_map(|call| call["file"].as_str())
                .collect();
            assert_eq!(
                unresolved,
                ["app/views.py", "go/p/p.go"],
                "{round}: {excluded}"
            );
            assert_eq!(dag["external_boundaries"], serde_json::json!([]), "{round}");
            assert_eq!(dag["stats"]["files_indexed"], 2_u64, "{round}: {excluded}");

            let included = work.checked(&with_tests, round);
            assert!(
                included.contains(r#""to":"tests/helpers.py::make""#),
                "{included}"
            );
            assert!(
                included.contains(r#""id":"go/p/h_test.go::p.helper""#),
                "{included}"
            );
        }
    }

    /// PIPE3-7. A bridge into a recursive group names the member it enters, as a direct
    /// edge does (`a -> b -> c <-> d`, with `a` and `d` changed).
    #[test]
    fn a_bridge_into_a_recursive_group_names_the_member() {
        let work = Scratch::new("bridge_member");
        work.write(
            "m.py",
            "def a():\n    return b()\n\n\ndef b():\n    return c(1)\n\n\n\
             def c(n):\n    return d(n)\n\n\ndef d(n):\n    return c(n - 1) if n else 0\n",
        );
        let sliced = with_patch(calls(), &[("m.py", 2), ("m.py", 14)], true);
        let json = work.checked(&sliced, "bridges");
        assert!(
            json.contains(
                r#"{"from":"m.py::a","to":"scc::m.py::c","dispatch":"bridge","call_lines":[],"to_member":"m.py::c"}"#
            ),
            "{json}"
        );
    }

    /// PIPE3-8. A comment or blank line between two functions is no change to the module
    /// initializer whose span encloses them; a line of one of its statements is. The
    /// comment directly above a function is part of that function, in every language.
    #[test]
    fn a_diff_marks_the_code_a_line_belongs_to() {
        let work = Scratch::new("diff_marks");
        work.write(
            "m.py",
            "import functools\n\nLIMIT = 4\n\n\ndef helper(x, y=0):\n    return x + 9\n\n\n\
             class K:\n    attr = helper(22)\n\n    def meth(self):\n        return helper(3)\n\n\n\
             def ping(n):\n    return pong(n)\n\n\n# just a comment\n\n\
             def pong(n):\n    return ping(n - 2) if n else 0\n\n\nprint(helper(5))\n",
        );
        let marked = |touched: &[(&str, u32)]| {
            changed_ids(&work.checked(&with_patch(calls(), touched, false), "diff"))
        };
        assert_eq!(
            marked(&[("m.py", 21)]),
            Vec::<String>::new(),
            "a comment in a gap"
        );
        assert_eq!(
            marked(&[("m.py", 19)]),
            Vec::<String>::new(),
            "a blank line in a gap"
        );
        assert_eq!(marked(&[("m.py", 27)]), vec!["m.py::module-init"]);
        assert_eq!(marked(&[("m.py", 11)]), vec!["m.py::module-init"]);
        assert_eq!(marked(&[("m.py", 14)]), vec!["m.py::K.meth"]);

        work.write("go.mod", "module x\n\ngo 1.21\n");
        work.write(
            "d.go",
            "package main\n\n// F does things.\n// More.\nfunc F() int {\n\treturn 1\n}\n\n\
             // detached\n\nfunc G() int {\n\treturn F()\n}\n",
        );
        work.write(
            "A.java",
            "package p;\n\nclass A {\n    /**\n     * Doc.\n     */\n    @Deprecated\n    int f() {\n        return 1;\n    }\n}\n",
        );
        work.write(
            "src/lib.rs",
            "/// Doc.\n#[inline]\nfn documented() -> i32 {\n    1\n}\n",
        );
        work.write(
            "defs.bzl",
            "# About rule_impl.\ndef rule_impl():\n    return 1\n",
        );
        work.write("p.py", "x = 1\n\n\n# About f.\ndef f():\n    return 1\n");
        assert_eq!(marked(&[("d.go", 3)]), vec!["d.go::main.F"]);
        assert_eq!(
            marked(&[("d.go", 9)]),
            Vec::<String>::new(),
            "a detached comment"
        );
        assert_eq!(marked(&[("A.java", 5)]), vec!["A.java::p/A.f"]);
        assert_eq!(marked(&[("src/lib.rs", 1)]), vec!["src/lib.rs::documented"]);
        assert_eq!(marked(&[("defs.bzl", 1)]), vec!["defs.bzl::rule_impl"]);
        assert_eq!(marked(&[("p.py", 4)]), vec!["p.py::f"]);
    }

    /// A small deterministic pseudo-random sequence of edits, renames, deletions, damage
    /// to the cache and flag changes over real adapters: after every step the cached graph
    /// is the uncached one.
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one walk: the operations are the arms of one match over one workspace"
    )]
    fn a_pseudo_random_sequence_of_edits_and_flags_matches_uncached_runs() {
        let work = Scratch::new("walk");
        let mut state = 0x9E37_79B9_7F4A_7C15_u64;
        let mut pick = |bound: u64| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33_u32).checked_rem(bound).unwrap_or(0)
        };
        // File `n` defines `work_n` and calls `work_<target>`; `shift` blank lines move it.
        let mut files: Vec<(String, u64, u64)> = [1_u64, 2, 3, 4, 5, 0]
            .iter()
            .zip(0_u32..)
            .map(|(&target, nth)| (format!("m{nth}.py"), target, 0))
            .collect();
        let render = |nth: usize, target: u64, shift: u64| {
            format!(
                "import os\nfrom m{target} import work_{target}\n{}\n\nclass Box{nth}:\n    pass\n\n\n\
                 def work_{nth}(n):\n    return work_{target}(n) if n else os.getpid()\n",
                "\n".repeat(usize::try_from(shift).expect("small"))
            )
        };
        for (nth, (name, target, shift)) in files.iter().enumerate() {
            work.write(name, render(nth, *target, *shift));
        }
        work.write(
            "test_all.py",
            "from m0 import work_0\n\n\ndef test_all():\n    assert work_0(3)\n",
        );
        work.write("go.mod", "module x\n\ngo 1.21\n");
        work.write(
            "main.go",
            "package main\n\nimport \"time\"\n\nfunc main() { _ = time.Now().UTC() }\n",
        );
        // TS files whose bare imports a manifest maps (edited by op 7).
        work.write(
            "web/lib/a.ts",
            "export function fa(): number { return 1 }\n",
        );
        work.write(
            "web/lib2/a.ts",
            "export function fa(): number { return 2 }\n",
        );
        work.write(
            "web/app.ts",
            "import { fa } from '@lib/a'\nimport { fb } from '@x/pkg'\nexport function run() { return fa() + fb() }\n",
        );
        work.write(
            "web/pkg/src/index.ts",
            "export function fb(): number { return 3 }\n",
        );

        for step in 0..48_u32 {
            let nth = usize::try_from(pick(6)).expect("small");
            let op = pick(8);
            match op {
                0 | 1 => {
                    if let Some(file) = files.get_mut(nth) {
                        file.1 = pick(6);
                    }
                }
                2 => {
                    if let Some(file) = files.get_mut(nth) {
                        file.2 = pick(3);
                    }
                }
                3 => {
                    if let Some(file) = files.get_mut(nth) {
                        let renamed = if file.0.starts_with('m') {
                            format!("pkg/r{nth}.py")
                        } else {
                            format!("m{nth}.py")
                        };
                        drop(fs::remove_file(work.root.join(&file.0)));
                        file.0 = renamed;
                    }
                }
                4 => {
                    let test = work.root.join("test_all.py");
                    if test.exists() {
                        fs::remove_file(test).expect("remove test");
                    } else {
                        work.write(
                            "test_all.py",
                            "from m1 import work_1\n\n\ndef test_all():\n    assert work_1(2)\n",
                        );
                    }
                }
                5 => {
                    let cached = work.cache_files();
                    let count = u64::try_from(cached.len()).expect("small");
                    let at = usize::try_from(pick(count.max(1))).expect("small");
                    if let Some(path) = cached.get(at) {
                        let mut bytes = fs::read(path).expect("read cache file");
                        let middle = bytes.len().checked_div(2).unwrap_or(0);
                        if let Some(byte) = bytes.get_mut(middle) {
                            *byte ^= 0x01;
                        }
                        fs::write(path, bytes).expect("damage cache file");
                    }
                }
                6 => work.write(
                    "bin.py",
                    if pick(2) == 0 {
                        &b"def hidden():\n    return 1\n\x00"[..]
                    } else {
                        &b"def hidden():\n    return 1\n"[..]
                    },
                ),
                7 => {
                    // A manifest edit: `paths` retargeted or dropped, a workspace package
                    // named, renamed or removed. Only the manifests change.
                    match pick(5) {
                        0 => work.write(
                            "web/tsconfig.json",
                            "{ // c\n \"compilerOptions\": { \"paths\": { \"@lib/*\": [\"./lib/*\"], } } }\n",
                        ),
                        1 => work.write(
                            "web/tsconfig.json",
                            "{ \"compilerOptions\": { \"paths\": { \"@lib/*\": [\"./lib2/*\"] } } }\n",
                        ),
                        2 => drop(fs::remove_file(work.root.join("web/tsconfig.json"))),
                        3 => {
                            work.write("package.json", "{ \"workspaces\": [\"web/*\"] }\n");
                            work.write(
                                "web/pkg/package.json",
                                if pick(2) == 0 {
                                    "{ \"name\": \"@x/pkg\", \"exports\": \"./dist/index.js\" }\n"
                                } else {
                                    "{ \"name\": \"@x/other\" }\n"
                                },
                            );
                        }
                        _ => drop(fs::remove_file(work.root.join("package.json"))),
                    }
                }
                _ => {}
            }
            for (at, (name, target, shift)) in files.iter().enumerate() {
                work.write(name, render(at, *target, *shift));
            }

            let layer = [
                super::DagLayer::Calls,
                super::DagLayer::Types,
                super::DagLayer::Both,
            ][usize::try_from(pick(3)).expect("small")];
            let boundaries = [
                super::BoundaryMode::All,
                super::BoundaryMode::ThirdParty,
                super::BoundaryMode::None,
            ][usize::try_from(pick(3)).expect("small")];
            let mut options = flags(layer, boundaries, pick(2) == 0);
            let diff = pick(4);
            if diff < 2 {
                let touched = files.get(nth).map_or("m0.py", |file| file.0.as_str());
                let line = u32::try_from(pick(12)).expect("small").saturating_add(1);
                options = with_patch(options, &[(touched, line), ("main.go", 5)], diff == 0);
            }
            drop(work.checked(&options, &format!("step {step} (op {op})")));
        }
    }

    /// `uh parse` names one file explicitly, so it parses any file an adapter handles,
    /// including Go files in directories (`testdata/`, `_*`, `.*`) and with names (`_x.go`)
    /// that `uh graph` skips like the go tool does.
    #[test]
    fn parse_accepts_files_that_graph_discovery_skips() {
        let source = "package main\nfunc main() {}\n";
        for path in [
            "pkg/testdata/main.go",
            "_build/main.go",
            ".hidden/main.go",
            "/abs/.cache/pkg/main.go",
            "_main.go",
        ] {
            let hir = extract_by_path(Path::new(path), source)
                .unwrap_or_else(|err| panic!("{path}: {err}"));
            assert_eq!(hir.callables.len(), 1, "{path}");
        }
        let err = extract_by_path(Path::new("testdata/notes.txt"), "hello")
            .expect_err("no adapter handles .txt");
        assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    }

    #[test]
    fn pretty_json_formatter_emits_valid_json() {
        let hir = extract_by_path(Path::new("main.go"), "package main\nfunc main() {}\n")
            .expect("valid Go");
        let mut out = Vec::new();
        format::pretty_json::write_pretty(&hir, &mut out).expect("JSON write should succeed");

        let parsed: serde_json::Value =
            serde_json::from_slice(&out).expect("output must be valid JSON");
        assert_eq!(parsed["package"], "main");
        assert_eq!(parsed["callables"][0]["name"], "main");
    }

    #[test]
    fn dispatches_every_supported_language() {
        assert_eq!(
            extract_by_path(Path::new("a.rs"), "fn f() {}\n")
                .expect("rust")
                .callables[0]
                .name,
            "f"
        );
        assert_eq!(
            extract_by_path(Path::new("a.py"), "def f(): pass\n")
                .expect("python")
                .callables[0]
                .name,
            "f"
        );
        assert_eq!(
            extract_by_path(Path::new("A.java"), "class A { void f() {} }\n")
                .expect("java")
                .callables[0]
                .name,
            "f"
        );
        assert_eq!(
            extract_by_path(Path::new("a.ts"), "function f() {}\n")
                .expect("ts")
                .callables[0]
                .name,
            "f"
        );
        assert_eq!(
            extract_by_path(Path::new("a.cpp"), "void f() {}\n")
                .expect("cpp")
                .callables[0]
                .name,
            "f"
        );
        assert_eq!(
            extract_by_path(Path::new("a.bzl"), "def f(): pass\n")
                .expect("starlark")
                .callables[0]
                .name,
            "f"
        );
        assert_eq!(
            extract_by_path(Path::new("a.proto"), "message M { string id = 1; }\n")
                .expect("proto")
                .types[0]
                .name,
            "M"
        );
    }

    #[test]
    fn rust_dag_tags_inline_tests_and_builds_companion_types() {
        let dir = env::temp_dir().join(format!("uhdiff_rust_dag_{}", process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        let source = "\
struct Engine { hp: u32 }
struct Car { engine: Engine }
fn leaf() {}
fn top() { leaf(); }
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_top() { top(); }
}
";
        fs::write(dir.join("lib.rs"), source).expect("write lib.rs");

        let registry = super::build_registry();
        let mut opts_with_tests = super::DagOptions::new(true);
        opts_with_tests.layer = super::DagLayer::Both;
        let dag =
            super::pipeline::build_dag(&dir, &registry, &opts_with_tests).expect("build rust dag");

        let test_node = dag
            .nodes
            .iter()
            .find(|node| node.name == "test_top")
            .expect("test_top should be included by default");
        assert!(
            test_node.is_test,
            "inline #[test] must have is_test == true"
        );

        let top_node = dag
            .nodes
            .iter()
            .find(|node| node.name == "top")
            .expect("top should exist");
        assert!(
            !top_node.is_test,
            "production fn must have is_test == false"
        );
        assert!(
            dag.edges
                .iter()
                .any(|edge| edge.from.ends_with("top") && edge.to.ends_with("leaf")),
            "expected top -> leaf edge"
        );

        let types_dag = dag
            .companion_types_dag
            .as_ref()
            .expect("companion_types_dag must be present for --layer both");
        assert!(
            types_dag
                .edges
                .iter()
                .any(|edge| edge.from.ends_with("Car") && edge.to.ends_with("Engine")),
            "expected Car -> Engine type edge"
        );

        let opts_no_tests = super::DagOptions::new(false);
        let dag_no_tests = super::pipeline::build_dag(&dir, &registry, &opts_no_tests)
            .expect("build rust dag without tests");
        assert!(
            !dag_no_tests
                .nodes
                .iter()
                .any(|node| node.name == "test_top"),
            "test_top should be excluded when include_tests == false"
        );

        drop(fs::remove_dir_all(&dir));
    }

    #[test]
    fn polyglot_dag_covers_python_ts_and_proto() {
        let dir = env::temp_dir().join(format!("uhdiff_poly_dag_{}", process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::write(
            dir.join("app.py"),
            "def py_leaf():\n    return 1\ndef py_top():\n    return py_leaf()\n",
        )
        .expect("write app.py");
        fs::write(
            dir.join("repo.ts"),
            "interface Repo { save(): void; }\nclass MemRepo { save() {} }\nfunction run(repo: Repo) { repo.save(); }\n",
        )
        .expect("write repo.ts");
        fs::write(
            dir.join("order.proto"),
            "syntax = \"proto3\";\nmessage Item { string id = 1; }\nmessage Order { Item item = 1; }\n",
        )
        .expect("write order.proto");

        let registry = super::build_registry();
        let mut opts = super::DagOptions::new(true);
        opts.layer = super::DagLayer::Both;
        let dag = super::pipeline::build_dag(&dir, &registry, &opts).expect("build polyglot dag");

        assert!(
            dag.edges
                .iter()
                .any(|edge| edge.from.ends_with("py_top") && edge.to.ends_with("py_leaf")),
            "expected Python py_top -> py_leaf edge"
        );
        // `repo` is declared as the interface `Repo`: the call binds to `Repo.save`, and the
        // structural implementation is reached through that declaration's override edge.
        assert!(
            dag.edges.iter().any(|edge| edge.from.ends_with("run")
                && edge.to.ends_with("Repo.save")
                && !edge.to.ends_with("MemRepo.save")),
            "expected TypeScript run -> Repo.save (the declared receiver type's method)"
        );
        assert!(
            dag.edges.iter().any(|edge| edge.from.ends_with("Repo.save")
                && !edge.from.ends_with("MemRepo.save")
                && edge.to.ends_with("MemRepo.save")),
            "expected TypeScript dynamic dispatch Repo.save -> MemRepo.save"
        );

        let types_dag = dag
            .companion_types_dag
            .as_ref()
            .expect("companion_types_dag present");
        assert!(
            types_dag
                .edges
                .iter()
                .any(|edge| edge.from.ends_with("Order") && edge.to.ends_with("Item")),
            "expected Protobuf Order -> Item type edge"
        );
        assert!(
            types_dag
                .edges
                .iter()
                .any(|edge| edge.from.ends_with("MemRepo") && edge.to.ends_with("Repo")),
            "expected TypeScript MemRepo --implements--> Repo type edge"
        );

        drop(fs::remove_dir_all(&dir));
    }

    #[test]
    fn borrowed_dag_json_is_byte_for_byte_identical_to_owned_dag() {
        let dir = env::temp_dir().join(format!("uhdiff_borrowed_parity_{}", process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::write(
            dir.join("main.go"),
            "\
package main

import \"fmt\"

type Leaf struct { val int }
type Node struct { leaf Leaf }

func selfRec(n int) int {
\tif n <= 0 {
\t\treturn 0
\t}
\treturn selfRec(n - 1)
}

func ping(n int) int {
\tif n <= 0 {
\t\treturn 0
\t}
\treturn pong(n - 1)
}

func pong(n int) int {
\treturn ping(n - 1)
}

func entry() {
\tfmt.Println(selfRec(1))
\tfmt.Println(ping(2))
\tping(3)
\tmissingHelper()
}
",
        )
        .expect("write main.go");
        fs::write(
            dir.join("repo.ts"),
            "\
interface Repo { save(): void; }
class MemRepo { save() {} }
class DiskRepo { save() {} }
function run(repo: Repo) {
\trepo.save();
\trepo.save();
}
",
        )
        .expect("write repo.ts");

        let registry = super::build_registry();
        for layer in [
            super::DagLayer::Calls,
            super::DagLayer::Types,
            super::DagLayer::Both,
        ] {
            let mut opts = super::DagOptions::new(true);
            opts.layer = layer;

            let owned = super::pipeline::build_dag(&dir, &registry, &opts).expect("build owned");
            let owned_compact = serde_json::to_string(&owned).expect("serialize owned compact");
            let owned_pretty =
                serde_json::to_string_pretty(&owned).expect("serialize owned pretty");

            let (borrowed_compact, borrowed_fast, borrowed_pretty) =
                super::pipeline::build_and_visit_borrowed_dag(&dir, &registry, &opts, |dag| {
                    let mut fast = Vec::new();
                    dag.write_compact_json(&mut fast)
                        .expect("fast serialize borrowed compact");
                    (
                        serde_json::to_string(dag).expect("serialize borrowed compact"),
                        String::from_utf8(fast).expect("fast compact JSON is valid UTF-8"),
                        serde_json::to_string_pretty(dag).expect("serialize borrowed pretty"),
                    )
                })
                .expect("build borrowed");

            let mut owned_fast = Vec::new();
            owned
                .write_compact_json(&mut owned_fast)
                .expect("fast serialize owned compact");

            assert_eq!(
                owned_compact, borrowed_compact,
                "compact JSON mismatch for layer {layer:?}"
            );
            assert_eq!(
                owned_compact, borrowed_fast,
                "fast borrowed compact JSON mismatch for layer {layer:?}"
            );
            assert_eq!(
                owned_compact.as_bytes(),
                owned_fast.as_slice(),
                "fast owned compact JSON mismatch for layer {layer:?}"
            );
            assert_eq!(
                owned_pretty, borrowed_pretty,
                "pretty JSON mismatch for layer {layer:?}"
            );
        }

        drop(fs::remove_dir_all(&dir));
    }

    use uhdiff_report::Dag;

    fn populate_edge_case_nodes_and_boundaries(dag: &mut Dag, tricky: &str) {
        use uhdiff_hir::edge::ExternalKind;
        use uhdiff_report::DagNodeKind;

        let base_node = dag.nodes.first().expect("at least one node").clone();
        let base_boundary = dag
            .external_boundaries
            .first()
            .expect("at least one external boundary")
            .clone();
        let base_unresolved = dag
            .unresolved_internal
            .first()
            .expect("at least one unresolved call")
            .clone();

        dag.nodes.clear();
        for (idx, kind) in [
            DagNodeKind::Callable,
            DagNodeKind::RecursiveGroup,
            DagNodeKind::Declaration,
        ]
        .into_iter()
        .enumerate()
        {
            let mut node = base_node.clone();
            node.id = format!("node_{idx}_{tricky}");
            node.kind = kind;
            node.name = format!("name_{idx}_{tricky}");
            node.qualified_name = format!("qual_{idx}_{tricky}");
            node.file = format!("dir/\"file\"_{idx}.go");
            node.start_line = u32::try_from(idx).unwrap_or(0);
            node.end_line = u32::MAX;
            node.topo_layer = 42;
            node.is_test = (idx & 1) == 0;
            node.changed = (idx & 1) == 1;
            node.members = match idx {
                0 => Vec::new(),
                1 => vec![format!("m0_{tricky}")],
                _ => vec![format!("m0_{tricky}"), format!("m1_{tricky}")],
            };
            dag.nodes.push(node);
        }
        // Exceed PARALLEL_THRESHOLD so parallel chunked array serialization runs.
        for idx in 0_usize..5000_usize {
            let mut node = base_node.clone();
            node.id = format!("bulk_node_{idx}");
            node.start_line = u32::try_from(idx).unwrap_or(0);
            dag.nodes.push(node);
        }

        dag.external_boundaries.clear();
        for (idx, kind) in [
            ExternalKind::Stdlib,
            ExternalKind::Dependency,
            ExternalKind::Interface,
            ExternalKind::Generated,
        ]
        .into_iter()
        .enumerate()
        {
            let mut boundary = base_boundary.clone();
            boundary.id = format!("ext_{idx}_{tricky}");
            boundary.kind = kind;
            boundary.origin = format!("orig_{idx}_{tricky}");
            boundary.target = format!("tgt_{idx}_{tricky}");
            boundary.topo_layer = u32::try_from(idx).unwrap_or(0);
            dag.external_boundaries.push(boundary);
        }

        dag.unresolved_internal.clear();
        let mut unresolved = base_unresolved;
        unresolved.file = format!("f_{tricky}");
        unresolved.line = 987_654;
        unresolved.expression = format!("expr({tricky})");
        unresolved.reason = format!("why: {tricky}");
        dag.unresolved_internal.push(unresolved);
    }

    fn populate_edge_case_edges(dag: &mut Dag, tricky: &str) {
        use uhdiff_hir::edge::{DispatchKind, PossibleReason};
        use uhdiff_report::DagEdge;

        let all_dispatches = [
            DispatchKind::Direct,
            DispatchKind::DynamicDispatch,
            DispatchKind::NonVirtual,
            DispatchKind::Override,
            DispatchKind::Bridge,
            DispatchKind::StructField,
            DispatchKind::Embeds,
            DispatchKind::Implements,
            DispatchKind::TypeAlias,
            DispatchKind::Generated,
            DispatchKind::FunctionRef,
        ];
        let all_reasons = [
            None,
            Some(PossibleReason::AmbiguousOverload),
            Some(PossibleReason::DispatchNoEvidence),
            Some(PossibleReason::FallbackNameMatch),
            Some(PossibleReason::UnresolvedInclude),
            Some(PossibleReason::AlternativeDefinition),
            Some(PossibleReason::ReassignableBinding),
            Some(PossibleReason::DecoratorWrapped),
            Some(PossibleReason::ExternalShadowing),
            Some(PossibleReason::UnionMember),
        ];

        dag.edges.clear();
        for (idx, (&dispatch, &reason)) in all_dispatches.iter().zip(all_reasons.iter()).enumerate()
        {
            let lines = match idx {
                0 | 3 | 6 | 9 => Vec::new(),
                1 | 4 | 7 => vec![1],
                _ => vec![1, 20, 300],
            };
            let mut edge = DagEdge::new(
                format!("from_{idx}_{tricky}"),
                format!("to_{idx}_{tricky}"),
                dispatch,
                lines,
            )
            .with_possible(reason);
            if (idx & 1) == 0 {
                edge = edge.with_members(
                    Some(format!("fm_{idx}_{tricky}")),
                    Some(format!("tm_{idx}_{tricky}")),
                );
            }
            dag.edges.push(edge);
        }
        for idx in 0_usize..5000_usize {
            dag.edges.push(DagEdge::new(
                format!("f_{idx}"),
                format!("t_{idx}"),
                DispatchKind::Direct,
                vec![u32::try_from(idx).unwrap_or(0)],
            ));
        }
        dag.intra_scc_edges = dag.edges.iter().take(4).cloned().collect();
    }

    #[test]
    fn fast_compact_json_matches_serde_json_across_edge_cases_and_parallel_chunks() {
        use uhdiff_report::BorrowedDag;

        let dir = env::temp_dir().join(format!("uhdiff_fast_json_edge_{}", process::id()));
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::write(
            dir.join("main.go"),
            "package main\nimport \"fmt\"\nfunc f() { fmt.Println(); missing() }\n",
        )
        .expect("write main.go");

        let registry = super::build_registry();
        let mut opts = super::DagOptions::new(true);
        opts.layer = super::DagLayer::Both;
        let mut dag = super::pipeline::build_dag(&dir, &registry, &opts).expect("build dag");
        drop(fs::remove_dir_all(&dir));

        let mut tricky = String::from("a\"b\\c\x08\x0c\n\r\t\x7f caf\u{e9} \u{1f680} ");
        for ctrl in 0_u8..0x20_u8 {
            tricky.push(char::from(ctrl));
        }

        populate_edge_case_nodes_and_boundaries(&mut dag, &tricky);
        populate_edge_case_edges(&mut dag, &tricky);

        let expected = serde_json::to_vec(&dag).expect("serde_json owned");
        let mut actual_owned = Vec::new();
        dag.write_compact_json(&mut actual_owned)
            .expect("fast owned");
        assert_eq!(actual_owned, expected, "owned Dag fast JSON mismatch");

        let borrowed = BorrowedDag::from_owned(&dag);
        let expected_borrowed = serde_json::to_vec(&borrowed).expect("serde_json borrowed");
        let mut actual_borrowed = Vec::new();
        borrowed
            .write_compact_json(&mut actual_borrowed)
            .expect("fast borrowed");
        assert_eq!(
            actual_borrowed, expected_borrowed,
            "borrowed Dag fast JSON mismatch"
        );
        assert_eq!(actual_borrowed, expected);
    }
}
