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
        let unresolved =
            pipeline::build_and_write_binary_dag(&args.path, &registry, &options, out)?;
        let flush_res = out.flush();
        bar.finish();
        flush_res?;
        if args.strict && unresolved > 0 {
            return Err(io::Error::other(format!(
                "strict mode failed: {unresolved} unresolved internal call(s)"
            )));
        }
        return Ok(());
    }

    if matches!(
        output_format,
        DagOutputFormat::Json | DagOutputFormat::PrettyJson
    ) && options.diff.is_none()
    {
        let (write_res, flush_res, strict_err) =
            pipeline::build_and_visit_borrowed_dag(&args.path, &registry, &options, |report| {
                bar.state().set_phase(Phase::Serializing);
                let write_res = if output_format == DagOutputFormat::PrettyJson {
                    format::pretty_json::write_pretty(report, out)
                } else {
                    report.write_compact_json(out).and_then(|()| writeln!(out))
                };
                let flush_res = out.flush();
                let strict_err =
                    (args.strict && !report.unresolved_internal.is_empty()).then(|| {
                        io::Error::other(format!(
                            "strict mode failed: {} unresolved internal call(s)",
                            report.unresolved_internal.len()
                        ))
                    });
                (write_res, flush_res, strict_err)
            })?;

        bar.finish();
        write_res?;
        flush_res?;
        if let Some(err) = strict_err {
            return Err(err);
        }
        return Ok(());
    }

    let report = pipeline::build_dag(&args.path, &registry, &options)?;
    bar.state().set_phase(Phase::Serializing);

    let write_res = match output_format {
        DagOutputFormat::PrettyJson => format::pretty_json::write_pretty(&report, out),
        DagOutputFormat::Json => format::pretty_json::write_compact(&report, out),
        DagOutputFormat::Bin => report.write_binary(out),
        DagOutputFormat::Text => format::text::write_dag(&report, out),
    };
    let flush_res = out.flush();
    bar.finish();

    let strict_err = (args.strict && !report.unresolved_internal.is_empty()).then(|| {
        io::Error::other(format!(
            "strict mode failed: {} unresolved internal call(s)",
            report.unresolved_internal.len()
        ))
    });

    #[expect(
        clippy::mem_forget,
        reason = "process exits immediately; skip ~94ms serial drop glue on large graphs"
    )]
    mem::forget(report);

    write_res?;
    flush_res?;
    if let Some(err) = strict_err {
        return Err(err);
    }
    Ok(())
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

/// Dispatches a file to its registered [`uhdiff_hir::language::Adapter`].
fn extract_by_path(path: &Path, source: &str) -> io::Result<hir::File> {
    let registry = build_registry();
    let adapter = registry.adapter_for(path).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("unsupported file type: '{}'", path.display()),
        )
    })?;
    adapter.extract(source).map_err(io::Error::other)
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::{env, fs, process};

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
        assert!(
            dag.edges
                .iter()
                .any(|edge| edge.from.ends_with("run") && edge.to.ends_with("MemRepo.save")),
            "expected TypeScript dynamic dispatch run -> MemRepo.save"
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
