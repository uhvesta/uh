//! Human-readable text formatter for extracted HIR.

use std::io;
use std::path::Path;

use uhdiff_hir::edge::ExternalKind;
use uhdiff_hir::hir;
use uhdiff_report::Dag;

/// Writes a human-readable summary of a [`Dag`] to `out`.
pub(crate) fn write_dag(report: &Dag, out: &mut impl io::Write) -> io::Result<()> {
    writeln!(
        out,
        "DAG: {} files, {} callables, {} nodes, {} edges, {} external, {} unresolved, \
         {} opaque external, {} untyped stdlib",
        report.stats.files_indexed,
        report.stats.callables,
        report.nodes.len(),
        report.stats.edges,
        report.external_boundaries.len(),
        report.stats.unresolved,
        report.stats.opaque_external,
        report.stats.untyped_stdlib
    )?;

    for node in &report.nodes {
        let tag = if node.is_test { " [test]" } else { "" };
        writeln!(
            out,
            "  [L{}] {}{tag} ({}:L{}-L{})",
            node.topo_layer, node.id, node.file, node.start_line, node.end_line
        )?;
    }

    for edge in &report.edges {
        writeln!(out, "  {} -> {}", edge.from, edge.to)?;
    }

    for unresolved in &report.unresolved_internal {
        writeln!(
            out,
            "  UNRESOLVED {}:L{} {} ({})",
            unresolved.file, unresolved.line, unresolved.expression, unresolved.reason
        )?;
    }
    for skipped in &report.skipped_files {
        writeln!(out, "  SKIPPED {} ({})", skipped.rel_path, skipped.reason)?;
    }
    write_opaque_summary(report, out)
}

/// Writes one summary line per kind of opaque external chain the report holds: the chains
/// are not unresolved calls, so the text form counts them and leaves the list to `--json`.
fn write_opaque_summary(report: &Dag, out: &mut impl io::Write) -> io::Result<()> {
    let chains_of = |stdlib: bool| {
        report
            .opaque_external_chains
            .iter()
            .filter(|chain| (chain.kind == ExternalKind::Stdlib) == stdlib)
            .count()
    };
    if report.stats.opaque_external > 0 {
        writeln!(
            out,
            "  OPAQUE-EXTERNAL {} call(s) in {} chain(s) on values third-party code returned: \
             types unknown, not counted as unresolved (list: --json, opaque_external_chains)",
            report.stats.opaque_external,
            chains_of(false)
        )?;
    }
    if report.stats.untyped_stdlib > 0 {
        writeln!(
            out,
            "  UNTYPED-STDLIB {} call(s) in {} chain(s) on standard-library values whose type \
             uh's tables do not supply: not counted as unresolved (list: --json, \
             opaque_external_chains with kind \"stdlib\")",
            report.stats.untyped_stdlib,
            chains_of(true)
        )?;
    }
    Ok(())
}

/// Writes a human-readable summary of a [`hir::File`] to `out`.
pub(crate) fn write_file(path: &Path, hir: &hir::File, out: &mut impl io::Write) -> io::Result<()> {
    writeln!(
        out,
        "{}: package {}",
        path.display(),
        hir.package.as_deref().unwrap_or("<none>")
    )?;

    for import in &hir.imports {
        if let Some(alias) = import.alias.as_deref() {
            writeln!(
                out,
                "  import L{}: {alias} \"{}\"",
                import.span.start_line, import.path
            )?;
        } else {
            writeln!(
                out,
                "  import L{}: \"{}\"",
                import.span.start_line, import.path
            )?;
        }
    }

    for type_decl in &hir.types {
        let kind_label = type_decl.kind.as_str();
        if let Some(target) = type_decl.alias_target.as_deref() {
            writeln!(
                out,
                "  type L{}: {kind_label} {} = {target}",
                type_decl.span.start_line, type_decl.name
            )?;
        } else {
            writeln!(
                out,
                "  type L{}: {kind_label} {}",
                type_decl.span.start_line, type_decl.name
            )?;
        }
    }

    for (idx, callable) in hir.callables.iter().enumerate() {
        if let Some(owner) = callable.owner_type.as_deref() {
            writeln!(
                out,
                "  fn L{}-L{}: ({owner}).{}",
                callable.span.start_line, callable.span.end_line, callable.name
            )?;
        } else {
            writeln!(
                out,
                "  fn L{}-L{}: {}",
                callable.span.start_line, callable.span.end_line, callable.name
            )?;
        }

        for call in &hir.calls {
            if call.enclosing_callable != Some(idx) {
                continue;
            }
            let type_args = if call.type_args.is_empty() {
                String::new()
            } else {
                format!("[{}]", call.type_args.join(", "))
            };
            if let Some(qualifier) = call.qualifier.as_deref() {
                writeln!(
                    out,
                    "    call L{}: {qualifier}.{}{type_args}()",
                    call.span.start_line, call.callee
                )?;
            } else {
                writeln!(
                    out,
                    "    call L{}: {}{type_args}()",
                    call.span.start_line, call.callee
                )?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::write_dag;
    use uhdiff_hir::edge::{ExternalKind, OpaqueChain, UnresolvedCall};
    use uhdiff_report::{Dag, DagStats};

    /// An opaque chain of `calls` call sites headed at `head`.
    fn chain(head: &str, kind: ExternalKind, calls: u32) -> OpaqueChain {
        OpaqueChain {
            file: "a.py".to_owned(),
            line: 3,
            expression: "made.go().further()".to_owned(),
            head: head.to_owned(),
            kind,
            calls,
        }
    }

    #[test]
    fn opaque_chains_are_counted_and_summarized_not_listed_as_unresolved() {
        let opaque_external_chains = vec![
            chain("ext::thirdparty.make", ExternalKind::Dependency, 2),
            chain("ext::thirdparty.wrap", ExternalKind::Dependency, 1),
            chain("ext::os.Stdout", ExternalKind::Stdlib, 4),
        ];
        let dag = Dag {
            unresolved_internal: vec![UnresolvedCall {
                file: "a.py".to_owned(),
                line: 9,
                expression: "x.run()".to_owned(),
                reason: "unknown receiver type".to_owned(),
            }],
            stats: DagStats {
                unresolved: 1,
                ..DagStats::default()
            }
            .with_opaque_chains(&opaque_external_chains),
            opaque_external_chains,
            ..Dag::default()
        };
        let mut out = Vec::new();
        write_dag(&dag, &mut out).expect("writing to a Vec cannot fail");
        let text = String::from_utf8(out).unwrap_or_default();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(
            lines.first().copied(),
            Some(
                "DAG: 0 files, 0 callables, 0 nodes, 0 edges, 0 external, 1 unresolved, \
                 3 opaque external, 4 untyped stdlib"
            )
        );
        assert_eq!(
            lines
                .iter()
                .filter(|line| line.trim_start().starts_with("UNRESOLVED "))
                .count(),
            1
        );
        assert!(
            lines
                .iter()
                .any(|line| line.starts_with("  OPAQUE-EXTERNAL 3 call(s) in 2 chain(s) ")),
            "{text}"
        );
        assert!(
            lines
                .iter()
                .any(|line| line.starts_with("  UNTYPED-STDLIB 4 call(s) in 1 chain(s) ")),
            "{text}"
        );
        assert!(!text.contains("made.go()"), "{text}");
        // Nothing opaque: no summary line.
        let mut plain = Vec::new();
        write_dag(&Dag::default(), &mut plain).expect("writing to a Vec cannot fail");
        assert_eq!(
            String::from_utf8(plain).unwrap_or_default().lines().count(),
            1
        );
    }
}
