//! Human-readable text formatter for extracted HIR.

use std::io;
use std::path::Path;

use uhdiff_hir::hir;
use uhdiff_report::Dag;

/// Writes a human-readable summary of a [`Dag`] to `out`.
pub(crate) fn write_dag(report: &Dag, out: &mut impl io::Write) -> io::Result<()> {
    writeln!(
        out,
        "DAG: {} files, {} callables, {} nodes, {} edges, {} external, {} unresolved",
        report.stats.files_indexed,
        report.stats.callables,
        report.nodes.len(),
        report.stats.edges,
        report.external_boundaries.len(),
        report.stats.unresolved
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
