//! Language-agnostic indirect function-reference linker (callbacks, HOF arguments,
//! route/handler registrations, and top-level vtable/dispatch-table bindings).

use alloc::collections::{BTreeMap, BTreeSet};
use std::collections::{HashMap, HashSet};
use std::path::Path;

use uhdiff_hir::edge::DispatchKind;
use uhdiff_hir::hir::Callable;
use uhdiff_index::ExtractedFile;
use uhdiff_report::{Dag, DagEdge};

/// Maximum targets propagated from a single top-level table binding (prevents mega-table fan-out).
const MAX_TABLE_TARGETS: usize = 32;

/// Maximum lines scanned for a single top-level binding initializer.
const MAX_BINDING_SCAN_LINES: usize = 120;

/// Lightweight metadata for a workspace callable node.
struct CallableEntry<'dag> {
    /// Full DAG node ID.
    id: &'dag str,
    /// Display/symbol name (e.g. `"wake_by_val"` or `"Handle.waker_ref"`).
    name: &'dag str,
    /// Enclosing owner type if `name` is `"Owner.method"`.
    owner: Option<&'dag str>,
    /// 1-based start line.
    start_line: u32,
    /// 1-based end line.
    end_line: u32,
}

/// Precomputed workspace-wide callable lookup tables for resolving value-position function refs.
struct FnRefResolver<'dag> {
    /// Same-file free functions (no owner): `(file, name) -> node IDs`.
    file_free_fns: HashMap<(&'dag str, &'dag str), Vec<&'dag str>>,
    /// Same-file methods by owner: `(file, owner, method) -> node IDs`.
    file_owner_methods: HashMap<(&'dag str, &'dag str, &'dag str), Vec<&'dag str>>,
    /// Same-directory free functions (package siblings in Go/Rust/Java): `(dir, name) -> node IDs`.
    dir_free_fns: HashMap<(String, &'dag str), Vec<&'dag str>>,
    /// Workspace-wide methods by `(owner, method) -> node IDs` (only used when explicitly qualified).
    global_owner_methods: HashMap<(&'dag str, &'dag str), Vec<&'dag str>>,
    /// Module/package stem -> files declaring it (used for `pkg.Func` / `mod::func` lookups).
    module_files: HashMap<String, Vec<&'dag str>>,
}

impl<'dag> FnRefResolver<'dag> {
    /// Builds workspace lookup indices over all non-external nodes in `dag`.
    fn build(dag: &'dag Dag, hir_files: &BTreeMap<String, ExtractedFile>) -> Self {
        let mut file_free_fns: HashMap<(&'dag str, &'dag str), Vec<&'dag str>> = HashMap::new();
        let mut file_owner_methods: HashMap<(&'dag str, &'dag str, &'dag str), Vec<&'dag str>> =
            HashMap::new();
        let mut dir_free_fns: HashMap<(String, &'dag str), Vec<&'dag str>> = HashMap::new();
        let mut global_owner_methods: HashMap<(&'dag str, &'dag str), Vec<&'dag str>> =
            HashMap::new();
        let mut module_files: HashMap<String, Vec<&'dag str>> = HashMap::new();
        let mut seen_file_modules: HashSet<(String, &'dag str)> = HashSet::new();

        for node in &dag.nodes {
            if node.id.starts_with("ext::") || node.file.is_empty() {
                continue;
            }
            let file = node.file.as_str();
            if let Some(stem) = Path::new(file).file_stem().and_then(|st| st.to_str())
                && seen_file_modules.insert((stem.to_owned(), file))
            {
                module_files.entry(stem.to_owned()).or_default().push(file);
            }
            if let Some(ef) = hir_files.get(file)
                && let Some(pkg) = ef.hir.package.as_deref()
                && !pkg.is_empty()
                && seen_file_modules.insert((pkg.to_owned(), file))
            {
                module_files.entry(pkg.to_owned()).or_default().push(file);
            }

            if let Some((owner, method)) = node.name.rsplit_once('.') {
                let short_owner = owner.rsplit('.').next().unwrap_or(owner);
                file_owner_methods
                    .entry((file, short_owner, method))
                    .or_default()
                    .push(node.id.as_str());
                global_owner_methods
                    .entry((short_owner, method))
                    .or_default()
                    .push(node.id.as_str());
            } else {
                file_free_fns
                    .entry((file, node.name.as_str()))
                    .or_default()
                    .push(node.id.as_str());
                let dir = parent_dir_str(file);
                dir_free_fns
                    .entry((dir, node.name.as_str()))
                    .or_default()
                    .push(node.id.as_str());
            }
        }

        Self {
            file_free_fns,
            file_owner_methods,
            dir_free_fns,
            global_owner_methods,
            module_files,
        }
    }

    /// Resolves a candidate `(qualifier, name)` inside `file` (with optional `caller_owner` and
    /// `hir_file` imports) to workspace callable node IDs.
    fn resolve(
        &self,
        file: &str,
        caller_owner: Option<&str>,
        hir_file: Option<&ExtractedFile>,
        qualifier: Option<&str>,
        name: &str,
    ) -> Vec<&'dag str> {
        if let Some(qual) = qualifier {
            // 1. Self / self / this -> method on caller's own owner in the same file.
            if matches!(qual, "Self" | "self" | "this") {
                if let Some(owner) = caller_owner
                    && let Some(ids) = self.file_owner_methods.get(&(file, owner, name))
                {
                    return ids.clone();
                }
                return Vec::new();
            }

            // 2. Same-file owner::method / owner.method.
            if let Some(ids) = self.file_owner_methods.get(&(file, qual, name)) {
                return ids.clone();
            }

            // 3. Imported module/package alias -> free function in matching file(s).
            if let Some(ef) = hir_file {
                let imported_matches = self.resolve_via_import(ef, qual, name);
                if !imported_matches.is_empty() {
                    return imported_matches;
                }
            }

            // 4. Module/package stem match (e.g. `handlers.list_users`, `routes::health`).
            if let Some(files) = self.module_files.get(qual) {
                let mut found = Vec::new();
                for &target_file in files {
                    if let Some(ids) = self.file_free_fns.get(&(target_file, name)) {
                        found.extend(ids.iter().copied());
                    }
                }
                if found.len() <= 2 && !found.is_empty() {
                    return found;
                }
            }

            // 5. Explicitly qualified Owner::method across workspace (only if unambiguous).
            if qual.chars().next().is_some_and(char::is_uppercase)
                && let Some(ids) = self.global_owner_methods.get(&(qual, name))
                && ids.len() == 1
            {
                return ids.clone();
            }

            return Vec::new();
        }

        // Bare identifier (no qualifier):
        // 1. Same-file free function.
        if let Some(ids) = self.file_free_fns.get(&(file, name)) {
            return ids.clone();
        }

        // 2. Explicitly imported symbol (e.g. `use crate::handlers::list_users;` or `from handlers import list_users`).
        if let Some(ef) = hir_file {
            let imported = self.resolve_bare_import(ef, name);
            if !imported.is_empty() {
                return imported;
            }
        }

        // 3. Same-directory sibling free function (e.g. Go package files, Rust sibling mods).
        let dir = parent_dir_str(file);
        if let Some(ids) = self.dir_free_fns.get(&(dir, name))
            && ids.len() == 1
        {
            return ids.clone();
        }

        Vec::new()
    }

    /// Resolves `qual.name` / `qual::name` using `ef.hir.imports`.
    fn resolve_via_import(&self, ef: &ExtractedFile, qual: &str, name: &str) -> Vec<&'dag str> {
        let mut found = Vec::new();
        for imp in &ef.hir.imports {
            let local = imp.alias.as_deref().unwrap_or_else(|| {
                imp.path
                    .rsplit(['/', ':', '.'])
                    .next()
                    .unwrap_or(imp.path.as_str())
            });
            if local != qual {
                continue;
            }
            let stem = imp
                .path
                .rsplit(['/', ':', '.'])
                .next()
                .unwrap_or(imp.path.as_str());
            if let Some(files) = self.module_files.get(stem) {
                for &target_file in files {
                    if let Some(ids) = self.file_free_fns.get(&(target_file, name)) {
                        found.extend(ids.iter().copied());
                    }
                }
            }
        }
        found
    }

    /// Resolves a bare imported symbol (`from mod import fn` / `use mod::fn`) using `ef.hir.imports`.
    fn resolve_bare_import(&self, ef: &ExtractedFile, name: &str) -> Vec<&'dag str> {
        let mut found = Vec::new();
        for imp in &ef.hir.imports {
            let matches_symbol = imp.alias.as_deref() == Some(name)
                || imp
                    .path
                    .rsplit(['/', ':', '.'])
                    .next()
                    .is_some_and(|tail| tail == name);
            if !matches_symbol {
                continue;
            }
            // Extract parent module segment from import path to locate the target file.
            let segments: Vec<&str> = imp
                .path
                .split(['/', ':', '.'])
                .filter(|seg| !seg.is_empty())
                .collect();
            let parent_seg = if imp.alias.is_some() {
                segments.last().copied()
            } else if segments.len() >= 2 {
                segments.get(segments.len().saturating_sub(2)).copied()
            } else {
                None
            };
            if let Some(stem) = parent_seg
                && let Some(files) = self.module_files.get(stem)
            {
                for &target_file in files {
                    if let Some(ids) = self.file_free_fns.get(&(target_file, name)) {
                        found.extend(ids.iter().copied());
                    }
                }
            }
        }
        found
    }
}

/// A scanned candidate identifier/qualified-path reference on one line.
struct ScannedRef<'line> {
    /// Optional qualifier immediately before `.` or `::`.
    qualifier: Option<&'line str>,
    /// Identifier name.
    name: &'line str,
    /// Whether this token is immediately followed by a call `(`.
    is_call: bool,
}

/// Augments `dag` in-place with [`DispatchKind::FunctionRef`] edges for indirect function-value
/// references (callbacks, HOF arguments, handler registrations, and top-level vtable/dispatch
/// table bindings) across all supported languages.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass workspace index + per-file table and body scan for function-ref edges"
)]
pub(crate) fn augment_dag_with_function_ref_edges<'lines>(
    dag: &mut Dag,
    hir_files: &BTreeMap<String, ExtractedFile>,
    get_lines: impl Fn(&str) -> Option<&'lines [String]>,
) {
    let new_edges: Vec<DagEdge> = {
        let resolver = FnRefResolver::build(dag, hir_files);

        // Pre-index existing directed edges to prevent duplicates and 2-cycles.
        let mut existing_edges: HashSet<(&str, &str)> = HashSet::with_capacity(dag.edges.len());
        for edge in &dag.edges {
            let _: bool = existing_edges.insert((edge.from.as_str(), edge.to.as_str()));
        }

        // Group workspace callable nodes by file (deterministic order via BTreeMap).
        let mut nodes_by_file: BTreeMap<&str, Vec<CallableEntry<'_>>> = BTreeMap::new();
        for node in &dag.nodes {
            if node.id.starts_with("ext::") || node.file.is_empty() || node.start_line == 0 {
                continue;
            }
            let owner = node
                .name
                .rsplit_once('.')
                .map(|(own, _)| own.rsplit('.').next().unwrap_or(own));
            nodes_by_file
                .entry(node.file.as_str())
                .or_default()
                .push(CallableEntry {
                    id: node.id.as_str(),
                    name: node.name.as_str(),
                    owner,
                    start_line: node.start_line,
                    end_line: node.end_line.max(node.start_line),
                });
        }

        let mut pending: BTreeMap<(String, String), BTreeSet<u32>> = BTreeMap::new();

        for (file_path, file_nodes) in &nodes_by_file {
            let Some(lines) = get_lines(file_path) else {
                continue;
            };
            if lines.is_empty() {
                continue;
            }
            let hir_file = hir_files.get(*file_path);

            // Step 1: Extract top-level `const`/`static`/global table bindings (e.g. VTABLE, ROUTES).
            let table_bindings =
                extract_top_level_binding_tables(file_path, lines, file_nodes, hir_file, &resolver);

            // Step 2: Scan each callable body for direct function-value refs and table-binding refs.
            for entry in file_nodes {
                let hir_callable = hir_file.and_then(|ef| find_matching_callable(ef, entry));
                let local_shadows = collect_local_shadows(entry, hir_callable, hir_file, lines);
                let (body_start_line, body_start_col) = find_body_start(lines, entry);

                let mut in_block_comment = false;
                for line_no in body_start_line..=entry.end_line {
                    let Some(raw_line) =
                        lines.get(usize::try_from(line_no.saturating_sub(1)).unwrap_or(usize::MAX))
                    else {
                        continue;
                    };
                    let slice = if line_no == body_start_line {
                        raw_line.get(body_start_col..).unwrap_or("")
                    } else {
                        raw_line.as_str()
                    };

                    let refs = scan_line_refs(slice, &mut in_block_comment);
                    for cand in refs {
                        // 2-hop via top-level table binding (e.g. `&VTABLE`, `ROUTES`, `my_rule(...)`).
                        if cand.qualifier.is_none()
                            && let Some(targets) = table_bindings.get(cand.name)
                        {
                            for &target_id in targets {
                                record_fn_ref_edge(
                                    entry.id,
                                    target_id,
                                    line_no,
                                    &existing_edges,
                                    &mut pending,
                                );
                            }
                            continue;
                        }

                        // Skip direct calls (`foo(...)`) — already resolved by `uhdiff-resolve`.
                        if cand.is_call {
                            continue;
                        }
                        // Skip bare identifiers shadowed by local variables or parameters.
                        if cand.qualifier.is_none() && local_shadows.contains(cand.name) {
                            continue;
                        }

                        let targets = resolver.resolve(
                            file_path,
                            entry.owner,
                            hir_file,
                            cand.qualifier,
                            cand.name,
                        );
                        for target_id in targets {
                            record_fn_ref_edge(
                                entry.id,
                                target_id,
                                line_no,
                                &existing_edges,
                                &mut pending,
                            );
                        }
                    }
                }
            }
        }

        pending
            .into_iter()
            .map(|((from, to), call_lines)| {
                DagEdge::new(
                    from,
                    to,
                    DispatchKind::FunctionRef,
                    call_lines.into_iter().collect(),
                )
            })
            .collect()
    };

    dag.edges.extend(new_edges);
}

/// Inserts a validated `(caller -> target)` function-ref edge into `pending`, skipping self-edges,
/// duplicates of existing edges, and 2-cycle back-edges.
fn record_fn_ref_edge(
    caller_id: &str,
    target_id: &str,
    line_no: u32,
    existing_edges: &HashSet<(&str, &str)>,
    pending: &mut BTreeMap<(String, String), BTreeSet<u32>>,
) {
    if caller_id == target_id
        || existing_edges.contains(&(caller_id, target_id))
        || existing_edges.contains(&(target_id, caller_id))
    {
        return;
    }
    let _: bool = pending
        .entry((caller_id.to_owned(), target_id.to_owned()))
        .or_default()
        .insert(line_no);
}

/// Finds the HIR [`Callable`] matching `entry` in `ef`.
fn find_matching_callable<'ef>(
    ef: &'ef ExtractedFile,
    entry: &CallableEntry<'_>,
) -> Option<&'ef Callable> {
    let bare = entry.name.rsplit('.').next().unwrap_or(entry.name);
    ef.hir
        .callables
        .iter()
        .find(|cb| cb.name == bare && cb.span.start_line == entry.start_line)
        .or_else(|| {
            ef.hir
                .callables
                .iter()
                .find(|cb| cb.name == entry.name && cb.span.start_line == entry.start_line)
        })
}

/// Extracts top-level `const`/`static`/`var`/`let`/global bindings outside all callables in a file,
/// mapping each binding name (e.g. `"VTABLE"`, `"ROUTES"`, `"my_ops"`) to the workspace callables
/// referenced in its initializer.
fn extract_top_level_binding_tables<'dag>(
    file_path: &str,
    lines: &[String],
    file_nodes: &[CallableEntry<'dag>],
    hir_file: Option<&ExtractedFile>,
    resolver: &FnRefResolver<'dag>,
) -> BTreeMap<String, Vec<&'dag str>> {
    let mut tables: BTreeMap<String, Vec<&'dag str>> = BTreeMap::new();
    let total_lines = lines.len();

    // Mark lines occupied by callable bodies so we only inspect top-level items.
    let mut in_callable = vec![false; total_lines];
    for entry in file_nodes {
        let start = usize::try_from(entry.start_line.saturating_sub(1)).unwrap_or(total_lines);
        let end = usize::try_from(entry.end_line)
            .unwrap_or(total_lines)
            .min(total_lines);
        for flag in in_callable.get_mut(start..end).into_iter().flatten() {
            *flag = true;
        }
    }

    let mut idx = 0_usize;
    while idx < total_lines {
        if *in_callable.get(idx).unwrap_or(&true) {
            idx = idx.saturating_add(1);
            continue;
        }
        let Some(line) = lines.get(idx) else {
            break;
        };
        let Some((binding_name, rhs_start_byte)) = parse_top_level_binding_decl(line) else {
            idx = idx.saturating_add(1);
            continue;
        };

        // Collect the initializer lines of this top-level binding until balanced delimiters finish.
        let mut depth: i32 = 0;
        let mut targets: BTreeSet<&'dag str> = BTreeSet::new();
        let mut in_block_comment = false;
        let scan_end = idx.saturating_add(MAX_BINDING_SCAN_LINES).min(total_lines);
        let mut cur = idx;

        while cur < scan_end {
            if cur > idx && *in_callable.get(cur).unwrap_or(&false) {
                break;
            }
            let Some(cur_line) = lines.get(cur) else {
                break;
            };
            let slice = if cur == idx {
                cur_line.get(rhs_start_byte..).unwrap_or("")
            } else {
                cur_line.as_str()
            };

            let refs = scan_line_refs(slice, &mut in_block_comment);
            for cand in refs {
                if cand.is_call || cand.name == binding_name {
                    continue;
                }
                for target_id in
                    resolver.resolve(file_path, None, hir_file, cand.qualifier, cand.name)
                {
                    if targets.len() < MAX_TABLE_TARGETS {
                        let _: bool = targets.insert(target_id);
                    }
                }
            }

            depth = depth.saturating_add(delimiter_delta(slice));
            let trimmed = slice.trim();
            cur = cur.saturating_add(1);
            if depth <= 0_i32
                && !trimmed.is_empty()
                && (trimmed.ends_with(';')
                    || (!trimmed.ends_with(',')
                        && !trimmed.ends_with('=')
                        && !trimmed.ends_with('\\')))
            {
                break;
            }
        }

        if !targets.is_empty() {
            drop(tables.insert(binding_name, targets.into_iter().collect()));
        }
        idx = cur.max(idx.saturating_add(1));
    }

    tables
}

/// Parses a top-level binding declaration line (across Rust, Go, Python, TS/JS, C/C++, Java,
/// Swift, Zig, Starlark) and returns `(binding_name, byte_offset_after_equals)`.
fn parse_top_level_binding_decl(line: &str) -> Option<(String, usize)> {
    let trimmed = line.trim_start();
    if trimmed.is_empty()
        || trimmed.starts_with("//")
        || trimmed.starts_with('#')
        || trimmed.starts_with("/*")
        || trimmed.starts_with('*')
        || trimmed.starts_with("import ")
        || trimmed.starts_with("from ")
        || trimmed.starts_with("use ")
        || trimmed.starts_with("package ")
        || trimmed.starts_with("type ")
        || trimmed.starts_with("pub type ")
        || trimmed.starts_with("struct ")
        || trimmed.starts_with("pub struct ")
        || trimmed.starts_with("enum ")
        || trimmed.starts_with("pub enum ")
        || trimmed.starts_with("class ")
        || trimmed.starts_with("interface ")
        || trimmed.starts_with("fn ")
        || trimmed.starts_with("pub fn ")
        || trimmed.starts_with("func ")
        || trimmed.starts_with("def ")
    {
        return None;
    }

    let eq_pos = find_top_level_equals(line)?;
    let lhs = line.get(..eq_pos)?.trim();
    if lhs.is_empty() {
        return None;
    }

    // Strip type annotation after `:` (e.g. `static VTABLE: RawWakerVTable`, `const x: Foo`).
    let before_type = lhs.split(':').next().unwrap_or(lhs).trim();
    // Strip trailing array brackets (e.g. `static const fn_t table[]`).
    let cleaned =
        before_type.trim_end_matches(|ch: char| ch == '[' || ch == ']' || ch.is_ascii_whitespace());
    // Take the final identifier token on the LHS.
    let ident = cleaned
        .rsplit(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_'))
        .find(|part| !part.is_empty())?;

    if !is_valid_ident(ident) || is_keyword(ident) {
        return None;
    }
    Some((ident.to_owned(), eq_pos.saturating_add(1)))
}

/// Finds the byte index of the first assignment `=` (not `==`, `!=`, `<=`, `>=`, `=>`) outside
/// quotes/comments.
fn find_top_level_equals(line: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut idx = 0_usize;
    let mut quote: Option<u8> = None;
    while idx < bytes.len() {
        let byte = *bytes.get(idx)?;
        if let Some(active) = quote {
            if byte == b'\\' {
                idx = idx.saturating_add(2);
                continue;
            }
            if byte == active {
                quote = None;
            }
            idx = idx.saturating_add(1);
            continue;
        }
        if matches!(byte, b'"' | b'\'' | b'`') {
            quote = Some(byte);
            idx = idx.saturating_add(1);
            continue;
        }
        if byte == b'/' && bytes.get(idx.saturating_add(1)) == Some(&b'/') {
            return None;
        }
        if byte == b'#' {
            return None;
        }
        if byte == b'=' {
            let prev = idx.checked_sub(1).and_then(|pos| bytes.get(pos).copied());
            let next = bytes.get(idx.saturating_add(1)).copied();
            if !matches!(prev, Some(b'=' | b'!' | b'<' | b'>'))
                && !matches!(next, Some(b'=' | b'>'))
            {
                return Some(idx);
            }
        }
        idx = idx.saturating_add(1);
    }
    None
}

/// Computes the net bracket/brace/paren nesting delta on `slice` outside strings and line comments.
fn delimiter_delta(slice: &str) -> i32 {
    let bytes = slice.as_bytes();
    let mut idx = 0_usize;
    let mut quote: Option<u8> = None;
    let mut delta: i32 = 0;
    while idx < bytes.len() {
        let Some(&byte) = bytes.get(idx) else {
            break;
        };
        if let Some(active) = quote {
            if byte == b'\\' {
                idx = idx.saturating_add(2);
                continue;
            }
            if byte == active {
                quote = None;
            }
            idx = idx.saturating_add(1);
            continue;
        }
        if matches!(byte, b'"' | b'\'' | b'`') {
            quote = Some(byte);
            idx = idx.saturating_add(1);
            continue;
        }
        if byte == b'/' && bytes.get(idx.saturating_add(1)) == Some(&b'/') {
            break;
        }
        if byte == b'#' {
            break;
        }
        match byte {
            b'(' | b'{' | b'[' => delta = delta.saturating_add(1),
            b')' | b'}' | b']' => delta = delta.saturating_sub(1),
            _ => {}
        }
        idx = idx.saturating_add(1);
    }
    delta
}

/// Finds `(start_line, start_byte_col)` where a callable's body begins (skipping its signature,
/// including inline brace types inside parameter lists such as Go `interface{}` or TS `{ a: T }`).
fn find_body_start(lines: &[String], entry: &CallableEntry<'_>) -> (u32, usize) {
    let header_limit = entry.start_line.saturating_add(12).min(entry.end_line);
    let mut paren_depth: i32 = 0;
    for line_no in entry.start_line..=header_limit {
        let Some(line) =
            lines.get(usize::try_from(line_no.saturating_sub(1)).unwrap_or(usize::MAX))
        else {
            continue;
        };
        // Brace-delimited languages (Rust, Go, C/C++, Java, TS/JS, Swift, Zig).
        if let Some(brace_pos) = find_top_level_open_brace(line, &mut paren_depth) {
            return (line_no, brace_pos.saturating_add(1));
        }
        // Python / Starlark `def name(...):` header (once parameter parens are closed).
        let trimmed = line.trim_end();
        if paren_depth <= 0_i32 && trimmed.ends_with(':') && !trimmed.starts_with('#') {
            return (line_no.saturating_add(1), 0);
        }
        // Single-line arrow function `const f = (...) => expr`.
        if paren_depth <= 0_i32
            && let Some(arrow_pos) = line.find("=>")
        {
            return (line_no, arrow_pos.saturating_add(2));
        }
    }
    (entry.start_line.saturating_add(1), 0)
}

/// Finds the first `{` at `paren_depth == 0` outside string literals and line comments, updating
/// `paren_depth` across multi-line signatures.
fn find_top_level_open_brace(line: &str, paren_depth: &mut i32) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut idx = 0_usize;
    let mut quote: Option<u8> = None;
    while idx < bytes.len() {
        let byte = *bytes.get(idx)?;
        if let Some(active) = quote {
            if byte == b'\\' {
                idx = idx.saturating_add(2);
                continue;
            }
            if byte == active {
                quote = None;
            }
            idx = idx.saturating_add(1);
            continue;
        }
        if matches!(byte, b'"' | b'\'' | b'`') {
            quote = Some(byte);
            idx = idx.saturating_add(1);
            continue;
        }
        if byte == b'/' && bytes.get(idx.saturating_add(1)) == Some(&b'/') {
            return None;
        }
        if byte == b'#' {
            return None;
        }
        match byte {
            b'(' => *paren_depth = paren_depth.saturating_add(1),
            b')' => *paren_depth = paren_depth.saturating_sub(1),
            b'{' if *paren_depth <= 0_i32 => return Some(idx),
            _ => {}
        }
        idx = idx.saturating_add(1);
    }
    None
}

/// Collects parameter names and local variable names inside `entry` so bare identifiers shadowed
/// by local bindings are never mislinked to free functions.
fn collect_local_shadows(
    entry: &CallableEntry<'_>,
    hir_callable: Option<&Callable>,
    hir_file: Option<&ExtractedFile>,
    lines: &[String],
) -> HashSet<String> {
    let mut shadows = HashSet::new();

    // 1. Parameters from HIR.
    if let Some(cb) = hir_callable {
        for param in &cb.params {
            if let Some(pname) = param.name.as_deref()
                && !pname.is_empty()
            {
                let _: bool = shadows.insert(pname.to_owned());
            }
        }
    }

    // 2. Local bindings from HIR overlapping this callable's line span.
    if let Some(ef) = hir_file {
        for binding in &ef.hir.bindings {
            if binding.enclosing_callable.is_some()
                && binding.span.start_line >= entry.start_line
                && binding.span.start_line <= entry.end_line
            {
                let _: bool = shadows.insert(binding.name.clone());
            }
        }
    }

    // 3. Lightweight LHS scan for local declarations (`let x =`, `const x =`, `var x =`, `x :=`).
    for line_no in entry.start_line..=entry.end_line {
        let Some(line) =
            lines.get(usize::try_from(line_no.saturating_sub(1)).unwrap_or(usize::MAX))
        else {
            continue;
        };
        let trimmed = line.trim_start();
        for prefix in ["let mut ", "let ", "const ", "var ", "auto "] {
            if let Some(rest) = trimmed.strip_prefix(prefix) {
                let name = rest
                    .split(|ch: char| !(ch.is_ascii_alphanumeric() || ch == '_'))
                    .next()
                    .unwrap_or("");
                if is_valid_ident(name) {
                    let _: bool = shadows.insert(name.to_owned());
                }
            }
        }
        if let Some((lhs, _)) = trimmed.split_once(":=") {
            for part in lhs.split(',') {
                let name = part.trim();
                if is_valid_ident(name) {
                    let _: bool = shadows.insert(name.to_owned());
                }
            }
        }
    }

    shadows
}

/// Scans one source line slice for candidate identifier and qualified-path references outside
/// comments and string literals.
#[expect(
    clippy::too_many_lines,
    reason = "single-pass lexical scanner handling strings, comments, qualified paths, and labels"
)]
fn scan_line_refs<'line>(line: &'line str, in_block_comment: &mut bool) -> Vec<ScannedRef<'line>> {
    let bytes = line.as_bytes();
    let mut out = Vec::new();
    let mut idx = 0_usize;
    let mut quote: Option<u8> = None;

    while idx < bytes.len() {
        let Some(&byte) = bytes.get(idx) else {
            break;
        };

        if *in_block_comment {
            if byte == b'*' && bytes.get(idx.saturating_add(1)) == Some(&b'/') {
                *in_block_comment = false;
                idx = idx.saturating_add(2);
            } else {
                idx = idx.saturating_add(1);
            }
            continue;
        }

        if let Some(active) = quote {
            if byte == b'\\' {
                idx = idx.saturating_add(2);
                continue;
            }
            if byte == active {
                quote = None;
            }
            idx = idx.saturating_add(1);
            continue;
        }

        // Skip string/char literals (avoid treating Rust lifetimes `'a` as char literals).
        if byte == b'"' || byte == b'`' {
            quote = Some(byte);
            idx = idx.saturating_add(1);
            continue;
        }
        if byte == b'\'' {
            if bytes.get(idx.saturating_add(2)) == Some(&b'\'')
                || (bytes.get(idx.saturating_add(1)) == Some(&b'\\')
                    && bytes.get(idx.saturating_add(3)) == Some(&b'\''))
            {
                quote = Some(b'\'');
            }
            idx = idx.saturating_add(1);
            continue;
        }

        // Comments.
        if byte == b'/' && bytes.get(idx.saturating_add(1)) == Some(&b'/') {
            break;
        }
        if byte == b'/' && bytes.get(idx.saturating_add(1)) == Some(&b'*') {
            *in_block_comment = true;
            idx = idx.saturating_add(2);
            continue;
        }
        if byte == b'#' {
            // Skip `#` line comments (Python/Starlark), but keep Swift `#selector(...)`.
            let after_hash = line.get(idx.saturating_add(1)..).unwrap_or("");
            if !after_hash.starts_with("selector") {
                break;
            }
            idx = idx.saturating_add(1);
            continue;
        }

        if byte.is_ascii_alphabetic() || byte == b'_' {
            // Parse a possibly qualified chain: `a::b::c` or `a.b.c`.
            let mut segments: Vec<&'line str> = Vec::new();
            let mut seg_start = idx;
            loop {
                idx = idx.saturating_add(1);
                while bytes
                    .get(idx)
                    .is_some_and(|ch| ch.is_ascii_alphanumeric() || *ch == b'_')
                {
                    idx = idx.saturating_add(1);
                }
                if let Some(seg) = line.get(seg_start..idx) {
                    segments.push(seg);
                }
                if bytes.get(idx) == Some(&b':')
                    && bytes.get(idx.saturating_add(1)) == Some(&b':')
                    && bytes
                        .get(idx.saturating_add(2))
                        .is_some_and(|ch| ch.is_ascii_alphabetic() || *ch == b'_')
                {
                    idx = idx.saturating_add(2);
                    seg_start = idx;
                    continue;
                }
                if bytes.get(idx) == Some(&b'.')
                    && bytes
                        .get(idx.saturating_add(1))
                        .is_some_and(|ch| ch.is_ascii_alphabetic() || *ch == b'_')
                {
                    idx = idx.saturating_add(1);
                    seg_start = idx;
                    continue;
                }
                break;
            }

            // Peek at the next non-whitespace token to classify call vs key/kwarg vs value ref.
            let mut peek = idx;
            while bytes.get(peek).is_some_and(u8::is_ascii_whitespace) {
                peek = peek.saturating_add(1);
            }
            let next_byte = bytes.get(peek).copied();
            let next_next = bytes.get(peek.saturating_add(1)).copied();

            // Skip object keys / struct field labels (`handler: ...`) and kwarg names (`view_func=...`).
            let is_label_or_kwarg =
                (next_byte == Some(b':') && next_next != Some(b':') && next_next != Some(b'='))
                    || (next_byte == Some(b'=') && !matches!(next_next, Some(b'=' | b'>')));
            if is_label_or_kwarg {
                continue;
            }

            // Skip generic turbofish `foo::<T>(` as a direct call too.
            let is_call =
                next_byte == Some(b'(') || (next_byte == Some(b'!') && next_next == Some(b'('));

            // Check if the chain was preceded by `.` (e.g. Zig `.wake = ...` or chained `.map(...)`).
            // Note: we only treat `.` before a single segment as a designated field if preceded by `.`.
            let Some(&last_seg) = segments.last() else {
                continue;
            };
            if is_keyword(last_seg) || last_seg.len() < 2 {
                continue;
            }
            let qualifier = if segments.len() >= 2 {
                segments.get(segments.len().saturating_sub(2)).copied()
            } else {
                None
            };
            out.push(ScannedRef {
                qualifier,
                name: last_seg,
                is_call,
            });
            continue;
        }

        idx = idx.saturating_add(1);
    }

    out
}

/// Returns the parent directory of `path` as a `String` (empty for root-level files).
fn parent_dir_str(path: &str) -> String {
    Path::new(path)
        .parent()
        .and_then(Path::to_str)
        .unwrap_or("")
        .to_owned()
}

/// Returns whether `ident` is a valid ASCII identifier.
fn is_valid_ident(ident: &str) -> bool {
    let mut chars = ident.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

/// Returns whether `word` is a common keyword across supported languages.
fn is_keyword(word: &str) -> bool {
    matches!(
        word,
        "if" | "else"
            | "for"
            | "while"
            | "loop"
            | "match"
            | "switch"
            | "case"
            | "default"
            | "return"
            | "break"
            | "continue"
            | "let"
            | "mut"
            | "const"
            | "static"
            | "var"
            | "val"
            | "auto"
            | "pub"
            | "fn"
            | "func"
            | "function"
            | "def"
            | "class"
            | "struct"
            | "enum"
            | "trait"
            | "impl"
            | "interface"
            | "type"
            | "typedef"
            | "using"
            | "namespace"
            | "import"
            | "export"
            | "from"
            | "as"
            | "in"
            | "of"
            | "is"
            | "not"
            | "and"
            | "or"
            | "true"
            | "false"
            | "null"
            | "nil"
            | "None"
            | "True"
            | "False"
            | "self"
            | "Self"
            | "this"
            | "super"
            | "new"
            | "async"
            | "await"
            | "unsafe"
            | "try"
            | "catch"
            | "throw"
            | "defer"
            | "go"
            | "select"
            | "void"
            | "int"
            | "bool"
            | "str"
            | "string"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "isize"
            | "f32"
            | "f64"
            | "Some"
            | "Ok"
            | "Err"
    )
}
