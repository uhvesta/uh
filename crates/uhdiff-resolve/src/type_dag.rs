//! Type and schema dependency DAG builder (`--layer types` / `--layer both`).

use alloc::borrow::Cow;

use uhdiff_hir::edge::{DispatchKind, PossibleReason};
use uhdiff_hir::fx::{FxBuildHasher, FxHashMap};
use uhdiff_hir::ids::FileId;
use uhdiff_hir::parse::treesitter::Span;
use uhdiff_index::interface_judge::lookup_scoped;
use uhdiff_index::{TypeLookup, Workspace};
use uhdiff_report::{Dag, DagEdge, DagMember, DagNode, DagNodeKind, DagStats};

use crate::csr::{CsrBuilder, CsrGraph, compute_topo_layers, tarjan_scc};

/// Builds a condensed, topologically layered Type/Schema [`Dag`] strictly from
/// [`Workspace::types`] with zero call-layer leakage.
#[must_use]
pub fn build(index: &Workspace) -> Dag {
    let num_types = index.types.len();
    let raw_edges = collect_type_edges(index);
    let adj = build_adjacency(num_types, &raw_edges);

    let components = tarjan_scc(num_types, &adj);
    let num_sccs = components.len();
    let mut type_to_scc: Vec<usize> = vec![0; num_types];
    for (scc_idx, members) in components.iter().enumerate() {
        for &tid in members {
            if let Some(slot) = type_to_scc.get_mut(tid) {
                *slot = scc_idx;
            }
        }
    }

    let scc_adj = build_scc_adjacency(num_sccs, &raw_edges, &type_to_scc);
    let no_externals = vec![false; num_sccs];
    let layers = compute_topo_layers(num_sccs, &scc_adj, &no_externals);

    let (scc_ids, mut node_pairs) = build_type_nodes(index, &components, &layers);
    let names = TypeEdgeNames::new(index, &components, &type_to_scc, &scc_ids, &raw_edges);
    let (edges, intra_scc_edges) = build_type_edges(&names, &raw_edges, &components, &type_to_scc);

    // Each SCC's rank in `names.scc` matches string order of `DagNode::id`, so integer sorting
    // produces the exact same order without comparing heap strings.
    node_pairs.sort_by_key(|(scc_idx, _)| names.scc.get(*scc_idx).copied().unwrap_or(u32::MAX));
    let nodes: Vec<DagNode> = node_pairs.into_iter().map(|(_, node)| node).collect();
    let stats = DagStats {
        // Under `--exclude-tests` the index knows the test files and leaves them out.
        files_indexed: index
            .files
            .iter()
            .filter(|file| !(index.meta.tests_excluded && file.is_test))
            .count(),
        callables: num_types,
        edges: edges.len(),
        unresolved: 0,
        opaque_external: 0,
        untyped_stdlib: 0,
        skipped_files: index.meta.skipped_files.len(),
    };

    Dag {
        nodes,
        edges,
        external_boundaries: Vec::new(),
        unresolved_internal: Vec::new(),
        opaque_external_chains: Vec::new(),
        skipped_files: index.meta.skipped_files.clone(),
        stats,
        intra_scc_edges,
        companion_types_dag: None,
    }
}

/// A type reference before SCC condensation.
#[derive(Clone, Copy)]
struct RawEdge {
    /// Referencing type index.
    from: usize,
    /// Referenced type index.
    to: usize,
    /// Kind of reference.
    dispatch: DispatchKind,
    /// 1-based line of the reference.
    line: u32,
    /// Why the reference is only possible (`None` = certain).
    possible: Option<PossibleReason>,
}

/// Collects raw edges from fields, embeds, type aliases, and interface implementations.
fn collect_type_edges(index: &Workspace) -> Vec<RawEdge> {
    let mut raw_edges = Vec::new();

    for type_decl in &index.types {
        let from_idx = type_decl.id.idx();

        // A field typed only by its assigned value declares no type to depend on.
        for field in type_decl
            .fields
            .iter()
            .filter(|field| field.value.is_none())
        {
            let dispatch = if field.name.is_none() {
                DispatchKind::Embeds
            } else {
                DispatchKind::StructField
            };
            push_target_edges(
                index,
                type_decl.file_id,
                from_idx,
                &field.type_name,
                dispatch,
                field.span.start_line,
                &mut raw_edges,
            );
        }

        if let Some(target_raw) = type_decl.alias_target.as_deref() {
            push_target_edges(
                index,
                type_decl.file_id,
                from_idx,
                target_raw,
                DispatchKind::TypeAlias,
                type_decl.span.start_line,
                &mut raw_edges,
            );
        }
    }

    // Interface implementation edges: `ConcreteType --implements--> InterfaceType`, as judged
    // once at index build ([`judge_interface_impls`]).
    #[expect(
        clippy::iter_over_hash_type,
        reason = "edges are deduplicated and sorted before output"
    )]
    for (iface_id, impl_ids) in &index.interface_impl_ids {
        for impl_id in impl_ids {
            let from_idx = impl_id.idx();
            let to_idx = iface_id.idx();
            if from_idx == to_idx {
                continue;
            }
            let line = index
                .types
                .get(from_idx)
                .map_or(0, |decl| decl.span.start_line);
            raw_edges.push(RawEdge {
                from: from_idx,
                to: to_idx,
                dispatch: DispatchKind::Implements,
                line,
                possible: index.possible_impls.get(&(*iface_id, *impl_id)).copied(),
            });
        }
    }

    raw_edges
}

/// Pushes edges from `from_idx` to the indexed types `target_raw` resolves to in the context
/// of the declaring file `file_id` (language-scoped, package-qualified).
fn push_target_edges(
    index: &Workspace,
    file_id: FileId,
    from_idx: usize,
    target_raw: &str,
    dispatch: DispatchKind,
    line: u32,
    raw_edges: &mut Vec<RawEdge>,
) {
    if let Some(elements) = tuple_elements(target_raw) {
        for element in elements {
            push_target_edges(index, file_id, from_idx, element, dispatch, line, raw_edges);
        }
        return;
    }
    if let TypeLookup::Found(target_ids) = lookup_scoped(index, file_id, target_raw) {
        let candidates: Vec<usize> = target_ids
            .iter()
            .map(|target_id| target_id.idx())
            .filter(|to_idx| {
                index
                    .types
                    .get(*to_idx)
                    .is_none_or(|decl| index.os_compatible(file_id, decl.file_id))
            })
            .collect();
        // Several declarations the name may bind to: each is one the reference may mean,
        // unless name scoping in the referencing file picks one.
        let compatible = if candidates.len() > 1 {
            scope_winner(index, from_idx, &candidates).map_or(candidates, |winner| vec![winner])
        } else {
            candidates
        };
        let possible = (compatible.len() > 1).then_some(PossibleReason::AlternativeDefinition);
        // A self reference (`type List struct { Next *List }`) is kept: it lands in
        // `intra_scc_edges`, like a self-recursive call, never in the condensed edges.
        for to_idx in compatible {
            raw_edges.push(RawEdge {
                from: from_idx,
                to: to_idx,
                dispatch,
                line,
                possible,
            });
        }
    }
}

/// The one candidate declaration that name scoping binds a reference from type `from_idx`
/// to, among `candidates` declared in its own file: the innermost visible one. A type
/// declared in a function (e.g. `test_make.py` redefines `C` in one test after another) is
/// visible only to types declared in that function, where the latest one up to the
/// reference binds the name; a module- or class-level one is visible throughout the file.
/// `None` when no same-file candidate is visible, only later redefinitions in one function
/// are, or two at module level (`if MYPY:` / `else:` branches each declaring the type) may
/// each be the binding.
fn scope_winner(index: &Workspace, from_idx: usize, candidates: &[usize]) -> Option<usize> {
    let from = index.types.get(from_idx)?;
    let visible: Vec<(Option<Span>, usize, u32)> = candidates
        .iter()
        .filter_map(|&idx| {
            let decl = index.types.get(idx)?;
            if decl.file_id != from.file_id {
                return None;
            }
            let scope = enclosing_function(index, decl.file_id, decl.span);
            let seen = scope.is_none_or(|body| contains(body, from.span));
            seen.then_some((scope, idx, decl.span.start_byte))
        })
        .collect();
    let width = |scope: Option<Span>| {
        scope.map_or(u32::MAX, |body| {
            body.end_byte.saturating_sub(body.start_byte)
        })
    };
    let innermost = visible.iter().map(|(scope, _, _)| width(*scope)).min()?;
    let inner: Vec<(usize, u32)> = visible
        .iter()
        .filter(|(scope, _, _)| width(*scope) == innermost)
        .map(|(_, idx, start)| (*idx, *start))
        .collect();
    if let [(only, _)] = inner.as_slice() {
        return Some(*only);
    }
    if innermost == u32::MAX {
        return None;
    }
    // Redefined in one function: the latest declaration up to the reference (the type itself
    // for `a: "A"`) binds the name; only later ones (string forward references) leave a choice.
    inner
        .iter()
        .filter(|(_, start)| *start <= from.span.start_byte)
        .max_by_key(|(_, start)| *start)
        .map(|(idx, _)| *idx)
}

/// The body span of the innermost callable of `file_id` that strictly encloses `span`: the
/// function a type is declared in, never the type's own constructor or a method of it.
fn enclosing_function(index: &Workspace, file_id: FileId, span: Span) -> Option<Span> {
    index
        .callables_by_file
        .get(file_id.idx())?
        .iter()
        .filter_map(|cid| index.callables.get(cid.idx()))
        .map(|callable| callable.span)
        .filter(|body| contains(*body, span) && *body != span)
        .min_by_key(|body| body.end_byte.saturating_sub(body.start_byte))
}

/// Whether `outer` holds all of `inner`.
const fn contains(outer: Span, inner: Span) -> bool {
    outer.start_byte <= inner.start_byte && inner.end_byte <= outer.end_byte
}

/// The element types of a parenthesized tuple type (`(Key, value: Value)?`, `(A, (B, C))`),
/// without element labels; `None` for any other type, including `(T)` and `()`.
fn tuple_elements(raw: &str) -> Option<Vec<&str>> {
    let inner = raw
        .trim()
        .trim_end_matches(['?', '!'])
        .strip_prefix('(')?
        .strip_suffix(')')?;
    let mut elements = Vec::new();
    let mut depth: u32 = 0;
    let mut start = 0;
    for (pos, ch) in inner.char_indices() {
        match ch {
            '(' | '[' | '<' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '>' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                elements.push(inner.get(start..pos)?);
                start = pos.saturating_add(1);
            }
            _ => {}
        }
    }
    elements.push(inner.get(start..)?);
    if elements.len() < 2 {
        return None;
    }
    Some(
        elements
            .into_iter()
            .map(|untrimmed| {
                let element = untrimmed.trim();
                // A label is an identifier followed by a single `:` (not a `::` path).
                match element.split_once(':') {
                    Some((label, ty))
                        if !ty.starts_with(':')
                            && !label.is_empty()
                            && label.chars().all(|ch| ch.is_alphanumeric() || ch == '_') =>
                    {
                        ty.trim()
                    }
                    _ => element,
                }
            })
            .filter(|element| !element.is_empty())
            .collect(),
    )
}

/// Builds deduplicated CSR adjacency for Tarjan SCC condensation.
fn build_adjacency(num_types: usize, raw_edges: &[RawEdge]) -> CsrGraph {
    let mut counts = CsrBuilder::new(num_types);
    for edge in raw_edges {
        counts.count(edge.from);
    }
    let mut filler = counts.finish_counts();
    for edge in raw_edges {
        filler.push(edge.from, edge.to);
    }
    let mut adj = filler.finish();
    adj.dedup_neighbors();
    adj
}

/// Builds condensed CSR SCC adjacency for topological layering.
fn build_scc_adjacency(num_sccs: usize, raw_edges: &[RawEdge], type_to_scc: &[usize]) -> CsrGraph {
    let mut counts = CsrBuilder::new(num_sccs);
    for edge in raw_edges {
        if let (Some(&from_scc), Some(&to_scc)) =
            (type_to_scc.get(edge.from), type_to_scc.get(edge.to))
            && from_scc != to_scc
        {
            counts.count(from_scc);
        }
    }
    let mut filler = counts.finish_counts();
    for edge in raw_edges {
        if let (Some(&from_scc), Some(&to_scc)) =
            (type_to_scc.get(edge.from), type_to_scc.get(edge.to))
            && from_scc != to_scc
        {
            filler.push(from_scc, to_scc);
        }
    }
    let mut scc_adj = filler.finish();
    scc_adj.dedup_neighbors();
    scc_adj
}

/// Converts Tarjan SCCs into deterministic `(scc_idx, DagNode)` records and their parallel
/// `scc_ids` table.
fn build_type_nodes<'idx>(
    index: &'idx Workspace,
    components: &[Vec<usize>],
    layers: &[u32],
) -> (Vec<Cow<'idx, str>>, Vec<(usize, DagNode)>) {
    let mut scc_ids: Vec<Cow<'idx, str>> = Vec::with_capacity(components.len());
    let mut nodes: Vec<(usize, DagNode)> = Vec::with_capacity(components.len());

    for (scc_idx, members) in components.iter().enumerate() {
        // A group is named and located by its member with the smallest qualified name.
        let first = members
            .iter()
            .filter_map(|&tid| index.types.get(tid))
            .min_by(|left, right| left.qualified_name.cmp(&right.qualified_name));
        let file = first
            .and_then(|decl| index.files.get(decl.file_id.idx()))
            .map_or_else(String::new, |indexed| indexed.rel_path.clone());
        let start_line = first.map_or(0, |decl| decl.span.start_line);
        let end_line = first.map_or(0, |decl| decl.span.end_line);
        let is_test = first.is_some_and(|decl| decl.is_test);
        let topo_layer = layers.get(scc_idx).copied().unwrap_or(0);

        if members.len() <= 1 {
            let qname_str = first.map_or("", |decl| decl.qualified_name.as_str());
            scc_ids.push(Cow::Borrowed(qname_str));
            let qname = qname_str.to_owned();
            let member_names = if first.is_some() {
                vec![qname.clone()]
            } else {
                Vec::new()
            };
            let (short, display) = first
                .and_then(|decl| index.type_display(decl.id))
                .unwrap_or_else(|| (String::new(), qname.clone()));
            nodes.push((
                scc_idx,
                DagNode {
                    id: qname,
                    kind: DagNodeKind::Callable,
                    name: short,
                    qualified_name: display,
                    file,
                    start_line,
                    end_line,
                    topo_layer,
                    is_test,
                    changed: false,
                    members: member_names,
                    is_initializer: false,
                    member_spans: Vec::new(),
                    type_kind: first.map(|decl| decl.kind),
                },
            ));
            continue;
        }

        let mut member_spans: Vec<DagMember> = members
            .iter()
            .filter_map(|&tid| index.types.get(tid))
            .map(|decl| DagMember {
                id: decl.qualified_name.clone(),
                kind: DagNodeKind::Callable,
                file: index
                    .files
                    .get(decl.file_id.idx())
                    .map_or_else(String::new, |indexed| indexed.rel_path.clone()),
                start_line: decl.span.start_line,
                end_line: decl.span.end_line,
                is_initializer: false,
                type_kind: Some(decl.kind),
            })
            .collect();
        member_spans.sort_by(|left, right| left.id.cmp(&right.id));
        let member_names: Vec<String> = member_spans
            .iter()
            .map(|member| member.id.clone())
            .collect();
        // A group is test code when any member is.
        let any_member_test = members
            .iter()
            .filter_map(|&tid| index.types.get(tid))
            .any(|decl| decl.is_test);

        let lead = member_names.first().map_or("", String::as_str);
        let mut scc_id = String::with_capacity(10_usize.saturating_add(lead.len()));
        scc_id.push_str("type_scc::");
        scc_id.push_str(lead);
        scc_ids.push(Cow::Owned(scc_id.clone()));
        nodes.push((
            scc_idx,
            DagNode {
                id: scc_id.clone(),
                kind: DagNodeKind::RecursiveGroup,
                name: format!("recursive_types({})", members.len()),
                qualified_name: scc_id,
                file,
                start_line,
                end_line,
                topo_layer,
                is_test: any_member_test,
                changed: false,
                members: member_names,
                is_initializer: false,
                member_spans,
                type_kind: None,
            },
        ));
    }

    (scc_ids, nodes)
}

/// Lines behind a type edge, and why it is only possible (`None` once any reference behind it
/// is certain). Stores the first line inline so single-site edges avoid heap allocation.
struct TypeEdgeSites {
    /// Additional 1-based reference lines beyond `first_line`.
    extra_lines: Vec<u32>,
    /// First 1-based reference line.
    first_line: u32,
    /// Why the edge is only possible (`None` = certain).
    possible: Option<PossibleReason>,
}

impl TypeEdgeSites {
    /// Starts an edge from its first reference site without heap allocation.
    const fn single(line: u32, possible: Option<PossibleReason>) -> Self {
        Self {
            extra_lines: Vec::new(),
            first_line: line,
            possible,
        }
    }

    /// Adds a reference site, keeping the minimum possible reason (or certain if either is).
    fn add(&mut self, line: u32, possible: Option<PossibleReason>) {
        if line != self.first_line {
            self.extra_lines.push(line);
        }
        self.possible = self
            .possible
            .zip(possible)
            .map(|(left, right)| left.min(right));
    }

    /// Materializes the merged [`DagEdge`] with sorted, deduplicated line numbers.
    fn into_edge(
        mut self,
        from: String,
        to: String,
        dispatch: DispatchKind,
        from_member: Option<String>,
        to_member: Option<String>,
    ) -> DagEdge {
        let lines = if self.extra_lines.is_empty() {
            vec![self.first_line]
        } else {
            self.extra_lines.push(self.first_line);
            self.extra_lines.sort_unstable();
            self.extra_lines.dedup();
            self.extra_lines
        };
        DagEdge::new(from, to, dispatch, lines)
            .with_possible(self.possible)
            .with_members(from_member, to_member)
    }
}

/// Every name a type edge key can hold (SCC ids and member qualified names), ranked by string
/// order so edges keyed by compact `u32` rank merge and sort identically to string keys.
struct TypeEdgeNames<'names> {
    /// Distinct names in sorted string order: a rank indexes this.
    sorted: Vec<&'names str>,
    /// Rank of each SCC's id.
    scc: Vec<u32>,
    /// Rank of each type's qualified name, for types that can name a member or intra-SCC endpoint.
    type_rank: Vec<Option<u32>>,
}

impl<'names> TypeEdgeNames<'names> {
    /// Ranks all SCC ids and the qualified names of types in multi-member SCCs or intra-SCC edges.
    fn new(
        index: &'names Workspace,
        components: &[Vec<usize>],
        type_to_scc: &[usize],
        scc_ids: &'names [Cow<'names, str>],
        raw_edges: &[RawEdge],
    ) -> Self {
        let mut named = vec![false; index.types.len()];
        for member in components
            .iter()
            .filter(|members| members.len() > 1)
            .flatten()
        {
            if let Some(slot) = named.get_mut(*member) {
                *slot = true;
            }
        }
        for edge in raw_edges {
            if let (Some(from_scc), Some(to_scc)) =
                (type_to_scc.get(edge.from), type_to_scc.get(edge.to))
                && from_scc == to_scc
            {
                for endpoint in [edge.from, edge.to] {
                    if let Some(slot) = named.get_mut(endpoint) {
                        *slot = true;
                    }
                }
            }
        }
        let qualified = |tid: usize| {
            index
                .types
                .get(tid)
                .map(|decl| decl.qualified_name.as_str())
        };
        let mut sorted: Vec<&str> = Vec::with_capacity(scc_ids.len());
        sorted.extend(scc_ids.iter().map(Cow::as_ref));
        sorted.extend(
            named
                .iter()
                .enumerate()
                .filter(|&(_, &is_named)| is_named)
                .filter_map(|(tid, _)| qualified(tid)),
        );
        sorted.sort_unstable();
        sorted.dedup();

        let mut rank_of: FxHashMap<&str, u32> =
            FxHashMap::with_capacity_and_hasher(sorted.len(), FxBuildHasher::default());
        for (rank, &name) in sorted.iter().enumerate() {
            let _prev = rank_of.insert(name, u32::try_from(rank).unwrap_or(u32::MAX));
        }
        let rank = |name: &str| rank_of.get(name).copied().unwrap_or(u32::MAX);
        let scc = scc_ids.iter().map(|id| rank(id.as_ref())).collect();
        let type_rank = named
            .iter()
            .enumerate()
            .map(|(tid, &is_named)| is_named.then(|| qualified(tid).map(rank)).flatten())
            .collect();
        Self {
            sorted,
            scc,
            type_rank,
        }
    }

    /// Materializes the name at `rank` as an owned `String`.
    fn name(&self, rank: u32) -> String {
        usize::try_from(rank)
            .ok()
            .and_then(|idx| self.sorted.get(idx))
            .map_or_else(String::new, |name| (*name).to_owned())
    }

    /// Ranked qualified name of `tid`, if it can name an edge endpoint.
    fn member_rank(&self, tid: usize) -> Option<u32> {
        self.type_rank.get(tid).copied().flatten()
    }
}

/// Condensed type edge key as [`TypeEdgeNames`] `u32` ranks.
type TypeEdgeKey = (u32, u32, DispatchKind, Option<u32>, Option<u32>);

/// Sorts deduplicated `(TypeEdgeKey, TypeEdgeSites)` entries by `TypeEdgeKey`, using a
/// counting/bucket pass over dense `from` ranks when profitable.
fn sort_and_emit_type_edges(
    map: FxHashMap<TypeEdgeKey, TypeEdgeSites>,
    names: &TypeEdgeNames<'_>,
) -> Vec<DagEdge> {
    let total = map.len();
    let emit =
        |((from, to, dispatch, from_member, to_member), sites): (TypeEdgeKey, TypeEdgeSites)| {
            sites.into_edge(
                names.name(from),
                names.name(to),
                dispatch,
                from_member.map(|rank| names.name(rank)),
                to_member.map(|rank| names.name(rank)),
            )
        };
    let num_buckets = names.sorted.len();
    if num_buckets == 0 || total <= 64 || num_buckets > total.saturating_mul(4) {
        let mut entries: Vec<(TypeEdgeKey, TypeEdgeSites)> = map.into_iter().collect();
        entries.sort_unstable_by_key(|(key, _)| *key);
        return entries.into_iter().map(emit).collect();
    }

    let bucket_of = |from: u32| {
        usize::try_from(from)
            .unwrap_or(num_buckets)
            .min(num_buckets)
    };
    let mut counts: Vec<u32> = vec![0; num_buckets.saturating_add(1)];
    #[expect(
        clippy::iter_over_hash_type,
        reason = "counting bucket sizes is order-independent"
    )]
    for &(from, ..) in map.keys() {
        if let Some(slot) = counts.get_mut(bucket_of(from)) {
            *slot = slot.saturating_add(1);
        }
    }
    let mut acc = 0_u32;
    for slot in &mut counts {
        let count = *slot;
        *slot = acc;
        acc = acc.saturating_add(count);
    }

    let mut slots: Vec<Option<(TypeEdgeKey, TypeEdgeSites)>> = Vec::with_capacity(total);
    slots.resize_with(total, || None);
    #[expect(
        clippy::iter_over_hash_type,
        reason = "every bucket is sorted by TypeEdgeKey before emitting"
    )]
    for entry in map {
        let bucket = bucket_of(entry.0.0);
        if let Some(cursor) = counts.get_mut(bucket) {
            let pos = usize::try_from(*cursor).unwrap_or(usize::MAX);
            *cursor = cursor.saturating_add(1);
            if let Some(slot) = slots.get_mut(pos) {
                *slot = Some(entry);
            }
        }
    }

    let mut start = 0_usize;
    for end_u32 in counts {
        let end = usize::try_from(end_u32).unwrap_or(usize::MAX);
        if end.saturating_sub(start) > 1
            && let Some(slice) = slots.get_mut(start..end)
        {
            slice.sort_unstable_by(|left, right| match (left, right) {
                (Some((left_key, _)), Some((right_key, _))) => left_key.cmp(right_key),
                (left_opt, right_opt) => left_opt.is_some().cmp(&right_opt.is_some()),
            });
        }
        start = end;
    }

    let mut edges = Vec::with_capacity(total);
    for entry in slots.into_iter().flatten() {
        edges.push(emit(entry));
    }
    edges
}

/// Condensed SCC edges into sorted, deduplicated [`DagEdge`] records, and the member-level
/// edges whose endpoints share an SCC (self-references included). An edge into or out of a
/// multi-member SCC is kept per member pair, naming the members.
fn build_type_edges(
    names: &TypeEdgeNames<'_>,
    raw_edges: &[RawEdge],
    components: &[Vec<usize>],
    type_to_scc: &[usize],
) -> (Vec<DagEdge>, Vec<DagEdge>) {
    let member = |scc: usize, tid: usize| -> Option<u32> {
        (components.get(scc).map_or(0, Vec::len) > 1)
            .then(|| names.member_rank(tid))
            .flatten()
    };
    let mut edge_map: FxHashMap<TypeEdgeKey, TypeEdgeSites> =
        FxHashMap::with_capacity_and_hasher(raw_edges.len(), FxBuildHasher::default());
    let mut intra_map: FxHashMap<TypeEdgeKey, TypeEdgeSites> = FxHashMap::default();
    for edge in raw_edges {
        let (Some(&from_scc), Some(&to_scc)) =
            (type_to_scc.get(edge.from), type_to_scc.get(edge.to))
        else {
            continue;
        };
        let key = if from_scc == to_scc {
            let (Some(from), Some(to)) = (names.member_rank(edge.from), names.member_rank(edge.to))
            else {
                continue;
            };
            (from, to, edge.dispatch, None, None)
        } else {
            let (Some(&from_id), Some(&to_id)) = (names.scc.get(from_scc), names.scc.get(to_scc))
            else {
                continue;
            };
            (
                from_id,
                to_id,
                edge.dispatch,
                member(from_scc, edge.from),
                member(to_scc, edge.to),
            )
        };
        let map = if from_scc == to_scc {
            &mut intra_map
        } else {
            &mut edge_map
        };
        let _: &mut TypeEdgeSites = map
            .entry(key)
            .and_modify(|sites| sites.add(edge.line, edge.possible))
            .or_insert_with(|| TypeEdgeSites::single(edge.line, edge.possible));
    }

    (
        sort_and_emit_type_edges(edge_map, names),
        sort_and_emit_type_edges(intra_map, names),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bucket_sort_type_edges_matches_string_order_and_inline_sites() {
        let wrap40 = |val: u32| {
            if val >= 40 {
                val.saturating_sub(40)
            } else {
                val
            }
        };
        let owned_names: Vec<String> = (0_u32..40).map(|num| format!("type_{num:03}")).collect();
        let sorted: Vec<&str> = owned_names.iter().map(String::as_str).collect();
        let names = TypeEdgeNames {
            sorted,
            scc: Vec::new(),
            type_rank: Vec::new(),
        };

        let mut map: FxHashMap<TypeEdgeKey, TypeEdgeSites> = FxHashMap::default();
        let mut expected_keys: Vec<(String, String, DispatchKind)> = Vec::new();
        for from in 0_u32..40 {
            for offset in [4_u32, 1_u32, 2_u32] {
                let to = wrap40(from.saturating_add(offset));
                let dispatch = if offset == 2 {
                    DispatchKind::Implements
                } else {
                    DispatchKind::StructField
                };
                let key: TypeEdgeKey = (from, to, dispatch, None, None);
                expected_keys.push((names.name(from), names.name(to), dispatch));
                let mut sites = TypeEdgeSites::single(20, Some(PossibleReason::DispatchNoEvidence));
                sites.add(20, Some(PossibleReason::DispatchNoEvidence));
                if offset == 4 {
                    sites.add(7, None);
                }
                drop(map.insert(key, sites));
            }
        }
        expected_keys.sort();

        let emitted = sort_and_emit_type_edges(map, &names);
        assert_eq!(emitted.len(), expected_keys.len());
        for (edge, (from, to, dispatch)) in emitted.iter().zip(&expected_keys) {
            assert_eq!(&edge.from, from);
            assert_eq!(&edge.to, to);
            assert_eq!(edge.dispatch, *dispatch);
        }
    }
}
