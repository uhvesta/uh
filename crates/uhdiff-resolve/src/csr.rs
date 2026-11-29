//! Flat Compressed Sparse Row (CSR) directed graph, iterative Tarjan SCC, and topological layering.

#![expect(
    clippy::module_name_repetitions,
    reason = "CSR types are imported directly by name"
)]

/// Converts a `u32` graph index to `usize` without lossy `as` casts.
fn u32_to_usize(val: u32) -> usize {
    usize::try_from(val).unwrap_or(usize::MAX)
}

/// Converts a `usize` graph index to `u32`, saturating on overflow.
fn usize_to_u32(val: usize) -> u32 {
    u32::try_from(val).unwrap_or(u32::MAX)
}

/// Flat Compressed Sparse Row (CSR) directed graph with `u32` offsets and neighbor indices.
///
/// Replaces `Vec<Vec<usize>>` adjacency tables with two flat allocations (`offsets` and `targets`),
/// eliminating per-node heap allocations across Tarjan SCC and topological layering passes.
#[derive(Debug)]
#[expect(
    clippy::exhaustive_structs,
    reason = "internal workspace CSR graph shared with uhdiff-pipeline"
)]
pub struct CsrGraph {
    /// Start index into `targets` for each node, plus a trailing sentinel equal to `targets.len()`.
    pub offsets: Vec<u32>,
    /// Flat array of outgoing neighbor node indices.
    pub targets: Vec<u32>,
}

impl CsrGraph {
    /// Number of nodes in the graph.
    #[must_use]
    pub const fn num_nodes(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    /// Whether the graph contains at least one directed edge.
    #[must_use]
    pub const fn has_edges(&self) -> bool {
        !self.targets.is_empty()
    }

    /// Outgoing neighbors of `node`.
    #[must_use]
    pub fn neighbors(&self, node: usize) -> &[u32] {
        let (Some(&start), Some(&end)) = (
            self.offsets.get(node),
            self.offsets.get(node.saturating_add(1)),
        ) else {
            return &[];
        };
        self.targets
            .get(u32_to_usize(start)..u32_to_usize(end))
            .unwrap_or(&[])
    }

    /// Sorts and deduplicates each node's outgoing neighbors in place, compacting `targets`.
    pub fn dedup_neighbors(&mut self) {
        let num_nodes = self.num_nodes();
        let mut write = 0_usize;
        for node in 0..num_nodes {
            let start = u32_to_usize(self.offsets.get(node).copied().unwrap_or(0));
            let end = u32_to_usize(
                self.offsets
                    .get(node.saturating_add(1))
                    .copied()
                    .unwrap_or(0),
            );
            if let Some(slot) = self.offsets.get_mut(node) {
                *slot = usize_to_u32(write);
            }
            if end <= start {
                continue;
            }
            if end.saturating_sub(start) > 1
                && let Some(slice) = self.targets.get_mut(start..end)
            {
                slice.sort_unstable();
            }
            let mut prev = u32::MAX;
            for read in start..end {
                let Some(&target) = self.targets.get(read) else {
                    break;
                };
                if read == start || target != prev {
                    if write != read
                        && let Some(slot) = self.targets.get_mut(write)
                    {
                        *slot = target;
                    }
                    write = write.saturating_add(1);
                    prev = target;
                }
            }
        }
        if let Some(slot) = self.offsets.get_mut(num_nodes) {
            *slot = usize_to_u32(write);
        }
        self.targets.truncate(write);
    }
}

/// First pass of two-pass [`CsrGraph`] construction: counts outgoing degree per node.
#[derive(Debug)]
pub struct CsrBuilder {
    /// Degree counts stored shifted by `+1` so `offsets[0] == 0`.
    offsets: Vec<u32>,
}

impl CsrBuilder {
    /// Starts counting outgoing edges for `num_nodes` nodes.
    #[must_use]
    pub fn new(num_nodes: usize) -> Self {
        Self {
            offsets: vec![0; num_nodes.saturating_add(1)],
        }
    }

    /// Records one outgoing edge from `from`.
    pub fn count(&mut self, from: usize) {
        if let Some(slot) = self.offsets.get_mut(from.saturating_add(1)) {
            *slot = slot.saturating_add(1);
        }
    }

    /// Prefix-sums degrees and allocates the flat `targets` buffer for the fill pass.
    #[must_use]
    pub fn finish_counts(mut self) -> CsrFiller {
        let mut acc = 0_u32;
        for slot in &mut self.offsets {
            acc = acc.saturating_add(*slot);
            *slot = acc;
        }
        let total = u32_to_usize(acc);
        CsrFiller {
            offsets: self.offsets,
            targets: vec![0; total],
        }
    }
}

/// Second pass of two-pass [`CsrGraph`] construction: scatters edges into flat `targets`.
#[derive(Debug)]
pub struct CsrFiller {
    /// Per-node write cursor into `targets`, plus the trailing total-edge sentinel.
    offsets: Vec<u32>,
    /// Flat outgoing neighbor array being populated.
    targets: Vec<u32>,
}

impl CsrFiller {
    /// Writes one directed edge `from -> to`.
    pub fn push(&mut self, from: usize, to: usize) {
        self.push_u32(from, usize_to_u32(to));
    }

    /// Writes one directed edge `from -> to` where `to` is already `u32`.
    pub fn push_u32(&mut self, from: usize, to: u32) {
        if from.saturating_add(1) >= self.offsets.len() {
            return;
        }
        if let Some(cursor) = self.offsets.get_mut(from) {
            let pos = u32_to_usize(*cursor);
            *cursor = cursor.saturating_add(1);
            if let Some(slot) = self.targets.get_mut(pos) {
                *slot = to;
            }
        }
    }

    /// Finalizes `offsets` and returns the completed [`CsrGraph`].
    #[must_use]
    pub fn finish(mut self) -> CsrGraph {
        self.offsets.rotate_right(1);
        if let Some(first) = self.offsets.first_mut() {
            *first = 0;
        }
        CsrGraph {
            offsets: self.offsets,
            targets: self.targets,
        }
    }
}

/// Tarjan's SCC algorithm returning components in reverse topological order.
///
/// Iterative (an explicit frame stack in place of recursion), visiting nodes and neighbors in
/// the same order as the recursive formulation, so deep call chains cannot overflow the stack.
#[must_use]
pub fn tarjan_scc(num_nodes: usize, adj: &CsrGraph) -> Vec<Vec<usize>> {
    /// Per-node Tarjan state, indexed by node.
    struct State {
        next_index: u32,
        indices: Vec<u32>,
        lowlink: Vec<u32>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
    }

    impl State {
        /// Not yet visited.
        const UNVISITED: u32 = u32::MAX;

        /// Assigns `node` the next index and pushes it on the stack.
        fn visit(&mut self, node: usize) {
            let idx = self.next_index;
            self.next_index = self.next_index.saturating_add(1);
            if let Some(slot) = self.indices.get_mut(node) {
                *slot = idx;
            }
            if let Some(slot) = self.lowlink.get_mut(node) {
                *slot = idx;
            }
            self.stack.push(node);
            if let Some(slot) = self.on_stack.get_mut(node) {
                *slot = true;
            }
        }

        /// The index of `node`, [`Self::UNVISITED`] before its visit.
        fn index(&self, node: usize) -> u32 {
            self.indices.get(node).copied().unwrap_or(Self::UNVISITED)
        }

        /// Lowers `node`'s lowlink to `low`.
        fn lower(&mut self, node: usize, low: u32) {
            if let Some(node_low) = self.lowlink.get_mut(node) {
                *node_low = (*node_low).min(low);
            }
        }

        /// Pops the component rooted at `node` off the stack, sorted.
        fn pop_component(&mut self, node: usize) -> Vec<usize> {
            if self.stack.last() == Some(&node) {
                let _: Option<usize> = self.stack.pop();
                if let Some(slot) = self.on_stack.get_mut(node) {
                    *slot = false;
                }
                return vec![node];
            }
            let mut component = Vec::new();
            while let Some(member) = self.stack.pop() {
                if let Some(slot) = self.on_stack.get_mut(member) {
                    *slot = false;
                }
                component.push(member);
                if member == node {
                    break;
                }
            }
            component.sort_unstable();
            component
        }
    }

    let stack_cap = num_nodes.min(1024);
    let mut state = State {
        next_index: 0,
        indices: vec![State::UNVISITED; num_nodes],
        lowlink: vec![0; num_nodes],
        on_stack: vec![false; num_nodes],
        stack: Vec::with_capacity(stack_cap),
    };
    // `(node, position of the next neighbor to visit)`.
    let mut frames: Vec<(usize, usize)> = Vec::with_capacity(stack_cap);
    let mut components: Vec<Vec<usize>> = Vec::with_capacity(num_nodes);

    for root in 0..num_nodes {
        if state.index(root) != State::UNVISITED {
            continue;
        }
        state.visit(root);
        frames.push((root, 0));
        while let Some(frame) = frames.last_mut() {
            let (node, position) = *frame;
            if let Some(&neighbor_u32) = adj.neighbors(node).get(position) {
                let neighbor = u32_to_usize(neighbor_u32);
                frame.1 = position.saturating_add(1);
                let neighbor_idx = state.index(neighbor);
                if neighbor_idx == State::UNVISITED {
                    state.visit(neighbor);
                    frames.push((neighbor, 0));
                    continue;
                }
                if state.on_stack.get(neighbor).copied().unwrap_or(false) {
                    state.lower(node, neighbor_idx);
                }
                continue;
            }
            let _: Option<(usize, usize)> = frames.pop();
            let node_low = state.lowlink.get(node).copied().unwrap_or(0);
            if node_low == state.index(node) {
                components.push(state.pop_component(node));
            }
            if let Some(&(parent, _)) = frames.last() {
                state.lower(parent, node_low);
            }
        }
    }

    components
}

/// Computes bottom-up topological layers (`0` for leaves, `1 + max(callee.layer)` for callers).
#[must_use]
pub fn compute_topo_layers(num_sccs: usize, scc_adj: &CsrGraph, has_external: &[bool]) -> Vec<u32> {
    let mut layers = vec![0_u32; num_sccs];

    for scc_idx in 0..num_sccs {
        let mut layer = u32::from(has_external.get(scc_idx).copied().unwrap_or(false));
        for &callee_scc in scc_adj.neighbors(scc_idx) {
            let callee_layer = layers.get(u32_to_usize(callee_scc)).copied().unwrap_or(0);
            layer = layer.max(callee_layer.saturating_add(1));
        }
        if let Some(slot) = layers.get_mut(scc_idx) {
            *slot = layer;
        }
    }

    layers
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn csr_builder_and_dedup_preserve_sorted_unique_neighbors() {
        let edges = [(2, 3), (0, 2), (0, 1), (0, 2), (2, 1), (2, 3)];
        let mut counts = CsrBuilder::new(4);
        for &(from, _) in &edges {
            counts.count(from);
        }
        let mut filler = counts.finish_counts();
        for &(from, to) in &edges {
            filler.push(from, to);
        }
        let mut graph = filler.finish();
        graph.dedup_neighbors();

        let empty: &[u32] = &[];
        assert_eq!(graph.num_nodes(), 4);
        assert!(graph.has_edges());
        assert_eq!(graph.neighbors(0), &[1, 2]);
        assert_eq!(graph.neighbors(1), empty);
        assert_eq!(graph.neighbors(2), &[1, 3]);
        assert_eq!(graph.neighbors(3), empty);
    }
}
