//! On-demand Dijkstra shortest-path graph search over lowered structural syntax trees,
//! accelerated by Patience + weighted-LCS unchanged-anchor splitting and descendant-hash pruning.

use alloc::collections::BinaryHeap;
use alloc::vec::Vec;
use core::cmp::Ordering;
use core::hash::{BuildHasherDefault, Hasher};
use std::collections::{HashMap, HashSet};

use crate::syntax::{ByteSpan, NodeId, NodeKind, SyntaxArena, nodes_structurally_equal};
use crate::{AstChangeKind, AstDiffOptions, AstDiffResult, AstSpan};

/// Cost of entering two matching delimited lists simultaneously.
const COST_ENTER_BOTH: u32 = 1;
/// Base cost per token when skipping a novel subtree on one side.
const COST_NOVEL_ATOM: u32 = 20;
/// Cost of entering a delimited novel list on one side (open delimiter + unwrap penalty).
const COST_ENTER_NOVEL_DELIM: u32 = 22;
/// Cost of exiting a delimited novel list on one side (close delimiter).
const COST_EXIT_NOVEL_DELIM: u32 = 20;
/// Cost of replacing one leaf atom with another at an aligned position.
const COST_REPLACE_ATOM: u32 = 30;
/// Maximum total parent-stack depth permitted during search.
const MAX_STACK_DEPTH: u16 = 64;
/// Maximum number of nested novel-wrapper frames allowed on the parent stack.
const MAX_NOVEL_DEPTH: u8 = 8;
/// Minimum child count on either side of a matching delimited list to trigger recursive
/// anchor splitting instead of running monolithic Dijkstra across the entire list body.
const ANCHOR_SPLIT_THRESHOLD: usize = 12;
/// Maximum DP cell count (`left_len * right_len`) for standard weighted LCS fallback on
/// unmatched spans between unique Patience anchors.
const MAX_LCS_CELLS: usize = 250_000;

/// Fast non-cryptographic multiplicative hasher for internal search tables and hash sets.
#[derive(Debug, Default, Clone, Copy)]
struct FxHasher {
    /// Running hash accumulator.
    hash: u64,
}

/// 64-bit golden-ratio multiplier used by [`FxHasher`].
const FX_SEED: u64 = 0x517c_c1b7_2722_0a95;

#[expect(
    clippy::missing_trait_methods,
    reason = "Hasher default methods delegate to write()"
)]
impl Hasher for FxHasher {
    fn finish(&self) -> u64 {
        self.hash
    }

    fn write(&mut self, bytes: &[u8]) {
        let mut acc = self.hash;
        for &byte in bytes {
            acc = (acc.rotate_left(5) ^ u64::from(byte)).wrapping_mul(FX_SEED);
        }
        self.hash = acc;
    }

    fn write_u32(&mut self, i: u32) {
        self.hash = (self.hash.rotate_left(5) ^ u64::from(i)).wrapping_mul(FX_SEED);
    }

    fn write_u64(&mut self, i: u64) {
        self.hash = (self.hash.rotate_left(5) ^ i).wrapping_mul(FX_SEED);
    }
}

/// Fast hash map backed by [`FxHasher`].
type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
/// Fast hash set backed by [`FxHasher`].
type FxHashSet<K> = HashSet<K, BuildHasherDefault<FxHasher>>;

/// Interned handle to a persistent parent-stack state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct StackId(u32);

/// One frame pushed onto the parent stack when entering a `List`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum StackFrame {
    /// Entered matching lists on both sides simultaneously.
    Both {
        /// Base-side list node.
        left_list: NodeId,
        /// Head-side list node.
        right_list: NodeId,
    },
    /// Entered a list on the Base side only (unwrapping deleted/surrounding structure).
    NovelLeft {
        /// Base-side list node.
        left_list: NodeId,
    },
    /// Entered a list on the Head side only (wrapping existing code in new structure).
    NovelRight {
        /// Head-side list node.
        right_list: NodeId,
    },
}

/// Stored entry in the hash-consed [`StackInterner`].
#[derive(Debug, Clone, Copy)]
struct StackNode {
    /// Top frame of this stack (`None` only for the empty root stack `StackId(0)`).
    top: Option<StackFrame>,
    /// Parent stack below `top`.
    parent: StackId,
    /// Total depth of this stack.
    depth: u16,
    /// Number of `NovelLeft` / `NovelRight` frames currently on this stack.
    novel_depth: u8,
}

/// Hash-consed persistent stack interner so graph vertices stay compact and `Copy`.
#[derive(Debug)]
struct StackInterner {
    /// Arena of interned stack states (`0` is always the empty stack).
    nodes: Vec<StackNode>,
    /// Deduplication table mapping `(parent, frame)` -> `StackId`.
    dedup: FxHashMap<(StackId, StackFrame), StackId>,
}

impl StackInterner {
    /// Creates a new interner pre-populated with the empty stack at `StackId(0)`.
    fn new() -> Self {
        let mut nodes = Vec::with_capacity(64);
        nodes.push(StackNode {
            top: None,
            parent: StackId(0),
            depth: 0,
            novel_depth: 0,
        });
        Self {
            nodes,
            dedup: FxHashMap::with_capacity_and_hasher(64, BuildHasherDefault::default()),
        }
    }

    /// Returns the empty root stack ID.
    const fn empty() -> StackId {
        StackId(0)
    }

    /// Returns the [`StackNode`] for `id`.
    fn get(&self, id: StackId) -> Option<StackNode> {
        let idx = usize::try_from(id.0).ok()?;
        self.nodes.get(idx).copied()
    }

    /// Pushes `frame` onto `parent`, returning an interned [`StackId`], or `None` if depth caps are hit.
    fn push(&mut self, parent: StackId, frame: StackFrame) -> Option<StackId> {
        if let Some(&existing) = self.dedup.get(&(parent, frame)) {
            return Some(existing);
        }
        let parent_node = self.get(parent)?;
        if parent_node.depth >= MAX_STACK_DEPTH {
            return None;
        }
        let is_novel = matches!(
            frame,
            StackFrame::NovelLeft { left_list: _ } | StackFrame::NovelRight { right_list: _ }
        );
        let next_novel = if is_novel {
            if parent_node.novel_depth >= MAX_NOVEL_DEPTH {
                return None;
            }
            parent_node.novel_depth.saturating_add(1)
        } else {
            parent_node.novel_depth
        };
        let raw_id = u32::try_from(self.nodes.len()).ok()?;
        let new_id = StackId(raw_id);
        self.nodes.push(StackNode {
            top: Some(frame),
            parent,
            depth: parent_node.depth.saturating_add(1),
            novel_depth: next_novel,
        });
        let _: Option<StackId> = self.dedup.insert((parent, frame), new_id);
        Some(new_id)
    }
}

/// One vertex in the on-demand structural diff search graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct Vertex {
    /// Current node cursor in the Base tree (`None` means end of current sibling list).
    left: Option<NodeId>,
    /// Current node cursor in the Head tree (`None` means end of current sibling list).
    right: Option<NodeId>,
    /// Interned parent-stack state.
    stack: StackId,
}

/// Edge action recorded for backtracking the optimal shortest path.
#[derive(Debug, Clone, Copy)]
enum EdgeAction {
    /// Matched two structurally identical subtrees at 0 cost.
    UnchangedNode {
        /// Base subtree root.
        left: NodeId,
        /// Head subtree root.
        right: NodeId,
    },
    /// Replaced one leaf atom with another at an aligned position.
    ReplacedAtom {
        /// Base atom.
        left: NodeId,
        /// Head atom.
        right: NodeId,
    },
    /// Skipped an entire novel Base subtree (deleted).
    NovelLeft {
        /// Deleted Base subtree root.
        left: NodeId,
    },
    /// Skipped an entire novel Head subtree (inserted).
    NovelRight {
        /// Inserted Head subtree root.
        right: NodeId,
    },
    /// Entered two matching lists simultaneously (delimiters unchanged).
    EnterBoth {
        /// Base list node.
        left: NodeId,
        /// Head list node.
        right: NodeId,
    },
    /// Exited two matching lists simultaneously.
    ExitBoth,
    /// Entered a novel Base list (open delimiter deleted if present).
    EnterNovelLeft {
        /// Base list node.
        left: NodeId,
    },
    /// Exited a novel Base list (close delimiter deleted if present).
    ExitNovelLeft {
        /// Base list node.
        left: NodeId,
    },
    /// Entered a novel Head list (open delimiter inserted if present).
    EnterNovelRight {
        /// Head list node.
        right: NodeId,
    },
    /// Exited a novel Head list (close delimiter inserted if present).
    ExitNovelRight {
        /// Head list node.
        right: NodeId,
    },
}

/// Min-heap priority queue item for Dijkstra search.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct QueueEntry {
    /// Total accumulated distance from start.
    dist: u32,
    /// Tie-breaker sequence number (smaller popped first for deterministic results).
    seq: u32,
    /// Target vertex.
    vertex: Vertex,
}

#[expect(
    clippy::missing_trait_methods,
    reason = "Ord default methods delegate to cmp()"
)]
impl Ord for QueueEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        // Reverse ordering so `BinaryHeap` acts as a min-heap on `(dist, seq)`.
        other
            .dist
            .cmp(&self.dist)
            .then_with(|| other.seq.cmp(&self.seq))
    }
}

#[expect(
    clippy::missing_trait_methods,
    reason = "PartialOrd default methods delegate to partial_cmp()"
)]
impl PartialOrd for QueueEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Shared output and budget accumulator across all anchor-split gaps of one scope diff.
#[derive(Debug, Default)]
struct DiffAccumulator {
    /// Collected changed spans on the Base side.
    base_spans: Vec<AstSpan>,
    /// Collected changed spans on the Head side.
    head_spans: Vec<AstSpan>,
    /// Collected unchanged aligned line pairs.
    aligned_lines: Vec<(u32, u32)>,
    /// Total Dijkstra states popped across all hunks in this scope.
    states_popped: usize,
}

/// Per-hunk bounds and descendant-hash pruning context for [`run_dijkstra_hunk`].
struct HunkContext {
    /// Exclusive stop cursor for the root Base sibling slice (`None` means natural end).
    left_end: Option<NodeId>,
    /// Exclusive stop cursor for the root Head sibling slice (`None` means natural end).
    right_end: Option<NodeId>,
    /// Set of all subtree hashes appearing anywhere on the Base side of this hunk.
    left_hashes: FxHashSet<u64>,
    /// Set of all subtree hashes appearing anywhere on the Head side of this hunk.
    right_hashes: FxHashSet<u64>,
    /// Memoized cache: whether a Base list node has any descendant hash in `right_hashes`.
    left_can_enter: FxHashMap<NodeId, bool>,
    /// Memoized cache: whether a Head list node has any descendant hash in `left_hashes`.
    right_can_enter: FxHashMap<NodeId, bool>,
}

impl HunkContext {
    /// Builds a [`HunkContext`] for the bounded sibling slices `left_slice` and `right_slice`.
    fn new(
        left_arena: &SyntaxArena<'_>,
        left_slice: &[NodeId],
        right_arena: &SyntaxArena<'_>,
        right_slice: &[NodeId],
    ) -> Self {
        let left_end = left_slice
            .last()
            .and_then(|&id| left_arena.node(id))
            .and_then(|node| node.next_sibling);
        let right_end = right_slice
            .last()
            .and_then(|&id| right_arena.node(id))
            .and_then(|node| node.next_sibling);
        let mut left_hashes: FxHashSet<u64> = FxHashSet::with_capacity_and_hasher(
            left_slice.len().saturating_mul(4),
            BuildHasherDefault::default(),
        );
        let mut right_hashes: FxHashSet<u64> = FxHashSet::with_capacity_and_hasher(
            right_slice.len().saturating_mul(4),
            BuildHasherDefault::default(),
        );
        for &id in left_slice {
            collect_subtree_hashes(left_arena, id, &mut left_hashes);
        }
        for &id in right_slice {
            collect_subtree_hashes(right_arena, id, &mut right_hashes);
        }
        Self {
            left_end,
            right_end,
            left_hashes,
            right_hashes,
            left_can_enter: FxHashMap::default(),
            right_can_enter: FxHashMap::default(),
        }
    }

    /// Returns `true` if `left_list` contains at least one descendant hash present on the Head side.
    fn can_enter_novel_left(&mut self, left_arena: &SyntaxArena<'_>, left_list: NodeId) -> bool {
        has_matching_descendant(
            left_arena,
            left_list,
            &self.right_hashes,
            &mut self.left_can_enter,
        )
    }

    /// Returns `true` if `right_list` contains at least one descendant hash present on the Base side.
    fn can_enter_novel_right(&mut self, right_arena: &SyntaxArena<'_>, right_list: NodeId) -> bool {
        has_matching_descendant(
            right_arena,
            right_list,
            &self.left_hashes,
            &mut self.right_can_enter,
        )
    }
}

/// Runs the structural AST diff between `left_arena` (Base) and `right_arena` (Head).
pub(crate) fn run_search(
    left_arena: &SyntaxArena<'_>,
    right_arena: &SyntaxArena<'_>,
    options: AstDiffOptions,
) -> AstDiffResult {
    let left_root = collect_siblings(left_arena, left_arena.root_first_child());
    let right_root = collect_siblings(right_arena, right_arena.root_first_child());

    if left_root.is_empty() && right_root.is_empty() {
        return AstDiffResult {
            base_spans: Vec::new(),
            head_spans: Vec::new(),
            aligned_lines: Vec::new(),
            fallback: false,
            fallback_reason: None,
            states_popped: 0,
        };
    }

    let mut acc = DiffAccumulator::default();
    if let Err(reason) = diff_sibling_slice(
        left_arena,
        &left_root,
        right_arena,
        &right_root,
        options,
        &mut acc,
    ) {
        return AstDiffResult::fallback(reason, acc.states_popped);
    }

    sort_spans(&mut acc.base_spans);
    sort_spans(&mut acc.head_spans);
    acc.aligned_lines.sort_unstable();
    acc.aligned_lines.dedup();

    AstDiffResult {
        base_spans: acc.base_spans,
        head_spans: acc.head_spans,
        aligned_lines: acc.aligned_lines,
        fallback: false,
        fallback_reason: None,
        states_popped: acc.states_popped,
    }
}

/// Collects a sibling-linked chain starting at `first` into a contiguous `Vec<NodeId>`.
fn collect_siblings(arena: &SyntaxArena<'_>, first: Option<NodeId>) -> Vec<NodeId> {
    let mut out = Vec::new();
    let mut cur = first;
    while let Some(id) = cur {
        out.push(id);
        cur = arena.node(id).and_then(|node| node.next_sibling);
    }
    out
}

/// Collects all structural hashes in the subtree rooted at `root_id` into `out`.
fn collect_subtree_hashes(arena: &SyntaxArena<'_>, root_id: NodeId, out: &mut FxHashSet<u64>) {
    let Some(node) = arena.node(root_id) else {
        return;
    };
    let _: bool = out.insert(node.hash);
    if let NodeKind::List {
        open_span: _,
        close_span: _,
        first_child,
    } = node.kind
    {
        let mut cur = first_child;
        while let Some(child_id) = cur {
            collect_subtree_hashes(arena, child_id, out);
            cur = arena.node(child_id).and_then(|child| child.next_sibling);
        }
    }
}

/// Returns `true` if any strict descendant of `list_id` has a hash present in `opposite_hashes`.
fn has_matching_descendant(
    arena: &SyntaxArena<'_>,
    list_id: NodeId,
    opposite_hashes: &FxHashSet<u64>,
    cache: &mut FxHashMap<NodeId, bool>,
) -> bool {
    if let Some(&cached) = cache.get(&list_id) {
        return cached;
    }
    let mut found = false;
    if let Some(node) = arena.node(list_id)
        && let NodeKind::List {
            open_span: _,
            close_span: _,
            first_child,
        } = node.kind
    {
        let mut cur = first_child;
        while let Some(child_id) = cur {
            if let Some(child) = arena.node(child_id) {
                if opposite_hashes.contains(&child.hash)
                    || (matches!(
                        child.kind,
                        NodeKind::List {
                            open_span: _,
                            close_span: _,
                            first_child: Some(_),
                        }
                    ) && has_matching_descendant(arena, child_id, opposite_hashes, cache))
                {
                    found = true;
                    break;
                }
                cur = child.next_sibling;
            } else {
                break;
            }
        }
    }
    let _: Option<bool> = cache.insert(list_id, found);
    found
}

/// Fast structural equality check comparing `(hash, subtree_size)` before deep verification.
fn nodes_equal(
    left_arena: &SyntaxArena<'_>,
    left_id: NodeId,
    right_arena: &SyntaxArena<'_>,
    right_id: NodeId,
) -> bool {
    let (Some(left_node), Some(right_node)) =
        (left_arena.node(left_id), right_arena.node(right_id))
    else {
        return false;
    };
    left_node.hash == right_node.hash
        && left_node.subtree_size == right_node.subtree_size
        && nodes_structurally_equal(left_arena, left_id, right_arena, right_id)
}

/// Diffs two sibling slices by matching unchanged anchors first (Patience + weighted LCS)
/// and running bounded Dijkstra independently on each unmatched gap.
fn diff_sibling_slice(
    left_arena: &SyntaxArena<'_>,
    left_slice: &[NodeId],
    right_arena: &SyntaxArena<'_>,
    right_slice: &[NodeId],
    options: AstDiffOptions,
    acc: &mut DiffAccumulator,
) -> Result<(), &'static str> {
    if left_slice.is_empty() && right_slice.is_empty() {
        return Ok(());
    }
    if left_slice.is_empty() {
        for &rid in right_slice {
            collect_subtree_spans(
                right_arena,
                rid,
                options.head_line_offset,
                AstChangeKind::Added,
                &mut acc.head_spans,
            );
        }
        return Ok(());
    }
    if right_slice.is_empty() {
        for &lid in left_slice {
            collect_subtree_spans(
                left_arena,
                lid,
                options.base_line_offset,
                AstChangeKind::Removed,
                &mut acc.base_spans,
            );
        }
        return Ok(());
    }

    let anchors = compute_anchors(left_arena, left_slice, right_arena, right_slice);
    let mut left_pos: usize = 0;
    let mut right_pos: usize = 0;

    for (anchor_l, anchor_r) in anchors {
        let l_gap = left_slice.get(left_pos..anchor_l).unwrap_or(&[]);
        let r_gap = right_slice.get(right_pos..anchor_r).unwrap_or(&[]);
        diff_gap(left_arena, l_gap, right_arena, r_gap, options, acc)?;

        if let (Some(&lid), Some(&rid)) = (left_slice.get(anchor_l), right_slice.get(anchor_r)) {
            collect_aligned_lines(
                left_arena,
                lid,
                right_arena,
                rid,
                options,
                &mut acc.aligned_lines,
            );
        }
        left_pos = anchor_l.saturating_add(1);
        right_pos = anchor_r.saturating_add(1);
    }

    let l_tail = left_slice.get(left_pos..).unwrap_or(&[]);
    let r_tail = right_slice.get(right_pos..).unwrap_or(&[]);
    diff_gap(left_arena, l_tail, right_arena, r_tail, options, acc)
}

/// Emits all nodes in `slice` as novel (`Removed` or `Added`) spans.
fn emit_novel_slice(
    arena: &SyntaxArena<'_>,
    slice: &[NodeId],
    line_offset: u32,
    kind: AstChangeKind,
    out: &mut Vec<AstSpan>,
) {
    for &node_id in slice {
        collect_subtree_spans(arena, node_id, line_offset, kind, out);
    }
}

/// Aligns the delimiters of two matching large list nodes and recursively diffs their children.
#[expect(
    clippy::too_many_arguments,
    reason = "pairs both arenas, list IDs, child slices, options, and shared accumulator"
)]
fn diff_large_list_pair(
    left_arena: &SyntaxArena<'_>,
    left_id: NodeId,
    l_children: &[NodeId],
    right_arena: &SyntaxArena<'_>,
    right_id: NodeId,
    r_children: &[NodeId],
    options: AstDiffOptions,
    acc: &mut DiffAccumulator,
) -> Result<(), &'static str> {
    collect_delimiter_alignment(
        left_arena,
        left_id,
        right_arena,
        right_id,
        options,
        &mut acc.aligned_lines,
    );
    diff_sibling_slice(
        left_arena,
        l_children,
        right_arena,
        r_children,
        options,
        acc,
    )
}

/// Diffs one unmatched gap between consecutive anchors, recursively splitting large matching
/// delimited lists before falling back to bounded Dijkstra on small hunks.
fn diff_gap(
    left_arena: &SyntaxArena<'_>,
    left_gap: &[NodeId],
    right_arena: &SyntaxArena<'_>,
    right_gap: &[NodeId],
    options: AstDiffOptions,
    acc: &mut DiffAccumulator,
) -> Result<(), &'static str> {
    if left_gap.is_empty() && right_gap.is_empty() {
        return Ok(());
    }
    if left_gap.is_empty() {
        emit_novel_slice(
            right_arena,
            right_gap,
            options.head_line_offset,
            AstChangeKind::Added,
            &mut acc.head_spans,
        );
        return Ok(());
    }
    if right_gap.is_empty() {
        emit_novel_slice(
            left_arena,
            left_gap,
            options.base_line_offset,
            AstChangeKind::Removed,
            &mut acc.base_spans,
        );
        return Ok(());
    }

    // 1-vs-1 matching delimited list: recurse into its children whenever either side exceeds
    // the anchor-split threshold (e.g. a method body `{ ... }` or large argument list).
    if left_gap.len() == 1
        && right_gap.len() == 1
        && let (Some(&lid), Some(&rid)) = (left_gap.first(), right_gap.first())
        && let Some((l_children, r_children)) =
            large_matching_list_children(left_arena, lid, right_arena, rid, false)
    {
        return diff_large_list_pair(
            left_arena,
            lid,
            &l_children,
            right_arena,
            rid,
            &r_children,
            options,
            acc,
        );
    }

    // Peel a trailing large matching delimited list (e.g. `if (oldCond) { ... }` vs
    // `if (newCond) { ... }` where `if` anchored, leaving `[(cond), { body }]`).
    if (left_gap.len() > 1 || right_gap.len() > 1)
        && let (Some(&l_last), Some(&r_last)) = (left_gap.last(), right_gap.last())
        && let Some((l_children, r_children)) =
            large_matching_list_children(left_arena, l_last, right_arena, r_last, true)
    {
        let l_init = left_gap
            .get(..left_gap.len().saturating_sub(1))
            .unwrap_or(&[]);
        let r_init = right_gap
            .get(..right_gap.len().saturating_sub(1))
            .unwrap_or(&[]);
        diff_gap(left_arena, l_init, right_arena, r_init, options, acc)?;
        return diff_large_list_pair(
            left_arena,
            l_last,
            &l_children,
            right_arena,
            r_last,
            &r_children,
            options,
            acc,
        );
    }

    // Peel a leading large matching delimited list with shared children.
    if (left_gap.len() > 1 || right_gap.len() > 1)
        && let (Some(&l_first), Some(&r_first)) = (left_gap.first(), right_gap.first())
        && let Some((l_children, r_children)) =
            large_matching_list_children(left_arena, l_first, right_arena, r_first, true)
    {
        diff_large_list_pair(
            left_arena,
            l_first,
            &l_children,
            right_arena,
            r_first,
            &r_children,
            options,
            acc,
        )?;
        let l_rest = left_gap.get(1..).unwrap_or(&[]);
        let r_rest = right_gap.get(1..).unwrap_or(&[]);
        return diff_gap(left_arena, l_rest, right_arena, r_rest, options, acc);
    }

    run_dijkstra_hunk(left_arena, left_gap, right_arena, right_gap, options, acc)
}

/// If `left_id` and `right_id` are both `List` nodes with identical delimiters and at least one
/// side has more than [`ANCHOR_SPLIT_THRESHOLD`] direct children, returns `(l_children, r_children)`.
///
/// When `require_shared_child` is `true`, also requires at least one direct child hash to appear
/// on both sides so unrelated adjacent lists in multi-node gaps are not paired prematurely.
fn large_matching_list_children(
    left_arena: &SyntaxArena<'_>,
    left_id: NodeId,
    right_arena: &SyntaxArena<'_>,
    right_id: NodeId,
    require_shared_child: bool,
) -> Option<(Vec<NodeId>, Vec<NodeId>)> {
    let left_node = left_arena.node(left_id)?;
    let right_node = right_arena.node(right_id)?;
    let (
        NodeKind::List {
            open_span: _,
            close_span: _,
            first_child: lfirst,
        },
        NodeKind::List {
            open_span: _,
            close_span: _,
            first_child: rfirst,
        },
    ) = (&left_node.kind, &right_node.kind)
    else {
        return None;
    };
    if left_arena.list_delimiters(left_id) != right_arena.list_delimiters(right_id) {
        return None;
    }
    let l_children = collect_siblings(left_arena, *lfirst);
    let r_children = collect_siblings(right_arena, *rfirst);
    if l_children.len().max(r_children.len()) <= ANCHOR_SPLIT_THRESHOLD {
        return None;
    }
    if require_shared_child {
        let mut left_child_hashes: FxHashSet<u64> =
            FxHashSet::with_capacity_and_hasher(l_children.len(), BuildHasherDefault::default());
        for &cid in &l_children {
            if let Some(child) = left_arena.node(cid) {
                let _: bool = left_child_hashes.insert(child.hash);
            }
        }
        let shares_any = r_children.iter().any(|&cid| {
            right_arena
                .node(cid)
                .is_some_and(|child| left_child_hashes.contains(&child.hash))
        });
        if !shares_any {
            return None;
        }
    }
    Some((l_children, r_children))
}

/// Computes strictly increasing unchanged anchor pairs `(left_idx, right_idx)` between
/// `left_slice` and `right_slice` using common prefix/suffix peeling, unique-hash Patience
/// anchoring, and weighted LCS fallback on remaining inter-anchor spans.
fn compute_anchors(
    left_arena: &SyntaxArena<'_>,
    left_slice: &[NodeId],
    right_arena: &SyntaxArena<'_>,
    right_slice: &[NodeId],
) -> Vec<(usize, usize)> {
    let l_len = left_slice.len();
    let r_len = right_slice.len();
    let mut anchors: Vec<(usize, usize)> = Vec::with_capacity(l_len.min(r_len));

    let mut prefix: usize = 0;
    while prefix < l_len && prefix < r_len {
        let (Some(&lid), Some(&rid)) = (left_slice.get(prefix), right_slice.get(prefix)) else {
            break;
        };
        if !nodes_equal(left_arena, lid, right_arena, rid) {
            break;
        }
        anchors.push((prefix, prefix));
        prefix = prefix.saturating_add(1);
    }

    let mut suffix: usize = 0;
    let rem_l = l_len.saturating_sub(prefix);
    let rem_r = r_len.saturating_sub(prefix);
    while suffix < rem_l && suffix < rem_r {
        let li = l_len.saturating_sub(1).saturating_sub(suffix);
        let ri = r_len.saturating_sub(1).saturating_sub(suffix);
        let (Some(&lid), Some(&rid)) = (left_slice.get(li), right_slice.get(ri)) else {
            break;
        };
        if !nodes_equal(left_arena, lid, right_arena, rid) {
            break;
        }
        suffix = suffix.saturating_add(1);
    }

    let l_mid_end = l_len.saturating_sub(suffix);
    let r_mid_end = r_len.saturating_sub(suffix);

    if prefix < l_mid_end && prefix < r_mid_end {
        let unique_anchors = patience_anchors(
            left_arena,
            left_slice,
            prefix,
            l_mid_end,
            right_arena,
            right_slice,
            prefix,
            r_mid_end,
        );

        let mut cur_l = prefix;
        let mut cur_r = prefix;
        for (ua_l, ua_r) in unique_anchors {
            fill_span_lcs(
                left_arena,
                left_slice,
                cur_l,
                ua_l,
                right_arena,
                right_slice,
                cur_r,
                ua_r,
                &mut anchors,
            );
            anchors.push((ua_l, ua_r));
            cur_l = ua_l.saturating_add(1);
            cur_r = ua_r.saturating_add(1);
        }
        fill_span_lcs(
            left_arena,
            left_slice,
            cur_l,
            l_mid_end,
            right_arena,
            right_slice,
            cur_r,
            r_mid_end,
            &mut anchors,
        );
    }

    for rev_idx in (0_usize..suffix).rev() {
        let li = l_len.saturating_sub(1).saturating_sub(rev_idx);
        let ri = r_len.saturating_sub(1).saturating_sub(rev_idx);
        anchors.push((li, ri));
    }

    anchors
}

/// Finds the longest monotonic sequence of uniquely occurring identical sibling subtrees
/// (Patience anchoring) within `left_slice[l_start..l_end]` and `right_slice[r_start..r_end]`.
#[expect(
    clippy::too_many_arguments,
    reason = "bounded sub-slice indices across both arenas"
)]
fn patience_anchors(
    left_arena: &SyntaxArena<'_>,
    left_slice: &[NodeId],
    l_start: usize,
    l_end: usize,
    right_arena: &SyntaxArena<'_>,
    right_slice: &[NodeId],
    r_start: usize,
    r_end: usize,
) -> Vec<(usize, usize)> {
    let l_count = l_end.saturating_sub(l_start);
    let r_count = r_end.saturating_sub(r_start);
    let mut left_occ: FxHashMap<(u64, u32), Option<usize>> =
        FxHashMap::with_capacity_and_hasher(l_count, BuildHasherDefault::default());
    for li in l_start..l_end {
        if let Some(&lid) = left_slice.get(li)
            && let Some(node) = left_arena.node(lid)
        {
            let key = (node.hash, node.subtree_size);
            let _: &mut Option<usize> = left_occ
                .entry(key)
                .and_modify(|slot| *slot = None)
                .or_insert(Some(li));
        }
    }

    let mut right_occ: FxHashMap<(u64, u32), Option<usize>> =
        FxHashMap::with_capacity_and_hasher(r_count, BuildHasherDefault::default());
    for ri in r_start..r_end {
        if let Some(&rid) = right_slice.get(ri)
            && let Some(node) = right_arena.node(rid)
        {
            let key = (node.hash, node.subtree_size);
            if left_occ.get(&key).is_some_and(Option::is_some) {
                let _: &mut Option<usize> = right_occ
                    .entry(key)
                    .and_modify(|slot| *slot = None)
                    .or_insert(Some(ri));
            }
        }
    }

    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for li in l_start..l_end {
        if let Some(&lid) = left_slice.get(li)
            && let Some(node) = left_arena.node(lid)
        {
            let key = (node.hash, node.subtree_size);
            if left_occ.get(&key).copied().flatten() == Some(li)
                && let Some(ri) = right_occ.get(&key).copied().flatten()
                && let Some(&rid) = right_slice.get(ri)
                && nodes_structurally_equal(left_arena, lid, right_arena, rid)
            {
                pairs.push((li, ri));
            }
        }
    }

    if pairs.len() <= 1 {
        return pairs;
    }

    // Standard O(k log k) Longest Increasing Subsequence over `ri`.
    let mut tail_vals: Vec<usize> = Vec::with_capacity(pairs.len());
    let mut tail_indices: Vec<usize> = Vec::with_capacity(pairs.len());
    let mut prev_pair: Vec<Option<usize>> = vec![None; pairs.len()];

    for (idx, &(_li, ri)) in pairs.iter().enumerate() {
        let pos = tail_vals.partition_point(|&val| val < ri);
        if pos > 0
            && let Some(&prev_idx) = tail_indices.get(pos.saturating_sub(1))
            && let Some(slot) = prev_pair.get_mut(idx)
        {
            *slot = Some(prev_idx);
        }
        if let Some(val_slot) = tail_vals.get_mut(pos) {
            *val_slot = ri;
            if let Some(idx_slot) = tail_indices.get_mut(pos) {
                *idx_slot = idx;
            }
        } else {
            tail_vals.push(ri);
            tail_indices.push(idx);
        }
    }

    let mut lis: Vec<(usize, usize)> = Vec::with_capacity(tail_indices.len());
    let mut cur = tail_indices.last().copied();
    while let Some(pair_idx) = cur {
        if let Some(&pair) = pairs.get(pair_idx) {
            lis.push(pair);
        }
        cur = prev_pair.get(pair_idx).copied().flatten();
    }
    lis.reverse();
    lis
}

/// Matches remaining identical sibling subtrees in `[l_start..l_end]` vs `[r_start..r_end]`
/// using prefix/suffix peeling followed by subtree-size-weighted LCS when within [`MAX_LCS_CELLS`].
#[expect(
    clippy::too_many_arguments,
    reason = "bounded sub-slice indices across both arenas with output accumulator"
)]
fn fill_span_lcs(
    left_arena: &SyntaxArena<'_>,
    left_slice: &[NodeId],
    l_start: usize,
    l_end: usize,
    right_arena: &SyntaxArena<'_>,
    right_slice: &[NodeId],
    r_start: usize,
    r_end: usize,
    out: &mut Vec<(usize, usize)>,
) {
    let mut l_lo = l_start;
    let mut r_lo = r_start;
    while l_lo < l_end && r_lo < r_end {
        let (Some(&lid), Some(&rid)) = (left_slice.get(l_lo), right_slice.get(r_lo)) else {
            break;
        };
        if !nodes_equal(left_arena, lid, right_arena, rid) {
            break;
        }
        out.push((l_lo, r_lo));
        l_lo = l_lo.saturating_add(1);
        r_lo = r_lo.saturating_add(1);
    }

    let mut l_hi = l_end;
    let mut r_hi = r_end;
    let mut suffix_pairs: Vec<(usize, usize)> = Vec::new();
    while l_hi > l_lo && r_hi > r_lo {
        let li = l_hi.saturating_sub(1);
        let ri = r_hi.saturating_sub(1);
        let (Some(&lid), Some(&rid)) = (left_slice.get(li), right_slice.get(ri)) else {
            break;
        };
        if !nodes_equal(left_arena, lid, right_arena, rid) {
            break;
        }
        suffix_pairs.push((li, ri));
        l_hi = li;
        r_hi = ri;
    }

    let left_len = l_hi.saturating_sub(l_lo);
    let right_len = r_hi.saturating_sub(r_lo);
    if left_len > 0 && right_len > 0 && left_len.saturating_mul(right_len) <= MAX_LCS_CELLS {
        run_weighted_lcs_dp(
            left_arena,
            left_slice,
            l_lo,
            left_len,
            right_arena,
            right_slice,
            r_lo,
            right_len,
            out,
        );
    }

    for &pair in suffix_pairs.iter().rev() {
        out.push(pair);
    }
}

/// Reads cell `(row, col)` from a flattened `stride`-wide DP table, defaulting to `0`.
fn dp_cell(dp: &[u32], stride: usize, row: usize, col: usize) -> u32 {
    dp.get(row.saturating_mul(stride).saturating_add(col))
        .copied()
        .unwrap_or(0)
}

/// Runs subtree-size-weighted DP LCS on `left_slice[l_lo..l_lo+left_len]` vs
/// `right_slice[r_lo..r_lo+right_len]` and appends matched `(left_idx, right_idx)` pairs to `out`.
#[expect(
    clippy::too_many_arguments,
    reason = "bounded sub-slice indices across both arenas with output accumulator"
)]
fn run_weighted_lcs_dp(
    left_arena: &SyntaxArena<'_>,
    left_slice: &[NodeId],
    l_lo: usize,
    left_len: usize,
    right_arena: &SyntaxArena<'_>,
    right_slice: &[NodeId],
    r_lo: usize,
    right_len: usize,
    out: &mut Vec<(usize, usize)>,
) {
    let stride = right_len.saturating_add(1);
    let total_cells = left_len.saturating_add(1).saturating_mul(stride);
    let mut dp: Vec<u32> = vec![0_u32; total_cells];

    for row in (0_usize..left_len).rev() {
        let Some(&lid) = left_slice.get(l_lo.saturating_add(row)) else {
            continue;
        };
        let weight = left_arena
            .node(lid)
            .map_or(1_u32, |node| node.subtree_size.max(1));
        for col in (0_usize..right_len).rev() {
            let Some(&rid) = right_slice.get(r_lo.saturating_add(col)) else {
                continue;
            };
            let best = if nodes_equal(left_arena, lid, right_arena, rid) {
                dp_cell(&dp, stride, row.saturating_add(1), col.saturating_add(1))
                    .saturating_add(weight)
            } else {
                dp_cell(&dp, stride, row.saturating_add(1), col).max(dp_cell(
                    &dp,
                    stride,
                    row,
                    col.saturating_add(1),
                ))
            };
            let cell_idx = row.saturating_mul(stride).saturating_add(col);
            if let Some(slot) = dp.get_mut(cell_idx) {
                *slot = best;
            }
        }
    }

    let mut row: usize = 0;
    let mut col: usize = 0;
    while row < left_len && col < right_len {
        let li = l_lo.saturating_add(row);
        let ri = r_lo.saturating_add(col);
        let (Some(&lid), Some(&rid)) = (left_slice.get(li), right_slice.get(ri)) else {
            break;
        };
        let cur_val = dp_cell(&dp, stride, row, col);
        if cur_val == 0 {
            break;
        }
        if nodes_equal(left_arena, lid, right_arena, rid) {
            let weight = left_arena
                .node(lid)
                .map_or(1_u32, |node| node.subtree_size.max(1));
            let diag = dp_cell(&dp, stride, row.saturating_add(1), col.saturating_add(1));
            if cur_val == diag.saturating_add(weight) {
                out.push((li, ri));
                row = row.saturating_add(1);
                col = col.saturating_add(1);
                continue;
            }
        }
        let down = dp_cell(&dp, stride, row.saturating_add(1), col);
        let right = dp_cell(&dp, stride, row, col.saturating_add(1));
        if down >= right {
            row = row.saturating_add(1);
        } else {
            col = col.saturating_add(1);
        }
    }
}

/// Runs bounded Dijkstra shortest-path search on one unmatched hunk `(left_slice, right_slice)`.
fn run_dijkstra_hunk(
    left_arena: &SyntaxArena<'_>,
    left_slice: &[NodeId],
    right_arena: &SyntaxArena<'_>,
    right_slice: &[NodeId],
    options: AstDiffOptions,
    acc: &mut DiffAccumulator,
) -> Result<(), &'static str> {
    let start = Vertex {
        left: left_slice.first().copied(),
        right: right_slice.first().copied(),
        stack: StackInterner::empty(),
    };
    let goal = Vertex {
        left: None,
        right: None,
        stack: StackInterner::empty(),
    };
    if start == goal {
        return Ok(());
    }

    let mut hunk = HunkContext::new(left_arena, left_slice, right_arena, right_slice);
    let mut stacks = StackInterner::new();
    let mut best_dist: FxHashMap<Vertex, u32> =
        FxHashMap::with_capacity_and_hasher(128, BuildHasherDefault::default());
    let mut prev_edge: FxHashMap<Vertex, (Vertex, EdgeAction)> =
        FxHashMap::with_capacity_and_hasher(128, BuildHasherDefault::default());
    let mut heap: BinaryHeap<QueueEntry> = BinaryHeap::with_capacity(128);

    let _: Option<u32> = best_dist.insert(start, 0_u32);
    heap.push(QueueEntry {
        dist: 0_u32,
        seq: 0_u32,
        vertex: start,
    });

    let mut seq_counter: u32 = 1;
    let mut neighbors: Vec<(Vertex, u32, EdgeAction)> = Vec::with_capacity(8);

    while let Some(entry) = heap.pop() {
        let cur = entry.vertex;
        let cur_dist = entry.dist;
        if best_dist.get(&cur).is_some_and(|&known| cur_dist > known) {
            continue;
        }
        acc.states_popped = acc.states_popped.saturating_add(1);
        if cur == goal {
            materialize_hunk_path(
                left_arena,
                right_arena,
                start,
                goal,
                &prev_edge,
                options,
                acc,
            );
            return Ok(());
        }
        if acc.states_popped > options.vertex_budget {
            return Err("budget_exceeded");
        }

        neighbors.clear();
        generate_neighbors(
            left_arena,
            right_arena,
            &mut stacks,
            &mut hunk,
            cur,
            &mut neighbors,
        );

        for &(next_vertex, edge_cost, action) in &neighbors {
            let next_dist = cur_dist.saturating_add(edge_cost);
            let is_better = best_dist
                .get(&next_vertex)
                .is_none_or(|&known| next_dist < known);
            if is_better {
                let _: Option<u32> = best_dist.insert(next_vertex, next_dist);
                let _: Option<(Vertex, EdgeAction)> = prev_edge.insert(next_vertex, (cur, action));
                heap.push(QueueEntry {
                    dist: next_dist,
                    seq: seq_counter,
                    vertex: next_vertex,
                });
                seq_counter = seq_counter.wrapping_add(1);
            }
        }
    }

    Err("search_exhausted")
}

/// Advances `node_id` to its next sibling, returning `None` when reaching `root_end` at the
/// empty root stack level.
fn advance_sibling(
    arena: &SyntaxArena<'_>,
    node_id: NodeId,
    target_stack: StackId,
    root_end: Option<NodeId>,
) -> Option<NodeId> {
    let next = arena.node(node_id).and_then(|node| node.next_sibling);
    if target_stack == StackInterner::empty() && next == root_end {
        None
    } else {
        next
    }
}

/// Lazily generates outgoing transitions from `cur`.
#[expect(
    clippy::too_many_lines,
    reason = "single cohesive state-transition dispatch table for structural diff graph"
)]
fn generate_neighbors(
    left_arena: &SyntaxArena<'_>,
    right_arena: &SyntaxArena<'_>,
    stacks: &mut StackInterner,
    hunk: &mut HunkContext,
    cur: Vertex,
    out: &mut Vec<(Vertex, u32, EdgeAction)>,
) {
    // 1. Handle mandatory/available stack exits when one or both sibling lists finished.
    if let Some(stack_node) = stacks.get(cur.stack)
        && let Some(top_frame) = stack_node.top
    {
        match top_frame {
            StackFrame::Both {
                left_list,
                right_list,
            } => {
                if cur.left.is_none() && cur.right.is_none() {
                    let next_left =
                        advance_sibling(left_arena, left_list, stack_node.parent, hunk.left_end);
                    let next_right =
                        advance_sibling(right_arena, right_list, stack_node.parent, hunk.right_end);
                    out.push((
                        Vertex {
                            left: next_left,
                            right: next_right,
                            stack: stack_node.parent,
                        },
                        0_u32,
                        EdgeAction::ExitBoth,
                    ));
                    return;
                }
            }
            StackFrame::NovelLeft { left_list } => {
                if cur.left.is_none() {
                    let next_left =
                        advance_sibling(left_arena, left_list, stack_node.parent, hunk.left_end);
                    out.push((
                        Vertex {
                            left: next_left,
                            right: cur.right,
                            stack: stack_node.parent,
                        },
                        COST_EXIT_NOVEL_DELIM,
                        EdgeAction::ExitNovelLeft { left: left_list },
                    ));
                    return;
                }
            }
            StackFrame::NovelRight { right_list } => {
                if cur.right.is_none() {
                    let next_right =
                        advance_sibling(right_arena, right_list, stack_node.parent, hunk.right_end);
                    out.push((
                        Vertex {
                            left: cur.left,
                            right: next_right,
                            stack: stack_node.parent,
                        },
                        COST_EXIT_NOVEL_DELIM,
                        EdgeAction::ExitNovelRight { right: right_list },
                    ));
                    return;
                }
            }
        }
    }

    // 2. If both cursors point at nodes, check for 0-cost identical subtree match first.
    if let (Some(left_id), Some(right_id)) = (cur.left, cur.right)
        && let (Some(left_node), Some(right_node)) =
            (left_arena.node(left_id), right_arena.node(right_id))
    {
        if left_node.hash == right_node.hash
            && left_node.subtree_size == right_node.subtree_size
            && nodes_structurally_equal(left_arena, left_id, right_arena, right_id)
        {
            out.push((
                Vertex {
                    left: advance_sibling(left_arena, left_id, cur.stack, hunk.left_end),
                    right: advance_sibling(right_arena, right_id, cur.stack, hunk.right_end),
                    stack: cur.stack,
                },
                0_u32,
                EdgeAction::UnchangedNode {
                    left: left_id,
                    right: right_id,
                },
            ));
            return;
        }

        // Enter matching lists simultaneously.
        if let (
            NodeKind::List {
                open_span: _,
                close_span: _,
                first_child: lfirst,
            },
            NodeKind::List {
                open_span: _,
                close_span: _,
                first_child: rfirst,
            },
        ) = (&left_node.kind, &right_node.kind)
            && left_arena.list_delimiters(left_id) == right_arena.list_delimiters(right_id)
            && let Some(next_stack) = stacks.push(
                cur.stack,
                StackFrame::Both {
                    left_list: left_id,
                    right_list: right_id,
                },
            )
        {
            out.push((
                Vertex {
                    left: *lfirst,
                    right: *rfirst,
                    stack: next_stack,
                },
                COST_ENTER_BOTH,
                EdgeAction::EnterBoth {
                    left: left_id,
                    right: right_id,
                },
            ));
        }

        // Replace leaf atom in place.
        if matches!(left_node.kind, NodeKind::Atom { span: _ })
            && matches!(right_node.kind, NodeKind::Atom { span: _ })
        {
            out.push((
                Vertex {
                    left: advance_sibling(left_arena, left_id, cur.stack, hunk.left_end),
                    right: advance_sibling(right_arena, right_id, cur.stack, hunk.right_end),
                    stack: cur.stack,
                },
                COST_REPLACE_ATOM,
                EdgeAction::ReplacedAtom {
                    left: left_id,
                    right: right_id,
                },
            ));
        }
    }

    // 3. Novel left transitions (skip whole subtree, or enter list if a descendant can match).
    if let Some(left_id) = cur.left
        && let Some(left_node) = left_arena.node(left_id)
    {
        let skip_cost = COST_NOVEL_ATOM.saturating_mul(left_node.subtree_size.max(1));
        out.push((
            Vertex {
                left: advance_sibling(left_arena, left_id, cur.stack, hunk.left_end),
                right: cur.right,
                stack: cur.stack,
            },
            skip_cost,
            EdgeAction::NovelLeft { left: left_id },
        ));

        if cur.right.is_some()
            && let NodeKind::List {
                open_span: _,
                close_span: _,
                first_child: Some(lfirst),
            } = left_node.kind
            && hunk.can_enter_novel_left(left_arena, left_id)
            && let Some(next_stack) =
                stacks.push(cur.stack, StackFrame::NovelLeft { left_list: left_id })
        {
            let mut enter_cost = COST_ENTER_NOVEL_DELIM;
            if let Some(right_id) = cur.right
                && left_arena.list_delimiters(left_id) == right_arena.list_delimiters(right_id)
            {
                enter_cost = enter_cost.saturating_add(2);
            }
            out.push((
                Vertex {
                    left: Some(lfirst),
                    right: cur.right,
                    stack: next_stack,
                },
                enter_cost,
                EdgeAction::EnterNovelLeft { left: left_id },
            ));
        }
    }

    // 4. Novel right transitions (skip whole subtree, or enter list if a descendant can match).
    if let Some(right_id) = cur.right
        && let Some(right_node) = right_arena.node(right_id)
    {
        let skip_cost = COST_NOVEL_ATOM.saturating_mul(right_node.subtree_size.max(1));
        out.push((
            Vertex {
                left: cur.left,
                right: advance_sibling(right_arena, right_id, cur.stack, hunk.right_end),
                stack: cur.stack,
            },
            skip_cost,
            EdgeAction::NovelRight { right: right_id },
        ));

        if cur.left.is_some()
            && let NodeKind::List {
                open_span: _,
                close_span: _,
                first_child: Some(rfirst),
            } = right_node.kind
            && hunk.can_enter_novel_right(right_arena, right_id)
            && let Some(next_stack) = stacks.push(
                cur.stack,
                StackFrame::NovelRight {
                    right_list: right_id,
                },
            )
        {
            let mut enter_cost = COST_ENTER_NOVEL_DELIM;
            if let Some(left_id) = cur.left
                && left_arena.list_delimiters(left_id) == right_arena.list_delimiters(right_id)
            {
                enter_cost = enter_cost.saturating_add(2);
            }
            out.push((
                Vertex {
                    left: cur.left,
                    right: Some(rfirst),
                    stack: next_stack,
                },
                enter_cost,
                EdgeAction::EnterNovelRight { right: right_id },
            ));
        }
    }
}

/// Backtracks the optimal path from `goal` to `start` and appends spans/alignments into `acc`.
#[expect(
    clippy::too_many_lines,
    reason = "single exhaustive dispatch over all EdgeAction variants when materializing spans"
)]
fn materialize_hunk_path(
    left_arena: &SyntaxArena<'_>,
    right_arena: &SyntaxArena<'_>,
    start: Vertex,
    goal: Vertex,
    prev_edge: &FxHashMap<Vertex, (Vertex, EdgeAction)>,
    options: AstDiffOptions,
    acc: &mut DiffAccumulator,
) {
    let mut actions: Vec<EdgeAction> = Vec::new();
    let mut cursor = goal;
    while cursor != start {
        let Some(&(prev_vertex, action)) = prev_edge.get(&cursor) else {
            break;
        };
        actions.push(action);
        cursor = prev_vertex;
    }
    actions.reverse();

    for action in actions {
        match action {
            EdgeAction::UnchangedNode { left, right } => {
                collect_aligned_lines(
                    left_arena,
                    left,
                    right_arena,
                    right,
                    options,
                    &mut acc.aligned_lines,
                );
            }
            EdgeAction::EnterBoth { left, right } => {
                collect_delimiter_alignment(
                    left_arena,
                    left,
                    right_arena,
                    right,
                    options,
                    &mut acc.aligned_lines,
                );
            }
            EdgeAction::ExitBoth => {}
            EdgeAction::ReplacedAtom { left, right } => {
                if let Some(SyntaxNodeKindSpan::Single(lspan)) = atom_span(left_arena, left) {
                    push_byte_span(
                        left_arena,
                        lspan,
                        options.base_line_offset,
                        AstChangeKind::Replaced,
                        &mut acc.base_spans,
                    );
                }
                if let Some(SyntaxNodeKindSpan::Single(rspan)) = atom_span(right_arena, right) {
                    push_byte_span(
                        right_arena,
                        rspan,
                        options.head_line_offset,
                        AstChangeKind::Replaced,
                        &mut acc.head_spans,
                    );
                }
            }
            EdgeAction::NovelLeft { left } => {
                collect_subtree_spans(
                    left_arena,
                    left,
                    options.base_line_offset,
                    AstChangeKind::Removed,
                    &mut acc.base_spans,
                );
            }
            EdgeAction::NovelRight { right } => {
                collect_subtree_spans(
                    right_arena,
                    right,
                    options.head_line_offset,
                    AstChangeKind::Added,
                    &mut acc.head_spans,
                );
            }
            EdgeAction::EnterNovelLeft { left } => {
                if let Some(span) = list_open_span(left_arena, left) {
                    push_byte_span(
                        left_arena,
                        span,
                        options.base_line_offset,
                        AstChangeKind::Removed,
                        &mut acc.base_spans,
                    );
                }
            }
            EdgeAction::ExitNovelLeft { left } => {
                if let Some(span) = list_close_span(left_arena, left) {
                    push_byte_span(
                        left_arena,
                        span,
                        options.base_line_offset,
                        AstChangeKind::Removed,
                        &mut acc.base_spans,
                    );
                }
            }
            EdgeAction::EnterNovelRight { right } => {
                if let Some(span) = list_open_span(right_arena, right) {
                    push_byte_span(
                        right_arena,
                        span,
                        options.head_line_offset,
                        AstChangeKind::Added,
                        &mut acc.head_spans,
                    );
                }
            }
            EdgeAction::ExitNovelRight { right } => {
                if let Some(span) = list_close_span(right_arena, right) {
                    push_byte_span(
                        right_arena,
                        span,
                        options.head_line_offset,
                        AstChangeKind::Added,
                        &mut acc.head_spans,
                    );
                }
            }
        }
    }
}

/// Helper wrapper for an atom's byte span.
#[derive(Debug, Clone, Copy)]
enum SyntaxNodeKindSpan {
    /// Single token span.
    Single(ByteSpan),
}

/// Returns the byte span of an atom node, if `id` is an atom.
fn atom_span(arena: &SyntaxArena<'_>, id: NodeId) -> Option<SyntaxNodeKindSpan> {
    match arena.node(id)?.kind {
        NodeKind::Atom { span } => Some(SyntaxNodeKindSpan::Single(span)),
        NodeKind::List {
            open_span: _,
            close_span: _,
            first_child: _,
        } => None,
    }
}

/// Returns the open delimiter span of a list node, if present.
fn list_open_span(arena: &SyntaxArena<'_>, id: NodeId) -> Option<ByteSpan> {
    match arena.node(id)?.kind {
        NodeKind::List {
            open_span,
            close_span: _,
            first_child: _,
        } => Some(open_span),
        NodeKind::Atom { span: _ } => None,
    }
}

/// Returns the close delimiter span of a list node, if present.
fn list_close_span(arena: &SyntaxArena<'_>, id: NodeId) -> Option<ByteSpan> {
    match arena.node(id)?.kind {
        NodeKind::List {
            open_span: _,
            close_span,
            first_child: _,
        } => Some(close_span),
        NodeKind::Atom { span: _ } => None,
    }
}

/// Recursively collects all leaf/delimiter spans inside `root_id` with `kind`.
fn collect_subtree_spans(
    arena: &SyntaxArena<'_>,
    root_id: NodeId,
    line_offset: u32,
    kind: AstChangeKind,
    out: &mut Vec<AstSpan>,
) {
    let Some(node) = arena.node(root_id) else {
        return;
    };
    match node.kind {
        NodeKind::Atom { span } => {
            push_byte_span(arena, span, line_offset, kind, out);
        }
        NodeKind::List {
            open_span,
            close_span,
            first_child,
        } => {
            push_byte_span(arena, open_span, line_offset, kind, out);
            let mut cur = first_child;
            while let Some(child_id) = cur {
                collect_subtree_spans(arena, child_id, line_offset, kind, out);
                cur = arena.node(child_id).and_then(|child| child.next_sibling);
            }
            push_byte_span(arena, close_span, line_offset, kind, out);
        }
    }
}

/// Collects aligned `(base_file_line, head_file_line)` pairs for two structurally identical subtrees.
fn collect_aligned_lines(
    left_arena: &SyntaxArena<'_>,
    left_id: NodeId,
    right_arena: &SyntaxArena<'_>,
    right_id: NodeId,
    options: AstDiffOptions,
    out: &mut Vec<(u32, u32)>,
) {
    let (Some(left_node), Some(right_node)) =
        (left_arena.node(left_id), right_arena.node(right_id))
    else {
        return;
    };
    match (&left_node.kind, &right_node.kind) {
        (NodeKind::Atom { span: lspan }, NodeKind::Atom { span: rspan }) => {
            record_span_line_pair(left_arena, *lspan, right_arena, *rspan, options, out);
        }
        (
            NodeKind::List {
                open_span: lopen,
                close_span: lclose,
                first_child: lfirst,
            },
            NodeKind::List {
                open_span: ropen,
                close_span: rclose,
                first_child: rfirst,
            },
        ) => {
            record_span_line_pair(left_arena, *lopen, right_arena, *ropen, options, out);
            let mut lcur = *lfirst;
            let mut rcur = *rfirst;
            while let (Some(lid), Some(rid)) = (lcur, rcur) {
                collect_aligned_lines(left_arena, lid, right_arena, rid, options, out);
                lcur = left_arena.node(lid).and_then(|node| node.next_sibling);
                rcur = right_arena.node(rid).and_then(|node| node.next_sibling);
            }
            record_span_line_pair(left_arena, *lclose, right_arena, *rclose, options, out);
        }
        (
            NodeKind::Atom { span: _ },
            NodeKind::List {
                open_span: _,
                close_span: _,
                first_child: _,
            },
        )
        | (
            NodeKind::List {
                open_span: _,
                close_span: _,
                first_child: _,
            },
            NodeKind::Atom { span: _ },
        ) => {}
    }
}

/// Records line alignment for matching open/close delimiters when entering two matching lists.
fn collect_delimiter_alignment(
    left_arena: &SyntaxArena<'_>,
    left_id: NodeId,
    right_arena: &SyntaxArena<'_>,
    right_id: NodeId,
    options: AstDiffOptions,
    out: &mut Vec<(u32, u32)>,
) {
    if let (Some(lopen), Some(ropen)) = (
        list_open_span(left_arena, left_id),
        list_open_span(right_arena, right_id),
    ) {
        record_span_line_pair(left_arena, lopen, right_arena, ropen, options, out);
    }
    if let (Some(lclose), Some(rclose)) = (
        list_close_span(left_arena, left_id),
        list_close_span(right_arena, right_id),
    ) {
        record_span_line_pair(left_arena, lclose, right_arena, rclose, options, out);
    }
}

/// Maps the start lines of two matched spans to 1-based file-relative lines and appends to `out`.
fn record_span_line_pair(
    left_arena: &SyntaxArena<'_>,
    lspan: ByteSpan,
    right_arena: &SyntaxArena<'_>,
    rspan: ByteSpan,
    options: AstDiffOptions,
    out: &mut Vec<(u32, u32)>,
) {
    let lstart = usize::try_from(lspan.start).unwrap_or(0);
    let rstart = usize::try_from(rspan.start).unwrap_or(0);
    let (l_scope_line, _) = left_arena.byte_to_line_col(lstart);
    let (r_scope_line, _) = right_arena.byte_to_line_col(rstart);
    let base_line = options
        .base_line_offset
        .saturating_add(l_scope_line.saturating_sub(1));
    let head_line = options
        .head_line_offset
        .saturating_add(r_scope_line.saturating_sub(1));
    out.push((base_line, head_line));
}

/// Converts a [`ByteSpan`] into one or more per-line [`AstSpan`] entries and appends to `out`.
fn push_byte_span(
    arena: &SyntaxArena<'_>,
    span: ByteSpan,
    line_offset: u32,
    kind: AstChangeKind,
    out: &mut Vec<AstSpan>,
) {
    if span.end <= span.start {
        return;
    }
    let start_byte = usize::try_from(span.start).unwrap_or(0);
    let end_byte = usize::try_from(span.end).unwrap_or(0);
    let (start_scope_line, start_col) = arena.byte_to_line_col(start_byte);
    let (end_scope_line, end_col) = arena.byte_to_line_col(end_byte);

    if start_scope_line == end_scope_line {
        let file_line = line_offset.saturating_add(start_scope_line.saturating_sub(1));
        out.push(AstSpan {
            start_line: file_line,
            start_col,
            end_line: file_line,
            end_col,
            scope_start_line: start_scope_line,
            scope_end_line: end_scope_line,
            kind,
        });
        return;
    }

    // Split multi-line tokens (e.g. block comments or multi-line strings) per line so consumers
    // can index changed spans by 1-based line number in O(1).
    let mut cur_line = start_scope_line;
    while cur_line <= end_scope_line {
        let col_from = if cur_line == start_scope_line {
            start_col
        } else {
            1_u32
        };
        let col_to = if cur_line == end_scope_line {
            end_col
        } else {
            arena.line_end_col(cur_line)
        };
        if col_to > col_from {
            let file_line = line_offset.saturating_add(cur_line.saturating_sub(1));
            out.push(AstSpan {
                start_line: file_line,
                start_col: col_from,
                end_line: file_line,
                end_col: col_to,
                scope_start_line: cur_line,
                scope_end_line: cur_line,
                kind,
            });
        }
        cur_line = cur_line.saturating_add(1);
    }
}

/// Sorts spans by `(start_line, start_col, end_line, end_col)`.
fn sort_spans(spans: &mut [AstSpan]) {
    spans.sort_unstable_by_key(|span| {
        (span.start_line, span.start_col, span.end_line, span.end_col)
    });
}
