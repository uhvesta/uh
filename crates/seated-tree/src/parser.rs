//! Non-incremental flat-arena LR/GLR parser with Tree-sitter-matching minimum-cost error recovery.

use std::ffi::{c_char, c_void};

use crate::arena::{
    FLAG_EXT_STATE_CHANGED, FLAG_EXTRA, FLAG_HAS_ERROR, FLAG_HAS_EXTERNAL, FLAG_IS_KEYWORD,
    FLAG_MISSING, FLAG_NAMED, FLAG_VISIBLE, FlatArena, FlatNode, NODE_NONE,
};
use crate::ffi::{
    ERROR_STATE, LangRef, TREE_SITTER_SERIALIZATION_BUFFER_SIZE, TS_ACTION_ACCEPT,
    TS_ACTION_RECOVER, TS_ACTION_REDUCE, TS_ACTION_SHIFT, TS_BUILTIN_SYM_END, TS_BUILTIN_SYM_ERROR,
    TS_BUILTIN_SYM_ERROR_REPEAT, TSLexerMode, TSParseAction, TSStateId, TSSymbol,
};
use crate::lexer::FastLexer;
use crate::simd::LineIndex;

const MAX_VERSION_COUNT: usize = 6;
const MAX_VERSION_COUNT_OVERFLOW: usize = 4;
const MAX_SUMMARY_DEPTH: u32 = 16;
const LINK_NONE: u32 = u32::MAX;

const ERROR_COST_PER_RECOVERY: u32 = 500;
const ERROR_COST_PER_MISSING_TREE: u32 = 110;
const ERROR_COST_PER_SKIPPED_TREE: u32 = 100;
const ERROR_COST_PER_SKIPPED_LINE: u32 = 30;
const ERROR_COST_PER_SKIPPED_CHAR: u32 = 1;
const MAX_COST_DIFFERENCE: u32 = 18 * ERROR_COST_PER_SKIPPED_TREE;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FastParseError {
    SyntaxError,
    ScannerError,
}

#[derive(Clone, Copy)]
struct StackNode {
    state: TSStateId,
    position: u32,
    prev_node: u32,
    subtree: u32,
    extra_links_head: u32,
    dynamic_precedence: i32,
    error_cost: u32,
    node_count: u32,
}

#[derive(Clone, Copy)]
struct ExtraLink {
    prev_node: u32,
    subtree: u32,
    next: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HeadStatus {
    Active,
    Paused,
    Halted,
}

#[derive(Clone, Copy)]
struct StackHead {
    node: u32,
    ext_state_id: u32,
    status: HeadStatus,
    lookahead_when_paused: u32,
    lookahead_ext_when_paused: u32,
    node_count_at_last_error: u32,
    summary_start: u32,
    summary_len: u16,
}

#[derive(Clone, Copy)]
struct SummaryEntry {
    position: u32,
    depth: u32,
    state: TSStateId,
}

#[derive(Clone, Copy)]
struct ReduceActionEntry {
    symbol: TSSymbol,
    child_count: u8,
    dynamic_precedence: i16,
    production_id: u16,
}

#[derive(Clone, Copy)]
struct ErrorStatus {
    cost: u32,
    node_count: u32,
    dynamic_precedence: i32,
    is_in_error: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ErrorComparison {
    TakeLeft,
    PreferLeft,
    None,
    PreferRight,
    TakeRight,
}

#[derive(Clone, Copy)]
struct TokenCache {
    valid: bool,
    position: u32,
    ext_state_id: u32,
    parse_state: TSStateId,
    lex_mode: TSLexerMode,
    token_id: u32,
    token_ext_state_id: u32,
    is_keyword: bool,
}

impl Default for TokenCache {
    fn default() -> Self {
        Self {
            valid: false,
            position: 0,
            ext_state_id: 0,
            parse_state: 0,
            lex_mode: TSLexerMode {
                lex_state: 0,
                external_lex_state: 0,
                reserved_word_set_id: 0,
            },
            token_id: NODE_NONE,
            token_ext_state_id: 0,
            is_keyword: false,
        }
    }
}

struct GlrIter {
    node: u32,
    subtree_count: u32,
    subtrees: Vec<u32>,
}

/// Non-incremental flat-arena LR/GLR parser reusing Tree-sitter's compiled `TSLanguage`.
pub(crate) struct FastParser {
    lang: LangRef,
    lexer: FastLexer,
    scanner_payload: *mut c_void,
    scanner_dirty: bool,
    scanner_buf: [u8; TREE_SITTER_SERIALIZATION_BUFFER_SIZE],
    stack_nodes: Vec<StackNode>,
    extra_links: Vec<ExtraLink>,
    heads: Vec<StackHead>,
    pop_buf: Vec<u32>,
    trailing_extras: Vec<u32>,
    glr_paths: Vec<(u32, usize, usize)>,
    glr_subtrees: Vec<u32>,
    glr_iters: Vec<GlrIter>,
    glr_trailing2: Vec<u32>,
    summary_entries: Vec<SummaryEntry>,
    reduce_actions: Vec<ReduceActionEntry>,
    error_line_index: LineIndex,
    error_line_index_ready: bool,
    token_cache: TokenCache,
    finished_tree: u32,
    accept_count: usize,
    has_error: bool,
}

// SAFETY: Each `FastParser` exclusively owns its `scanner_payload` and never shares it across
// threads. `LangRef` is `Send + Sync`.
unsafe impl Send for FastParser {}

impl Drop for FastParser {
    fn drop(&mut self) {
        if !self.scanner_payload.is_null() {
            if let Some(destroy) = self.lang.raw().external_scanner.destroy {
                // SAFETY: `scanner_payload` was allocated by `external_scanner.create` for this
                // language and is destroyed exactly once here.
                unsafe { destroy(self.scanner_payload) };
            }
            self.scanner_payload = std::ptr::null_mut();
        }
    }
}

impl FastParser {
    pub(crate) fn new(lang: LangRef) -> Self {
        let scanner_payload = lang.raw().external_scanner.create.map_or_else(
            std::ptr::null_mut,
            // SAFETY: `external_scanner.create` is a valid C function pointer from `TSLanguage`.
            |create| unsafe { create() },
        );
        Self {
            lang,
            lexer: FastLexer::new(),
            scanner_payload,
            scanner_dirty: false,
            scanner_buf: [0u8; TREE_SITTER_SERIALIZATION_BUFFER_SIZE],
            stack_nodes: Vec::with_capacity(4096),
            extra_links: Vec::with_capacity(64),
            heads: Vec::with_capacity(16),
            pop_buf: Vec::with_capacity(32),
            trailing_extras: Vec::with_capacity(16),
            glr_paths: Vec::with_capacity(16),
            glr_subtrees: Vec::with_capacity(64),
            glr_iters: Vec::with_capacity(16),
            glr_trailing2: Vec::with_capacity(16),
            summary_entries: Vec::with_capacity(64),
            reduce_actions: Vec::with_capacity(16),
            error_line_index: LineIndex::new(),
            error_line_index_ready: false,
            token_cache: TokenCache::default(),
            finished_tree: NODE_NONE,
            accept_count: 0,
            has_error: false,
        }
    }

    #[inline(always)]
    pub(crate) fn language(&self) -> LangRef {
        self.lang
    }

    fn reset_state(&mut self, src: &[u8], arena: &mut FlatArena) {
        arena.clear();
        if self.scanner_dirty && !self.scanner_payload.is_null() {
            let ext = &self.lang.raw().external_scanner;
            if let Some(destroy) = ext.destroy {
                // SAFETY: `scanner_payload` was allocated by `external_scanner.create` for this
                // language and is exclusively owned by `self`.
                unsafe { destroy(self.scanner_payload) };
            }
            self.scanner_payload = ext.create.map_or_else(
                std::ptr::null_mut,
                // SAFETY: `external_scanner.create` is a valid C function pointer from
                // `TSLanguage`.
                |create| unsafe { create() },
            );
            self.scanner_dirty = false;
        }
        // SAFETY: `src` remains borrowed for the entire duration of `parse`, and `clear_input`
        // is called before `parse` returns.
        unsafe { self.lexer.set_input(src) };
        self.stack_nodes.clear();
        self.extra_links.clear();
        self.heads.clear();
        self.summary_entries.clear();
        self.reduce_actions.clear();
        self.error_line_index_ready = false;
        self.token_cache.valid = false;
        self.finished_tree = NODE_NONE;
        self.accept_count = 0;
        self.has_error = false;

        self.stack_nodes.push(StackNode {
            state: 1,
            position: 0,
            prev_node: LINK_NONE,
            subtree: NODE_NONE,
            extra_links_head: LINK_NONE,
            dynamic_precedence: 0,
            error_cost: 0,
            node_count: 0,
        });
        self.heads.push(StackHead {
            node: 0,
            ext_state_id: 0,
            status: HeadStatus::Active,
            lookahead_when_paused: NODE_NONE,
            lookahead_ext_when_paused: 0,
            node_count_at_last_error: 0,
            summary_start: 0,
            summary_len: 0,
        });
    }

    /// Parses `src` into `arena`. On success, `arena.root` is set to the root `FlatNode` ID.
    pub(crate) fn parse(
        &mut self,
        src: &[u8],
        arena: &mut FlatArena,
    ) -> Result<u32, FastParseError> {
        if u32::try_from(src.len()).is_err() {
            return Err(FastParseError::SyntaxError);
        }
        self.reset_state(src, arena);
        let result = self.parse_loop(arena);
        self.lexer.clear_input();
        result
    }

    fn parse_loop(&mut self, arena: &mut FlatArena) -> Result<u32, FastParseError> {
        let mut last_position: u32 = 0;

        loop {
            let mut version = if self.heads.len() == 1
                && self.heads[0].status == HeadStatus::Active
                && self.finished_tree == NODE_NONE
            {
                self.advance_single_head(arena)?;
                let pos = self.stack_nodes[self.heads[0].node as usize].position;
                if pos > last_position {
                    last_position = pos;
                    1usize
                } else {
                    usize::from(self.heads[0].status != HeadStatus::Active)
                }
            } else {
                0usize
            };

            while version < self.heads.len() {
                while self.heads[version].status == HeadStatus::Active {
                    self.advance(version, arena)?;

                    let pos = self.stack_nodes[self.heads[version].node as usize].position;
                    if pos > last_position || (version > 0 && pos == last_position) {
                        last_position = pos;
                        break;
                    }
                }
                version += 1;
            }

            let min_error_cost = self.condense_stack(arena);

            if self.finished_tree != NODE_NONE
                && arena.nodes[self.finished_tree as usize].error_cost < min_error_cost
            {
                arena.root = self.finished_tree;
                return Ok(self.finished_tree);
            }

            if self.heads.is_empty() {
                if self.finished_tree != NODE_NONE {
                    arena.root = self.finished_tree;
                    return Ok(self.finished_tree);
                }
                return Err(FastParseError::SyntaxError);
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn ensure_error_line_index(&mut self) {
        if !self.error_line_index_ready && !self.lexer.src_ptr.is_null() {
            // SAFETY: `src_ptr` is valid for `src_len` bytes during `parse`.
            let src = unsafe {
                std::slice::from_raw_parts(self.lexer.src_ptr, self.lexer.src_len as usize)
            };
            self.error_line_index.build(src);
            self.error_line_index_ready = true;
        }
    }

    #[inline(always)]
    fn count_newlines(&self, start_byte: u32, end_byte: u32) -> u32 {
        if start_byte >= end_byte {
            return 0;
        }
        if self.error_line_index_ready {
            return self
                .error_line_index
                .byte_to_line(end_byte)
                .saturating_sub(self.error_line_index.byte_to_line(start_byte));
        }
        let start = (start_byte as usize).min(self.lexer.src_len as usize);
        let end = (end_byte as usize).min(self.lexer.src_len as usize);
        if start >= end || self.lexer.src_ptr.is_null() {
            return 0;
        }
        // SAFETY: `src_ptr` is valid for `src_len` bytes during `parse`, and `start <= end <= src_len`.
        let slice =
            unsafe { std::slice::from_raw_parts(self.lexer.src_ptr.add(start), end - start) };
        let mut count = 0u32;
        for &b in slice {
            if b == b'\n' {
                count += 1;
            }
        }
        count
    }

    #[inline(always)]
    fn error_extent_cost(&self, start_byte: u32, end_byte: u32) -> u32 {
        let bytes = end_byte.saturating_sub(start_byte);
        let lines = self.count_newlines(start_byte, end_byte);
        ERROR_COST_PER_RECOVERY
            .saturating_add(ERROR_COST_PER_SKIPPED_CHAR.saturating_mul(bytes))
            .saturating_add(ERROR_COST_PER_SKIPPED_LINE.saturating_mul(lines))
    }

    #[inline(always)]
    fn push_stack(
        &mut self,
        version: usize,
        subtree_id: u32,
        next_state: TSStateId,
        new_pos: u32,
        arena: &FlatArena,
    ) {
        let prev = self.heads[version].node;
        let prev_sn = self.stack_nodes[prev as usize];
        let (sub_dp, sub_err, sub_nc) = if subtree_id == NODE_NONE {
            (0, 0, 0)
        } else {
            let sub = arena.nodes[subtree_id as usize];
            (
                sub.dynamic_precedence,
                sub.error_cost,
                stack_subtree_node_count(sub),
            )
        };
        let new_nc = prev_sn.node_count.saturating_add(sub_nc);
        let new_id = self.stack_nodes.len() as u32;
        self.stack_nodes.push(StackNode {
            state: next_state,
            position: new_pos,
            prev_node: prev,
            subtree: subtree_id,
            extra_links_head: LINK_NONE,
            dynamic_precedence: prev_sn.dynamic_precedence + sub_dp,
            error_cost: prev_sn.error_cost.saturating_add(sub_err),
            node_count: new_nc,
        });
        let head = &mut self.heads[version];
        if subtree_id == NODE_NONE {
            head.node_count_at_last_error = new_nc;
        }
        head.node = new_id;
    }

    #[inline(always)]
    fn head_error_cost(&self, version: usize) -> u32 {
        let head = self.heads[version];
        let node = self.stack_nodes[head.node as usize];
        let mut result = node.error_cost;
        if head.status == HeadStatus::Paused
            || (node.state == ERROR_STATE && node.subtree == NODE_NONE)
        {
            result = result.saturating_add(ERROR_COST_PER_RECOVERY);
        }
        result
    }

    #[inline(always)]
    fn head_node_count_since_error(&mut self, version: usize) -> u32 {
        let head = &mut self.heads[version];
        let nc = self.stack_nodes[head.node as usize].node_count;
        if nc < head.node_count_at_last_error {
            head.node_count_at_last_error = nc;
        }
        nc - head.node_count_at_last_error
    }

    #[inline(always)]
    fn version_status(&mut self, version: usize) -> ErrorStatus {
        let node_count = self.head_node_count_since_error(version);
        let head = self.heads[version];
        let node = self.stack_nodes[head.node as usize];
        let is_paused = head.status == HeadStatus::Paused;
        let mut cost = self.head_error_cost(version);
        if is_paused {
            cost = cost.saturating_add(ERROR_COST_PER_SKIPPED_TREE);
        }
        ErrorStatus {
            cost,
            node_count,
            dynamic_precedence: node.dynamic_precedence,
            is_in_error: is_paused || node.state == ERROR_STATE,
        }
    }

    fn has_advanced_since_error(&self, version: usize, arena: &FlatArena) -> bool {
        let head = self.heads[version];
        let mut node_id = head.node;
        if self.stack_nodes[node_id as usize].error_cost == 0 {
            return true;
        }
        loop {
            let sn = self.stack_nodes[node_id as usize];
            if sn.prev_node != LINK_NONE && sn.subtree != NODE_NONE {
                let sub = arena.nodes[sn.subtree as usize];
                if sub.end_byte > sub.start_byte {
                    return true;
                }
                if sn.node_count > head.node_count_at_last_error && sub.error_cost == 0 {
                    node_id = sn.prev_node;
                    continue;
                }
            }
            break;
        }
        false
    }

    fn lex(
        &mut self,
        version: usize,
        parse_state: TSStateId,
        position: u32,
        ext_state_id: u32,
        arena: &mut FlatArena,
    ) -> Result<(u32, u32), FastParseError> {
        let mut lex_mode = self.lang.lex_mode_for_state(parse_state);
        if lex_mode.lex_state == u16::MAX {
            return Ok((NODE_NONE, ext_state_id));
        }

        if self.token_cache.position == position
            && self.token_cache.valid
            && self.token_cache.lex_mode == lex_mode
            && (!self.token_cache.is_keyword || self.token_cache.parse_state == parse_state)
            && (lex_mode.external_lex_state == 0
                || arena.ext_states_eq(self.token_cache.ext_state_id, ext_state_id))
        {
            return Ok((
                self.token_cache.token_id,
                self.token_cache.token_ext_state_id,
            ));
        }

        self.lexer.reset(position);

        let mut found_external = false;
        let mut ext_state_changed = false;
        let mut new_ext_state_id = ext_state_id;
        let mut error_mode = parse_state == ERROR_STATE;
        let mut skipped_error = false;
        let mut error_start_pos = position;
        let mut error_end_pos = position;

        loop {
            let current_pos = self.lexer.pos();

            if lex_mode.external_lex_state != 0 {
                let lang = self.lang.raw();
                self.lexer.start();
                if let Some(deserialize) = lang.external_scanner.deserialize {
                    let state_bytes = arena.ext_state(ext_state_id);
                    // SAFETY: `scanner_payload` belongs to `self`, and `state_bytes` is a valid
                    // serialized scanner state buffer (or null with length 0).
                    unsafe {
                        deserialize(
                            self.scanner_payload,
                            if state_bytes.is_empty() {
                                std::ptr::null()
                            } else {
                                state_bytes.as_ptr() as *const c_char
                            },
                            state_bytes.len() as u32,
                        );
                    }
                }
                let valid_syms = self
                    .lang
                    .enabled_external_tokens(lex_mode.external_lex_state);
                let scanned = lang.external_scanner.scan.is_some_and(|scan| {
                    self.scanner_dirty = true;
                    // SAFETY: `scanner_payload`, `&mut self.lexer.data`, and `valid_syms` are valid
                    // for the duration of the external scanner call.
                    unsafe { scan(self.scanner_payload, &raw mut self.lexer.data, valid_syms) }
                });
                self.lexer.finish();

                if scanned {
                    let ext_len = lang.external_scanner.serialize.map_or(0, |serialize| {
                        // SAFETY: `scanner_buf` has size `TREE_SITTER_SERIALIZATION_BUFFER_SIZE`.
                        unsafe {
                            serialize(
                                self.scanner_payload,
                                self.scanner_buf.as_mut_ptr() as *mut c_char,
                            ) as usize
                        }
                    });
                    if ext_len > TREE_SITTER_SERIALIZATION_BUFFER_SIZE {
                        return Err(FastParseError::ScannerError);
                    }
                    let prev_bytes = arena.ext_state(ext_state_id);
                    let state_changed = prev_bytes != &self.scanner_buf[..ext_len];

                    let mut accept_ext = true;
                    if self.lexer.token_end() <= current_pos && !state_changed {
                        let sym = self.lang.external_symbol(self.lexer.data.result_symbol);
                        let next_ps = self.lang.next_state(parse_state, sym);
                        let is_extra = next_ps == parse_state;
                        if error_mode || !self.has_advanced_since_error(version, arena) || is_extra
                        {
                            accept_ext = false;
                        }
                    }

                    if accept_ext {
                        found_external = true;
                        ext_state_changed = state_changed;
                        if state_changed {
                            new_ext_state_id = arena.push_ext_state(&self.scanner_buf[..ext_len]);
                        }
                        break;
                    }
                }

                self.lexer.reset(current_pos);
            }

            self.lexer.start();
            // SAFETY: `lex_fn` is the valid C lexer function from `TSLanguage`, and
            // `&mut self.lexer.data` is backed by the live input slice.
            let found =
                unsafe { (self.lang.raw().lex_fn)(&raw mut self.lexer.data, lex_mode.lex_state) };
            self.lexer.finish();
            if found {
                break;
            }

            if !error_mode {
                error_mode = true;
                lex_mode = self.lang.lex_mode_for_state(ERROR_STATE);
                self.lexer.reset(position);
                continue;
            }

            if !skipped_error {
                skipped_error = true;
                error_start_pos = self.lexer.token_start();
                error_end_pos = error_start_pos;
            }

            if self.lexer.pos() == error_end_pos {
                if self.lexer.cur_ptr >= self.lexer.end_ptr {
                    self.lexer.data.result_symbol = TS_BUILTIN_SYM_ERROR;
                    break;
                }
                // SAFETY: `&mut self.lexer.data` is the leading `TSLexer` field of `self.lexer`.
                unsafe {
                    (self.lexer.data.advance)(&raw mut self.lexer.data, false);
                }
            }

            error_end_pos = self.lexer.pos();
        }

        if skipped_error {
            let err_cost = self.error_extent_cost(error_start_pos, error_end_pos);
            let node_id = arena.push_node(FlatNode {
                raw_symbol: TS_BUILTIN_SYM_ERROR,
                production_id: 0,
                flags: FLAG_VISIBLE | FLAG_NAMED | FLAG_HAS_ERROR,
                child_count: 0,
                start_byte: error_start_pos,
                end_byte: error_end_pos,
                children_start: 0,
                dynamic_precedence: 0,
                error_cost: err_cost,
                visible_descendant_count: 0,
            });
            return Ok((node_id, ext_state_id));
        }

        let mut is_keyword = false;
        let mut symbol = self.lexer.data.result_symbol;
        let token_start_ptr = self.lexer.token_start_ptr;
        let token_end_ptr = self.lexer.token_end_ptr;
        let token_start = self.lexer.token_start();
        let token_end = self.lexer.token_end();

        if found_external {
            symbol = self.lang.external_symbol(symbol);
        } else {
            let lang = self.lang.raw();
            if symbol == lang.keyword_capture_token
                && symbol != 0
                && let Some(kw_fn) = lang.keyword_lex_fn
            {
                self.lexer.reset_to_ptr(token_start_ptr);
                self.lexer.start();
                // SAFETY: `kw_fn` is the valid C keyword lexer function from `TSLanguage`.
                is_keyword = unsafe { kw_fn(&raw mut self.lexer.data, 0) };
                self.lexer.finish();
                if is_keyword
                    && self.lexer.token_end_ptr == token_end_ptr
                    && (self
                        .lang
                        .has_actions(parse_state, self.lexer.data.result_symbol)
                        || self
                            .lang
                            .is_reserved_word(parse_state, self.lexer.data.result_symbol))
                {
                    symbol = self.lexer.data.result_symbol;
                }
            }
        }

        let meta = self.lang.symbol_metadata(symbol);
        let mut flags = 0u16;
        if symbol == TS_BUILTIN_SYM_END {
            flags |= FLAG_EXTRA;
        } else {
            if meta.visible {
                flags |= FLAG_VISIBLE;
            }
            if meta.named {
                flags |= FLAG_NAMED;
            }
        }
        if is_keyword {
            flags |= FLAG_IS_KEYWORD;
        }
        if found_external {
            flags |= FLAG_HAS_EXTERNAL;
            if ext_state_changed {
                flags |= FLAG_EXT_STATE_CHANGED;
            }
        }

        let node_id = arena.push_node(FlatNode {
            raw_symbol: symbol,
            production_id: 0,
            flags,
            child_count: 0,
            start_byte: token_start,
            end_byte: token_end,
            children_start: 0,
            dynamic_precedence: 0,
            error_cost: 0,
            visible_descendant_count: 0,
        });

        self.token_cache = TokenCache {
            valid: true,
            position,
            ext_state_id,
            parse_state,
            lex_mode,
            token_id: node_id,
            token_ext_state_id: new_ext_state_id,
            is_keyword,
        };

        Ok((node_id, new_ext_state_id))
    }

    /// Tight deterministic single-head LR loop: stays in registers across consecutive shifts and
    /// reduces without returning to `parse_loop` or calling `condense_stack` until a GLR split,
    /// `ACCEPT`, `RECOVER`, or pause occurs.
    fn advance_single_head(&mut self, arena: &mut FlatArena) -> Result<(), FastParseError> {
        let mut head_node = self.heads[0].node;
        let mut state = self.stack_nodes[head_node as usize].state;
        let mut position = self.stack_nodes[head_node as usize].position;
        let mut ext_state_id = self.heads[0].ext_state_id;

        let mut lookahead = NODE_NONE;
        let mut lookahead_sym = TS_BUILTIN_SYM_END;
        let mut lookahead_ext_state = ext_state_id;
        let mut needs_lex = true;

        loop {
            if needs_lex {
                needs_lex = false;
                let (tok, new_ext) = self.lex(0, state, position, ext_state_id, arena)?;
                lookahead = tok;
                lookahead_ext_state = new_ext;
                lookahead_sym = if lookahead == NODE_NONE {
                    TS_BUILTIN_SYM_END
                } else {
                    arena.nodes[lookahead as usize].raw_symbol
                };
            }

            let actions = self.lang.table_actions(state, lookahead_sym);

            if actions.len() == 1 {
                let action = actions[0];
                // SAFETY: `action_type` is the common leading `u8` tag of `TSParseAction`.
                let ty = unsafe { action.action_type };
                if ty == TS_ACTION_SHIFT {
                    // SAFETY: Tag `TS_ACTION_SHIFT` selects `action.shift`.
                    let sh = unsafe { action.shift };
                    if !sh.repetition {
                        let next_state = if sh.extra { state } else { sh.state };
                        let mut tok_id = lookahead;
                        let tok_node = arena.nodes[tok_id as usize];
                        if sh.extra != tok_node.is_extra() {
                            let mut cloned = tok_node;
                            if sh.extra {
                                cloned.flags |= FLAG_EXTRA;
                            } else {
                                cloned.flags &= !FLAG_EXTRA;
                            }
                            tok_id = arena.push_node(cloned);
                        }
                        let end_pos = tok_node.end_byte;
                        let prev_sn = self.stack_nodes[head_node as usize];
                        let new_nc = if self.has_error {
                            prev_sn
                                .node_count
                                .saturating_add(stack_subtree_node_count(tok_node))
                        } else {
                            prev_sn.node_count + u32::from(tok_node.is_visible())
                        };
                        let new_id = self.stack_nodes.len() as u32;
                        self.stack_nodes.push(StackNode {
                            state: next_state,
                            position: end_pos,
                            prev_node: head_node,
                            subtree: tok_id,
                            extra_links_head: LINK_NONE,
                            dynamic_precedence: prev_sn.dynamic_precedence,
                            error_cost: prev_sn.error_cost.saturating_add(tok_node.error_cost),
                            node_count: new_nc,
                        });
                        head_node = new_id;
                        self.heads[0].node = new_id;
                        if tok_node.has_external() {
                            ext_state_id = lookahead_ext_state;
                            self.heads[0].ext_state_id = ext_state_id;
                        }
                        state = next_state;
                        position = end_pos;
                        needs_lex = true;
                        continue;
                    }
                } else if ty == TS_ACTION_REDUCE {
                    // SAFETY: Tag `TS_ACTION_REDUCE` selects `action.reduce`.
                    let red = unsafe { action.reduce };
                    let end_of_non_terminal_extra = lookahead == NODE_NONE;
                    if self.reduce_inplace_single_head(
                        0,
                        red.symbol,
                        u32::from(red.child_count),
                        i32::from(red.dynamic_precedence),
                        red.production_id,
                        end_of_non_terminal_extra,
                        arena,
                    ) {
                        head_node = self.heads[0].node;
                        let sn = self.stack_nodes[head_node as usize];
                        state = sn.state;
                        position = sn.position;
                        if lookahead == NODE_NONE {
                            needs_lex = true;
                        }
                        continue;
                    }
                } else if ty == TS_ACTION_ACCEPT {
                    self.accept(0, lookahead, arena);
                    return Ok(());
                }
            }

            return self.advance_from(0, state, lookahead, lookahead_ext_state, actions, arena);
        }
    }

    fn advance(&mut self, version: usize, arena: &mut FlatArena) -> Result<(), FastParseError> {
        let state = self.stack_nodes[self.heads[version].node as usize].state;
        let position = self.stack_nodes[self.heads[version].node as usize].position;
        let ext_state_id = self.heads[version].ext_state_id;

        let (lookahead, lookahead_ext_state) =
            self.lex(version, state, position, ext_state_id, arena)?;
        let actions = if lookahead == NODE_NONE {
            self.lang.table_actions(state, TS_BUILTIN_SYM_END)
        } else {
            let sym = arena.nodes[lookahead as usize].raw_symbol;
            self.lang.table_actions(state, sym)
        };
        self.advance_from(
            version,
            state,
            lookahead,
            lookahead_ext_state,
            actions,
            arena,
        )
    }

    fn advance_from(
        &mut self,
        version: usize,
        mut state: TSStateId,
        mut lookahead: u32,
        mut lookahead_ext_state: u32,
        mut actions: &'static [TSParseAction],
        arena: &mut FlatArena,
    ) -> Result<(), FastParseError> {
        let position = self.stack_nodes[self.heads[version].node as usize].position;
        let ext_state_id = self.heads[version].ext_state_id;
        let mut have_actions = true;
        let mut needs_lex = false;

        loop {
            if !have_actions {
                actions = if needs_lex {
                    needs_lex = false;
                    let (tok, new_ext) = self.lex(version, state, position, ext_state_id, arena)?;
                    lookahead = tok;
                    lookahead_ext_state = new_ext;
                    if lookahead == NODE_NONE {
                        self.lang.table_actions(state, TS_BUILTIN_SYM_END)
                    } else {
                        let sym = arena.nodes[lookahead as usize].raw_symbol;
                        self.lang.table_actions(state, sym)
                    }
                } else if lookahead == NODE_NONE {
                    self.lang.table_actions(state, TS_BUILTIN_SYM_END)
                } else {
                    let sym = arena.nodes[lookahead as usize].raw_symbol;
                    self.lang.table_actions(state, sym)
                };
            }
            have_actions = false;

            // Fast path: single deterministic action (~92% of all LR steps).
            if actions.len() == 1 {
                let action = actions[0];
                // SAFETY: `action_type` is the common leading `u8` tag of `TSParseAction`.
                let ty = unsafe { action.action_type };
                if ty == TS_ACTION_SHIFT {
                    // SAFETY: Tag `TS_ACTION_SHIFT` selects `action.shift`.
                    let sh = unsafe { action.shift };
                    if !sh.repetition {
                        let next_state = if sh.extra { state } else { sh.state };
                        let mut tok_id = lookahead;
                        let tok_node = arena.nodes[tok_id as usize];
                        if sh.extra != tok_node.is_extra() {
                            let mut cloned = tok_node;
                            if sh.extra {
                                cloned.flags |= FLAG_EXTRA;
                            } else {
                                cloned.flags &= !FLAG_EXTRA;
                            }
                            tok_id = arena.push_node(cloned);
                        }
                        let end_pos = arena.nodes[tok_id as usize].end_byte;
                        self.push_stack(version, tok_id, next_state, end_pos, arena);
                        if tok_node.has_external() {
                            self.heads[version].ext_state_id = lookahead_ext_state;
                        }
                        return Ok(());
                    }
                } else if ty == TS_ACTION_REDUCE && self.heads.len() == 1 {
                    // SAFETY: Tag `TS_ACTION_REDUCE` selects `action.reduce`.
                    let red = unsafe { action.reduce };
                    let end_of_non_terminal_extra = lookahead == NODE_NONE;
                    if self.reduce_inplace_single_head(
                        version,
                        red.symbol,
                        u32::from(red.child_count),
                        i32::from(red.dynamic_precedence),
                        red.production_id,
                        end_of_non_terminal_extra,
                        arena,
                    ) {
                        state = self.stack_nodes[self.heads[version].node as usize].state;
                        if lookahead == NODE_NONE {
                            needs_lex = true;
                        }
                        continue;
                    }
                }
            }

            let mut did_reduce = false;
            let mut last_reduction_version: Option<usize> = None;

            for &action in actions {
                // SAFETY: `action_type` is the common leading `u8` tag of `TSParseAction`.
                let ty = unsafe { action.action_type };
                match ty {
                    TS_ACTION_SHIFT => {
                        // SAFETY: Tag `TS_ACTION_SHIFT` selects `action.shift`.
                        let sh = unsafe { action.shift };
                        if sh.repetition {
                            continue;
                        }
                        let next_state = if sh.extra { state } else { sh.state };
                        let mut tok_id = lookahead;
                        let tok_node = arena.nodes[tok_id as usize];
                        if sh.extra != tok_node.is_extra() {
                            let mut cloned = tok_node;
                            if sh.extra {
                                cloned.flags |= FLAG_EXTRA;
                            } else {
                                cloned.flags &= !FLAG_EXTRA;
                            }
                            tok_id = arena.push_node(cloned);
                        }
                        let end_pos = arena.nodes[tok_id as usize].end_byte;
                        self.push_stack(version, tok_id, next_state, end_pos, arena);
                        if arena.nodes[tok_id as usize].has_external() {
                            self.heads[version].ext_state_id = lookahead_ext_state;
                        }
                        return Ok(());
                    }
                    TS_ACTION_REDUCE => {
                        // SAFETY: Tag `TS_ACTION_REDUCE` selects `action.reduce`.
                        let red = unsafe { action.reduce };
                        let end_of_non_terminal_extra = lookahead == NODE_NONE;
                        let red_ver = self.reduce(
                            version,
                            red.symbol,
                            u32::from(red.child_count),
                            i32::from(red.dynamic_precedence),
                            red.production_id,
                            end_of_non_terminal_extra,
                            arena,
                        );
                        did_reduce = true;
                        if let Some(rv) = red_ver {
                            last_reduction_version = Some(rv);
                        }
                    }
                    TS_ACTION_ACCEPT => {
                        self.accept(version, lookahead, arena);
                        return Ok(());
                    }
                    TS_ACTION_RECOVER => {
                        self.recover(version, lookahead, lookahead_ext_state, arena);
                        return Ok(());
                    }
                    _ => {}
                }
            }

            if let Some(rv) = last_reduction_version {
                self.heads[version] = self.heads[rv];
                let _ = self.heads.remove(rv);
                state = self.stack_nodes[self.heads[version].node as usize].state;
                if lookahead == NODE_NONE {
                    needs_lex = true;
                }
                continue;
            }

            if did_reduce {
                self.heads[version].status = HeadStatus::Halted;
                return Ok(());
            }

            if lookahead != NODE_NONE {
                let tok = arena.nodes[lookahead as usize];
                let kw_cap = self.lang.raw().keyword_capture_token;
                if tok.is_keyword()
                    && tok.raw_symbol != kw_cap
                    && !self.lang.is_reserved_word(state, tok.raw_symbol)
                {
                    let cap_actions = self.lang.table_actions(state, kw_cap);
                    if !cap_actions.is_empty() {
                        let meta = self.lang.symbol_metadata(kw_cap);
                        let mut cloned = tok;
                        cloned.raw_symbol = kw_cap;
                        cloned.flags = (cloned.flags & !(FLAG_VISIBLE | FLAG_NAMED))
                            | if meta.visible { FLAG_VISIBLE } else { 0 }
                            | if meta.named { FLAG_NAMED } else { 0 };
                        lookahead = arena.push_node(cloned);
                        continue;
                    }
                }
            }

            if state == ERROR_STATE {
                self.recover(version, lookahead, lookahead_ext_state, arena);
                return Ok(());
            }

            // Pause this version with its lookahead; `condense_stack` will either discard it
            // if another version succeeds, or resume it into error recovery.
            let nc = self.stack_nodes[self.heads[version].node as usize].node_count;
            let head = &mut self.heads[version];
            head.status = HeadStatus::Paused;
            head.lookahead_when_paused = lookahead;
            head.lookahead_ext_when_paused = lookahead_ext_state;
            head.node_count_at_last_error = nc;
            return Ok(());
        }
    }

    #[inline]
    fn reduce_inplace_single_head(
        &mut self,
        version: usize,
        symbol: TSSymbol,
        count: u32,
        dynamic_precedence: i32,
        production_id: u16,
        end_of_non_terminal_extra: bool,
        arena: &mut FlatArena,
    ) -> bool {
        let mut cur = self.heads[version].node;

        // Ultra-fast path for unary/binary clean reductions (no extras, no GLR links, no errors).
        if !self.has_error {
            if count == 1 {
                let sn = self.stack_nodes[cur as usize];
                if sn.extra_links_head == LINK_NONE && sn.prev_node != LINK_NONE {
                    let sub = sn.subtree;
                    if sub != NODE_NONE {
                        let cn = arena.nodes[sub as usize];
                        if !cn.is_extra() {
                            let base_node = sn.prev_node;
                            let base_sn = self.stack_nodes[base_node as usize];
                            let next_state = self.lang.goto_state(base_sn.state, symbol);
                            let is_extra = end_of_non_terminal_extra && next_state == base_sn.state;
                            let children_start = arena.children.len() as u32;
                            arena.children.push(sub);
                            let meta = self.lang.symbol_metadata(symbol);
                            let mut flags = cn.flags & (FLAG_HAS_EXTERNAL | FLAG_EXT_STATE_CHANGED);
                            if meta.visible {
                                flags |= FLAG_VISIBLE;
                            }
                            if meta.named {
                                flags |= FLAG_NAMED;
                            }
                            if is_extra {
                                flags |= FLAG_EXTRA;
                            }
                            let total_dp = dynamic_precedence + cn.dynamic_precedence;
                            let vis_desc = cn.visible_descendant_count + u32::from(cn.is_visible());
                            let parent_id = arena.push_node(FlatNode {
                                raw_symbol: symbol,
                                production_id,
                                flags,
                                child_count: 1,
                                start_byte: cn.start_byte,
                                end_byte: cn.end_byte,
                                children_start,
                                dynamic_precedence: total_dp,
                                error_cost: 0,
                                visible_descendant_count: vis_desc,
                            });
                            if self.extra_links.is_empty() {
                                self.stack_nodes.truncate(base_node as usize + 1);
                            }
                            let new_id = self.stack_nodes.len() as u32;
                            self.stack_nodes.push(StackNode {
                                state: next_state,
                                position: cn.end_byte,
                                prev_node: base_node,
                                subtree: parent_id,
                                extra_links_head: LINK_NONE,
                                dynamic_precedence: base_sn.dynamic_precedence + total_dp,
                                error_cost: base_sn.error_cost,
                                node_count: base_sn.node_count + vis_desc + u32::from(meta.visible),
                            });
                            self.heads[version].node = new_id;
                            return true;
                        }
                    }
                }
            } else if count == 2 {
                let sn1 = self.stack_nodes[cur as usize];
                if sn1.extra_links_head == LINK_NONE && sn1.prev_node != LINK_NONE {
                    let sub1 = sn1.subtree;
                    let sn0 = self.stack_nodes[sn1.prev_node as usize];
                    if sub1 != NODE_NONE
                        && sn0.extra_links_head == LINK_NONE
                        && sn0.prev_node != LINK_NONE
                    {
                        let sub0 = sn0.subtree;
                        if sub0 != NODE_NONE {
                            let cn1 = arena.nodes[sub1 as usize];
                            let cn0 = arena.nodes[sub0 as usize];
                            if !cn1.is_extra() && !cn0.is_extra() {
                                let base_node = sn0.prev_node;
                                let base_sn = self.stack_nodes[base_node as usize];
                                let next_state = self.lang.goto_state(base_sn.state, symbol);
                                let is_extra =
                                    end_of_non_terminal_extra && next_state == base_sn.state;
                                let children_start = arena.children.len() as u32;
                                arena.children.push(sub0);
                                arena.children.push(sub1);
                                let meta = self.lang.symbol_metadata(symbol);
                                let mut flags = (cn0.flags | cn1.flags)
                                    & (FLAG_HAS_EXTERNAL | FLAG_EXT_STATE_CHANGED);
                                if meta.visible {
                                    flags |= FLAG_VISIBLE;
                                }
                                if meta.named {
                                    flags |= FLAG_NAMED;
                                }
                                if is_extra {
                                    flags |= FLAG_EXTRA;
                                }
                                let total_dp = dynamic_precedence
                                    + cn0.dynamic_precedence
                                    + cn1.dynamic_precedence;
                                let vis_desc = cn0.visible_descendant_count
                                    + u32::from(cn0.is_visible())
                                    + cn1.visible_descendant_count
                                    + u32::from(cn1.is_visible());
                                let parent_id = arena.push_node(FlatNode {
                                    raw_symbol: symbol,
                                    production_id,
                                    flags,
                                    child_count: 2,
                                    start_byte: cn0.start_byte,
                                    end_byte: cn1.end_byte,
                                    children_start,
                                    dynamic_precedence: total_dp,
                                    error_cost: 0,
                                    visible_descendant_count: vis_desc,
                                });
                                if self.extra_links.is_empty() {
                                    self.stack_nodes.truncate(base_node as usize + 1);
                                }
                                let new_id = self.stack_nodes.len() as u32;
                                self.stack_nodes.push(StackNode {
                                    state: next_state,
                                    position: cn1.end_byte,
                                    prev_node: base_node,
                                    subtree: parent_id,
                                    extra_links_head: LINK_NONE,
                                    dynamic_precedence: base_sn.dynamic_precedence + total_dp,
                                    error_cost: base_sn.error_cost,
                                    node_count: base_sn.node_count
                                        + vis_desc
                                        + u32::from(meta.visible),
                                });
                                self.heads[version].node = new_id;
                                return true;
                            }
                        }
                    }
                }
            }
        }

        let mut non_extra_popped = 0u32;
        let mut saw_extra = false;
        self.pop_buf.clear();

        while non_extra_popped < count {
            let sn = self.stack_nodes[cur as usize];
            if sn.extra_links_head != LINK_NONE {
                return false;
            }
            if sn.prev_node == LINK_NONE {
                break;
            }
            let sub = sn.subtree;
            if sub == NODE_NONE {
                non_extra_popped += 1;
            } else {
                self.pop_buf.push(sub);
                if arena.nodes[sub as usize].is_extra() {
                    saw_extra = true;
                } else {
                    non_extra_popped += 1;
                }
            }
            cur = sn.prev_node;
        }

        self.pop_buf.reverse();
        let base_node = cur;
        let base_sn = self.stack_nodes[base_node as usize];

        let has_trailing_extras = if saw_extra {
            self.trailing_extras.clear();
            while let Some(&last) = self.pop_buf.last() {
                if arena.nodes[last as usize].is_extra() {
                    self.trailing_extras.push(last);
                    let _ = self.pop_buf.pop();
                } else {
                    break;
                }
            }
            if self.trailing_extras.is_empty() {
                false
            } else {
                self.trailing_extras.reverse();
                true
            }
        } else {
            false
        };

        let next_state = self.lang.goto_state(base_sn.state, symbol);
        let is_extra = end_of_non_terminal_extra && next_state == base_sn.state;
        let parent_id = self.make_parent_node(
            symbol,
            &self.pop_buf,
            production_id,
            dynamic_precedence,
            is_extra,
            base_sn.position,
            arena,
        );
        let parent_end = arena.nodes[parent_id as usize].end_byte;

        if self.extra_links.is_empty() {
            self.stack_nodes.truncate(base_node as usize + 1);
        }
        self.heads[version].node = base_node;
        self.push_stack(version, parent_id, next_state, parent_end, arena);
        if has_trailing_extras {
            for i in 0..self.trailing_extras.len() {
                let ex = self.trailing_extras[i];
                let ex_end = arena.nodes[ex as usize].end_byte;
                self.push_stack(version, ex, next_state, ex_end, arena);
            }
        }
        true
    }

    #[inline]
    fn reduce(
        &mut self,
        version: usize,
        symbol: TSSymbol,
        count: u32,
        dynamic_precedence: i32,
        production_id: u16,
        end_of_non_terminal_extra: bool,
        arena: &mut FlatArena,
    ) -> Option<usize> {
        let initial_version_count = self.heads.len();

        let head = self.heads[version];
        let mut cur = head.node;
        let mut non_extra_popped = 0u32;
        self.pop_buf.clear();
        let mut hit_multi_link = false;

        while non_extra_popped < count {
            let sn = self.stack_nodes[cur as usize];
            if sn.extra_links_head != LINK_NONE {
                hit_multi_link = true;
                break;
            }
            if sn.prev_node == LINK_NONE {
                break;
            }
            let sub = sn.subtree;
            if sub == NODE_NONE {
                non_extra_popped += 1;
            } else {
                self.pop_buf.push(sub);
                if !arena.nodes[sub as usize].is_extra() {
                    non_extra_popped += 1;
                }
            }
            cur = sn.prev_node;
        }

        if !hit_multi_link {
            self.pop_buf.reverse();
            let base_node = cur;
            let base_state = self.stack_nodes[base_node as usize].state;
            let base_pos = self.stack_nodes[base_node as usize].position;

            self.trailing_extras.clear();
            while let Some(&last) = self.pop_buf.last() {
                if arena.nodes[last as usize].is_extra() {
                    self.trailing_extras.push(last);
                    let _ = self.pop_buf.pop();
                } else {
                    break;
                }
            }
            self.trailing_extras.reverse();

            let next_state = self.lang.next_state(base_state, symbol);
            let is_extra = end_of_non_terminal_extra && next_state == base_state;
            let parent_id = self.make_parent_node(
                symbol,
                &self.pop_buf,
                production_id,
                dynamic_precedence,
                is_extra,
                base_pos,
                arena,
            );
            let parent_end = arena.nodes[parent_id as usize].end_byte;

            let new_ver = self.heads.len();
            self.heads.push(StackHead {
                node: base_node,
                ext_state_id: head.ext_state_id,
                status: HeadStatus::Active,
                lookahead_when_paused: NODE_NONE,
                lookahead_ext_when_paused: 0,
                node_count_at_last_error: head.node_count_at_last_error,
                summary_start: 0,
                summary_len: 0,
            });
            self.push_stack(new_ver, parent_id, next_state, parent_end, arena);
            for i in 0..self.trailing_extras.len() {
                let ex = self.trailing_extras[i];
                let ex_end = arena.nodes[ex as usize].end_byte;
                self.push_stack(new_ver, ex, next_state, ex_end, arena);
            }

            for j in 0..new_ver {
                if j == version {
                    continue;
                }
                if self.try_merge(j, new_ver, arena) {
                    return (self.heads.len() > initial_version_count)
                        .then_some(initial_version_count);
                }
            }

            return (self.heads.len() > initial_version_count).then_some(initial_version_count);
        }

        self.reduce_glr(
            version,
            symbol,
            count,
            dynamic_precedence,
            production_id,
            end_of_non_terminal_extra,
            arena,
        )
    }

    #[cold]
    #[inline(never)]
    fn reduce_glr(
        &mut self,
        version: usize,
        symbol: TSSymbol,
        count: u32,
        dynamic_precedence: i32,
        production_id: u16,
        end_of_non_terminal_extra: bool,
        arena: &mut FlatArena,
    ) -> Option<usize> {
        let initial_version_count = self.heads.len();
        let orig_head = self.heads[version];

        self.collect_pop_paths(orig_head.node, count, arena);

        // Group paths by `base_node` while preserving first-seen `base_node` order (matching
        // Tree-sitter's `stack__iter`, where primary links precede extra links).
        let mut idx = 0;
        while idx < self.glr_paths.len() {
            let (base_node, start, len) = self.glr_paths[idx];
            if base_node == LINK_NONE {
                idx += 1;
                continue;
            }
            if self.heads.len() > MAX_VERSION_COUNT + MAX_VERSION_COUNT_OVERFLOW {
                for p in &mut self.glr_paths[idx..] {
                    if p.0 == base_node {
                        p.0 = LINK_NONE;
                    }
                }
                idx += 1;
                continue;
            }

            let base_state = self.stack_nodes[base_node as usize].state;
            let base_pos = self.stack_nodes[base_node as usize].position;
            let next_state = self.lang.next_state(base_state, symbol);
            let is_extra = end_of_non_terminal_extra && next_state == base_state;

            self.pop_buf.clear();
            self.pop_buf
                .extend_from_slice(&self.glr_subtrees[start..start + len]);
            self.trailing_extras.clear();
            while let Some(&last) = self.pop_buf.last() {
                if arena.nodes[last as usize].is_extra() {
                    self.trailing_extras.push(last);
                    let _ = self.pop_buf.pop();
                } else {
                    break;
                }
            }
            self.trailing_extras.reverse();

            let mut best_parent = self.make_parent_node(
                symbol,
                &self.pop_buf,
                production_id,
                dynamic_precedence,
                is_extra,
                base_pos,
                arena,
            );

            self.glr_paths[idx].0 = LINK_NONE;
            idx += 1;
            for j in idx..self.glr_paths.len() {
                if self.glr_paths[j].0 != base_node {
                    continue;
                }
                let (_, s2, l2) = self.glr_paths[j];
                self.glr_paths[j].0 = LINK_NONE;
                self.pop_buf.clear();
                self.pop_buf
                    .extend_from_slice(&self.glr_subtrees[s2..s2 + l2]);
                self.glr_trailing2.clear();
                while let Some(&last) = self.pop_buf.last() {
                    if arena.nodes[last as usize].is_extra() {
                        self.glr_trailing2.push(last);
                        let _ = self.pop_buf.pop();
                    } else {
                        break;
                    }
                }
                self.glr_trailing2.reverse();

                let cand = self.make_parent_node(
                    symbol,
                    &self.pop_buf,
                    production_id,
                    dynamic_precedence,
                    is_extra,
                    base_pos,
                    arena,
                );
                if select_tree(best_parent, cand, arena) {
                    best_parent = cand;
                    std::mem::swap(&mut self.trailing_extras, &mut self.glr_trailing2);
                }
            }

            let parent_end = arena.nodes[best_parent as usize].end_byte;
            let new_ver = self.heads.len();
            self.heads.push(StackHead {
                node: base_node,
                ext_state_id: orig_head.ext_state_id,
                status: HeadStatus::Active,
                lookahead_when_paused: NODE_NONE,
                lookahead_ext_when_paused: 0,
                node_count_at_last_error: orig_head.node_count_at_last_error,
                summary_start: 0,
                summary_len: 0,
            });
            self.push_stack(new_ver, best_parent, next_state, parent_end, arena);
            for j in 0..self.trailing_extras.len() {
                let ex = self.trailing_extras[j];
                let ex_end = arena.nodes[ex as usize].end_byte;
                self.push_stack(new_ver, ex, next_state, ex_end, arena);
            }

            for j in 0..new_ver {
                if j == version {
                    continue;
                }
                if self.try_merge(j, new_ver, arena) {
                    break;
                }
            }
        }

        (self.heads.len() > initial_version_count).then_some(initial_version_count)
    }

    fn collect_pop_paths(&mut self, start_node: u32, count: u32, arena: &FlatArena) {
        self.glr_paths.clear();
        self.glr_subtrees.clear();
        self.glr_iters.clear();
        self.glr_iters.push(GlrIter {
            node: start_node,
            subtree_count: 0,
            subtrees: Vec::with_capacity(count as usize + 2),
        });

        while !self.glr_iters.is_empty() {
            let mut i = 0;
            let mut size = self.glr_iters.len();
            while i < size {
                let it_node = self.glr_iters[i].node;
                let it_count = self.glr_iters[i].subtree_count;
                let sn = self.stack_nodes[it_node as usize];

                if it_count == count || sn.prev_node == LINK_NONE {
                    if it_count == count {
                        let mut subs = std::mem::take(&mut self.glr_iters[i].subtrees);
                        subs.reverse();
                        let start = self.glr_subtrees.len();
                        self.glr_subtrees.extend_from_slice(&subs);
                        self.glr_paths.push((it_node, start, subs.len()));
                    }
                    drop(self.glr_iters.remove(i));
                    size -= 1;
                    continue;
                }

                let mut ex = sn.extra_links_head;
                while ex != LINK_NONE {
                    let link = self.extra_links[ex as usize];
                    if self.glr_iters.len() < 64 {
                        let mut cloned_subs = self.glr_iters[i].subtrees.clone();
                        let mut next_cnt = it_count;
                        if link.subtree == NODE_NONE {
                            next_cnt += 1;
                        } else {
                            cloned_subs.push(link.subtree);
                            if !arena.nodes[link.subtree as usize].is_extra() {
                                next_cnt += 1;
                            }
                        }
                        self.glr_iters.push(GlrIter {
                            node: link.prev_node,
                            subtree_count: next_cnt,
                            subtrees: cloned_subs,
                        });
                    }
                    ex = link.next;
                }

                let it = &mut self.glr_iters[i];
                it.node = sn.prev_node;
                if sn.subtree == NODE_NONE {
                    it.subtree_count += 1;
                } else {
                    it.subtrees.push(sn.subtree);
                    if !arena.nodes[sn.subtree as usize].is_extra() {
                        it.subtree_count += 1;
                    }
                }
                i += 1;
            }
        }
    }

    #[inline(always)]
    fn make_parent_node(
        &self,
        symbol: TSSymbol,
        children: &[u32],
        production_id: u16,
        dynamic_precedence: i32,
        is_extra: bool,
        fallback_pos: u32,
        arena: &mut FlatArena,
    ) -> u32 {
        let children_start = arena.children.len() as u32;
        let child_count = children.len() as u16;
        let mut total_dp = dynamic_precedence;

        // Clean fast path: no syntax errors have occurred yet, so skip error-cost and `alias_at`
        // bookkeeping while maintaining `visible_descendant_count` in case error recovery triggers
        // later in the file.
        if !self.has_error {
            let mut propagated = 0u16;
            let mut vis_desc = 0u32;
            let (start_byte, end_byte) =
                if let (Some(&first_id), Some(&last_id)) = (children.first(), children.last()) {
                    let first = arena.nodes[first_id as usize];
                    let last = arena.nodes[last_id as usize];
                    for &cid in children {
                        arena.children.push(cid);
                        let cn = arena.nodes[cid as usize];
                        total_dp += cn.dynamic_precedence;
                        vis_desc += cn.visible_descendant_count + u32::from(cn.is_visible());
                        propagated |= cn.flags & (FLAG_HAS_EXTERNAL | FLAG_EXT_STATE_CHANGED);
                    }
                    (first.start_byte, last.end_byte)
                } else {
                    (fallback_pos, fallback_pos)
                };

            let meta = self.lang.symbol_metadata(symbol);
            let mut flags = propagated;
            if meta.visible {
                flags |= FLAG_VISIBLE;
            }
            if meta.named {
                flags |= FLAG_NAMED;
            }
            if is_extra {
                flags |= FLAG_EXTRA;
            }

            return arena.push_node(FlatNode {
                raw_symbol: symbol,
                production_id,
                flags,
                child_count,
                start_byte,
                end_byte,
                children_start,
                dynamic_precedence: total_dp,
                error_cost: 0,
                visible_descendant_count: vis_desc,
            });
        }

        self.make_parent_node_with_errors(
            symbol,
            children,
            production_id,
            dynamic_precedence,
            is_extra,
            fallback_pos,
            children_start,
            child_count,
            arena,
        )
    }

    #[cold]
    #[inline(never)]
    fn make_parent_node_with_errors(
        &self,
        symbol: TSSymbol,
        children: &[u32],
        production_id: u16,
        dynamic_precedence: i32,
        is_extra: bool,
        fallback_pos: u32,
        children_start: u32,
        child_count: u16,
        arena: &mut FlatArena,
    ) -> u32 {
        let mut total_dp = dynamic_precedence;
        let mut total_error_cost = 0u32;
        let mut vis_desc = 0u32;
        let is_err_sym = symbol == TS_BUILTIN_SYM_ERROR || symbol == TS_BUILTIN_SYM_ERROR_REPEAT;
        let mut propagated = if is_err_sym { FLAG_HAS_ERROR } else { 0u16 };

        let (start_byte, end_byte) =
            if let (Some(&first_id), Some(&last_id)) = (children.first(), children.last()) {
                let first = arena.nodes[first_id as usize];
                let last = arena.nodes[last_id as usize];
                let mut struct_idx = 0usize;
                for &cid in children {
                    arena.children.push(cid);
                    let cn = arena.nodes[cid as usize];
                    total_dp += cn.dynamic_precedence;
                    vis_desc = vis_desc.saturating_add(cn.visible_descendant_count);
                    propagated |=
                        cn.flags & (FLAG_HAS_EXTERNAL | FLAG_EXT_STATE_CHANGED | FLAG_HAS_ERROR);
                    if cn.raw_symbol == TS_BUILTIN_SYM_ERROR_REPEAT {
                        let extent_cost = self.error_extent_cost(cn.start_byte, cn.end_byte);
                        total_error_cost = total_error_cost
                            .saturating_add(cn.error_cost.saturating_sub(extent_cost));
                    } else {
                        total_error_cost = total_error_cost.saturating_add(cn.error_cost);
                        if is_err_sym && !cn.is_extra() && !(cn.is_error() && cn.child_count == 0) {
                            if cn.is_visible() {
                                total_error_cost =
                                    total_error_cost.saturating_add(ERROR_COST_PER_SKIPPED_TREE);
                            } else if cn.child_count > 0 {
                                let vc = count_visible_children(cid, arena);
                                total_error_cost = total_error_cost
                                    .saturating_add(ERROR_COST_PER_SKIPPED_TREE.saturating_mul(vc));
                            }
                        }
                    }

                    if cn.is_visible()
                        || (!cn.is_extra()
                            && cn.raw_symbol != 0
                            && production_id != 0
                            && self.lang.alias_at(production_id, struct_idx) != 0)
                    {
                        vis_desc = vis_desc.saturating_add(1);
                    }
                    if !cn.is_extra() {
                        struct_idx += 1;
                    }
                }
                (first.start_byte, last.end_byte)
            } else {
                (fallback_pos, fallback_pos)
            };

        if is_err_sym {
            total_error_cost =
                total_error_cost.saturating_add(self.error_extent_cost(start_byte, end_byte));
        }

        let meta = self.lang.symbol_metadata(symbol);
        let mut flags = propagated;
        if meta.visible {
            flags |= FLAG_VISIBLE;
        }
        if meta.named {
            flags |= FLAG_NAMED;
        }
        if is_extra {
            flags |= FLAG_EXTRA;
        }

        arena.push_node(FlatNode {
            raw_symbol: symbol,
            production_id,
            flags,
            child_count,
            start_byte,
            end_byte,
            children_start,
            dynamic_precedence: total_dp,
            error_cost: total_error_cost,
            visible_descendant_count: vis_desc,
        })
    }

    fn accept(&mut self, version: usize, lookahead: u32, arena: &mut FlatArena) {
        let end_pos = arena.nodes[lookahead as usize].end_byte;
        self.push_stack(version, lookahead, 1, end_pos, arena);

        self.glr_iters.clear();
        self.glr_iters.push(GlrIter {
            node: self.heads[version].node,
            subtree_count: 0,
            subtrees: Vec::with_capacity(8),
        });

        let mut spawned = 1usize;

        while !self.glr_iters.is_empty() {
            let mut size = self.glr_iters.len();
            let mut i = 0;
            while i < size {
                let sn = self.stack_nodes[self.glr_iters[i].node as usize];
                if sn.prev_node == LINK_NONE {
                    let mut it = self.glr_iters.remove(i);
                    size -= 1;
                    it.subtrees.reverse();
                    for j in (0..it.subtrees.len()).rev() {
                        let tid = it.subtrees[j];
                        let tnode = arena.nodes[tid as usize];
                        if !tnode.is_extra() {
                            let mut merged_children = Vec::with_capacity(
                                it.subtrees.len() - 1 + usize::from(tnode.child_count),
                            );
                            merged_children.extend_from_slice(&it.subtrees[..j]);
                            let cs = tnode.children_start as usize;
                            let ce = cs + usize::from(tnode.child_count);
                            merged_children.extend_from_slice(&arena.children[cs..ce]);
                            merged_children.extend_from_slice(&it.subtrees[j + 1..]);

                            let root_id = self.make_parent_node(
                                tnode.raw_symbol,
                                &merged_children,
                                tnode.production_id,
                                0,
                                false,
                                0,
                                arena,
                            );
                            arena.nodes[root_id as usize].dynamic_precedence =
                                tnode.dynamic_precedence;

                            self.accept_count += 1;
                            if self.finished_tree == NODE_NONE
                                || select_tree(self.finished_tree, root_id, arena)
                            {
                                self.finished_tree = root_id;
                            }
                            break;
                        }
                    }
                    continue;
                }

                let mut ex = sn.extra_links_head;
                while ex != LINK_NONE {
                    let link = self.extra_links[ex as usize];
                    if spawned < 64 {
                        spawned += 1;
                        let mut cloned_subs = self.glr_iters[i].subtrees.clone();
                        if link.subtree != NODE_NONE {
                            cloned_subs.push(link.subtree);
                        }
                        self.glr_iters.push(GlrIter {
                            node: link.prev_node,
                            subtree_count: 0,
                            subtrees: cloned_subs,
                        });
                    }
                    ex = link.next;
                }

                self.glr_iters[i].node = sn.prev_node;
                if sn.subtree != NODE_NONE {
                    self.glr_iters[i].subtrees.push(sn.subtree);
                }
                i += 1;
            }
        }

        self.heads[version].status = HeadStatus::Halted;
    }

    // -------------------------------------------------------------------------
    // Tree-sitter-matching minimum-cost error recovery (cold path)
    // -------------------------------------------------------------------------

    #[cold]
    #[inline(never)]
    fn handle_error(
        &mut self,
        version: usize,
        lookahead: u32,
        lookahead_ext: u32,
        arena: &mut FlatArena,
    ) {
        self.has_error = true;
        self.ensure_error_line_index();
        let previous_version_count = self.heads.len();

        let _ = self.do_all_potential_reductions(version, 0, arena);
        let version_count = self.heads.len();
        let position = self.stack_nodes[self.heads[version].node as usize].position;
        let lookahead_sym = if lookahead == NODE_NONE {
            TS_BUILTIN_SYM_END
        } else {
            arena.nodes[lookahead as usize].raw_symbol
        };

        let mut did_insert_missing_token = false;
        let mut v = version;
        while v < version_count {
            if !did_insert_missing_token {
                let state = self.stack_nodes[self.heads[v].node as usize].state;
                let token_count = self.lang.raw().token_count as TSSymbol;
                for missing_symbol in 1..token_count {
                    let state_after = self.lang.next_state(state, missing_symbol);
                    if state_after == 0 || state_after == state {
                        continue;
                    }
                    if self.lang.has_reduce_action(state_after, lookahead_sym) {
                        let meta = self.lang.symbol_metadata(missing_symbol);
                        let mut flags = FLAG_MISSING | FLAG_HAS_ERROR;
                        if meta.visible {
                            flags |= FLAG_VISIBLE;
                        }
                        if meta.named {
                            flags |= FLAG_NAMED;
                        }
                        let missing_tree = arena.push_node(FlatNode {
                            raw_symbol: missing_symbol,
                            production_id: 0,
                            flags,
                            child_count: 0,
                            start_byte: position,
                            end_byte: position,
                            children_start: 0,
                            dynamic_precedence: 0,
                            error_cost: ERROR_COST_PER_MISSING_TREE + ERROR_COST_PER_RECOVERY,
                            visible_descendant_count: 0,
                        });
                        let ver_with_missing = self.heads.len();
                        let copied = self.heads[v];
                        self.heads.push(StackHead {
                            status: HeadStatus::Active,
                            lookahead_when_paused: NODE_NONE,
                            lookahead_ext_when_paused: 0,
                            summary_start: 0,
                            summary_len: 0,
                            ..copied
                        });
                        self.push_stack(
                            ver_with_missing,
                            missing_tree,
                            state_after,
                            position,
                            arena,
                        );
                        if self.do_all_potential_reductions(ver_with_missing, lookahead_sym, arena)
                        {
                            did_insert_missing_token = true;
                            break;
                        }
                    }
                }
            }

            self.push_stack(v, NODE_NONE, ERROR_STATE, position, arena);
            v = if v == version {
                previous_version_count
            } else {
                v + 1
            };
        }

        for _ in previous_version_count..version_count {
            let _ = self.try_merge(version, previous_version_count, arena);
        }

        self.record_summary(version, MAX_SUMMARY_DEPTH, arena);
        self.recover(version, lookahead, lookahead_ext, arena);
    }

    #[cold]
    #[inline(never)]
    fn do_all_potential_reductions(
        &mut self,
        starting_version: usize,
        lookahead_symbol: TSSymbol,
        arena: &mut FlatArena,
    ) -> bool {
        let initial_version_count = self.heads.len();
        let mut can_shift_lookahead_symbol = false;
        let mut version = starting_version;

        for i in 0usize.. {
            let version_count = self.heads.len();
            if version >= version_count {
                break;
            }

            let mut merged = false;
            for j in initial_version_count..version {
                if self.try_merge(j, version, arena) {
                    merged = true;
                    break;
                }
            }
            if merged {
                continue;
            }

            let state = self.stack_nodes[self.heads[version].node as usize].state;
            let mut has_shift_action = false;
            self.reduce_actions.clear();

            if lookahead_symbol != 0 {
                let actions = self.lang.table_actions(state, lookahead_symbol);
                if process_candidate_recovery_actions(actions, &mut self.reduce_actions) {
                    has_shift_action = true;
                }
            } else {
                let reduce_actions = &mut self.reduce_actions;
                self.lang.for_each_lookahead_token(state, |_sym, actions| {
                    if process_candidate_recovery_actions(actions, reduce_actions) {
                        has_shift_action = true;
                    }
                });
                // Sort reduce_actions by symbol descending to match C tree-sitter determinism.
                for j in 1..self.reduce_actions.len() {
                    let key = self.reduce_actions[j];
                    let mut k = j;
                    while k > 0 && self.reduce_actions[k - 1].symbol < key.symbol {
                        self.reduce_actions[k] = self.reduce_actions[k - 1];
                        k -= 1;
                    }
                    self.reduce_actions[k] = key;
                }
            }

            let mut reduction_version: Option<usize> = None;
            let ra_len = self.reduce_actions.len();
            for j in 0..ra_len {
                let action = self.reduce_actions[j];
                reduction_version = self.reduce(
                    version,
                    action.symbol,
                    u32::from(action.child_count),
                    i32::from(action.dynamic_precedence),
                    action.production_id,
                    false,
                    arena,
                );
            }

            if has_shift_action {
                can_shift_lookahead_symbol = true;
            } else if let Some(rv) = reduction_version
                && i < MAX_VERSION_COUNT
            {
                self.heads[version] = self.heads[rv];
                let _ = self.heads.remove(rv);
                continue;
            } else if lookahead_symbol != 0 {
                let _ = self.heads.remove(version);
                continue;
            }

            if version == starting_version {
                version = version_count;
            } else {
                version += 1;
            }
        }

        can_shift_lookahead_symbol
    }

    #[cold]
    #[inline(never)]
    fn record_summary(&mut self, version: usize, max_depth: u32, arena: &FlatArena) {
        let summary_start = self.summary_entries.len();

        self.glr_iters.clear();
        self.glr_iters.push(GlrIter {
            node: self.heads[version].node,
            subtree_count: 0,
            subtrees: Vec::new(),
        });

        while !self.glr_iters.is_empty() {
            let mut i = 0;
            let mut size = self.glr_iters.len();
            while i < size {
                let it_node = self.glr_iters[i].node;
                let depth = self.glr_iters[i].subtree_count;
                if depth > max_depth {
                    drop(self.glr_iters.remove(i));
                    size -= 1;
                    continue;
                }

                let sn = self.stack_nodes[it_node as usize];
                let state = sn.state;

                let mut duplicate = false;
                for entry in self.summary_entries[summary_start..].iter().rev() {
                    if entry.depth < depth {
                        break;
                    }
                    if entry.depth == depth && entry.state == state {
                        duplicate = true;
                        break;
                    }
                }
                if !duplicate {
                    self.summary_entries.push(SummaryEntry {
                        position: sn.position,
                        depth,
                        state,
                    });
                }

                if sn.prev_node == LINK_NONE {
                    drop(self.glr_iters.remove(i));
                    size -= 1;
                    continue;
                }

                let mut ex = sn.extra_links_head;
                while ex != LINK_NONE {
                    let link = self.extra_links[ex as usize];
                    if self.glr_iters.len() < 64 {
                        let next_depth = if link.subtree == NODE_NONE
                            || !arena.nodes[link.subtree as usize].is_extra()
                        {
                            depth + 1
                        } else {
                            depth
                        };
                        self.glr_iters.push(GlrIter {
                            node: link.prev_node,
                            subtree_count: next_depth,
                            subtrees: Vec::new(),
                        });
                    }
                    ex = link.next;
                }

                let next_depth =
                    if sn.subtree == NODE_NONE || !arena.nodes[sn.subtree as usize].is_extra() {
                        depth + 1
                    } else {
                        depth
                    };
                self.glr_iters[i].node = sn.prev_node;
                self.glr_iters[i].subtree_count = next_depth;
                i += 1;
            }
        }

        self.summary_entries[summary_start..].sort_by_key(|e| e.depth);
        // Deduplicate `(depth, state)` entries after sorting by depth.
        let mut write = summary_start;
        for read in summary_start..self.summary_entries.len() {
            let entry = self.summary_entries[read];
            let dup = self.summary_entries[summary_start..write]
                .iter()
                .rev()
                .take_while(|e| e.depth == entry.depth)
                .any(|e| e.state == entry.state);
            if !dup {
                self.summary_entries[write] = entry;
                write += 1;
            }
        }
        self.summary_entries.truncate(write);

        let summary_len = (self.summary_entries.len() - summary_start).min(usize::from(u16::MAX));
        self.heads[version].summary_start = summary_start as u32;
        self.heads[version].summary_len = summary_len as u16;
    }

    #[cold]
    #[inline(never)]
    fn recover(
        &mut self,
        version: usize,
        mut lookahead: u32,
        lookahead_ext: u32,
        arena: &mut FlatArena,
    ) {
        self.has_error = true;
        self.ensure_error_line_index();
        let mut did_recover = false;
        let previous_version_count = self.heads.len();
        let position = self.stack_nodes[self.heads[version].node as usize].position;
        let summary_start = self.heads[version].summary_start as usize;
        let summary_len = usize::from(self.heads[version].summary_len);
        let node_count_since_error = self.head_node_count_since_error(version);
        let current_error_cost = self.head_error_cost(version);

        let lookahead_node = if lookahead == NODE_NONE {
            None
        } else {
            Some(arena.nodes[lookahead as usize])
        };
        let lookahead_is_error = lookahead_node.is_some_and(FlatNode::is_error);
        let lookahead_is_eof = lookahead_node.is_none_or(|n| n.raw_symbol == TS_BUILTIN_SYM_END);
        let lookahead_sym = lookahead_node.map_or(TS_BUILTIN_SYM_END, |n| n.raw_symbol);

        // Strategy 1: recover to a previous state from the recorded stack summary.
        if summary_len > 0 && !lookahead_is_error {
            for idx in 0..summary_len {
                let entry = self.summary_entries[summary_start + idx];
                if entry.state == ERROR_STATE || entry.position == position {
                    continue;
                }
                let mut depth = entry.depth;
                if node_count_since_error > 0 {
                    depth += 1;
                }

                let mut would_merge = false;
                for j in 0..previous_version_count {
                    let sn = self.stack_nodes[self.heads[j].node as usize];
                    if sn.state == entry.state && sn.position == position {
                        would_merge = true;
                        break;
                    }
                }
                if would_merge {
                    continue;
                }

                let lines = self.count_newlines(entry.position, position);
                let new_cost = current_error_cost
                    .saturating_add(entry.depth.saturating_mul(ERROR_COST_PER_SKIPPED_TREE))
                    .saturating_add(
                        position
                            .saturating_sub(entry.position)
                            .saturating_mul(ERROR_COST_PER_SKIPPED_CHAR),
                    )
                    .saturating_add(lines.saturating_mul(ERROR_COST_PER_SKIPPED_LINE));
                if self.better_version_exists(version, false, new_cost, arena) {
                    break;
                }

                if self.lang.has_actions(entry.state, lookahead_sym)
                    && self.recover_to_state(version, depth, entry.state, arena)
                {
                    did_recover = true;
                    break;
                }
            }
        }

        // Remove any inactive versions created during recovery attempts.
        let mut i = previous_version_count;
        while i < self.heads.len() {
            if self.heads[i].status == HeadStatus::Active {
                i += 1;
            } else {
                let _ = self.heads.remove(i);
            }
        }

        // If still in error state at EOF, wrap everything in an ERROR node and accept.
        if lookahead_is_eof {
            let empty_err =
                self.make_parent_node(TS_BUILTIN_SYM_ERROR, &[], 0, 0, false, position, arena);
            self.push_stack(version, empty_err, 1, position, arena);
            if lookahead == NODE_NONE {
                let eof_node = arena.push_node(FlatNode {
                    raw_symbol: TS_BUILTIN_SYM_END,
                    production_id: 0,
                    flags: FLAG_EXTRA,
                    child_count: 0,
                    start_byte: position,
                    end_byte: position,
                    children_start: 0,
                    dynamic_precedence: 0,
                    error_cost: 0,
                    visible_descendant_count: 0,
                });
                self.accept(version, eof_node, arena);
            } else {
                self.accept(version, lookahead, arena);
            }
            return;
        }

        // Strategy 2: skip the current lookahead token by wrapping it in an ERROR_REPEAT node.
        if did_recover && self.heads.len() > MAX_VERSION_COUNT {
            self.heads[version].status = HeadStatus::Halted;
            return;
        }

        let la_node = arena.nodes[lookahead as usize];
        if did_recover && la_node.ext_state_changed() {
            self.heads[version].status = HeadStatus::Halted;
            return;
        }

        let la_bytes = la_node.end_byte.saturating_sub(position);
        let la_lines = self.count_newlines(position, la_node.end_byte);
        let new_cost = current_error_cost
            .saturating_add(ERROR_COST_PER_SKIPPED_TREE)
            .saturating_add(la_bytes.saturating_mul(ERROR_COST_PER_SKIPPED_CHAR))
            .saturating_add(la_lines.saturating_mul(ERROR_COST_PER_SKIPPED_LINE));
        if self.better_version_exists(version, false, new_cost, arena) {
            self.heads[version].status = HeadStatus::Halted;
            return;
        }

        // If the lookahead token is an extra token in state 1, mark it as extra.
        let actions1 = self.lang.table_actions(1, la_node.raw_symbol);
        if let Some(&last_act) = actions1.last() {
            // SAFETY: `action_type` is the common leading `u8` tag of `TSParseAction`.
            let ty = unsafe { last_act.action_type };
            if ty == TS_ACTION_SHIFT {
                // SAFETY: Tag `TS_ACTION_SHIFT` selects `shift`.
                let sh = unsafe { last_act.shift };
                if sh.extra && !la_node.is_extra() {
                    let mut cloned = la_node;
                    cloned.flags |= FLAG_EXTRA;
                    lookahead = arena.push_node(cloned);
                }
            }
        }

        let mut error_repeat = self.make_parent_node(
            TS_BUILTIN_SYM_ERROR_REPEAT,
            &[lookahead],
            0,
            0,
            false,
            position,
            arena,
        );

        // Merge with an existing ERROR_REPEAT at the top of the stack.
        if node_count_since_error > 0 {
            let head_node = self.heads[version].node;
            self.collect_pop_paths(head_node, 1, arena);
            if let Some(&(base_node, start, len)) = self.glr_paths.first() {
                self.pop_buf.clear();
                self.pop_buf
                    .extend_from_slice(&self.glr_subtrees[start..start + len]);
                self.pop_buf.push(error_repeat);
                let base_pos = self.stack_nodes[base_node as usize].position;
                error_repeat = self.make_parent_node(
                    TS_BUILTIN_SYM_ERROR_REPEAT,
                    &self.pop_buf,
                    0,
                    0,
                    false,
                    base_pos,
                    arena,
                );
                self.heads[version].node = base_node;
            }
        }

        let end_pos = arena.nodes[error_repeat as usize].end_byte;
        self.push_stack(version, error_repeat, ERROR_STATE, end_pos, arena);
        if arena.nodes[lookahead as usize].has_external() {
            self.heads[version].ext_state_id = lookahead_ext;
        }
    }

    #[cold]
    #[inline(never)]
    fn recover_to_state(
        &mut self,
        version: usize,
        depth: u32,
        goal_state: TSStateId,
        arena: &mut FlatArena,
    ) -> bool {
        let orig_head = self.heads[version];
        self.collect_pop_paths(orig_head.node, depth, arena);

        let mut recovered = false;
        let mut idx = 0;
        while idx < self.glr_paths.len() {
            let (base_node, start, len) = self.glr_paths[idx];
            if base_node == LINK_NONE {
                idx += 1;
                continue;
            }
            // Skip duplicate paths to the same base_node (matching C `previous_version` dedup)
            // while preserving first-seen `base_node` order.
            for p in &mut self.glr_paths[idx..] {
                if p.0 == base_node {
                    p.0 = LINK_NONE;
                }
            }
            idx += 1;

            let base_sn = self.stack_nodes[base_node as usize];
            if base_sn.state != goal_state {
                continue;
            }

            let new_ver = self.heads.len();
            self.heads.push(StackHead {
                node: base_node,
                ext_state_id: orig_head.ext_state_id,
                status: HeadStatus::Active,
                lookahead_when_paused: NODE_NONE,
                lookahead_ext_when_paused: 0,
                node_count_at_last_error: orig_head.node_count_at_last_error,
                summary_start: 0,
                summary_len: 0,
            });

            self.pop_buf.clear();
            // If the goal_state stack top already has an ERROR subtree, pop it and wrap its
            // children in an ERROR_REPEAT at the front of `pop_buf` (matching `ts_stack_pop_error`).
            if let Some(prev_err) = self.pop_error(new_ver, arena) {
                let err_node = arena.nodes[prev_err as usize];
                if err_node.child_count > 0 {
                    let cs = err_node.children_start as usize;
                    let ce = cs + usize::from(err_node.child_count);
                    let nested_children: Vec<u32> = arena.children[cs..ce].to_vec();
                    let nested_err = self.make_parent_node(
                        TS_BUILTIN_SYM_ERROR_REPEAT,
                        &nested_children,
                        0,
                        0,
                        false,
                        err_node.start_byte,
                        arena,
                    );
                    self.pop_buf.push(nested_err);
                }
            }

            self.pop_buf
                .extend_from_slice(&self.glr_subtrees[start..start + len]);

            self.trailing_extras.clear();
            while let Some(&last) = self.pop_buf.last() {
                if arena.nodes[last as usize].is_extra() {
                    self.trailing_extras.push(last);
                    let _ = self.pop_buf.pop();
                } else {
                    break;
                }
            }
            self.trailing_extras.reverse();

            if !self.pop_buf.is_empty() {
                let err_id = self.make_parent_node(
                    TS_BUILTIN_SYM_ERROR,
                    &self.pop_buf,
                    0,
                    0,
                    true,
                    base_sn.position,
                    arena,
                );
                let err_end = arena.nodes[err_id as usize].end_byte;
                self.push_stack(new_ver, err_id, goal_state, err_end, arena);
            }

            for j in 0..self.trailing_extras.len() {
                let ex = self.trailing_extras[j];
                let ex_end = arena.nodes[ex as usize].end_byte;
                self.push_stack(new_ver, ex, goal_state, ex_end, arena);
            }

            recovered = true;
        }

        recovered
    }

    fn pop_error(&mut self, version: usize, arena: &FlatArena) -> Option<u32> {
        let node_id = self.heads[version].node;
        let sn = self.stack_nodes[node_id as usize];
        if sn.prev_node != LINK_NONE
            && sn.subtree != NODE_NONE
            && arena.nodes[sn.subtree as usize].is_error()
        {
            self.heads[version].node = sn.prev_node;
            return Some(sn.subtree);
        }
        let mut ex = sn.extra_links_head;
        while ex != LINK_NONE {
            let link = self.extra_links[ex as usize];
            if link.subtree != NODE_NONE && arena.nodes[link.subtree as usize].is_error() {
                self.heads[version].node = link.prev_node;
                return Some(link.subtree);
            }
            ex = link.next;
        }
        None
    }

    fn better_version_exists(
        &mut self,
        version: usize,
        is_in_error: bool,
        cost: u32,
        arena: &FlatArena,
    ) -> bool {
        if self.finished_tree != NODE_NONE
            && arena.nodes[self.finished_tree as usize].error_cost <= cost
        {
            return true;
        }

        let position = self.stack_nodes[self.heads[version].node as usize].position;
        let node_count = self.head_node_count_since_error(version);
        let status = ErrorStatus {
            cost,
            is_in_error,
            dynamic_precedence: self.stack_nodes[self.heads[version].node as usize]
                .dynamic_precedence,
            node_count,
        };

        for i in 0..self.heads.len() {
            if i == version
                || self.heads[i].status != HeadStatus::Active
                || self.stack_nodes[self.heads[i].node as usize].position < position
            {
                continue;
            }
            let status_i = self.version_status(i);
            match compare_versions(status, status_i) {
                ErrorComparison::TakeRight => return true,
                ErrorComparison::PreferRight if self.can_merge(i, version, arena) => return true,
                _ => {}
            }
        }
        false
    }

    #[inline]
    fn can_merge(&self, v1: usize, v2: usize, arena: &FlatArena) -> bool {
        let h1 = self.heads[v1];
        let h2 = self.heads[v2];
        if h1.status != HeadStatus::Active || h2.status != HeadStatus::Active {
            return false;
        }
        let n1 = self.stack_nodes[h1.node as usize];
        let n2 = self.stack_nodes[h2.node as usize];
        n1.state == n2.state
            && n1.position == n2.position
            && n1.error_cost == n2.error_cost
            && arena.ext_states_eq(h1.ext_state_id, h2.ext_state_id)
    }

    #[inline]
    fn try_merge(&mut self, v1: usize, v2: usize, arena: &FlatArena) -> bool {
        if !self.can_merge(v1, v2, arena) {
            return false;
        }
        let h1 = self.heads[v1];
        let h2 = self.heads[v2];
        let n2 = self.stack_nodes[h2.node as usize];
        if n2.prev_node != LINK_NONE {
            self.add_extra_link(h1.node, n2.prev_node, n2.subtree, arena);
        }
        let mut ex = n2.extra_links_head;
        while ex != LINK_NONE {
            let link = self.extra_links[ex as usize];
            self.add_extra_link(h1.node, link.prev_node, link.subtree, arena);
            ex = link.next;
        }
        if n2.dynamic_precedence > self.stack_nodes[h1.node as usize].dynamic_precedence {
            self.stack_nodes[h1.node as usize].dynamic_precedence = n2.dynamic_precedence;
        }
        if n2.node_count > self.stack_nodes[h1.node as usize].node_count {
            self.stack_nodes[h1.node as usize].node_count = n2.node_count;
        }
        if self.stack_nodes[h1.node as usize].state == ERROR_STATE {
            self.heads[v1].node_count_at_last_error = self.stack_nodes[h1.node as usize].node_count;
        }
        let _ = self.heads.remove(v2);
        true
    }

    fn add_extra_link(
        &mut self,
        target_node: u32,
        prev_node: u32,
        subtree: u32,
        arena: &FlatArena,
    ) {
        const MAX_LINK_COUNT: usize = 8;

        if target_node == prev_node {
            return;
        }

        let sub_dp = if subtree == NODE_NONE {
            0
        } else {
            arena.nodes[subtree as usize].dynamic_precedence
        };

        let tn = self.stack_nodes[target_node as usize];
        let mut link_count = usize::from(tn.prev_node != LINK_NONE);

        // Check primary link for equivalence (matching Tree-sitter's `stack_node_add_link`).
        if tn.prev_node != LINK_NONE && subtree_is_equivalent(tn.subtree, subtree, arena) {
            if tn.prev_node == prev_node {
                let existing_dp = if tn.subtree == NODE_NONE {
                    0
                } else {
                    arena.nodes[tn.subtree as usize].dynamic_precedence
                };
                if sub_dp > existing_dp {
                    self.stack_nodes[target_node as usize].subtree = subtree;
                    let prev_dp = self.stack_nodes[prev_node as usize].dynamic_precedence;
                    self.stack_nodes[target_node as usize].dynamic_precedence = prev_dp + sub_dp;
                }
                return;
            }
            if prev_node != LINK_NONE {
                let ep = self.stack_nodes[tn.prev_node as usize];
                let np = self.stack_nodes[prev_node as usize];
                if ep.state == np.state
                    && ep.position == np.position
                    && ep.error_cost == np.error_cost
                {
                    self.merge_node_links(tn.prev_node, prev_node, arena);
                    let dp = np.dynamic_precedence + sub_dp;
                    if dp > self.stack_nodes[target_node as usize].dynamic_precedence {
                        self.stack_nodes[target_node as usize].dynamic_precedence = dp;
                    }
                    return;
                }
            }
        }

        // Check existing extra links for equivalence (tracking tail to preserve FIFO order).
        let mut ex = tn.extra_links_head;
        let mut last_ex = LINK_NONE;
        while ex != LINK_NONE {
            link_count += 1;
            let link = self.extra_links[ex as usize];
            if subtree_is_equivalent(link.subtree, subtree, arena) {
                if link.prev_node == prev_node {
                    let existing_dp = if link.subtree == NODE_NONE {
                        0
                    } else {
                        arena.nodes[link.subtree as usize].dynamic_precedence
                    };
                    if sub_dp > existing_dp {
                        self.extra_links[ex as usize].subtree = subtree;
                        let prev_dp = self.stack_nodes[prev_node as usize].dynamic_precedence;
                        self.stack_nodes[target_node as usize].dynamic_precedence =
                            prev_dp + sub_dp;
                    }
                    return;
                }
                if link.prev_node != LINK_NONE && prev_node != LINK_NONE {
                    let ep = self.stack_nodes[link.prev_node as usize];
                    let np = self.stack_nodes[prev_node as usize];
                    if ep.state == np.state
                        && ep.position == np.position
                        && ep.error_cost == np.error_cost
                    {
                        self.merge_node_links(link.prev_node, prev_node, arena);
                        let dp = np.dynamic_precedence + sub_dp;
                        if dp > self.stack_nodes[target_node as usize].dynamic_precedence {
                            self.stack_nodes[target_node as usize].dynamic_precedence = dp;
                        }
                        return;
                    }
                }
            }
            last_ex = ex;
            ex = link.next;
        }

        if link_count >= MAX_LINK_COUNT {
            return;
        }

        let new_link = self.extra_links.len() as u32;
        self.extra_links.push(ExtraLink {
            prev_node,
            subtree,
            next: LINK_NONE,
        });
        if last_ex == LINK_NONE {
            self.stack_nodes[target_node as usize].extra_links_head = new_link;
        } else {
            self.extra_links[last_ex as usize].next = new_link;
        }
        if prev_node != LINK_NONE {
            let dp = self.stack_nodes[prev_node as usize].dynamic_precedence + sub_dp;
            if dp > self.stack_nodes[target_node as usize].dynamic_precedence {
                self.stack_nodes[target_node as usize].dynamic_precedence = dp;
            }
        }
    }

    fn merge_node_links(&mut self, target_node: u32, source_node: u32, arena: &FlatArena) {
        let src = self.stack_nodes[source_node as usize];
        if src.prev_node != LINK_NONE {
            self.add_extra_link(target_node, src.prev_node, src.subtree, arena);
        }
        let mut ex = src.extra_links_head;
        while ex != LINK_NONE {
            let link = self.extra_links[ex as usize];
            self.add_extra_link(target_node, link.prev_node, link.subtree, arena);
            ex = link.next;
        }
    }

    #[inline]
    fn condense_stack(&mut self, arena: &mut FlatArena) -> u32 {
        // Fast path: single active head (~95% of all LR steps).
        if self.heads.len() == 1 && self.heads[0].status == HeadStatus::Active {
            let node = self.stack_nodes[self.heads[0].node as usize];
            return if node.state == ERROR_STATE {
                u32::MAX
            } else {
                node.error_cost
            };
        }

        let mut min_error_cost = u32::MAX;
        let mut i = 0;

        while i < self.heads.len() {
            if self.heads[i].status == HeadStatus::Halted {
                let _ = self.heads.remove(i);
                continue;
            }

            let mut status_i = self.version_status(i);
            if !status_i.is_in_error && status_i.cost < min_error_cost {
                min_error_cost = status_i.cost;
            }

            let mut j = 0;
            let mut removed_i = false;
            while j < i {
                let status_j = self.version_status(j);
                match compare_versions(status_j, status_i) {
                    ErrorComparison::TakeLeft => {
                        let _ = self.heads.remove(i);
                        removed_i = true;
                        break;
                    }
                    ErrorComparison::PreferLeft | ErrorComparison::None => {
                        if self.try_merge(j, i, arena) {
                            removed_i = true;
                            break;
                        }
                    }
                    ErrorComparison::PreferRight => {
                        if self.try_merge(j, i, arena) {
                            removed_i = true;
                            break;
                        }
                        self.heads.swap(i, j);
                        status_i = status_j;
                    }
                    ErrorComparison::TakeRight => {
                        let _ = self.heads.remove(j);
                        i -= 1;
                        continue;
                    }
                }
                j += 1;
            }
            if !removed_i {
                i += 1;
            }
        }

        if self.heads.len() > MAX_VERSION_COUNT {
            self.heads.truncate(MAX_VERSION_COUNT);
        }

        if !self.heads.is_empty() {
            let mut has_unpaused = false;
            let mut idx = 0;
            let mut n = self.heads.len();
            while idx < n {
                if self.heads[idx].status == HeadStatus::Paused {
                    if !has_unpaused && self.accept_count < MAX_VERSION_COUNT {
                        min_error_cost = self.head_error_cost(idx);
                        let lookahead = self.heads[idx].lookahead_when_paused;
                        let lookahead_ext = self.heads[idx].lookahead_ext_when_paused;
                        self.heads[idx].status = HeadStatus::Active;
                        self.heads[idx].lookahead_when_paused = NODE_NONE;
                        self.heads[idx].lookahead_ext_when_paused = 0;
                        self.handle_error(idx, lookahead, lookahead_ext, arena);
                        has_unpaused = true;
                        // `handle_error` may have added/merged versions; refresh `n`.
                        n = self.heads.len();
                        idx += 1;
                    } else {
                        let _ = self.heads.remove(idx);
                        n -= 1;
                    }
                } else {
                    has_unpaused = true;
                    idx += 1;
                }
            }
        }

        min_error_cost
    }
}

#[inline(always)]
fn stack_subtree_node_count(sub: FlatNode) -> u32 {
    let mut count = sub.visible_descendant_count;
    if sub.is_visible() {
        count += 1;
    }
    if sub.raw_symbol == TS_BUILTIN_SYM_ERROR_REPEAT {
        count += 1;
    }
    count
}

fn count_visible_children(node_id: u32, arena: &FlatArena) -> u32 {
    let node = arena.nodes[node_id as usize];
    let cs = node.children_start as usize;
    let ce = cs + usize::from(node.child_count);
    let mut count = 0u32;
    for &cid in &arena.children[cs..ce] {
        let cn = arena.nodes[cid as usize];
        if cn.is_visible() {
            count += 1;
        } else if cn.child_count > 0 {
            count += count_visible_children(cid, arena);
        }
    }
    count
}

fn process_candidate_recovery_actions(
    actions: &[TSParseAction],
    reduce_actions: &mut Vec<ReduceActionEntry>,
) -> bool {
    let mut has_shift_action = false;
    for &action in actions {
        // SAFETY: `action_type` is the common leading `u8` tag of `TSParseAction`.
        let ty = unsafe { action.action_type };
        match ty {
            TS_ACTION_SHIFT | TS_ACTION_RECOVER => {
                // SAFETY: `shift` fields are valid for `TS_ACTION_SHIFT`; `TS_ACTION_RECOVER`
                // has zeroed `extra`/`repetition` flags in the compiled table.
                let sh = unsafe { action.shift };
                if !sh.extra && !sh.repetition {
                    has_shift_action = true;
                }
            }
            TS_ACTION_REDUCE => {
                // SAFETY: Tag `TS_ACTION_REDUCE` selects `reduce`.
                let red = unsafe { action.reduce };
                if red.child_count > 0 {
                    let already = reduce_actions.iter().any(|existing| {
                        existing.symbol == red.symbol
                            && existing.child_count == red.child_count
                            && existing.dynamic_precedence == red.dynamic_precedence
                            && existing.production_id == red.production_id
                    });
                    if !already {
                        reduce_actions.push(ReduceActionEntry {
                            symbol: red.symbol,
                            child_count: red.child_count,
                            dynamic_precedence: red.dynamic_precedence,
                            production_id: red.production_id,
                        });
                    }
                }
            }
            _ => {}
        }
    }
    has_shift_action
}

#[inline(always)]
fn compare_versions(a: ErrorStatus, b: ErrorStatus) -> ErrorComparison {
    if !a.is_in_error && b.is_in_error {
        return if a.cost < b.cost {
            ErrorComparison::TakeLeft
        } else {
            ErrorComparison::PreferLeft
        };
    }

    if a.is_in_error && !b.is_in_error {
        return if b.cost < a.cost {
            ErrorComparison::TakeRight
        } else {
            ErrorComparison::PreferRight
        };
    }

    if a.cost < b.cost {
        return if (b.cost - a.cost).saturating_mul(1 + a.node_count) > MAX_COST_DIFFERENCE {
            ErrorComparison::TakeLeft
        } else {
            ErrorComparison::PreferLeft
        };
    }

    if b.cost < a.cost {
        return if (a.cost - b.cost).saturating_mul(1 + b.node_count) > MAX_COST_DIFFERENCE {
            ErrorComparison::TakeRight
        } else {
            ErrorComparison::PreferRight
        };
    }

    if a.dynamic_precedence > b.dynamic_precedence {
        return ErrorComparison::PreferLeft;
    }
    if b.dynamic_precedence > a.dynamic_precedence {
        return ErrorComparison::PreferRight;
    }
    ErrorComparison::None
}

#[inline]
fn subtree_is_equivalent(left: u32, right: u32, arena: &FlatArena) -> bool {
    if left == right {
        return true;
    }
    if left == NODE_NONE || right == NODE_NONE {
        return false;
    }
    let l = arena.nodes[left as usize];
    let r = arena.nodes[right as usize];
    if l.raw_symbol != r.raw_symbol {
        return false;
    }
    if l.error_cost > 0 && r.error_cost > 0 {
        return true;
    }
    l.start_byte == r.start_byte
        && l.end_byte == r.end_byte
        && l.child_count == r.child_count
        && l.is_extra() == r.is_extra()
        && l.has_external() == r.has_external()
}

#[inline]
fn select_tree(left: u32, right: u32, arena: &FlatArena) -> bool {
    let l = arena.nodes[left as usize];
    let r = arena.nodes[right as usize];
    if r.error_cost != l.error_cost {
        return r.error_cost < l.error_cost;
    }
    if r.dynamic_precedence != l.dynamic_precedence {
        return r.dynamic_precedence > l.dynamic_precedence;
    }
    if l.error_cost > 0 {
        return true;
    }
    compare_subtrees(left, right, arena) > 0
}

fn compare_subtrees(left: u32, right: u32, arena: &FlatArena) -> i32 {
    if left == right {
        return 0;
    }
    let l = arena.nodes[left as usize];
    let r = arena.nodes[right as usize];
    if l.raw_symbol < r.raw_symbol {
        return -1;
    }
    if r.raw_symbol < l.raw_symbol {
        return 1;
    }
    if l.child_count < r.child_count {
        return -1;
    }
    if r.child_count < l.child_count {
        return 1;
    }
    for i in 0..usize::from(l.child_count) {
        let lc = arena.children[l.children_start as usize + i];
        let rc = arena.children[r.children_start as usize + i];
        let cmp = compare_subtrees(lc, rc, arena);
        if cmp != 0 {
            return cmp;
        }
    }
    0
}
