//! Low-level C ABI definitions and safe-wrapper accessors for Tree-sitter's compiled `TSLanguage`.

use std::ffi::{c_char, c_void};

/// Parser state identifier in Tree-sitter's LR/GLR tables.
pub(crate) type TSStateId = u16;
/// Grammar symbol identifier (terminal, non-terminal, or alias).
pub(crate) type TSSymbol = u16;
/// Grammar field identifier (`0` means no field).
pub(crate) type TSFieldId = u16;

pub(crate) const TS_BUILTIN_SYM_END: TSSymbol = 0;
pub(crate) const TS_BUILTIN_SYM_ERROR: TSSymbol = u16::MAX;
pub(crate) const TS_BUILTIN_SYM_ERROR_REPEAT: TSSymbol = u16::MAX - 1;
pub(crate) const TREE_SITTER_SERIALIZATION_BUFFER_SIZE: usize = 1024;
pub(crate) const LANGUAGE_VERSION_WITH_RESERVED_WORDS: u32 = 15;
pub(crate) const ERROR_STATE: TSStateId = 0;

pub(crate) const TS_ACTION_SHIFT: u8 = 0;
pub(crate) const TS_ACTION_REDUCE: u8 = 1;
pub(crate) const TS_ACTION_ACCEPT: u8 = 2;
pub(crate) const TS_ACTION_RECOVER: u8 = 3;

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct TSLanguageMetadata {
    pub(crate) major: u8,
    pub(crate) minor: u8,
    pub(crate) patch: u8,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct TSFieldMapEntry {
    pub(crate) field_id: TSFieldId,
    pub(crate) child_index: u8,
    pub(crate) inherited: bool,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct TSMapSlice {
    pub(crate) index: u16,
    pub(crate) length: u16,
}

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct TSSymbolMetadata {
    pub(crate) visible: bool,
    pub(crate) named: bool,
    pub(crate) supertype: bool,
}

#[repr(C)]
pub(crate) struct TSLexer {
    pub(crate) lookahead: i32,
    pub(crate) result_symbol: TSSymbol,
    pub(crate) advance: unsafe extern "C" fn(*mut Self, bool),
    pub(crate) mark_end: unsafe extern "C" fn(*mut Self),
    pub(crate) get_column: unsafe extern "C" fn(*mut Self) -> u32,
    pub(crate) is_at_included_range_start: unsafe extern "C" fn(*const Self) -> bool,
    pub(crate) eof: unsafe extern "C" fn(*const Self) -> bool,
    pub(crate) log: Option<unsafe extern "C" fn(*const Self, *const c_char, ...)>,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct TSShiftAction {
    pub(crate) action_type: u8,
    pub(crate) state: TSStateId,
    pub(crate) extra: bool,
    pub(crate) repetition: bool,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct TSReduceAction {
    pub(crate) action_type: u8,
    pub(crate) child_count: u8,
    pub(crate) symbol: TSSymbol,
    pub(crate) dynamic_precedence: i16,
    pub(crate) production_id: u16,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) union TSParseAction {
    pub(crate) shift: TSShiftAction,
    pub(crate) reduce: TSReduceAction,
    pub(crate) action_type: u8,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct TSParseActionHeader {
    pub(crate) count: u8,
    pub(crate) reusable: bool,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) union TSParseActionEntry {
    pub(crate) action: TSParseAction,
    pub(crate) entry: TSParseActionHeader,
}

// Compile-time ABI size assertions matching tree-sitter 0.27.2 `parser.h`.
const _: () = assert!(size_of::<TSParseAction>() == 8);
const _: () = assert!(size_of::<TSParseActionEntry>() == 8);
const _: () = assert!(size_of::<TSFieldMapEntry>() == 4);
const _: () = assert!(size_of::<TSMapSlice>() == 4);
const _: () = assert!(size_of::<TSSymbolMetadata>() == 3);

#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub(crate) struct TSLexMode {
    pub(crate) lex_state: u16,
    pub(crate) external_lex_state: u16,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TSLexerMode {
    pub(crate) lex_state: u16,
    pub(crate) external_lex_state: u16,
    pub(crate) reserved_word_set_id: u16,
}

#[repr(C)]
pub(crate) struct TSExternalScanner {
    pub(crate) states: *const bool,
    pub(crate) symbol_map: *const TSSymbol,
    pub(crate) create: Option<unsafe extern "C" fn() -> *mut c_void>,
    pub(crate) destroy: Option<unsafe extern "C" fn(*mut c_void)>,
    pub(crate) scan: Option<unsafe extern "C" fn(*mut c_void, *mut TSLexer, *const bool) -> bool>,
    pub(crate) serialize: Option<unsafe extern "C" fn(*mut c_void, *mut c_char) -> u32>,
    pub(crate) deserialize: Option<unsafe extern "C" fn(*mut c_void, *const c_char, u32)>,
}

#[repr(C)]
pub(crate) struct TSLanguage {
    pub(crate) abi_version: u32,
    pub(crate) symbol_count: u32,
    pub(crate) alias_count: u32,
    pub(crate) token_count: u32,
    pub(crate) external_token_count: u32,
    pub(crate) state_count: u32,
    pub(crate) large_state_count: u32,
    pub(crate) production_id_count: u32,
    pub(crate) field_count: u32,
    pub(crate) max_alias_sequence_length: u16,
    pub(crate) parse_table: *const u16,
    pub(crate) small_parse_table: *const u16,
    pub(crate) small_parse_table_map: *const u32,
    pub(crate) parse_actions: *const TSParseActionEntry,
    pub(crate) symbol_names: *const *const c_char,
    pub(crate) field_names: *const *const c_char,
    pub(crate) field_map_slices: *const TSMapSlice,
    pub(crate) field_map_entries: *const TSFieldMapEntry,
    pub(crate) symbol_metadata: *const TSSymbolMetadata,
    pub(crate) public_symbol_map: *const TSSymbol,
    pub(crate) alias_map: *const u16,
    pub(crate) alias_sequences: *const TSSymbol,
    pub(crate) lex_modes: *const TSLexerMode,
    pub(crate) lex_fn: unsafe extern "C" fn(*mut TSLexer, TSStateId) -> bool,
    pub(crate) keyword_lex_fn: Option<unsafe extern "C" fn(*mut TSLexer, TSStateId) -> bool>,
    pub(crate) keyword_capture_token: TSSymbol,
    pub(crate) external_scanner: TSExternalScanner,
    pub(crate) primary_state_ids: *const TSStateId,
    // ABI 15+ fields only! Never read unless `abi_version >= 15`.
    pub(crate) name: *const c_char,
    pub(crate) reserved_words: *const TSSymbol,
    pub(crate) max_reserved_word_set_size: u16,
    pub(crate) supertype_count: u32,
    pub(crate) supertype_symbols: *const TSSymbol,
    pub(crate) supertype_map_slices: *const TSMapSlice,
    pub(crate) supertype_map_entries: *const TSSymbol,
    pub(crate) metadata: TSLanguageMetadata,
}

/// Wrapper around `*const TSLanguage` that is `Copy + Send + Sync`.
///
/// Compiled Tree-sitter `TSLanguage` tables are immutable static C structs.
#[derive(Clone, Copy, Debug)]
pub(crate) struct LangRef {
    ptr: *const TSLanguage,
}

// SAFETY: Compiled `TSLanguage` structs are immutable static C tables with `'static` lifetime.
unsafe impl Send for LangRef {}
// SAFETY: Compiled `TSLanguage` structs are immutable static C tables with `'static` lifetime.
unsafe impl Sync for LangRef {}

impl LangRef {
    /// Extracts a `LangRef` from a `tree_sitter::Language`.
    pub(crate) fn from_ts_language(lang: &tree_sitter::Language) -> Self {
        let cloned = lang.clone();
        let raw = cloned.into_raw();
        Self {
            ptr: raw as *const TSLanguage,
        }
    }

    #[inline(always)]
    pub(crate) fn raw(self) -> &'static TSLanguage {
        // SAFETY: `self.ptr` came from a valid static `tree_sitter::Language` via `into_raw`.
        unsafe { &*self.ptr }
    }

    #[inline(always)]
    pub(crate) fn lex_mode_for_state(self, state: TSStateId) -> TSLexerMode {
        let lang = self.raw();
        if lang.abi_version < LANGUAGE_VERSION_WITH_RESERVED_WORDS {
            // SAFETY: For ABI < 15, `lex_modes` is an array of `state_count` `TSLexMode` entries
            // and `state < state_count` is guaranteed by the LR parse table.
            let mode = unsafe { *(lang.lex_modes as *const TSLexMode).add(usize::from(state)) };
            TSLexerMode {
                lex_state: mode.lex_state,
                external_lex_state: mode.external_lex_state,
                reserved_word_set_id: 0,
            }
        } else {
            // SAFETY: For ABI >= 15, `lex_modes` is an array of `state_count` `TSLexerMode`
            // entries and `state < state_count`.
            unsafe { *lang.lex_modes.add(usize::from(state)) }
        }
    }

    #[inline(always)]
    pub(crate) fn lookup(self, state: TSStateId, symbol: TSSymbol) -> u16 {
        let lang = self.raw();
        if u32::from(state) >= lang.large_state_count {
            let small_idx = (u32::from(state) - lang.large_state_count) as usize;
            // SAFETY: `state` is a valid small state (`large_state_count <= state < state_count`),
            // so `small_parse_table_map[small_idx]` and the encoded groups inside
            // `small_parse_table` are valid static grammar table entries.
            unsafe {
                let index = *lang.small_parse_table_map.add(small_idx) as usize;
                let mut data = lang.small_parse_table.add(index);
                let group_count = *data;
                data = data.add(1);
                for _ in 0..group_count {
                    let section_value = *data;
                    let symbol_count = usize::from(*data.add(1));
                    data = data.add(2);
                    if symbol_count == 1 {
                        if *data == symbol {
                            return section_value;
                        }
                        data = data.add(1);
                    } else {
                        let syms = std::slice::from_raw_parts(data, symbol_count);
                        if crate::simd::simd_contains_u16(syms, symbol) {
                            return section_value;
                        }
                        data = data.add(symbol_count);
                    }
                }
            }
            0
        } else {
            let offset = usize::from(state) * (lang.symbol_count as usize) + usize::from(symbol);
            // SAFETY: `state < large_state_count` and `symbol < symbol_count`, so `offset` is
            // within the flat `large_state_count * symbol_count` `parse_table`.
            unsafe { *lang.parse_table.add(offset) }
        }
    }

    #[inline(always)]
    pub(crate) fn has_actions(self, state: TSStateId, symbol: TSSymbol) -> bool {
        self.lookup(state, symbol) != 0
    }

    #[inline(always)]
    pub(crate) fn has_reduce_action(self, state: TSStateId, symbol: TSSymbol) -> bool {
        let actions = self.table_actions(state, symbol);
        if let Some(first) = actions.first() {
            // SAFETY: `action_type` is the common leading `u8` tag of `TSParseAction`.
            unsafe { first.action_type == TS_ACTION_REDUCE }
        } else {
            false
        }
    }

    /// Invokes `visit(symbol, actions)` for every valid non-EOF terminal lookahead in `state`.
    pub(crate) fn for_each_lookahead_token(
        self,
        state: TSStateId,
        mut visit: impl FnMut(TSSymbol, &'static [TSParseAction]),
    ) {
        let lang = self.raw();
        let token_count = lang.token_count;
        if u32::from(state) >= lang.large_state_count {
            let small_idx = (u32::from(state) - lang.large_state_count) as usize;
            // SAFETY: `state` is a valid small state (`large_state_count <= state < state_count`),
            // so `small_parse_table_map[small_idx]` and its encoded symbol groups are valid static
            // grammar table entries.
            unsafe {
                let index = *lang.small_parse_table_map.add(small_idx) as usize;
                let mut data = lang.small_parse_table.add(index);
                let group_count = *data;
                data = data.add(1);
                for _ in 0..group_count {
                    let action_index = usize::from(*data);
                    data = data.add(1);
                    let symbol_count = usize::from(*data);
                    data = data.add(1);
                    let syms = std::slice::from_raw_parts(data, symbol_count);
                    data = data.add(symbol_count);
                    if action_index == 0 {
                        continue;
                    }
                    let entry = &*lang.parse_actions.add(action_index);
                    let count = usize::from(entry.entry.count);
                    let actions_ptr =
                        lang.parse_actions.add(action_index + 1) as *const TSParseAction;
                    let actions = std::slice::from_raw_parts(actions_ptr, count);
                    for &sym in syms {
                        if sym != TS_BUILTIN_SYM_END && u32::from(sym) < token_count {
                            visit(sym, actions);
                        }
                    }
                }
            }
        } else {
            let row_offset = usize::from(state) * (lang.symbol_count as usize);
            for sym in 1..token_count {
                // SAFETY: `state < large_state_count` and `sym < token_count <= symbol_count`.
                let action_index =
                    usize::from(unsafe { *lang.parse_table.add(row_offset + sym as usize) });
                if action_index == 0 {
                    continue;
                }
                // SAFETY: `action_index` is a valid index into `parse_actions`.
                let actions = unsafe {
                    let entry = &*lang.parse_actions.add(action_index);
                    let count = usize::from(entry.entry.count);
                    let actions_ptr =
                        lang.parse_actions.add(action_index + 1) as *const TSParseAction;
                    std::slice::from_raw_parts(actions_ptr, count)
                };
                visit(sym as TSSymbol, actions);
            }
        }
    }

    #[inline(always)]
    pub(crate) fn table_actions(
        self,
        state: TSStateId,
        symbol: TSSymbol,
    ) -> &'static [TSParseAction] {
        if symbol == TS_BUILTIN_SYM_ERROR || symbol == TS_BUILTIN_SYM_ERROR_REPEAT {
            return &[];
        }
        let lang = self.raw();
        let action_index = usize::from(self.lookup(state, symbol));
        // SAFETY: `action_index` came from `lookup` into the valid `parse_actions` table, where
        // entry `action_index` is a `TSParseActionHeader` followed by `entry.count`
        // `TSParseAction` items.
        unsafe {
            let entry = &*lang.parse_actions.add(action_index);
            let count = usize::from(entry.entry.count);
            let actions_ptr = lang.parse_actions.add(action_index + 1) as *const TSParseAction;
            std::slice::from_raw_parts(actions_ptr, count)
        }
    }

    #[inline(always)]
    pub(crate) fn goto_state(self, state: TSStateId, symbol: TSSymbol) -> TSStateId {
        let lang = self.raw();
        if u32::from(symbol) >= lang.token_count && u32::from(symbol) < lang.symbol_count {
            self.lookup(state, symbol)
        } else {
            self.next_state(state, symbol)
        }
    }

    #[inline(always)]
    pub(crate) fn next_state(self, state: TSStateId, symbol: TSSymbol) -> TSStateId {
        let lang = self.raw();
        if symbol == TS_BUILTIN_SYM_ERROR
            || symbol == TS_BUILTIN_SYM_ERROR_REPEAT
            || u32::from(symbol) >= lang.symbol_count
            || u32::from(state) >= lang.state_count
        {
            return 0;
        }
        if u32::from(symbol) < lang.token_count {
            let actions = self.table_actions(state, symbol);
            if let Some(action) = actions.last() {
                // SAFETY: `action_type` is the common leading `u8` tag of every union variant.
                let ty = unsafe { action.action_type };
                if ty == TS_ACTION_SHIFT {
                    // SAFETY: Tag `TS_ACTION_SHIFT` selects the `shift` variant.
                    let sh = unsafe { action.shift };
                    return if sh.extra { state } else { sh.state };
                }
            }
            0
        } else {
            self.lookup(state, symbol)
        }
    }

    #[inline(always)]
    pub(crate) fn is_reserved_word(self, state: TSStateId, symbol: TSSymbol) -> bool {
        let lang = self.raw();
        if lang.abi_version < LANGUAGE_VERSION_WITH_RESERVED_WORDS {
            return false;
        }
        let lex_mode = self.lex_mode_for_state(state);
        if lex_mode.reserved_word_set_id > 0 {
            let stride = usize::from(lang.max_reserved_word_set_size);
            let start = usize::from(lex_mode.reserved_word_set_id) * stride;
            let end = start + stride;
            for i in start..end {
                // SAFETY: `abi_version >= 15` and `reserved_word_set_id` is a valid row index into
                // the static `reserved_words` table of width `max_reserved_word_set_size`.
                let rw = unsafe { *lang.reserved_words.add(i) };
                if rw == symbol {
                    return true;
                }
                if rw == 0 {
                    break;
                }
            }
        }
        false
    }

    #[inline(always)]
    pub(crate) fn symbol_metadata(self, symbol: TSSymbol) -> TSSymbolMetadata {
        if symbol == TS_BUILTIN_SYM_ERROR {
            TSSymbolMetadata {
                visible: true,
                named: true,
                supertype: false,
            }
        } else if symbol == TS_BUILTIN_SYM_ERROR_REPEAT {
            TSSymbolMetadata {
                visible: false,
                named: false,
                supertype: false,
            }
        } else {
            // SAFETY: `symbol < symbol_count + alias_count` is guaranteed for all symbols emitted
            // by the grammar's lex/parse/alias tables.
            unsafe { *self.raw().symbol_metadata.add(usize::from(symbol)) }
        }
    }

    #[inline(always)]
    pub(crate) fn public_symbol(self, symbol: TSSymbol) -> TSSymbol {
        if symbol == TS_BUILTIN_SYM_ERROR {
            symbol
        } else {
            // SAFETY: `symbol` is a valid index into `public_symbol_map`.
            unsafe { *self.raw().public_symbol_map.add(usize::from(symbol)) }
        }
    }

    #[inline(always)]
    pub(crate) fn alias_at(self, production_id: u16, structural_child_index: usize) -> TSSymbol {
        if production_id == 0 {
            0
        } else {
            let lang = self.raw();
            let stride = usize::from(lang.max_alias_sequence_length);
            if structural_child_index >= stride {
                return 0;
            }
            // SAFETY: `production_id < production_id_count` and
            // `structural_child_index < max_alias_sequence_length`.
            unsafe {
                *lang
                    .alias_sequences
                    .add(usize::from(production_id) * stride + structural_child_index)
            }
        }
    }

    #[inline(always)]
    pub(crate) fn enabled_external_tokens(self, external_lex_state: u16) -> *const bool {
        if external_lex_state == 0 {
            std::ptr::null()
        } else {
            let lang = self.raw();
            // SAFETY: `external_lex_state` is a valid row index into `external_scanner.states` of
            // width `external_token_count`.
            unsafe {
                lang.external_scanner
                    .states
                    .add((lang.external_token_count as usize) * usize::from(external_lex_state))
            }
        }
    }

    #[inline(always)]
    pub(crate) fn external_symbol(self, external_token: TSSymbol) -> TSSymbol {
        // SAFETY: `external_token < external_token_count` is returned by the external scanner.
        unsafe {
            *self
                .raw()
                .external_scanner
                .symbol_map
                .add(usize::from(external_token))
        }
    }
}
