//! Non-incremental `TSLexer` implementation backed by a contiguous UTF-8 byte buffer.

use crate::ffi::TSLexer;

const BYTE_ORDER_MARK: i32 = 0xFEFF;

/// Non-incremental `TSLexer` implementation with `TSLexer` at offset 0.
///
/// - Zero row/column tracking at lex time (column is computed lazily on `get_column`).
/// - Zero `TSInput` chunk callbacks or `TSRange` included-range checks.
/// - Direct pointer cursor (`cur_ptr`/`end_ptr`) with a branchless ASCII fast path.
#[repr(C)]
pub(crate) struct FastLexer {
    pub(crate) data: TSLexer,
    pub(crate) cur_ptr: *const u8,
    pub(crate) end_ptr: *const u8,
    pub(crate) token_start_ptr: *const u8,
    pub(crate) token_end_ptr: *const u8,
    pub(crate) src_ptr: *const u8,
    pub(crate) src_len: u32,
    pub(crate) lookahead_size: u8,
    pub(crate) did_get_column: bool,
}

// SAFETY: `FastLexer` is exclusively owned by a single `FastParser`, and `src_ptr` is only
// non-null during an active `FastParser::parse` call on the current thread (cleared before return).
unsafe impl Send for FastLexer {}

impl FastLexer {
    pub(crate) fn new() -> Self {
        Self {
            data: TSLexer {
                lookahead: 0,
                result_symbol: 0,
                advance: fast_lexer_advance,
                mark_end: fast_lexer_mark_end,
                get_column: fast_lexer_get_column,
                is_at_included_range_start: fast_lexer_is_at_included_range_start,
                eof: fast_lexer_eof,
                log: None,
            },
            cur_ptr: std::ptr::null(),
            end_ptr: std::ptr::null(),
            token_start_ptr: std::ptr::null(),
            token_end_ptr: std::ptr::null(),
            src_ptr: std::ptr::null(),
            src_len: 0,
            lookahead_size: 0,
            did_get_column: false,
        }
    }

    /// Configures the lexer to read from `src`.
    ///
    /// # Safety
    ///
    /// `src` must remain alive and unmodified for the entire duration of the parse until
    /// `clear_input` or a subsequent `set_input` is called.
    #[inline(always)]
    pub(crate) unsafe fn set_input(&mut self, src: &[u8]) {
        let ptr = src.as_ptr();
        let len = src.len();
        self.src_ptr = ptr;
        self.src_len = len as u32;
        self.cur_ptr = ptr;
        // SAFETY: `ptr.add(len)` is the one-past-the-end pointer of `src`.
        self.end_ptr = unsafe { ptr.add(len) };
        self.token_start_ptr = ptr;
        self.token_end_ptr = std::ptr::null();
        self.lookahead_size = 0;
        self.data.lookahead = 0;
        self.data.result_symbol = 0;
    }

    #[inline(always)]
    pub(crate) fn clear_input(&mut self) {
        self.src_ptr = std::ptr::null();
        self.cur_ptr = std::ptr::null();
        self.end_ptr = std::ptr::null();
        self.token_start_ptr = std::ptr::null();
        self.token_end_ptr = std::ptr::null();
        self.src_len = 0;
    }

    #[inline(always)]
    pub(crate) fn pos(&self) -> u32 {
        // SAFETY: `cur_ptr` and `src_ptr` belong to the same live input slice during `parse`.
        unsafe { self.cur_ptr.offset_from(self.src_ptr) as u32 }
    }

    #[inline(always)]
    pub(crate) fn token_start(&self) -> u32 {
        // SAFETY: `token_start_ptr` and `src_ptr` belong to the same live input slice.
        unsafe { self.token_start_ptr.offset_from(self.src_ptr) as u32 }
    }

    #[inline(always)]
    pub(crate) fn token_end(&self) -> u32 {
        // SAFETY: `token_end_ptr` and `src_ptr` belong to the same live input slice after `finish`.
        unsafe { self.token_end_ptr.offset_from(self.src_ptr) as u32 }
    }

    #[inline(always)]
    pub(crate) fn reset(&mut self, byte_pos: u32) {
        // SAFETY: `byte_pos <= self.src_len`, so `src_ptr.add(byte_pos)` is within or one-past
        // the live input slice.
        self.cur_ptr = unsafe { self.src_ptr.add(byte_pos as usize) };
        self.lookahead_size = 0;
        self.data.lookahead = 0;
    }

    #[inline(always)]
    pub(crate) fn reset_to_ptr(&mut self, ptr: *const u8) {
        self.cur_ptr = ptr;
        self.lookahead_size = 0;
        self.data.lookahead = 0;
    }

    #[inline(always)]
    pub(crate) fn start(&mut self) {
        let cur = self.cur_ptr;
        self.token_start_ptr = cur;
        self.token_end_ptr = std::ptr::null();
        self.data.result_symbol = 0;
        self.did_get_column = false;
        if cur < self.end_ptr {
            // SAFETY: `cur < self.end_ptr`, so `*cur` is within the live input slice.
            let b = unsafe { *cur };
            if b < 0x80 {
                self.data.lookahead = i32::from(b);
                self.lookahead_size = 1;
            } else {
                self.decode_utf8_and_bom_cold(cur);
            }
        } else {
            self.data.lookahead = 0;
            self.lookahead_size = 0;
        }
    }

    #[inline(always)]
    pub(crate) fn finish(&mut self) {
        if self.token_end_ptr.is_null() {
            self.token_end_ptr = self.cur_ptr;
        }
        if self.token_end_ptr < self.token_start_ptr {
            self.token_start_ptr = self.token_end_ptr;
        }
    }

    #[cold]
    #[inline(never)]
    fn decode_utf8_and_bom_cold(&mut self, cur: *const u8) {
        self.decode_utf8_cold(cur);
        if cur == self.src_ptr && self.data.lookahead == BYTE_ORDER_MARK {
            // SAFETY: `&mut self.data` is the leading `TSLexer` field of `self` (`#[repr(C)]`),
            // and `src_ptr..end_ptr` is valid during the active parse.
            unsafe {
                fast_lexer_advance(&raw mut self.data, true);
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn advance_eof_cold(&mut self, next: *const u8, skip: bool) {
        if self.cur_ptr >= self.end_ptr {
            return;
        }
        self.cur_ptr = next;
        if skip {
            self.token_start_ptr = next;
        }
        self.data.lookahead = 0;
        self.lookahead_size = 0;
    }

    #[cold]
    #[inline(never)]
    fn decode_utf8_cold(&mut self, ptr: *const u8) {
        // SAFETY: `ptr < self.end_ptr`, so `ptr..end_ptr` is a valid non-empty byte slice.
        let rem = unsafe { self.end_ptr.offset_from(ptr) as usize };
        // SAFETY: `ptr` is valid for `rem` bytes within the live input slice.
        let slice = unsafe { std::slice::from_raw_parts(ptr, rem) };
        let b0 = slice[0];
        if b0 < 0xC2 {
            self.data.lookahead = -1;
            self.lookahead_size = 1;
            return;
        }
        if b0 < 0xE0 {
            if rem >= 2 && (slice[1] & 0xC0) == 0x80 {
                let cp = (i32::from(b0 & 0x1F) << 6) | i32::from(slice[1] & 0x3F);
                self.data.lookahead = cp;
                self.lookahead_size = 2;
                return;
            }
        } else if b0 < 0xF0 {
            if rem >= 3 && (slice[1] & 0xC0) == 0x80 && (slice[2] & 0xC0) == 0x80 {
                let cp = (i32::from(b0 & 0x0F) << 12)
                    | (i32::from(slice[1] & 0x3F) << 6)
                    | i32::from(slice[2] & 0x3F);
                if cp >= 0x800 && !(0xD800..=0xDFFF).contains(&cp) {
                    self.data.lookahead = cp;
                    self.lookahead_size = 3;
                    return;
                }
            }
        } else if b0 < 0xF5
            && rem >= 4
            && (slice[1] & 0xC0) == 0x80
            && (slice[2] & 0xC0) == 0x80
            && (slice[3] & 0xC0) == 0x80
        {
            let cp = (i32::from(b0 & 0x07) << 18)
                | (i32::from(slice[1] & 0x3F) << 12)
                | (i32::from(slice[2] & 0x3F) << 6)
                | i32::from(slice[3] & 0x3F);
            if (0x10000..=0x10_FFFF).contains(&cp) {
                self.data.lookahead = cp;
                self.lookahead_size = 4;
                return;
            }
        }
        self.data.lookahead = -1;
        self.lookahead_size = 1;
    }
}

unsafe extern "C" fn fast_lexer_advance(lexer: *mut TSLexer, skip: bool) {
    // SAFETY: `lexer` is always `&mut FastLexer.data` passed to `lex_fn`/`scan`, and `FastLexer`
    // is `#[repr(C)]` with `data: TSLexer` at offset 0. `cur_ptr..end_ptr` is within the live
    // input buffer.
    unsafe {
        let this = &mut *(lexer as *mut FastLexer);
        let next = this.cur_ptr.add(usize::from(this.lookahead_size));
        if next < this.end_ptr {
            this.cur_ptr = next;
            if skip {
                this.token_start_ptr = next;
            }
            let b = *next;
            if b < 0x80 {
                this.data.lookahead = i32::from(b);
                this.lookahead_size = 1;
                return;
            }
            this.decode_utf8_cold(next);
            return;
        }
        this.advance_eof_cold(next, skip);
    }
}

unsafe extern "C" fn fast_lexer_mark_end(lexer: *mut TSLexer) {
    // SAFETY: `lexer` points to `FastLexer.data` at offset 0 of a valid `FastLexer`.
    unsafe {
        let this = &mut *(lexer as *mut FastLexer);
        this.token_end_ptr = this.cur_ptr;
    }
}

unsafe extern "C" fn fast_lexer_get_column(lexer: *mut TSLexer) -> u32 {
    // SAFETY: `lexer` points to `FastLexer.data` at offset 0 of a valid `FastLexer`, and
    // `src_ptr` is valid for `src_len` bytes.
    unsafe {
        let this = &mut *(lexer as *mut FastLexer);
        this.did_get_column = true;
        let src = std::slice::from_raw_parts(this.src_ptr, this.src_len as usize);
        let pos = (this.pos() as usize).min(src.len());
        let line_start = crate::simd::find_line_start(src, pos);
        let mut col = 0u32;
        let mut i = line_start;
        if i == 0 && src.len() >= 3 && src[0] == 0xEF && src[1] == 0xBB && src[2] == 0xBF {
            i = 3;
        }
        while i < pos {
            let b = *src.get_unchecked(i);
            if (b & 0xC0) != 0x80 {
                col += 1;
            }
            i += 1;
        }
        col
    }
}

unsafe extern "C" fn fast_lexer_is_at_included_range_start(lexer: *const TSLexer) -> bool {
    // SAFETY: `lexer` points to `FastLexer.data` at offset 0 of a valid `FastLexer`.
    unsafe {
        let this = &*(lexer as *const FastLexer);
        this.cur_ptr == this.src_ptr
    }
}

unsafe extern "C" fn fast_lexer_eof(lexer: *const TSLexer) -> bool {
    // SAFETY: `lexer` points to `FastLexer.data` at offset 0 of a valid `FastLexer`.
    unsafe {
        let this = &*(lexer as *const FastLexer);
        this.cur_ptr >= this.end_ptr
    }
}
