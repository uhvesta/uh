//! Cross-platform SIMD helpers for `seated-tree`:
//! - ARM64 (`aarch64`): NEON (`vceqq_u8`, `vceqq_u16`, `vpaddq_u8`).
//! - `x86_64`: AVX2 (runtime-detected) + SSE2 (`_mm_cmpeq_epi8`, `_mm_movemask_epi8`, `_mm_cmpeq_epi16`).
//! - Other targets: Portable 64-bit SWAR (`u64` 8-byte parallel) fallback.

#[cfg(target_arch = "aarch64")]
use std::arch::aarch64::{
    uint8x16_t, vandq_u8, vceqq_u8, vdupq_n_u8, vgetq_lane_u16, vgetq_lane_u64, vld1q_u8,
    vmaxvq_u8, vorrq_u8, vpaddq_u8, vreinterpretq_u16_u8, vreinterpretq_u64_u8,
};
#[cfg(all(feature = "seated", target_arch = "aarch64"))]
use std::arch::aarch64::{vceqq_u16, vdupq_n_u16, vld1q_u16, vmaxvq_u16};
#[cfg(target_arch = "x86_64")]
use std::arch::x86_64::{
    __m128i, __m256i, _mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8, _mm_set1_epi8,
    _mm256_cmpeq_epi8, _mm256_loadu_si256, _mm256_movemask_epi8, _mm256_set1_epi8,
};
#[cfg(all(feature = "seated", target_arch = "x86_64"))]
use std::arch::x86_64::{_mm_cmpeq_epi16, _mm_set1_epi16};

/// Reusable byte-offset to `(row, col)` index built with platform SIMD.
#[derive(Debug, Default)]
pub struct LineIndex {
    /// Byte offsets of every `'\n'` character in the source buffer.
    newline_offsets: Vec<u32>,
}

impl LineIndex {
    /// Creates an empty [`LineIndex`] with pre-allocated capacity.
    #[must_use]
    pub fn new() -> Self {
        Self {
            newline_offsets: Vec::with_capacity(1024),
        }
    }

    /// Clears the recorded newline offsets while retaining the backing allocation.
    #[inline]
    pub fn clear(&mut self) {
        self.newline_offsets.clear();
    }

    /// Rebuilds the newline index for `src` using the fastest SIMD backend available.
    pub fn build(&mut self, src: &[u8]) {
        self.newline_offsets.clear();
        #[cfg(target_arch = "aarch64")]
        // SAFETY: NEON is mandatory on all `aarch64` targets.
        unsafe {
            build_newlines_neon(src, &mut self.newline_offsets);
        }
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx2") {
                // SAFETY: AVX2 availability was verified at runtime above.
                unsafe { build_newlines_avx2(src, &mut self.newline_offsets) };
            } else {
                // SAFETY: SSE2 is mandatory on all `x86_64` targets.
                unsafe { build_newlines_sse2(src, &mut self.newline_offsets) };
            }
        }
        #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
        {
            build_newlines_swar(src, &mut self.newline_offsets);
        }
    }

    /// Converts a 0-based byte offset to 0-based `(row, byte_col)` in `O(log lines)`.
    #[inline]
    #[must_use]
    pub fn byte_to_point(&self, byte_offset: u32) -> (u32, u32) {
        let row = self.newline_offsets.partition_point(|&nl| nl < byte_offset);
        let line_start = if row == 0 {
            0
        } else {
            self.newline_offsets[row - 1] + 1
        };
        (row as u32, byte_offset.saturating_sub(line_start))
    }

    /// Converts a 0-based byte offset to a 1-based line number in `O(log lines)`.
    #[inline]
    #[must_use]
    pub fn byte_to_line(&self, byte_offset: u32) -> u32 {
        (self.newline_offsets.partition_point(|&nl| nl < byte_offset) as u32).saturating_add(1)
    }

    /// Returns the recorded byte offsets of every `'\n'` in the indexed source.
    #[inline]
    #[must_use]
    pub fn newline_offsets(&self) -> &[u32] {
        &self.newline_offsets
    }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn build_newlines_neon(src: &[u8], out: &mut Vec<u32>) {
    let len = src.len();
    let ptr = src.as_ptr();
    let nl = vdupq_n_u8(b'\n');
    let bit_mask_arr: [u8; 16] = [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128];
    // SAFETY: `bit_mask_arr` has 16 bytes, matching `vld1q_u8`.
    let bit_mask: uint8x16_t = unsafe { vld1q_u8(bit_mask_arr.as_ptr()) };

    let mut i = 0usize;
    while i + 64 <= len {
        // SAFETY: `i + 64 <= len`, so reads at `i..i+64` are within `src`.
        unsafe {
            let v0 = vceqq_u8(vld1q_u8(ptr.add(i)), nl);
            let v1 = vceqq_u8(vld1q_u8(ptr.add(i + 16)), nl);
            let v2 = vceqq_u8(vld1q_u8(ptr.add(i + 32)), nl);
            let v3 = vceqq_u8(vld1q_u8(ptr.add(i + 48)), nl);

            let any = vorrq_u8(vorrq_u8(v0, v1), vorrq_u8(v2, v3));
            if vmaxvq_u8(any) != 0 {
                let m0 = vandq_u8(v0, bit_mask);
                let m1 = vandq_u8(v1, bit_mask);
                let m2 = vandq_u8(v2, bit_mask);
                let m3 = vandq_u8(v3, bit_mask);

                let p01 = vpaddq_u8(m0, m1);
                let p23 = vpaddq_u8(m2, m3);
                let p = vpaddq_u8(p01, p23);
                let final_bytes = vpaddq_u8(p, p);
                let mut mask = vgetq_lane_u64(vreinterpretq_u64_u8(final_bytes), 0);

                while mask != 0 {
                    let tz = mask.trailing_zeros();
                    out.push((i as u32) + tz);
                    mask &= mask - 1;
                }
            }
        }
        i += 64;
    }

    while i + 16 <= len {
        // SAFETY: `i + 16 <= len`, so reads at `i..i+16` are within `src`.
        unsafe {
            let v = vceqq_u8(vld1q_u8(ptr.add(i)), nl);
            if vmaxvq_u8(v) != 0 {
                let m = vandq_u8(v, bit_mask);
                let p1 = vpaddq_u8(m, m);
                let p2 = vpaddq_u8(p1, p1);
                let p3 = vpaddq_u8(p2, p2);
                let mut mask = vgetq_lane_u16(vreinterpretq_u16_u8(p3), 0);
                while mask != 0 {
                    let tz = mask.trailing_zeros();
                    out.push((i as u32) + tz);
                    mask &= mask - 1;
                }
            }
        }
        i += 16;
    }

    while i < len {
        // SAFETY: `i < len`, so `ptr.add(i)` is within `src`.
        if unsafe { *ptr.add(i) } == b'\n' {
            out.push(i as u32);
        }
        i += 1;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn build_newlines_avx2(src: &[u8], out: &mut Vec<u32>) {
    let len = src.len();
    let ptr = src.as_ptr();
    let nl = _mm256_set1_epi8(b'\n' as i8);
    let mut i = 0usize;

    while i + 64 <= len {
        // SAFETY: `i + 64 <= len`, so unaligned 32-byte loads at `i` and `i + 32` are in bounds.
        unsafe {
            let v0 = _mm256_cmpeq_epi8(_mm256_loadu_si256(ptr.add(i) as *const __m256i), nl);
            let v1 = _mm256_cmpeq_epi8(_mm256_loadu_si256(ptr.add(i + 32) as *const __m256i), nl);
            let m0 = u64::from(_mm256_movemask_epi8(v0) as u32);
            let m1 = u64::from(_mm256_movemask_epi8(v1) as u32);
            let mut mask = m0 | (m1 << 32);
            while mask != 0 {
                let tz = mask.trailing_zeros();
                out.push((i as u32) + tz);
                mask &= mask - 1;
            }
        }
        i += 64;
    }

    while i + 32 <= len {
        // SAFETY: `i + 32 <= len`, so unaligned 32-byte load at `i` is in bounds.
        unsafe {
            let v = _mm256_cmpeq_epi8(_mm256_loadu_si256(ptr.add(i) as *const __m256i), nl);
            let mut mask = _mm256_movemask_epi8(v) as u32;
            while mask != 0 {
                let tz = mask.trailing_zeros();
                out.push((i as u32) + tz);
                mask &= mask - 1;
            }
        }
        i += 32;
    }

    while i < len {
        // SAFETY: `i < len`, so `ptr.add(i)` is in bounds.
        if unsafe { *ptr.add(i) } == b'\n' {
            out.push(i as u32);
        }
        i += 1;
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sse2")]
unsafe fn build_newlines_sse2(src: &[u8], out: &mut Vec<u32>) {
    let len = src.len();
    let ptr = src.as_ptr();
    let nl = _mm_set1_epi8(b'\n' as i8);
    let mut i = 0usize;

    while i + 64 <= len {
        // SAFETY: `i + 64 <= len`, so unaligned 16-byte loads at `i..i+64` are in bounds.
        unsafe {
            let m0 = u64::from(_mm_movemask_epi8(_mm_cmpeq_epi8(
                _mm_loadu_si128(ptr.add(i) as *const __m128i),
                nl,
            )) as u32);
            let m1 = u64::from(_mm_movemask_epi8(_mm_cmpeq_epi8(
                _mm_loadu_si128(ptr.add(i + 16) as *const __m128i),
                nl,
            )) as u32);
            let m2 = u64::from(_mm_movemask_epi8(_mm_cmpeq_epi8(
                _mm_loadu_si128(ptr.add(i + 32) as *const __m128i),
                nl,
            )) as u32);
            let m3 = u64::from(_mm_movemask_epi8(_mm_cmpeq_epi8(
                _mm_loadu_si128(ptr.add(i + 48) as *const __m128i),
                nl,
            )) as u32);
            let mut mask = m0 | (m1 << 16) | (m2 << 32) | (m3 << 48);
            while mask != 0 {
                let tz = mask.trailing_zeros();
                out.push((i as u32) + tz);
                mask &= mask - 1;
            }
        }
        i += 64;
    }

    while i + 16 <= len {
        // SAFETY: `i + 16 <= len`, so unaligned 16-byte load at `i` is in bounds.
        unsafe {
            let mut mask = _mm_movemask_epi8(_mm_cmpeq_epi8(
                _mm_loadu_si128(ptr.add(i) as *const __m128i),
                nl,
            )) as u32;
            while mask != 0 {
                let tz = mask.trailing_zeros();
                out.push((i as u32) + tz);
                mask &= mask - 1;
            }
        }
        i += 16;
    }

    while i < len {
        // SAFETY: `i < len`, so `ptr.add(i)` is in bounds.
        if unsafe { *ptr.add(i) } == b'\n' {
            out.push(i as u32);
        }
        i += 1;
    }
}

/// Portable 64-bit SWAR newline finder (8 bytes per iteration).
#[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
fn build_newlines_swar(src: &[u8], out: &mut Vec<u32>) {
    const LO: u64 = 0x0101_0101_0101_0101;
    const HI: u64 = 0x8080_8080_8080_8080;
    const NL: u64 = 0x0A0A_0A0A_0A0A_0A0A;

    let len = src.len();
    let mut i = 0usize;
    while i + 8 <= len {
        let mut chunk = [0u8; 8];
        chunk.copy_from_slice(&src[i..i + 8]);
        let word = u64::from_le_bytes(chunk);
        let xor = word ^ NL;
        let mut mask = xor.wrapping_sub(LO) & !xor & HI;
        while mask != 0 {
            let byte_idx = (mask.trailing_zeros() >> 3) as usize;
            out.push((i + byte_idx) as u32);
            mask &= mask - 1;
        }
        i += 8;
    }
    while i < len {
        if src[i] == b'\n' {
            out.push(i as u32);
        }
        i += 1;
    }
}

/// Cross-platform SIMD membership test in a `u16` slice (used for `small_parse_table` groups).
#[cfg(feature = "seated")]
#[inline(always)]
pub(crate) fn simd_contains_u16(slice: &[u16], needle: u16) -> bool {
    let len = slice.len();
    #[cfg(target_arch = "aarch64")]
    {
        if len >= 8 {
            // SAFETY: NEON is mandatory on `aarch64` and `len >= 8` satisfies the precondition.
            return unsafe { simd_contains_u16_neon(slice, needle) };
        }
    }
    #[cfg(target_arch = "x86_64")]
    {
        if len >= 8 {
            // SAFETY: SSE2 is mandatory on `x86_64` and `len >= 8` satisfies the precondition.
            return unsafe { simd_contains_u16_sse2(slice, needle) };
        }
    }
    let _ = len;
    slice.contains(&needle)
}

#[cfg(all(feature = "seated", target_arch = "aarch64"))]
#[inline(always)]
unsafe fn simd_contains_u16_neon(slice: &[u16], needle: u16) -> bool {
    // SAFETY: Caller guarantees `slice.len() >= 8`; every `vld1q_u16` reads 8 `u16`s within
    // `slice`, including the final overlapping tail load at `len - 8`.
    unsafe {
        let ptr = slice.as_ptr();
        let len = slice.len();
        let target = vdupq_n_u16(needle);
        let mut i = 0usize;
        while i + 8 <= len {
            let v = vld1q_u16(ptr.add(i));
            let eq = vceqq_u16(v, target);
            if vmaxvq_u16(eq) != 0 {
                return true;
            }
            i += 8;
        }
        if i < len {
            let v = vld1q_u16(ptr.add(len - 8));
            let eq = vceqq_u16(v, target);
            if vmaxvq_u16(eq) != 0 {
                return true;
            }
        }
        false
    }
}

#[cfg(all(feature = "seated", target_arch = "x86_64"))]
#[inline(always)]
unsafe fn simd_contains_u16_sse2(slice: &[u16], needle: u16) -> bool {
    // SAFETY: Caller guarantees `slice.len() >= 8`; every `_mm_loadu_si128` reads 8 `u16`s within
    // `slice`, including the final overlapping tail load at `len - 8`.
    unsafe {
        let ptr = slice.as_ptr();
        let len = slice.len();
        let target = _mm_set1_epi16(needle as i16);
        let mut i = 0usize;
        while i + 8 <= len {
            let v = _mm_loadu_si128(ptr.add(i) as *const __m128i);
            let eq = _mm_cmpeq_epi16(v, target);
            if _mm_movemask_epi8(eq) != 0 {
                return true;
            }
            i += 8;
        }
        if i < len {
            let v = _mm_loadu_si128(ptr.add(len - 8) as *const __m128i);
            let eq = _mm_cmpeq_epi16(v, target);
            if _mm_movemask_epi8(eq) != 0 {
                return true;
            }
        }
        false
    }
}

/// Finds the byte index right after the last `'\n'` before `pos` (or `0` if on the first line).
#[cfg(feature = "seated")]
#[inline]
pub(crate) fn find_line_start(src: &[u8], pos: usize) -> usize {
    let clamped = pos.min(src.len());
    #[cfg(target_arch = "aarch64")]
    // SAFETY: `clamped <= src.len()` and NEON is mandatory on `aarch64`; every load is in bounds.
    unsafe {
        let nl = vdupq_n_u8(b'\n');
        let ptr = src.as_ptr();
        let mut cur = clamped;
        while cur >= 16 {
            cur -= 16;
            let v = vceqq_u8(vld1q_u8(ptr.add(cur)), nl);
            if vmaxvq_u8(v) != 0 {
                for j in (0..16).rev() {
                    if *ptr.add(cur + j) == b'\n' {
                        return cur + j + 1;
                    }
                }
            }
        }
        while cur > 0 {
            cur -= 1;
            if *ptr.add(cur) == b'\n' {
                return cur + 1;
            }
        }
        0
    }
    #[cfg(target_arch = "x86_64")]
    // SAFETY: `clamped <= src.len()` and SSE2 is mandatory on `x86_64`; every load is in bounds.
    unsafe {
        let nl = _mm_set1_epi8(b'\n' as i8);
        let ptr = src.as_ptr();
        let mut cur = clamped;
        while cur >= 16 {
            cur -= 16;
            let mask = _mm_movemask_epi8(_mm_cmpeq_epi8(
                _mm_loadu_si128(ptr.add(cur) as *const __m128i),
                nl,
            )) as u32;
            if mask != 0 {
                let highest = 31 - mask.leading_zeros() as usize;
                return cur + highest + 1;
            }
        }
        while cur > 0 {
            cur -= 1;
            if *ptr.add(cur) == b'\n' {
                return cur + 1;
            }
        }
        0
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        let mut cur = clamped;
        while cur > 0 {
            cur -= 1;
            if src[cur] == b'\n' {
                return cur + 1;
            }
        }
        0
    }
}
