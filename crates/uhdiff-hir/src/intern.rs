//! Zero-dependency bump-slab string interner mapping strings to dense [`SymId`]s.
//!
//! Strings are packed contiguously into UTF-8 `String` slabs (zero per-string heap allocations)
//! and indexed by a flat open-addressing [`FxHasher`] table, giving `Send + Sync` read access
//! with single-probe O(1) lookup and insertion.

#![expect(
    clippy::exhaustive_structs,
    reason = "internal workspace data types matched and constructed across uhdiff crates"
)]

use core::hash::Hasher as _;

use serde::{Deserialize, Serialize};

use crate::fx::FxHasher;

/// Dense interned symbol identifier (`u32`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct SymId(pub u32);

impl SymId {
    /// Sentinel value representing an invalid or absent symbol.
    pub const INVALID: Self = Self(u32::MAX);

    /// Converts this ID to a `usize` slice index.
    #[inline]
    #[must_use]
    pub fn idx(self) -> usize {
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }

    /// Returns whether this symbol ID is valid (not [`Self::INVALID`]).
    #[inline]
    #[must_use]
    pub const fn is_valid(self) -> bool {
        self.0 != u32::MAX
    }
}

/// Maximum slab capacity (256 KiB) for bump-allocated string storage.
const ARENA_CHUNK_BYTES: usize = 256 * 1024;

/// Minimum initial slab capacity (1 KiB) for small pre-sized interners.
const MIN_INITIAL_CHUNK_BYTES: usize = 1024;

/// Minimum power-of-two bucket table length when allocating a non-empty table.
const MIN_BUCKETS: usize = 16;

/// Computes the 64-bit `FxHash` of `text`.
#[inline]
#[must_use]
pub fn fx_hash_str(text: &str) -> u64 {
    let mut hasher = FxHasher::default();
    hasher.write(text.as_bytes());
    hasher.finish()
}

/// Computes the 32-bit hash fingerprint stored alongside each bucket entry.
#[inline]
fn hash_tag(hash: u64) -> u32 {
    u32::try_from(hash >> 32_u32).unwrap_or(0)
}

/// Computes the initial bucket index for `hash` in a power-of-two table with `mask`.
#[inline]
fn hash_slot(hash: u64, mask: usize) -> usize {
    let mixed = hash ^ (hash >> 32_u32);
    usize::try_from(mixed & u64::try_from(mask).unwrap_or(u64::MAX)).unwrap_or(0)
}

/// Computes the power-of-two bucket count needed to hold `capacity` symbols at <= 62.5% load.
#[inline]
fn bucket_count_for(capacity: usize) -> usize {
    if capacity == 0 {
        return 0;
    }
    let min_needed = capacity.saturating_mul(8).div_ceil(5).max(MIN_BUCKETS);
    min_needed.checked_next_power_of_two().unwrap_or(min_needed)
}

/// Byte span of one interned string inside [`StringInterner::chunks`].
#[derive(Clone, Copy, Debug)]
struct SpanRef {
    /// Index into [`StringInterner::chunks`].
    chunk: u32,
    /// Byte offset inside the chunk.
    start: u32,
    /// Byte length of the string.
    len: u32,
}

/// One slot in [`StringInterner`]'s flat open-addressing hash table.
#[derive(Clone, Copy, Debug)]
struct Bucket {
    /// Upper 32 bits of the entry's 64-bit hash to reject mismatches without reading the slab.
    tag: u32,
    /// Interned symbol ID, or `SymId::INVALID.0` when the slot is empty.
    sym: u32,
}

impl Bucket {
    /// Empty bucket sentinel.
    const EMPTY: Self = Self {
        tag: 0,
        sym: SymId::INVALID.0,
    };
}

/// Deterministic append-only, bump-slab-backed string interner mapping strings to dense
/// [`SymId`]s.
#[derive(Clone, Debug, Default)]
pub struct StringInterner {
    /// Contiguous UTF-8 slabs storing interned string bytes.
    chunks: Vec<String>,
    /// Span table indexed by `SymId::idx()`.
    spans: Vec<SpanRef>,
    /// 64-bit `FxHash` of each interned symbol, indexed by `SymId::idx()`.
    hashes: Vec<u64>,
    /// Power-of-two open-addressing hash table mapping `(tag, sym)` for single-probe lookup.
    buckets: Vec<Bucket>,
}

impl StringInterner {
    /// Creates an empty [`StringInterner`].
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates an empty [`StringInterner`] pre-sized for `capacity` distinct symbols.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        let initial_slab = capacity
            .saturating_mul(16)
            .clamp(MIN_INITIAL_CHUNK_BYTES, ARENA_CHUNK_BYTES);
        let bucket_len = bucket_count_for(capacity);
        Self {
            chunks: vec![String::with_capacity(initial_slab)],
            spans: Vec::with_capacity(capacity),
            hashes: Vec::with_capacity(capacity),
            buckets: vec![Bucket::EMPTY; bucket_len],
        }
    }

    /// Resolves `span` back to its backing `&str` slice.
    #[inline]
    fn resolve_span(&self, span: SpanRef) -> &str {
        let chunk_idx = usize::try_from(span.chunk).unwrap_or(usize::MAX);
        let start = usize::try_from(span.start).unwrap_or(usize::MAX);
        let len = usize::try_from(span.len).unwrap_or(0);
        let end = start.saturating_add(len);
        self.chunks
            .get(chunk_idx)
            .and_then(|chunk| chunk.get(start..end))
            .unwrap_or("")
    }

    /// Reserves capacity for at least `total_capacity` distinct symbols in the lookup table
    /// and metadata arrays to avoid repeated rehashes during bulk merges.
    pub fn reserve_total(&mut self, total_capacity: usize) {
        if total_capacity > self.spans.len() {
            let additional = total_capacity.saturating_sub(self.spans.len());
            self.spans.reserve(additional);
            self.hashes.reserve(additional);
        }
        let target_buckets = bucket_count_for(total_capacity);
        if target_buckets > self.buckets.len() {
            let mask = target_buckets.saturating_sub(1);
            let mut new_buckets = vec![Bucket::EMPTY; target_buckets];
            for (idx, &hash) in self.hashes.iter().enumerate() {
                let sym = u32::try_from(idx).unwrap_or(u32::MAX);
                let tag = hash_tag(hash);
                let mut slot = hash_slot(hash, mask);
                loop {
                    if let Some(bucket) = new_buckets.get_mut(slot)
                        && bucket.sym == SymId::INVALID.0
                    {
                        *bucket = Bucket { tag, sym };
                        break;
                    }
                    slot = slot.wrapping_add(1) & mask;
                }
            }
            self.buckets = new_buckets;
        }
    }

    /// Doubles (or initializes) [`Self::buckets`] and re-scatters all existing symbols using
    /// their cached 64-bit [`Self::hashes`] without touching string slabs.
    #[cold]
    fn grow_buckets(&mut self) {
        let new_len = if self.buckets.is_empty() {
            MIN_BUCKETS
        } else {
            self.buckets.len().saturating_mul(2)
        };
        let mask = new_len.saturating_sub(1);
        let mut new_buckets = vec![Bucket::EMPTY; new_len];
        for (idx, &hash) in self.hashes.iter().enumerate() {
            let sym = u32::try_from(idx).unwrap_or(u32::MAX);
            let tag = hash_tag(hash);
            let mut slot = hash_slot(hash, mask);
            loop {
                if let Some(bucket) = new_buckets.get_mut(slot)
                    && bucket.sym == SymId::INVALID.0
                {
                    *bucket = Bucket { tag, sym };
                    break;
                }
                slot = slot.wrapping_add(1) & mask;
            }
        }
        self.buckets = new_buckets;
    }

    /// Interns `text` and returns its deterministic [`SymId`].
    #[inline]
    pub fn intern(&mut self, text: &str) -> SymId {
        let hash = fx_hash_str(text);
        self.intern_with_hash(hash, text)
    }

    /// Interns `text` with a precomputed `fx_hash_str(text)` value and returns its deterministic
    /// [`SymId`].
    #[inline]
    pub fn intern_with_hash(&mut self, hash: u64, text: &str) -> SymId {
        let next_len = self.spans.len().saturating_add(1);
        if next_len.saturating_mul(8) > self.buckets.len().saturating_mul(5) {
            self.grow_buckets();
        }
        let mask = self.buckets.len().saturating_sub(1);
        let tag = hash_tag(hash);
        let mut slot = hash_slot(hash, mask);
        loop {
            let Some(&bucket) = self.buckets.get(slot) else {
                return SymId::INVALID;
            };
            if bucket.sym == SymId::INVALID.0 {
                break;
            }
            if bucket.tag == tag && self.resolve(SymId(bucket.sym)) == text {
                return SymId(bucket.sym);
            }
            slot = slot.wrapping_add(1) & mask;
        }

        let raw = u32::try_from(self.spans.len()).unwrap_or(u32::MAX);
        if raw == u32::MAX {
            return SymId::INVALID;
        }
        let sym_id = SymId(raw);

        let need_new_chunk = self.chunks.last().is_none_or(|buf| {
            buf.len().saturating_add(text.len()) > buf.capacity() && !buf.is_empty()
        });
        if need_new_chunk {
            let cap = ARENA_CHUNK_BYTES.max(text.len());
            self.chunks.push(String::with_capacity(cap));
        }

        let chunk_idx = u32::try_from(self.chunks.len().saturating_sub(1)).unwrap_or(u32::MAX);
        let start = self.chunks.last_mut().map_or(0, |buf| {
            let offset = u32::try_from(buf.len()).unwrap_or(u32::MAX);
            buf.push_str(text);
            offset
        });
        let len = u32::try_from(text.len()).unwrap_or(u32::MAX);

        self.spans.push(SpanRef {
            chunk: chunk_idx,
            start,
            len,
        });
        self.hashes.push(hash);
        if let Some(bucket) = self.buckets.get_mut(slot) {
            *bucket = Bucket { tag, sym: raw };
        }
        sym_id
    }

    /// Resolves a previously interned [`SymId`] back to its string slice.
    #[inline]
    #[must_use]
    pub fn resolve(&self, sym_id: SymId) -> &str {
        self.spans
            .get(sym_id.idx())
            .map_or("", |span| self.resolve_span(*span))
    }

    /// Looks up `text` without inserting it.
    #[inline]
    #[must_use]
    pub fn get(&self, text: &str) -> Option<SymId> {
        if self.buckets.is_empty() {
            return None;
        }
        let hash = fx_hash_str(text);
        let mask = self.buckets.len().saturating_sub(1);
        let tag = hash_tag(hash);
        let mut slot = hash_slot(hash, mask);
        loop {
            let &bucket = self.buckets.get(slot)?;
            if bucket.sym == SymId::INVALID.0 {
                return None;
            }
            if bucket.tag == tag && self.resolve(SymId(bucket.sym)) == text {
                return Some(SymId(bucket.sym));
            }
            slot = slot.wrapping_add(1) & mask;
        }
    }

    /// Returns the number of distinct interned strings.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.spans.len()
    }

    /// Returns whether no strings have been interned yet.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.spans.is_empty()
    }

    /// Iterates over all interned `(SymId, &str)` pairs in insertion order.
    pub fn iter(&self) -> impl Iterator<Item = (SymId, &str)> {
        self.spans.iter().enumerate().map(|(idx, span)| {
            let raw = u32::try_from(idx).unwrap_or(u32::MAX);
            (SymId(raw), self.resolve_span(*span))
        })
    }

    /// Iterates over all interned `(hash, &str)` pairs in insertion order.
    pub fn iter_hashes_and_strs(&self) -> impl Iterator<Item = (u64, &str)> {
        self.hashes
            .iter()
            .zip(&self.spans)
            .map(|(&hash, &span)| (hash, self.resolve_span(span)))
    }

    /// Exports this interner into flat contiguous arrays suitable for zero-rehash persistence in
    /// `.uhdm` flat archives (`bytes`, `offsets`, `hashes`, `packed_buckets`).
    ///
    /// `offsets` has length `self.len() + 1` where symbol `i` occupies `bytes[offsets[i]..offsets[i+1]]`.
    /// Each entry of `packed_buckets` encodes `(u64::from(tag) << 32) | u64::from(sym)`.
    #[must_use]
    pub fn export_flat(&self) -> FlatInterner {
        let total_bytes: usize = self.chunks.iter().map(String::len).sum();
        let mut bytes = Vec::with_capacity(total_bytes);
        let mut offsets = Vec::with_capacity(self.spans.len().saturating_add(1));
        offsets.push(0_u32);
        for &span in &self.spans {
            bytes.extend_from_slice(self.resolve_span(span).as_bytes());
            offsets.push(u32::try_from(bytes.len()).unwrap_or(u32::MAX));
        }
        let packed_buckets: Vec<u64> = self
            .buckets
            .iter()
            .map(|bucket| (u64::from(bucket.tag) << 32_u32) | u64::from(bucket.sym))
            .collect();
        FlatInterner {
            bytes,
            offsets,
            hashes: self.hashes.clone(),
            packed_buckets,
        }
    }

    /// Reconstructs a [`StringInterner`] directly from flat contiguous arrays in O(n) bulk copies
    /// with zero per-string hashing or hash-table probing.
    ///
    /// Returns `None` if any structural invariant (UTF-8, offset monotonicity, power-of-two bucket
    /// table length, or count consistency) is violated.
    #[must_use]
    pub fn from_flat(
        bytes: Vec<u8>,
        offsets: &[u32],
        hashes: Vec<u64>,
        packed_buckets: &[u64],
    ) -> Option<Self> {
        let sym_count = hashes.len();
        if offsets.len() != sym_count.saturating_add(1) {
            return None;
        }
        if !packed_buckets.is_empty() && !packed_buckets.len().is_power_of_two() {
            return None;
        }
        let byte_len = bytes.len();
        let text = String::from_utf8(bytes).ok()?;
        let last_off = usize::try_from(*offsets.last()?).ok()?;
        if last_off != byte_len {
            return None;
        }
        let mut spans = Vec::with_capacity(sym_count);
        for pair in offsets.windows(2) {
            let start = *pair.first()?;
            let end = *pair.get(1)?;
            if end < start {
                return None;
            }
            spans.push(SpanRef {
                chunk: 0,
                start,
                len: end.saturating_sub(start),
            });
        }
        let mut buckets = Vec::with_capacity(packed_buckets.len());
        for &word in packed_buckets {
            let tag = u32::try_from(word >> 32_u32).unwrap_or(0);
            let sym = u32::try_from(word & u64::from(u32::MAX)).unwrap_or(SymId::INVALID.0);
            buckets.push(Bucket { tag, sym });
        }
        let chunks = if text.is_empty() {
            Vec::new()
        } else {
            vec![text]
        };
        Some(Self {
            chunks,
            spans,
            hashes,
            buckets,
        })
    }
}

/// Flat contiguous export of a [`StringInterner`] for bulk `.uhdm` persistence and O(n) zero-rehash
/// restore via [`StringInterner::from_flat`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FlatInterner {
    /// Contiguous UTF-8 bytes of all interned strings in `SymId` order.
    pub bytes: Vec<u8>,
    /// Byte offsets into `bytes` (`len == hashes.len() + 1`).
    pub offsets: Vec<u32>,
    /// Cached 64-bit `FxHash` per symbol in `SymId` order.
    pub hashes: Vec<u64>,
    /// Packed open-addressing buckets (`(u64::from(tag) << 32) | u64::from(sym)`).
    pub packed_buckets: Vec<u64>,
}

#[cfg(test)]
mod tests {
    use super::{StringInterner, SymId};

    #[test]
    fn intern_roundtrip_and_dedup() {
        let mut interner = StringInterner::with_capacity(8);
        assert!(interner.is_empty());
        let first = interner.intern("hello");
        let second = interner.intern("world");
        let dup = interner.intern("hello");
        assert_eq!(first, dup);
        assert_ne!(first, second);
        assert_eq!(interner.len(), 2);
        assert_eq!(interner.resolve(first), "hello");
        assert_eq!(interner.resolve(second), "world");
        assert_eq!(interner.get("world"), Some(second));
        assert_eq!(interner.get("missing"), None);
        assert!(first.is_valid());
        assert!(!SymId::INVALID.is_valid());
    }

    #[test]
    fn intern_grows_across_rehashes() {
        let mut interner = StringInterner::new();
        assert_eq!(interner.get("absent"), None);
        let mut ids = Vec::new();
        for idx in 0..200_u32 {
            let text = format!("sym_{idx}");
            let sym = interner.intern(&text);
            assert_eq!(sym.0, idx);
            ids.push((sym, text));
        }
        assert_eq!(interner.len(), 200);
        for (sym, text) in &ids {
            assert_eq!(interner.resolve(*sym), text.as_str());
            assert_eq!(interner.get(text), Some(*sym));
            assert_eq!(interner.intern(text), *sym);
        }
    }

    #[test]
    fn flat_export_and_import_roundtrip() {
        let mut interner = StringInterner::with_capacity(64);
        let mut pairs = Vec::new();
        for idx in 0..300_u32 {
            let text = format!("pkg.sub.Type_{idx}");
            let sym = interner.intern(&text);
            pairs.push((sym, text));
        }
        let flat = interner.export_flat();
        let mut restored =
            StringInterner::from_flat(flat.bytes, &flat.offsets, flat.hashes, &flat.packed_buckets)
                .expect("valid flat interner");
        assert_eq!(restored.len(), interner.len());
        for (sym, text) in &pairs {
            assert_eq!(restored.resolve(*sym), text.as_str());
            assert_eq!(restored.get(text), Some(*sym));
            assert_eq!(restored.intern(text), *sym);
        }
        let fresh = restored.intern("brand_new_symbol");
        assert_eq!(fresh.0, 300);
        assert_eq!(restored.resolve(fresh), "brand_new_symbol");
        assert_eq!(restored.get("brand_new_symbol"), Some(fresh));
    }
}
