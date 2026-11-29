//! Fast non-cryptographic `FxHash` collections for internal extraction maps and sets.

use core::hash::{BuildHasherDefault, Hasher};
use std::collections::{HashMap, HashSet};

/// Multiplicative constant used by `rustc-hash` (`FxHasher`).
const FX_MULTIPLIER: u64 = 0x517c_c1b7_2722_0a95_u64;

/// A [`HashMap`] using [`FxHasher`].
pub(crate) type FxHashMap<Key, Val> = HashMap<Key, Val, BuildHasherDefault<FxHasher>>;

/// A [`HashSet`] using [`FxHasher`].
pub(crate) type FxHashSet<Val> = HashSet<Val, BuildHasherDefault<FxHasher>>;

/// Fast non-cryptographic hasher modeled on `rustc-hash`.
#[derive(Debug, Default)]
pub(crate) struct FxHasher {
    /// Running hash state.
    hash: u64,
}

impl FxHasher {
    /// Mixes a 64-bit word into the running hash state.
    #[inline]
    const fn add_word(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(FX_MULTIPLIER);
    }
}

#[expect(
    clippy::missing_trait_methods,
    reason = "Hasher default methods delegate to write/write_u8/write_u64 as needed"
)]
impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }

    #[inline]
    #[expect(
        clippy::host_endian_bytes,
        reason = "in-process hash table key hashing never serializes hash values"
    )]
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rem) = bytes.as_chunks::<8>();
        for &arr in chunks {
            self.add_word(u64::from_ne_bytes(arr));
        }
        if !rem.is_empty() {
            let mut tail = [0_u8; 8];
            if let Some(dest) = tail.get_mut(..rem.len()) {
                dest.copy_from_slice(rem);
            }
            self.add_word(u64::from_ne_bytes(tail));
        }
    }

    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_word(u64::from(i));
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_word(u64::from(i));
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_word(i);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_word(u64::try_from(i).unwrap_or(u64::MAX));
    }
}
