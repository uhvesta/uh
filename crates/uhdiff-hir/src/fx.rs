//! A fast, deterministic, non-cryptographic hasher (`FxHash`) for in-memory lookup tables.
//!
//! Every key hashed here comes from the analyzed repository, which is trusted input, so the
//! `HashDoS` resistance of the default `SipHash` buys nothing while costing most of a short key's
//! lookup. Iteration order of these maps must never reach output, exactly as with
//! [`std::collections::HashMap`]'s random seeds.

use core::hash::{BuildHasherDefault, Hasher};
use std::collections::{HashMap, HashSet};

/// The 64-bit `FxHash` multiply-rotate hasher (the `rustc-hash` 1.x step).
#[derive(Debug, Default, Clone, Copy)]
#[expect(
    clippy::module_name_repetitions,
    reason = "the conventional FxHash names"
)]
pub struct FxHasher {
    /// Running hash.
    hash: u64,
}

/// The `FxHash` multiplier.
const SEED: u64 = 0x517c_c1b7_2722_0a95;

impl FxHasher {
    /// Mixes one word into the hash.
    #[inline]
    const fn add_to_hash(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(SEED);
    }
}

#[expect(
    clippy::missing_trait_methods,
    reason = "the signed and 128-bit writes forward to the unsigned ones"
)]
#[expect(
    clippy::host_endian_bytes,
    reason = "a hash only has to be stable within one process"
)]
#[expect(
    clippy::renamed_function_params,
    reason = "the trait's one-letter names fail min_ident_chars"
)]
impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut rest = bytes;
        while let Some((word, tail)) = rest.split_first_chunk::<8>() {
            self.add_to_hash(u64::from_ne_bytes(*word));
            rest = tail;
        }
        if let Some((word, tail)) = rest.split_first_chunk::<4>() {
            self.add_to_hash(u64::from(u32::from_ne_bytes(*word)));
            rest = tail;
        }
        if let Some((word, tail)) = rest.split_first_chunk::<2>() {
            self.add_to_hash(u64::from(u16::from_ne_bytes(*word)));
            rest = tail;
        }
        if let Some(&last) = rest.first() {
            self.add_to_hash(u64::from(last));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.add_to_hash(u64::from(value));
    }

    #[inline]
    fn write_u16(&mut self, value: u16) {
        self.add_to_hash(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.add_to_hash(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.add_to_hash(value);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.write(&value.to_ne_bytes());
    }
}

/// Builds [`FxHasher`]s.
#[expect(
    clippy::module_name_repetitions,
    reason = "the conventional FxHash names"
)]
pub type FxBuildHasher = BuildHasherDefault<FxHasher>;

/// A [`HashMap`] hashed with [`FxHasher`].
#[expect(
    clippy::module_name_repetitions,
    reason = "the conventional FxHash names"
)]
pub type FxHashMap<K, V> = HashMap<K, V, FxBuildHasher>;

/// A [`HashSet`] hashed with [`FxHasher`].
#[expect(
    clippy::module_name_repetitions,
    reason = "the conventional FxHash names"
)]
pub type FxHashSet<K> = HashSet<K, FxBuildHasher>;
