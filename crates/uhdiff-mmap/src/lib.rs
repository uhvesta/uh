//! Zero-copy `mmap`-backed flat binary archives (`.uhdm`) for `uhdiff`.
//!
//! Encapsulates a minimal, audited POSIX `mmap`/`munmap` wrapper on Unix (with a safe `fs::read`
//! fallback on non-Unix platforms) behind a 100% safe public API. All other workspace crates
//! remain `#![forbid(unsafe_code)]`.

pub mod rows;

use core::fmt;
use core::mem::{align_of, size_of};
use core::slice;
use core::str;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::fs::{self, File};
use std::io::{self, BufWriter, Write as _};
use std::path::Path;

/// Monotonic counter used to disambiguate concurrent atomic temp files within one process.
static ATOMIC_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Magic bytes identifying a `uhdiff` zero-copy flat archive (`.uhdm`).
pub const ARCHIVE_MAGIC: [u8; 4] = *b"UHDM";

/// Trailing 8-byte sentinel written at the end of every `.uhdm` archive to detect truncation in O(1).
const ARCHIVE_TAIL_SENTINEL: [u8; 8] = *b"UHDMEND!";

/// Current binary format version for `.uhdm` archives.
pub const ARCHIVE_VERSION: u32 = 1_u32;

/// Fixed byte size of the archive header.
const HEADER_BYTES: usize = 32_usize;

/// Fixed byte size of each section directory entry.
const SECTION_ENTRY_BYTES: usize = 32_usize;

/// Required byte alignment for every section payload in a `.uhdm` archive.
const SECTION_ALIGN: usize = 8_usize;

/// Marker trait for `#[repr(C)]` plain-old-data types with no uninitialized padding bytes and
/// alignment `<= 8`, safe to view directly from 8-byte-aligned `mmap` pages.
///
/// # Safety
///
/// Implementors must be `#[repr(C)]` (or primitive integers), have no uninitialized padding bytes,
/// accept any bit pattern as valid, and have `align_of::<Self>() <= 8`.
pub unsafe trait Pod: Copy + 'static {}

// SAFETY: Primitive integers have no padding, accept all bit patterns, and have alignment <= 8.
unsafe impl Pod for u8 {}
// SAFETY: Primitive integers have no padding, accept all bit patterns, and have alignment <= 8.
unsafe impl Pod for u16 {}
// SAFETY: Primitive integers have no padding, accept all bit patterns, and have alignment <= 8.
unsafe impl Pod for u32 {}
// SAFETY: Primitive integers have no padding, accept all bit patterns, and have alignment <= 8.
unsafe impl Pod for u64 {}
// SAFETY: Primitive integers have no padding, accept all bit patterns, and have alignment <= 8.
unsafe impl Pod for i32 {}
// SAFETY: Primitive integers have no padding, accept all bit patterns, and have alignment <= 8.
unsafe impl Pod for i64 {}

/// Reinterprets a [`Pod`] slice as raw bytes.
fn pod_as_bytes<T: Pod>(items: &[T]) -> &[u8] {
    let byte_len = items.len().saturating_mul(size_of::<T>());
    if byte_len == 0 {
        return &[];
    }
    // SAFETY: `T: Pod` guarantees no uninitialized padding bytes and valid byte representation
    // across the contiguous slice `items` of length `byte_len`.
    unsafe { slice::from_raw_parts(items.as_ptr().cast::<u8>(), byte_len) }
}

/// Reinterprets a byte slice as a [`Pod`] slice after verifying alignment and size divisibility.
fn pod_from_bytes<T: Pod>(bytes: &[u8]) -> Option<&[T]> {
    let elem_size = size_of::<T>();
    if elem_size == 0 || align_of::<T>() > SECTION_ALIGN {
        return None;
    }
    if bytes.is_empty() {
        return Some(&[]);
    }
    if !bytes.len().is_multiple_of(elem_size) {
        return None;
    }
    if bytes.as_ptr().align_offset(align_of::<T>()) != 0 {
        return None;
    }
    let count = bytes.len() / elem_size;
    // SAFETY: `bytes` is non-empty, properly aligned for `T`, has length `count * size_of::<T>()`,
    // and `T: Pod` guarantees all bit patterns are valid and no interior mutability exists.
    Some(unsafe { slice::from_raw_parts(bytes.as_ptr().cast::<T>(), count) })
}

#[cfg(unix)]
mod unix_mmap {
    use core::ffi::c_void;
    use core::ptr;
    use std::fs::File;
    use std::io;
    use std::os::unix::io::AsRawFd as _;

    /// POSIX `PROT_READ` flag.
    const PROT_READ: i32 = 1;
    /// POSIX `MAP_PRIVATE` flag.
    const MAP_PRIVATE: i32 = 2;
    /// POSIX `MADV_WILLNEED` hint (same numeric value on macOS and Linux).
    const MADV_WILLNEED: i32 = 3;

    unsafe extern "C" {
        fn mmap(
            addr: *mut c_void,
            len: usize,
            prot: i32,
            flags: i32,
            fd: i32,
            offset: i64,
        ) -> *mut c_void;
        fn munmap(addr: *mut c_void, len: usize) -> i32;
        fn madvise(addr: *mut c_void, len: usize, advice: i32) -> i32;
    }

    /// Raw read-only `MAP_PRIVATE` mapping owned by [`super::MappedFile`].
    pub(super) struct RawMmap {
        /// Base pointer returned by `mmap(2)` (page-aligned, therefore always >= 8-byte aligned).
        ptr: *mut c_void,
        /// Exact mapped byte length (`> 0`).
        len: usize,
    }

    // SAFETY: `RawMmap` holds an immutable `PROT_READ | MAP_PRIVATE` mapping; sharing `&[u8]`
    // across threads or moving ownership to another thread is sound.
    unsafe impl Send for RawMmap {}
    // SAFETY: Read-only mapping has no interior mutability.
    unsafe impl Sync for RawMmap {}

    impl RawMmap {
        /// Maps `file` read-only (`PROT_READ | MAP_PRIVATE`) for `len` bytes (`len > 0`).
        pub(super) fn map_file(file: &File, len: usize, will_need: bool) -> io::Result<Self> {
            let map_failed = ptr::without_provenance_mut::<c_void>(usize::MAX);
            // SAFETY: `file.as_raw_fd()` is a valid open file descriptor, `len > 0`, and
            // `PROT_READ | MAP_PRIVATE` creates an immutable private mapping at offset 0.
            let mapped = unsafe {
                mmap(
                    ptr::null_mut(),
                    len,
                    PROT_READ,
                    MAP_PRIVATE,
                    file.as_raw_fd(),
                    0_i64,
                )
            };
            if mapped == map_failed || mapped.is_null() {
                return Err(io::Error::last_os_error());
            }
            if will_need {
                // SAFETY: `mapped..mapped+len` is a valid live mapping just returned by `mmap`.
                let _ = unsafe { madvise(mapped, len, MADV_WILLNEED) };
            }
            Ok(Self { ptr: mapped, len })
        }

        /// Returns the mapped bytes as a read-only slice.
        #[inline]
        pub(super) fn as_bytes(&self) -> &[u8] {
            // SAFETY: `self.ptr` is non-null, page-aligned, valid for `self.len` bytes for the
            // lifetime of `self`, and mapped read-only.
            unsafe { core::slice::from_raw_parts(self.ptr.cast::<u8>(), self.len) }
        }
    }

    impl Drop for RawMmap {
        fn drop(&mut self) {
            // SAFETY: `self.ptr` and `self.len` came directly from a successful `mmap(2)` call
            // and are unmapped exactly once here.
            let _ = unsafe { munmap(self.ptr, self.len) };
        }
    }
}

/// Backing storage for [`MappedFile`]: either a POSIX `mmap` region or an aligned `Vec<u64>`
/// buffer (used for in-memory archives, empty files, or non-Unix fallback).
enum MappedBacking {
    /// Read-only POSIX `mmap(2)` region.
    #[cfg(unix)]
    Mmap(unix_mmap::RawMmap),
    /// 8-byte-aligned owned heap buffer (`Vec<u64>` + exact byte length).
    Owned {
        /// Backing 8-byte-aligned words.
        words: Vec<u64>,
        /// Exact valid byte length (`<= words.len() * 8`).
        byte_len: usize,
    },
}

/// RAII read-only memory-mapped file handle that unmaps cleanly on [`Drop`].
///
/// Always guarantees at least 8-byte alignment for [`Self::as_bytes`] so 8-byte-aligned sections
/// inside a `.uhdm` archive can be viewed directly as `&[T]` without copying.
pub struct MappedFile {
    /// Underlying OS mapping or aligned buffer.
    backing: MappedBacking,
    /// Number of leading bytes [`Self::as_bytes`] exposes (`usize::MAX` for the whole mapping;
    /// a sealed archive hides its trailing seal this way).
    limit: usize,
}

impl fmt::Debug for MappedFile {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("MappedFile")
            .field("len", &self.len())
            .finish()
    }
}

impl MappedFile {
    /// Opens `path` read-only and maps it into memory (with `MADV_WILLNEED` when `will_need` is
    /// `true`). Empty files succeed without calling `mmap(2)`.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if the file cannot be opened, stat'd, or mapped.
    pub fn open_with_hint(path: &Path, will_need: bool) -> io::Result<Self> {
        let file = File::open(path)?;
        let meta_len = file.metadata()?.len();
        let len = usize::try_from(meta_len)
            .map_err(|_err| io::Error::new(io::ErrorKind::InvalidData, "file exceeds usize"))?;
        if len == 0 {
            return Ok(Self {
                backing: MappedBacking::Owned {
                    words: Vec::new(),
                    byte_len: 0,
                },
                limit: usize::MAX,
            });
        }
        #[cfg(unix)]
        {
            let raw = unix_mmap::RawMmap::map_file(&file, len, will_need)?;
            Ok(Self {
                backing: MappedBacking::Mmap(raw),
                limit: usize::MAX,
            })
        }
        #[cfg(not(unix))]
        {
            let _ = will_need;
            let bytes = fs::read(path)?;
            Ok(Self::from_bytes(&bytes))
        }
    }

    /// Opens `path` read-only and maps it into memory with `MADV_WILLNEED`.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if the file cannot be opened or mapped.
    pub fn open(path: &Path) -> io::Result<Self> {
        Self::open_with_hint(path, true)
    }

    /// Creates an 8-byte-aligned in-memory [`MappedFile`] by copying `bytes`.
    #[must_use]
    pub fn from_bytes(bytes: &[u8]) -> Self {
        let word_count = bytes.len().div_ceil(8_usize);
        let mut words = vec![0_u64; word_count];
        for (idx, chunk) in bytes.chunks(8_usize).enumerate() {
            let mut buf = [0_u8; 8];
            if let Some(dst) = buf.get_mut(..chunk.len()) {
                dst.copy_from_slice(chunk);
            }
            if let Some(slot) = words.get_mut(idx) {
                *slot = u64::from_ne_bytes(buf);
            }
        }
        Self {
            backing: MappedBacking::Owned {
                words,
                byte_len: bytes.len(),
            },
            limit: usize::MAX,
        }
    }

    /// Restricts [`Self::as_bytes`] to the first `len` bytes of the mapping.
    #[must_use]
    fn with_limit(mut self, len: usize) -> Self {
        self.limit = len;
        self
    }

    /// Returns every mapped byte, ignoring any limit set by [`Self::with_limit`].
    #[inline]
    fn all_bytes(&self) -> &[u8] {
        match &self.backing {
            #[cfg(unix)]
            MappedBacking::Mmap(raw) => raw.as_bytes(),
            MappedBacking::Owned { words, byte_len } => {
                let full = pod_as_bytes(words.as_slice());
                full.get(..*byte_len).unwrap_or(&[])
            }
        }
    }

    /// Returns the mapped file contents as a read-only byte slice (at least 8-byte aligned).
    #[must_use]
    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        let all = self.all_bytes();
        all.get(..self.limit).unwrap_or(all)
    }

    /// Returns the mapped byte length.
    #[must_use]
    #[inline]
    pub fn len(&self) -> usize {
        self.as_bytes().len()
    }

    /// Returns `true` when the mapped file is 0 bytes long.
    #[must_use]
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Computes a 64-bit FNV-1a checksum over `bytes`.
#[must_use]
fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for &byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3_u64);
    }
    hash
}

/// Fast 64-bit integrity checksum over `bytes`.
///
/// Four independent word-at-a-time lanes (several GiB/s): any change confined to one 8-byte
/// word always changes the result, and any other change does with probability `1 - 2^-64`.
/// Not cryptographic: it detects corruption, not tampering.
#[must_use]
pub fn checksum64(bytes: &[u8]) -> u64 {
    const K1: u64 = 0x9e37_79b9_7f4a_7c15;
    const K2: u64 = 0xc2b2_ae3d_27d4_eb4f;
    const K3: u64 = 0x1656_67b1_9e37_79f9;
    const K4: u64 = 0x27d4_eb2f_1656_67c5;
    let step = |lane: u64, word: u64, mul: u64| (lane ^ word).rotate_left(29).wrapping_mul(mul);
    let [mut lane_a, mut lane_b, mut lane_c, mut lane_d] = [K1, K2, K3, K4];
    let (blocks, tail) = bytes.as_chunks::<32>();
    for block in blocks {
        let (words, _) = block.as_chunks::<8>();
        if let [word_a, word_b, word_c, word_d] = *words {
            lane_a = step(lane_a, u64::from_le_bytes(word_a), K1);
            lane_b = step(lane_b, u64::from_le_bytes(word_b), K2);
            lane_c = step(lane_c, u64::from_le_bytes(word_c), K3);
            lane_d = step(lane_d, u64::from_le_bytes(word_d), K4);
        }
    }
    // The tail is zero-padded to a whole block; the total length is mixed in below, so a
    // trailing zero byte still changes the result.
    if !tail.is_empty() {
        let mut padded = [0_u8; 32];
        if let Some(dst) = padded.get_mut(..tail.len()) {
            dst.copy_from_slice(tail);
        }
        let (words, _) = padded.as_chunks::<8>();
        if let [word_a, word_b, word_c, word_d] = *words {
            lane_a = step(lane_a, u64::from_le_bytes(word_a), K1);
            lane_b = step(lane_b, u64::from_le_bytes(word_b), K2);
            lane_c = step(lane_c, u64::from_le_bytes(word_c), K3);
            lane_d = step(lane_d, u64::from_le_bytes(word_d), K4);
        }
    }
    let lanes = [lane_a, lane_b, lane_c, lane_d];
    let mut mixed = (bytes.len() as u64).wrapping_mul(K4);
    for lane in lanes {
        mixed = (mixed.rotate_left(23) ^ lane).wrapping_mul(K1);
    }
    mixed ^= mixed >> 29;
    mixed = mixed.wrapping_mul(K3);
    mixed ^ (mixed >> 32)
}

/// Magic bytes ending every sealed file.
const SEAL_MAGIC: [u8; 8] = *b"UHDSEAL1";

/// Byte length of the seal appended to a sealed file.
const SEAL_BYTES: usize = 32;

/// Identity of a sealed cache file: what kind of artefact it is and the key of the exact
/// inputs it was derived from.
///
/// A sealed file is the payload (for a `.uhdm` archive, the archive bytes, unchanged) followed
/// by a 32-byte seal: `key`, `kind`, a reserved zero word, a [`checksum64`] over everything
/// before it, and [`SEAL_MAGIC`]. [`open_sealed_payload`] hands the payload out only when the
/// kind and key are the expected ones and the checksum matches, so a file that was derived
/// from other inputs, or whose bytes changed on disk, is never read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Seal {
    /// Caller-chosen artefact kind (one per file role).
    pub kind: u32,
    /// Key of the inputs the payload was derived from.
    pub key: u64,
}

impl Seal {
    /// Creates a seal for artefact `kind` derived from the inputs identified by `key`.
    #[must_use]
    pub const fn new(kind: u32, key: u64) -> Self {
        Self { kind, key }
    }

    /// The 16 seal bytes that precede the checksum.
    fn prefix(self) -> [u8; 16] {
        let mut out = [0_u8; 16];
        let (key_dst, rest) = out.split_at_mut(8);
        key_dst.copy_from_slice(&self.key.to_le_bytes());
        if let Some(kind_dst) = rest.get_mut(..4) {
            kind_dst.copy_from_slice(&self.kind.to_le_bytes());
        }
        out
    }

    /// Checksum of `payload` followed by this seal's prefix.
    fn checksum(self, payload: &[u8]) -> u64 {
        checksum64(payload) ^ checksum64(&self.prefix()).rotate_left(31)
    }

    /// The complete 32-byte seal for `payload`.
    fn trailer(self, payload: &[u8]) -> [u8; SEAL_BYTES] {
        let mut out = [0_u8; SEAL_BYTES];
        let (prefix_dst, rest) = out.split_at_mut(16);
        prefix_dst.copy_from_slice(&self.prefix());
        let (sum_dst, magic_dst) = rest.split_at_mut(8);
        sum_dst.copy_from_slice(&self.checksum(payload).to_le_bytes());
        magic_dst.copy_from_slice(&SEAL_MAGIC);
        out
    }
}

/// Atomically writes `payload` followed by its `seal` to `path` (a unique sibling temp file,
/// then a rename), creating the parent directory first.
///
/// # Errors
///
/// Returns [`io::Error`] if creating, writing, or renaming the file fails.
pub fn write_sealed_atomic(path: &Path, payload: &[u8], seal: Seal) -> io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let pid = std::process::id();
    let seq = ATOMIC_TMP_SEQ.fetch_add(1_u64, Ordering::Relaxed);
    let tmp_name = format!(
        ".{}.{pid}.{seq}.tmp",
        path.file_name()
            .and_then(|name| name.to_str())
            .unwrap_or("sealed.bin")
    );
    let tmp_path = path.with_file_name(tmp_name);
    let write_result = (|| -> io::Result<()> {
        let mut file = File::create(&tmp_path)?;
        file.write_all(payload)?;
        file.write_all(&seal.trailer(payload))?;
        drop(file);
        fs::rename(&tmp_path, path)
    })();
    if write_result.is_err() {
        drop(fs::remove_file(&tmp_path));
    }
    write_result
}

/// Maps the sealed file at `path` and returns its payload, after checking that it ends with a
/// seal of the `expected` kind and key whose checksum matches the payload.
///
/// # Errors
///
/// Returns [`io::Error`] if the file cannot be mapped, or [`io::ErrorKind::InvalidData`] when
/// the seal is missing, names another kind or key, or its checksum does not match.
pub fn open_sealed_payload(path: &Path, expected: Seal) -> io::Result<MappedFile> {
    let result = open_sealed_payload_inner(path, expected);
    if let Err(err) = &result
        && err.kind() != io::ErrorKind::NotFound
        && SEAL_TRACE.load(Ordering::Relaxed)
    {
        drop(writeln!(
            io::stderr(),
            "uh: cache: not using {}: {err}",
            path.display()
        ));
    }
    result
}

/// Whether [`open_sealed_payload`] reports each file it refuses on stderr.
static SEAL_TRACE: AtomicBool = AtomicBool::new(false);

/// Turns on (or off) a one-line stderr note for every sealed file that is refused.
///
/// A file is refused when it is damaged, truncated, or sealed for other inputs than the
/// caller expects. The caller then rebuilds what the file held; the note says why the cache
/// was not used.
pub fn trace_seal_rejections(enabled: bool) {
    SEAL_TRACE.store(enabled, Ordering::Relaxed);
}

/// [`open_sealed_payload`] without the trace note.
fn open_sealed_payload_inner(path: &Path, expected: Seal) -> io::Result<MappedFile> {
    let invalid = |msg: &'static str| io::Error::new(io::ErrorKind::InvalidData, msg);
    let mapped = MappedFile::open(path)?;
    let all = mapped.all_bytes();
    let payload_len = all
        .len()
        .checked_sub(SEAL_BYTES)
        .ok_or_else(|| invalid("file too small for a seal"))?;
    let (payload, seal_bytes) = all.split_at(payload_len);
    if seal_bytes.get(24..) != Some(SEAL_MAGIC.as_slice()) {
        return Err(invalid("missing seal"));
    }
    if seal_bytes.get(..16) != Some(expected.prefix().as_slice()) {
        return Err(invalid("sealed for other inputs"));
    }
    if seal_bytes.get(16..24) != Some(expected.checksum(payload).to_le_bytes().as_slice()) {
        return Err(invalid("seal checksum mismatch"));
    }
    Ok(mapped.with_limit(payload_len))
}

/// On-disk header at offset 0 of every `.uhdm` archive (32 bytes, 8-byte aligned).
#[repr(C)]
#[derive(Debug, Clone, Copy)]
struct ArchiveHeader {
    /// Magic bytes (`*b"UHDM"`).
    magic: [u8; 4],
    /// Archive format version (`ARCHIVE_VERSION`).
    version: u32,
    /// Number of entries in the section directory immediately following this header.
    section_count: u32,
    /// Reserved flags (0).
    flags: u32,
    /// Expected total file length in bytes.
    file_len: u64,
    /// FNV-1a 64-bit checksum over header prefix `[0..24]` + section directory bytes.
    dir_checksum: u64,
}

// SAFETY: `ArchiveHeader` is `#[repr(C)]`, 32 bytes with zero padding, alignment 8 <= 8.
unsafe impl Pod for ArchiveHeader {}

/// On-disk section directory entry (32 bytes, 8-byte aligned).
#[repr(C)]
#[derive(Debug, Clone, Copy)]
struct SectionEntry {
    /// Caller-chosen section tag.
    tag: u32,
    /// Explicit padding (0).
    _pad: u32,
    /// 8-byte-aligned byte offset from start of archive.
    offset: u64,
    /// Exact payload byte length (excluding trailing alignment padding).
    byte_len: u64,
    /// Logical element count (informational / for POD slices).
    count: u64,
}

// SAFETY: `SectionEntry` is `#[repr(C)]`, 32 bytes with explicit `_pad`, alignment 8 <= 8.
unsafe impl Pod for SectionEntry {}

/// Fast 64-bit `FxHash` over a byte slice (word-at-a-time for low-overhead string pooling).
#[inline]
#[must_use]
fn fx_hash_bytes(bytes: &[u8]) -> u64 {
    const K: u64 = 0x517c_c1b7_2722_0a95_u64;
    let mut hash = 0_u64;
    let (chunks, remainder) = bytes.as_chunks::<8>();
    for &arr in chunks {
        hash = (hash.rotate_left(5_u32) ^ u64::from_ne_bytes(arr)).wrapping_mul(K);
    }
    for &byte in remainder {
        hash = (hash.rotate_left(5_u32) ^ u64::from(byte)).wrapping_mul(K);
    }
    hash
}

/// Empty bucket sentinel for [`StringPoolBuilder`].
const EMPTY_BUCKET: u64 = u32::MAX as u64;

/// Computes the power-of-two bucket count for `capacity` entries at <= 62.5% load.
#[inline]
fn pool_bucket_count(capacity: usize) -> usize {
    if capacity == 0 {
        return 0;
    }
    let min_needed = capacity.saturating_mul(8).div_ceil(5).max(16);
    min_needed.checked_next_power_of_two().unwrap_or(min_needed)
}

/// Deduplicating UTF-8 string pool builder for `.uhdm` flat archives.
///
/// Uses a zero-allocation flat open-addressing hash table over the contiguous `bytes` buffer so
/// interning hundreds of thousands of strings performs zero per-string heap allocations.
#[derive(Debug, Default)]
pub struct StringPoolBuilder {
    /// Open-addressing buckets storing `(u64::from(tag) << 32) | u64::from(id)`.
    buckets: Vec<u64>,
    /// Cached 64-bit hash per interned string ID for fast table growth.
    hashes: Vec<u64>,
    /// Byte offsets into `bytes`: string `id` occupies `offsets[id]..offsets[id + 1]`.
    offsets: Vec<u32>,
    /// Contiguous UTF-8 bytes of all interned strings.
    bytes: Vec<u8>,
}

impl StringPoolBuilder {
    /// Creates an empty [`StringPoolBuilder`] with preallocated capacities.
    #[must_use]
    pub fn with_capacity(strings_cap: usize, bytes_cap: usize) -> Self {
        let mut offsets = Vec::with_capacity(strings_cap.saturating_add(1));
        offsets.push(0_u32);
        let bucket_len = pool_bucket_count(strings_cap);
        Self {
            buckets: vec![EMPTY_BUCKET; bucket_len],
            hashes: Vec::with_capacity(strings_cap),
            offsets,
            bytes: Vec::with_capacity(bytes_cap),
        }
    }

    /// Returns the raw byte slice of string `id`.
    #[inline]
    fn get_bytes(&self, id: u32) -> &[u8] {
        let idx = id as usize;
        let (Some(&start), Some(&end)) = (
            self.offsets.get(idx),
            self.offsets.get(idx.saturating_add(1)),
        ) else {
            return &[];
        };
        self.bytes
            .get((start as usize)..(end as usize))
            .unwrap_or(&[])
    }

    /// Doubles (or initializes) [`Self::buckets`] using cached [`Self::hashes`].
    #[cold]
    fn grow_buckets(&mut self) {
        let new_len = if self.buckets.is_empty() {
            16_usize
        } else {
            self.buckets.len().saturating_mul(2)
        };
        let mask = new_len.saturating_sub(1);
        let mut new_buckets = vec![EMPTY_BUCKET; new_len];
        for (idx, &hash) in self.hashes.iter().enumerate() {
            let id = u32::try_from(idx).unwrap_or(u32::MAX);
            let tag = hash & !u64::from(u32::MAX);
            let mut slot = usize::try_from((hash ^ (hash >> 32_u32)) & (mask as u64)).unwrap_or(0);
            loop {
                if let Some(bucket) = new_buckets.get_mut(slot)
                    && *bucket == EMPTY_BUCKET
                {
                    *bucket = tag | u64::from(id);
                    break;
                }
                slot = slot.wrapping_add(1) & mask;
            }
        }
        self.buckets = new_buckets;
    }

    /// Looks up `text` without inserting it (read-only, safe to call concurrently from threads).
    #[must_use]
    #[inline]
    pub fn get(&self, text: &str) -> Option<u32> {
        if self.buckets.is_empty() {
            return None;
        }
        let needle = text.as_bytes();
        let hash = fx_hash_bytes(needle);
        let tag = hash & !u64::from(u32::MAX);
        let mask = self.buckets.len().saturating_sub(1);
        let mut slot = usize::try_from((hash ^ (hash >> 32_u32)) & (mask as u64)).unwrap_or(0);
        loop {
            let &bucket = self.buckets.get(slot)?;
            if bucket == EMPTY_BUCKET {
                return None;
            }
            if (bucket & !u64::from(u32::MAX)) == tag {
                let id = u32::try_from(bucket & u64::from(u32::MAX)).unwrap_or(u32::MAX);
                if self.get_bytes(id) == needle {
                    return Some(id);
                }
            }
            slot = slot.wrapping_add(1) & mask;
        }
    }

    /// Interns `text` and returns its dense `u32` string ID.
    #[inline]
    pub fn intern(&mut self, text: &str) -> u32 {
        let needle = text.as_bytes();
        let hash = fx_hash_bytes(needle);
        let next_len = self.hashes.len().saturating_add(1);
        if next_len.saturating_mul(8) > self.buckets.len().saturating_mul(5) {
            self.grow_buckets();
        }
        let tag = hash & !u64::from(u32::MAX);
        let mask = self.buckets.len().saturating_sub(1);
        let mut slot = usize::try_from((hash ^ (hash >> 32_u32)) & (mask as u64)).unwrap_or(0);
        loop {
            let Some(&bucket) = self.buckets.get(slot) else {
                return u32::MAX;
            };
            if bucket == EMPTY_BUCKET {
                break;
            }
            if (bucket & !u64::from(u32::MAX)) == tag {
                let id = u32::try_from(bucket & u64::from(u32::MAX)).unwrap_or(u32::MAX);
                if self.get_bytes(id) == needle {
                    return id;
                }
            }
            slot = slot.wrapping_add(1) & mask;
        }
        if self.offsets.is_empty() {
            self.offsets.push(0_u32);
        }
        let id = u32::try_from(self.offsets.len().saturating_sub(1)).unwrap_or(u32::MAX);
        self.bytes.extend_from_slice(needle);
        let end_off = u32::try_from(self.bytes.len()).unwrap_or(u32::MAX);
        self.offsets.push(end_off);
        self.hashes.push(hash);
        if let Some(bucket) = self.buckets.get_mut(slot) {
            *bucket = tag | u64::from(id);
        }
        id
    }

    /// Interns an optional string, returning [`rows::NO_STR`] for `None`.
    pub fn intern_opt(&mut self, text: Option<&str>) -> u32 {
        text.map_or(rows::NO_STR, |s| self.intern(s))
    }

    /// Returns the offset table (`len == string_count + 1`).
    #[must_use]
    pub fn offsets(&self) -> &[u32] {
        if self.offsets.is_empty() {
            &[0_u32]
        } else {
            &self.offsets
        }
    }

    /// Returns the contiguous UTF-8 byte buffer.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Returns the number of unique interned strings.
    #[must_use]
    pub fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    /// Returns `true` when no strings have been interned.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Zero-copy read-only view of a flat UTF-8 string pool inside a [`FlatArchive`].
#[derive(Debug, Clone, Copy)]
pub struct StringPoolView<'archive> {
    /// Byte offsets (`len == string_count + 1`).
    offsets: &'archive [u32],
    /// Validated UTF-8 string bytes.
    text: &'archive str,
}

impl<'archive> StringPoolView<'archive> {
    /// Returns the string for `id` in O(1), or `""` if `id` is out of range.
    #[must_use]
    #[inline]
    pub fn get(&self, id: u32) -> &'archive str {
        let idx = id as usize;
        let (Some(&start), Some(&end)) = (
            self.offsets.get(idx),
            self.offsets.get(idx.saturating_add(1)),
        ) else {
            return "";
        };
        self.text
            .get((start as usize)..(end as usize))
            .unwrap_or("")
    }

    /// Returns `Some(&str)` for `id` unless `id == rows::NO_STR`.
    #[must_use]
    #[inline]
    pub fn get_opt(&self, id: u32) -> Option<&'archive str> {
        if id == rows::NO_STR {
            None
        } else {
            Some(self.get(id))
        }
    }

    /// Returns the number of strings in this pool.
    #[must_use]
    #[inline]
    pub const fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    /// Returns `true` when the pool contains zero strings.
    #[must_use]
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// Staged section buffered by [`FlatArchiveWriter`] prior to writing.
struct StagedSection {
    /// Caller section tag.
    tag: u32,
    /// Logical element count.
    count: u64,
    /// Raw payload bytes.
    bytes: Vec<u8>,
}

/// Builder for writing an 8-byte-aligned `.uhdm` flat binary archive atomically to disk or bytes.
#[derive(Default)]
pub struct FlatArchiveWriter {
    /// Staged sections in write order.
    sections: Vec<StagedSection>,
}

impl fmt::Debug for FlatArchiveWriter {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FlatArchiveWriter")
            .field("section_count", &self.sections.len())
            .finish()
    }
}

impl FlatArchiveWriter {
    /// Creates an empty [`FlatArchiveWriter`].
    #[must_use]
    pub const fn new() -> Self {
        Self {
            sections: Vec::new(),
        }
    }

    /// Appends a contiguous [`Pod`] slice section under `tag`.
    pub fn push_slice<T: Pod>(&mut self, tag: u32, items: &[T]) {
        self.sections.push(StagedSection {
            tag,
            count: u64::try_from(items.len()).unwrap_or(u64::MAX),
            bytes: pod_as_bytes(items).to_vec(),
        });
    }

    /// Appends a raw byte section under `tag`.
    pub fn push_bytes(&mut self, tag: u32, bytes: &[u8]) {
        self.sections.push(StagedSection {
            tag,
            count: u64::try_from(bytes.len()).unwrap_or(u64::MAX),
            bytes: bytes.to_vec(),
        });
    }

    /// Appends an owned raw byte section under `tag` without copying `bytes`.
    pub fn push_owned_bytes(&mut self, tag: u32, bytes: Vec<u8>) {
        self.sections.push(StagedSection {
            tag,
            count: u64::try_from(bytes.len()).unwrap_or(u64::MAX),
            bytes,
        });
    }

    /// Appends a [`StringPoolBuilder`] as two sections (`offsets_tag` and `bytes_tag`).
    pub fn push_string_pool(&mut self, offsets_tag: u32, bytes_tag: u32, pool: &StringPoolBuilder) {
        self.push_slice(offsets_tag, pool.offsets());
        self.push_bytes(bytes_tag, pool.bytes());
    }

    /// Streams the complete `.uhdm` archive directly into `out` without allocating an extra
    /// contiguous copy of the full archive.
    ///
    /// # Errors
    ///
    /// Returns any [`io::Error`] reported by `out`.
    pub fn write_to<W: io::Write + ?Sized>(&self, out: &mut W) -> io::Result<()> {
        let section_count = self.sections.len();
        let dir_bytes_len = section_count.saturating_mul(SECTION_ENTRY_BYTES);
        let data_start = HEADER_BYTES.saturating_add(dir_bytes_len);

        let mut entries = Vec::with_capacity(section_count);
        let mut cursor = data_start;
        for sec in &self.sections {
            let offset = cursor;
            let byte_len = sec.bytes.len();
            entries.push(SectionEntry {
                tag: sec.tag,
                _pad: 0,
                offset: u64::try_from(offset).unwrap_or(u64::MAX),
                byte_len: u64::try_from(byte_len).unwrap_or(u64::MAX),
                count: sec.count,
            });
            cursor = align_up_8(cursor.saturating_add(byte_len));
        }
        let total_len = cursor.saturating_add(ARCHIVE_TAIL_SENTINEL.len());

        let mut header = ArchiveHeader {
            magic: ARCHIVE_MAGIC,
            version: ARCHIVE_VERSION,
            section_count: u32::try_from(section_count).unwrap_or(u32::MAX),
            flags: 0,
            file_len: u64::try_from(total_len).unwrap_or(u64::MAX),
            dir_checksum: 0,
        };
        let header_prefix = &pod_as_bytes(slice::from_ref(&header))[..24];
        let dir_raw = pod_as_bytes(&entries);
        header.dir_checksum = compute_dir_checksum(header_prefix, dir_raw);

        out.write_all(pod_as_bytes(slice::from_ref(&header)))?;
        out.write_all(dir_raw)?;
        let zeros = [0_u8; 8];
        for sec in &self.sections {
            out.write_all(&sec.bytes)?;
            let pad = align_up_8(sec.bytes.len()).saturating_sub(sec.bytes.len());
            if pad > 0
                && let Some(pad_slice) = zeros.get(..pad)
            {
                out.write_all(pad_slice)?;
            }
        }
        out.write_all(&ARCHIVE_TAIL_SENTINEL)
    }

    /// Encodes the complete `.uhdm` archive into an in-memory `Vec<u8>`.
    #[must_use]
    pub fn finish_to_vec(&self) -> Vec<u8> {
        let mut out = Vec::new();
        drop(self.write_to(&mut out));
        out
    }

    /// Writes the archive atomically to `path` (via a unique sibling `.tmp` file + rename).
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if creating, writing, or renaming the file fails.
    pub fn write_atomic(&self, path: &Path) -> io::Result<()> {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        let pid = std::process::id();
        let seq = ATOMIC_TMP_SEQ.fetch_add(1_u64, Ordering::Relaxed);
        let tmp_name = format!(
            ".{}.{pid}.{seq}.tmp",
            path.file_name()
                .and_then(|name| name.to_str())
                .unwrap_or("archive.uhdm")
        );
        let tmp_path = path.with_file_name(tmp_name);
        let write_result = (|| -> io::Result<()> {
            let file = File::create(&tmp_path)?;
            let mut writer = BufWriter::with_capacity(1024 * 1024, file);
            self.write_to(&mut writer)?;
            writer.flush()?;
            drop(writer);
            fs::rename(&tmp_path, path)
        })();
        if write_result.is_err() {
            drop(fs::remove_file(&tmp_path));
        }
        write_result
    }

    /// Writes the archive followed by its `seal` atomically to `path` (see [`Seal`]); read it
    /// back with [`FlatArchive::open_sealed`].
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if creating, writing, or renaming the file fails.
    pub fn write_sealed_atomic(&self, path: &Path, seal: Seal) -> io::Result<()> {
        write_sealed_atomic(path, &self.finish_to_vec(), seal)
    }
}

/// Rounds `val` up to the next multiple of 8.
#[inline]
const fn align_up_8(val: usize) -> usize {
    (val.saturating_add(7_usize)) & !7_usize
}

/// Computes the O(1) header + section-directory FNV-1a checksum.
fn compute_dir_checksum(header_prefix: &[u8], dir_bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for &byte in header_prefix.iter().chain(dir_bytes.iter()) {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3_u64);
    }
    hash
}

/// Validated zero-copy view of a `.uhdm` flat binary archive backed by [`MappedFile`].
pub struct FlatArchive {
    /// Read-only memory-mapped backing file.
    mapped: MappedFile,
    /// Number of validated sections in the directory.
    section_count: usize,
}

impl fmt::Debug for FlatArchive {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FlatArchive")
            .field("len", &self.mapped.len())
            .field("section_count", &self.section_count)
            .finish()
    }
}

impl FlatArchive {
    /// Opens and validates a `.uhdm` archive on disk in O(1) using `mmap`.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if the file cannot be opened/mapped or fails header, version,
    /// checksum, alignment, bounds, or tail-sentinel validation.
    pub fn open(path: &Path) -> io::Result<Self> {
        let mapped = MappedFile::open(path)?;
        Self::from_mapped(mapped)
    }

    /// Opens a sealed `.uhdm` archive written by [`FlatArchiveWriter::write_sealed_atomic`]:
    /// the seal must name the `expected` kind and key and its checksum must match every archive
    /// byte, so an archive derived from other inputs or corrupted on disk is rejected.
    /// [`Self::as_bytes`] returns the archive without its seal.
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] if the file cannot be mapped, the seal check fails, or the archive
    /// fails structural validation.
    pub fn open_sealed(path: &Path, expected: Seal) -> io::Result<Self> {
        Self::from_mapped(open_sealed_payload(path, expected)?)
    }

    /// Validates an already-mapped [`MappedFile`] as a `.uhdm` archive in O(1).
    ///
    /// # Errors
    ///
    /// Returns [`io::Error`] with [`io::ErrorKind::InvalidData`] if any structural invariant fails.
    pub fn from_mapped(mapped: MappedFile) -> io::Result<Self> {
        let invalid = |msg: &'static str| io::Error::new(io::ErrorKind::InvalidData, msg);
        let bytes = mapped.as_bytes();
        let min_len = HEADER_BYTES.saturating_add(ARCHIVE_TAIL_SENTINEL.len());
        if bytes.len() < min_len {
            return Err(invalid("archive too small for header and sentinel"));
        }
        let header_slice =
            pod_from_bytes::<ArchiveHeader>(bytes.get(..HEADER_BYTES).unwrap_or(&[]))
                .ok_or_else(|| invalid("unaligned archive header"))?;
        let header = *header_slice
            .first()
            .ok_or_else(|| invalid("missing archive header"))?;

        if header.magic != ARCHIVE_MAGIC {
            return Err(invalid("invalid archive magic"));
        }
        if header.version != ARCHIVE_VERSION {
            return Err(invalid("unsupported archive version"));
        }
        if header.file_len != u64::try_from(bytes.len()).unwrap_or(u64::MAX) {
            return Err(invalid("archive length mismatch"));
        }
        let tail_start = bytes.len().saturating_sub(ARCHIVE_TAIL_SENTINEL.len());
        if bytes.get(tail_start..) != Some(ARCHIVE_TAIL_SENTINEL.as_slice()) {
            return Err(invalid("archive truncated or missing tail sentinel"));
        }

        let section_count = header.section_count as usize;
        let dir_bytes_len = section_count
            .checked_mul(SECTION_ENTRY_BYTES)
            .ok_or_else(|| invalid("section directory overflow"))?;
        let dir_end = HEADER_BYTES
            .checked_add(dir_bytes_len)
            .ok_or_else(|| invalid("section directory end overflow"))?;
        if dir_end > tail_start {
            return Err(invalid("section directory exceeds archive bounds"));
        }
        let dir_raw = bytes
            .get(HEADER_BYTES..dir_end)
            .ok_or_else(|| invalid("missing section directory"))?;
        let expected_cksum = compute_dir_checksum(bytes.get(..24).unwrap_or(&[]), dir_raw);
        if header.dir_checksum != expected_cksum {
            return Err(invalid("archive directory checksum mismatch"));
        }

        let entries = pod_from_bytes::<SectionEntry>(dir_raw)
            .ok_or_else(|| invalid("unaligned section directory"))?;
        for entry in entries {
            let off = usize::try_from(entry.offset)
                .map_err(|_err| invalid("section offset overflows usize"))?;
            let len = usize::try_from(entry.byte_len)
                .map_err(|_err| invalid("section length overflows usize"))?;
            if off % SECTION_ALIGN != 0 {
                return Err(invalid("section offset not 8-byte aligned"));
            }
            if off < dir_end {
                return Err(invalid("section overlaps header or directory"));
            }
            let end = off
                .checked_add(len)
                .ok_or_else(|| invalid("section end overflows usize"))?;
            if end > tail_start {
                return Err(invalid("section exceeds archive bounds"));
            }
        }

        Ok(Self {
            mapped,
            section_count,
        })
    }

    /// Returns the total mapped byte length of this archive.
    #[must_use]
    pub fn byte_len(&self) -> usize {
        self.mapped.len()
    }

    /// Returns the raw mapped bytes of this validated archive.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        self.mapped.as_bytes()
    }

    /// Returns the number of sections in the archive directory.
    #[must_use]
    pub const fn section_count(&self) -> usize {
        self.section_count
    }

    /// Looks up the raw byte slice for section `tag` in O(sections).
    #[must_use]
    pub fn section_bytes(&self, tag: u32) -> Option<&[u8]> {
        let bytes = self.mapped.as_bytes();
        let dir_end =
            HEADER_BYTES.saturating_add(self.section_count.saturating_mul(SECTION_ENTRY_BYTES));
        let entries = pod_from_bytes::<SectionEntry>(bytes.get(HEADER_BYTES..dir_end)?)?;
        let entry = entries.iter().find(|sec| sec.tag == tag)?;
        let off = usize::try_from(entry.offset).ok()?;
        let len = usize::try_from(entry.byte_len).ok()?;
        bytes.get(off..off.saturating_add(len))
    }

    /// Returns a zero-copy `&[T]` view over the section identified by `tag`.
    #[must_use]
    pub fn section_slice<T: Pod>(&self, tag: u32) -> Option<&[T]> {
        let raw = self.section_bytes(tag)?;
        pod_from_bytes::<T>(raw)
    }

    /// Opens a zero-copy [`StringPoolView`] backed by `(offsets_tag, bytes_tag)`.
    #[must_use]
    pub fn string_pool(&self, offsets_tag: u32, bytes_tag: u32) -> Option<StringPoolView<'_>> {
        let offsets = self.section_slice::<u32>(offsets_tag)?;
        let raw_bytes = self.section_bytes(bytes_tag)?;
        let text = str::from_utf8(raw_bytes).ok()?;
        let last_off = *offsets.last()? as usize;
        if last_off != raw_bytes.len() {
            return None;
        }
        Some(StringPoolView { offsets, text })
    }

    /// Computes a full-file FNV-1a checksum (for optional integrity verification).
    #[must_use]
    pub fn full_fnv1a(&self) -> u64 {
        fnv1a_64(self.mapped.as_bytes())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rows::{DagEdgeRow, DagNodeRow, DagStatsRow, NO_STR};
    use std::sync::atomic::{AtomicU64, Ordering};

    static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

    fn temp_archive_path(name: &str) -> std::path::PathBuf {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        std::env::temp_dir().join(format!("uhdiff_mmap_test_{pid}_{id}_{name}.uhdm"))
    }

    #[test]
    fn pod_slices_and_string_pool_round_trip_via_mmap() {
        let mut pool = StringPoolBuilder::with_capacity(8, 64);
        let s_id = pool.intern("pkg/a.rs::foo");
        let s_name = pool.intern("foo");
        let s_file = pool.intern("pkg/a.rs");
        assert_eq!(pool.intern("foo"), s_name);
        assert_eq!(pool.intern_opt(None), NO_STR);

        let nodes = [DagNodeRow {
            id_str: s_id,
            name_str: s_name,
            qname_str: s_id,
            file_str: s_file,
            start_line: 10,
            end_line: 25,
            topo_layer: 2,
            kind_flags: 0,
            members_start: 0,
            members_len: 1,
        }];
        let edges = [DagEdgeRow {
            from_str: s_id,
            to_str: s_id,
            tags: 1,
            from_member_str: NO_STR,
            to_member_str: NO_STR,
            lines_start: 0,
            lines_len: 2,
        }];
        let lines = [12_u32, 18_u32];
        let stats = [DagStatsRow {
            files_indexed: 42,
            callables: 100,
            edges: 200,
            unresolved: 3,
        }];

        let mut writer = FlatArchiveWriter::new();
        writer.push_slice(1, &nodes);
        writer.push_slice(2, &edges);
        writer.push_slice(3, &lines);
        writer.push_slice(4, &stats);
        writer.push_string_pool(10, 11, &pool);

        let path = temp_archive_path("roundtrip");
        writer.write_atomic(&path).expect("write archive");

        let archive = FlatArchive::open(&path).expect("open mmap archive");
        drop(fs::remove_file(&path));

        assert_eq!(archive.section_count(), 6);
        assert_eq!(
            archive.section_slice::<DagNodeRow>(1),
            Some(nodes.as_slice())
        );
        assert_eq!(
            archive.section_slice::<DagEdgeRow>(2),
            Some(edges.as_slice())
        );
        assert_eq!(archive.section_slice::<u32>(3), Some(lines.as_slice()));
        assert_eq!(
            archive.section_slice::<DagStatsRow>(4),
            Some(stats.as_slice())
        );
        assert_eq!(archive.section_slice::<u32>(999), None);

        let view = archive.string_pool(10, 11).expect("string pool");
        assert_eq!(view.len(), 3);
        assert_eq!(view.get(s_id), "pkg/a.rs::foo");
        assert_eq!(view.get(s_name), "foo");
        assert_eq!(view.get(s_file), "pkg/a.rs");
        assert_eq!(view.get_opt(NO_STR), None);
        assert_eq!(view.get_opt(s_name), Some("foo"));
    }

    #[test]
    fn empty_sections_and_unaligned_byte_lengths_preserve_alignment() {
        let mut writer = FlatArchiveWriter::new();
        writer.push_bytes(1, b"abc"); // 3 bytes -> must pad next section to 8-byte boundary
        writer.push_slice::<u64>(2, &[0x1122_3344_5566_7788, 0x99aa_bbcc_ddee_ff00]);
        writer.push_slice::<u32>(3, &[]);
        writer.push_bytes(4, &[]);

        let raw = writer.finish_to_vec();
        let archive = FlatArchive::from_mapped(MappedFile::from_bytes(&raw)).expect("valid");
        assert_eq!(archive.section_bytes(1), Some(b"abc".as_slice()));
        assert_eq!(
            archive.section_slice::<u64>(2),
            Some(&[0x1122_3344_5566_7788_u64, 0x99aa_bbcc_ddee_ff00_u64][..])
        );
        assert_eq!(archive.section_slice::<u32>(3), Some(&[][..]));
        assert_eq!(archive.section_bytes(4), Some(&[][..]));
    }

    #[test]
    fn rejects_corrupt_truncated_or_bad_magic_archives() {
        let mut writer = FlatArchiveWriter::new();
        writer.push_slice::<u32>(1, &[1, 2, 3, 4]);
        let valid = writer.finish_to_vec();

        // Truncated file.
        assert!(FlatArchive::from_mapped(MappedFile::from_bytes(&valid[..16])).is_err());
        assert!(
            FlatArchive::from_mapped(MappedFile::from_bytes(&valid[..valid.len() - 4])).is_err()
        );

        // Corrupt magic.
        let mut bad_magic = valid.clone();
        bad_magic[0] = b'X';
        assert!(FlatArchive::from_mapped(MappedFile::from_bytes(&bad_magic)).is_err());

        // Corrupt directory checksum.
        let mut bad_cksum = valid.clone();
        bad_cksum[24] ^= 0xff;
        assert!(FlatArchive::from_mapped(MappedFile::from_bytes(&bad_cksum)).is_err());

        // Corrupt tail sentinel.
        let mut bad_tail = valid;
        let last = bad_tail.len() - 1;
        bad_tail[last] ^= 0xff;
        assert!(FlatArchive::from_mapped(MappedFile::from_bytes(&bad_tail)).is_err());
    }

    #[test]
    fn checksum64_sees_every_single_byte_change_and_the_length() {
        let base: Vec<u8> = (0_u32..203).map(|idx| (idx * 7 + 3) as u8).collect();
        let sum = checksum64(&base);
        for pos in 0..base.len() {
            for bit in 0..8 {
                let mut flipped = base.clone();
                flipped[pos] ^= 1 << bit;
                assert_ne!(checksum64(&flipped), sum, "flip of byte {pos} bit {bit}");
            }
            assert_ne!(checksum64(&base[..pos]), sum, "truncation to {pos}");
        }
        let mut padded = base;
        padded.push(0);
        assert_ne!(checksum64(&padded), sum);
        assert_ne!(checksum64(&[]), checksum64(&[0]));
    }

    #[test]
    fn sealed_archive_rejects_other_keys_kinds_and_any_flipped_byte() {
        let path = temp_archive_path("sealed");
        let mut writer = FlatArchiveWriter::new();
        writer.push_slice::<u32>(7, &[10, 20, 30, 40, 50]);
        writer.push_bytes(8, b"payload bytes");
        let seal = Seal::new(3, 0xdead_beef_0123_4567);
        writer.write_sealed_atomic(&path, seal).expect("write");

        let archive = FlatArchive::open_sealed(&path, seal).expect("open with its own seal");
        assert_eq!(archive.as_bytes(), writer.finish_to_vec().as_slice());
        assert_eq!(
            archive.section_slice::<u32>(7),
            Some(&[10, 20, 30, 40, 50][..])
        );
        drop(archive);

        // Derived from other inputs, or another artefact kind: never served.
        assert!(FlatArchive::open_sealed(&path, Seal::new(3, 1)).is_err());
        assert!(FlatArchive::open_sealed(&path, Seal::new(4, seal.key)).is_err());
        // A plain archive (no seal) and a sealed file read as a plain archive are both rejected.
        assert!(FlatArchive::open(&path).is_err());

        let good = fs::read(&path).expect("read");
        for pos in 0..good.len() {
            let mut bad = good.clone();
            bad[pos] ^= 0x10;
            fs::write(&path, &bad).expect("corrupt");
            assert!(
                FlatArchive::open_sealed(&path, seal).is_err(),
                "flipped byte {pos} of {} was accepted",
                good.len()
            );
        }
        for len in [0, 8, good.len() - 1] {
            fs::write(&path, &good[..len]).expect("truncate");
            assert!(FlatArchive::open_sealed(&path, seal).is_err());
        }
        fs::write(&path, vec![0_u8; good.len()]).expect("zero");
        assert!(FlatArchive::open_sealed(&path, seal).is_err());
        drop(fs::remove_file(&path));
    }
}
