//! What a session's caches cost on the heap against the encoded bytes their
//! limits count.
//!
//! `CachePolicy::Branches { bytes, .. }` and `ScanMemo::new(bytes)` limit the
//! encoded size of the pages they hold. The pages are held decoded, so the
//! heap they take is another number, and it depends on the key type, the
//! value size and the number of pages. This example fills both caches of
//! stores that differ in those and prints the two numbers for each.
//!
//! ```sh
//! cache_memory <empty directory> > cache_memory.csv
//! lab summary cache-memory < cache_memory.csv
//! ```
//!
//! A store has `rows` rows with ascending keys of one of four kinds:
//!
//! - `u64`: the row number.
//! - `text-16`: 16 bytes of text, the row number in decimal.
//! - `text-64`: 64 bytes of text, the row number and a fill.
//! - `text-varied`: 12 to 75 bytes of text, the length by the row number.
//!
//! Values are byte strings of 8 bytes to 4 KiB.
//!
//! Two caches are measured on each store:
//!
//! - `branches`: a `Branches` session without a limit, after a cached scan
//!   of one key in every eight, which descends through every branch.
//! - `leaves`: a `ScanMemo` without a limit, after one scan of all rows.
//!
//! The heap is counted by a counting allocator, twice: the bytes asked for,
//! and the bytes `malloc_usable_size` says the blocks have, which includes
//! the rounding of the allocator but not its headers. The growth of a hash
//! table is part of the cost and is counted; it makes the heap of two runs
//! of different size differ by more than their pages.
use persist_collections::{CachePolicy, DurableBPlusTree, Postcard, ScanBuffers, ScanMemo};
use serde::{Serialize, de::DeserializeOwned};
use std::{
    alloc::{GlobalAlloc, Layout, System},
    env, fs,
    io::{self, Write as _},
    path::Path,
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
};

/// Counts the live heap of the process, as asked for and as given.
struct Counting;

#[global_allocator]
static COUNTING: Counting = Counting;
static ASKED: AtomicUsize = AtomicUsize::new(0);
static GIVEN: AtomicUsize = AtomicUsize::new(0);

// SAFETY: every operation forwards unchanged to `System`; the counters are
// atomics, which neither allocate nor panic. `realloc` is the default, which
// goes through `alloc` and `dealloc` here and so keeps the counts.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller upholds the contract of `GlobalAlloc::alloc`,
        // which is that of `System.alloc`.
        let block = unsafe { System.alloc(layout) };
        if !block.is_null() {
            ASKED.fetch_add(layout.size(), Relaxed);
            // SAFETY: `block` is a live block of the system allocator, which
            // on this platform is `malloc`.
            GIVEN.fetch_add(unsafe { libc::malloc_usable_size(block.cast()) }, Relaxed);
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        ASKED.fetch_sub(layout.size(), Relaxed);
        // SAFETY: the caller passes a live block of this allocator, which
        // came from `malloc`.
        GIVEN.fetch_sub(unsafe { libc::malloc_usable_size(block.cast()) }, Relaxed);
        // SAFETY: the caller upholds the contract of `GlobalAlloc::dealloc`.
        unsafe { System.dealloc(block, layout) };
    }
}

fn heap() -> (usize, usize) {
    (ASKED.load(Relaxed), GIVEN.load(Relaxed))
}

/// A kind of key: ascending in the row number.
trait Key: Clone + Ord + Serialize + DeserializeOwned {
    const NAME: &'static str;
    fn of(row: u64) -> Self;
}

impl Key for u64 {
    const NAME: &'static str = "u64";
    fn of(row: u64) -> Self {
        row
    }
}

/// A text key of the kind `KIND`; stored as the text alone.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Text<const KIND: u8>(String);

impl<const KIND: u8> Serialize for Text<KIND> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.0.serialize(serializer)
    }
}

impl<'de, const KIND: u8> serde::Deserialize<'de> for Text<KIND> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        String::deserialize(deserializer).map(Self)
    }
}

impl Key for Text<16> {
    const NAME: &'static str = "text-16";
    fn of(row: u64) -> Self {
        Self(format!("{row:016}"))
    }
}

impl Key for Text<64> {
    const NAME: &'static str = "text-64";
    fn of(row: u64) -> Self {
        Self(format!("{row:012}{}", "k".repeat(52)))
    }
}

impl Key for Text<0> {
    const NAME: &'static str = "text-varied";
    fn of(row: u64) -> Self {
        // The fixed-width number orders the keys; the fill varies the
        // length over 0..64 in a way that does not follow the order.
        let fill = row.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 58;
        Self(format!(
            "{row:012}{}",
            "k".repeat(usize::try_from(fill).unwrap_or(0))
        ))
    }
}

const HEADER: &str =
    "key,value_bytes,rows,store_bytes,cache,pages,encoded_bytes,asked_bytes,given_bytes";

/// Build one store and print what its two caches hold and take.
fn measure<K: Key>(
    root: &Path,
    value_bytes: usize,
    rows: u64,
    out: &mut impl io::Write,
) -> io::Result<()> {
    let directory = root.join(format!("{}-{value_bytes}-{rows}", K::NAME));
    fs::create_dir(&directory)?;
    let mut db = DurableBPlusTree::<K, Vec<u8>, Postcard>::open(&directory, 1)?;
    db.load_sorted(0, (0..rows).map(|row| (K::of(row), vec![7; value_bytes])))?;
    let mut store_bytes = 0;
    for entry in fs::read_dir(&directory)? {
        store_bytes += entry?.metadata()?.len();
    }
    let unlimited = CachePolicy::Branches {
        pages: usize::MAX,
        bytes: usize::MAX,
    };

    // Everything a measurement needs besides the cache exists before the
    // first count, so the difference is the cache alone.
    let mut buffers = ScanBuffers::<false>::dual(16 * 1024, 0)?;
    let keys: Vec<K> = (0..rows).step_by(8).map(K::of).collect();
    let mut session = db.read_session(unlimited)?;
    let before = heap();
    for key in &keys {
        session.try_visit_range_cached(key, key, &mut buffers, |_, _| Ok(()))?;
    }
    let after = heap();
    let stats = session.stats();
    writeln!(
        out,
        "{},{value_bytes},{rows},{store_bytes},branches,{},{},{},{}",
        K::NAME,
        stats.pages,
        stats.bytes,
        after.0 - before.0,
        after.1 - before.1
    )?;
    drop(session);

    let session = db.read_session(CachePolicy::Disabled)?;
    let (first, last) = (K::of(0), K::of(rows - 1));
    let before = heap();
    let mut memo = ScanMemo::<K, Vec<u8>, Postcard>::new(usize::MAX);
    session.try_visit_range_memoized(&first, &last, &mut memo, |_, _| Ok(()))?;
    let after = heap();
    // Count the leaves by a second pass: every leaf is a hit then.
    session.try_visit_range_memoized(&first, &last, &mut memo, |_, _| Ok(()))?;
    let leaves = memo.hits();
    writeln!(
        out,
        "{},{value_bytes},{rows},{store_bytes},leaves,{leaves},{},{},{}",
        K::NAME,
        memo.encoded_bytes(),
        after.0 - before.0,
        after.1 - before.1
    )?;
    drop(memo);
    drop(session);
    drop(db);
    fs::remove_dir_all(&directory)
}

fn main() -> io::Result<()> {
    let arguments: Vec<String> = env::args().collect();
    let [_, root] = arguments.as_slice() else {
        return Err(io::Error::other("usage: cache_memory <empty directory>"));
    };
    let root = Path::new(root);
    if fs::read_dir(root)?.next().is_some() {
        return Err(io::Error::other("the directory is not empty"));
    }
    let mut out = io::stdout().lock();
    writeln!(out, "{HEADER}")?;
    // Row counts a factor of eight apart change the number of branches;
    // the larger values stop earlier to keep a store below a gibibyte.
    for (value_bytes, sizes) in [
        (8, &[1_u64 << 12, 1 << 15, 1 << 18, 1 << 21][..]),
        (256, &[1 << 12, 1 << 15, 1 << 18]),
        (1024, &[1 << 12, 1 << 15, 1 << 18]),
        (4096, &[1 << 12, 1 << 15]),
    ] {
        for &rows in sizes {
            measure::<u64>(root, value_bytes, rows, &mut out)?;
            measure::<Text<16>>(root, value_bytes, rows, &mut out)?;
            measure::<Text<64>>(root, value_bytes, rows, &mut out)?;
            measure::<Text<0>>(root, value_bytes, rows, &mut out)?;
        }
    }
    Ok(())
}
