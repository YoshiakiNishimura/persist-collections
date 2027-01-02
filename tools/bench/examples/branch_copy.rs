//! What it costs to hand a cached branch to a descent, by the way it is
//! handed over.
//!
//! A session that holds a branch in its cache gives the scan a copy of the
//! branch's links on every hit. This example takes that step alone, outside
//! the library, on branches of the library's shape: up to 16 links, each a
//! first key and an address. It times four ways to get from a held branch
//! to the child a key belongs to:
//!
//! - `copy-all`: copy every link, then find the child. What a hit does.
//! - `copy-used`: find the child, copy that link alone. Needs no change of
//!   the types a branch is held in; a range that spans more children copies
//!   those it spans.
//! - `share`: hold the links behind a counted pointer and copy the pointer.
//! - `borrow`: find the child in the held branch and copy nothing.
//!
//! Every way ends with the address of the child, so the search is in all of
//! them and the differences are the hand-over. The branches lie in one
//! allocation each, 65536 of them, visited in a scattered order: the cost of
//! reaching a branch that is not in the processor's cache is part of every
//! number, as it is in a descent.
//!
//! ```sh
//! branch_copy > branch_copy.csv
//! ```
//!
//! Columns: `key`, `way`, `round`, and the `ns` that `hits` hand-overs took. The numbers are of this
//! machine and this allocator; what carries over is their order and, with
//! care, their ratios.
use std::{hint::black_box, io, io::Write as _, rc::Rc, time::Instant};

const LINKS: usize = 16;
const BRANCHES: usize = 1 << 16;
const HITS: usize = 1 << 20;
const ROUNDS: usize = 7;

type Link<K> = (K, u64);

trait Key: Clone + Ord {
    const NAME: &'static str;
    fn of(index: u64) -> Self;
}

impl Key for u64 {
    const NAME: &'static str = "u64";
    fn of(index: u64) -> Self {
        index
    }
}

impl Key for String {
    const NAME: &'static str = "text-16";
    fn of(index: u64) -> Self {
        format!("{index:016}")
    }
}

/// A text key of 64 bytes.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Long(String);

impl Key for Long {
    const NAME: &'static str = "text-64";
    fn of(index: u64) -> Self {
        Self(format!("{index:012}{}", "k".repeat(52)))
    }
}

/// The child of `links` that `key` belongs to, as the library routes.
fn child<K: Ord>(links: &[Link<K>], key: &K) -> usize {
    links
        .partition_point(|link| &link.0 <= key)
        .saturating_sub(1)
}

const fn step(state: u64) -> u64 {
    let mut next = state;
    next ^= next << 13;
    next ^= next >> 7;
    next ^= next << 17;
    next
}

fn measure<K: Key>(out: &mut impl io::Write) -> io::Result<()> {
    let held: Vec<Vec<Link<K>>> = (0..BRANCHES as u64)
        .map(|branch| {
            (0..LINKS as u64)
                .map(|slot| (K::of(branch * LINKS as u64 + slot), branch ^ slot))
                .collect()
        })
        .collect();
    let shared: Vec<Rc<[Link<K>]>> = held.iter().map(|links| links.clone().into()).collect();
    // The same scattered visits, with the key looked for, for every way.
    let mut state = 0x9e37_79b9_7f4a_7c15_u64;
    let visits: Vec<(usize, K)> = (0..HITS)
        .map(|_| {
            state = step(state);
            let branch = usize::try_from(state % BRANCHES as u64).unwrap_or(0);
            let slot = (state >> 32) % LINKS as u64;
            (branch, K::of(branch as u64 * LINKS as u64 + slot))
        })
        .collect();
    let ways: [(&str, &dyn Fn() -> u64); 4] = [
        ("copy-all", &|| {
            let mut sum = 0_u64;
            for (branch, key) in &visits {
                let links = black_box(held[*branch].clone());
                sum = sum.wrapping_add(links[child(&links, key)].1);
            }
            sum
        }),
        ("copy-used", &|| {
            let mut sum = 0_u64;
            for (branch, key) in &visits {
                let links = &held[*branch];
                let link = black_box(links[child(links, key)].clone());
                sum = sum.wrapping_add(link.1);
            }
            sum
        }),
        ("share", &|| {
            let mut sum = 0_u64;
            for (branch, key) in &visits {
                let links = black_box(Rc::clone(&shared[*branch]));
                sum = sum.wrapping_add(links[child(&links, key)].1);
            }
            sum
        }),
        ("borrow", &|| {
            let mut sum = 0_u64;
            for (branch, key) in &visits {
                let links = black_box(&held[*branch]);
                sum = sum.wrapping_add(links[child(links, key)].1);
            }
            sum
        }),
    ];
    let mut sums = Vec::new();
    for round in 0..ROUNDS {
        // Every way takes every position once in four rounds.
        for at in 0..ways.len() {
            let (name, way) = ways[(at + round) % ways.len()];
            let start = Instant::now();
            sums.push(black_box(way()));
            let ns = start.elapsed().as_nanos();
            writeln!(out, "{},{name},{round},{ns},{HITS}", K::NAME)?;
        }
    }
    // Every way found the same children.
    if sums.windows(2).any(|pair| pair[0] != pair[1]) {
        return Err(io::Error::other("the ways found different children"));
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let mut out = io::stdout().lock();
    writeln!(out, "key,way,round,ns,hits")?;
    measure::<u64>(&mut out)?;
    measure::<String>(&mut out)?;
    measure::<Long>(&mut out)?;
    Ok(())
}
