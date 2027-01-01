//! Estimate before either file is built. All workload constants are experimental.
use persist_bench::cast;
use persist_collections::{
    CachePolicy, DurableBPlusTree, LeafPlacement, Postcard, stratified_blocks,
};
use std::{io, num::NonZeroU32, time::Instant};
const N: u64 = 65536;
const SAMPLE: u64 = N / 64;
const RESERVE: u64 = 1 << 20;
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}
fn length(case: &str, k: u64) -> usize {
    match case {
        "fixed" => 1024,
        "periodic" => {
            if k % 64 < 32 {
                256
            } else {
                1792
            }
        }
        "cluster" => {
            if k < 3 * N / 4 {
                256
            } else {
                3328
            }
        }
        "bimodal" => {
            if mix(k) & 1 == 0 {
                256
            } else {
                1792
            }
        }
        "tail" => {
            if mix(k).is_multiple_of(64) {
                32768
            } else {
                512
            }
        }
        _ => unreachable!(),
    }
}
fn row(case: &str, k: u64) -> (u64, Vec<u8>) {
    (k, vec![cast::low_u8(k); length(case, k)])
}
fn main() -> io::Result<()> {
    let unit: NonZeroU32 = std::env::args().nth(1).unwrap().parse().unwrap();
    let payload = std::env::args().nth(2).as_deref() == Some("--payload");
    let budget = (unit.get() as usize).try_into().unwrap();
    println!(
        "case,round,method,block,rows,sample,reserve,page,estimate_ns,dense_est,boundary_est,dense_actual,boundary_actual"
    );
    for (idx, case) in ["fixed", "periodic", "cluster", "bimodal", "tail"]
        .into_iter()
        .enumerate()
    {
        let mut estimates = Vec::new();
        let lengths: Vec<_> = (0..if payload { N } else { 0 })
            .map(|k| length(case, k) as u64)
            .collect();
        let sum_lengths = || std::hint::black_box(lengths.as_slice()).iter().sum::<u64>();
        let known = if payload { sum_lengths() } else { 0 };
        let arms = if payload {
            [("block", 64), ("known", 64), ("scan", 64)]
        } else {
            [("stride", 1), ("jitter", 1), ("block", 64)]
        };
        for trial in 0..24 {
            for i in 0..arms.len() {
                let (method, block) = arms[(trial + i) % arms.len()];
                let mut state = trial as u64 + if payload { 24 } else { 0 };
                let t = Instant::now();
                let ranges = stratified_blocks(
                    N,
                    (SAMPLE / block).try_into().unwrap(),
                    block.try_into().unwrap(),
                    || {
                        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
                        if method == "stride" { 0 } else { mix(state) }
                    },
                )?;
                let totals = match method {
                    "known" => Some(known),
                    "scan" => Some(sum_lengths()),
                    _ => None,
                };
                let mut positions = ranges.flatten();
                let policy = if let Some(total) = totals {
                    let keys: Vec<_> = positions.collect();
                    let sampled = keys.iter().map(|&k| lengths[cast::to_usize(k)]).sum();
                    LeafPlacement::estimate_with_payload::<u64, Vec<u8>, Postcard>(
                        keys.into_iter().map(|k| row(case, k)),
                        N,
                        budget,
                        unit,
                        0,
                        RESERVE,
                        Some((total, sampled)),
                    )?
                } else {
                    LeafPlacement::estimate_predicted::<u64, Vec<u8>, Postcard>(
                        positions.by_ref().map(|k| row(case, k)),
                        N,
                        budget,
                        unit,
                        0,
                        RESERVE,
                    )?
                };
                let ns = t.elapsed().as_nanos();
                let LeafPlacement::Adaptive {
                    dense_bytes,
                    boundary_bytes,
                    ..
                } = policy
                else {
                    unreachable!()
                };
                estimates.push((trial, method, block, ns, dense_bytes, boundary_bytes));
            }
        }
        let mut actual = [0; 2];
        for i in [idx % 2, 1 - idx % 2] {
            let dir = tempfile::tempdir()?;
            type Tree = DurableBPlusTree<u64, Vec<u8>, Postcard>;
            let mut tree = Tree::open(dir.path(), 1)?
                .with_predicted_leaf_budget(budget)
                .with_leaf_boundary((i == 1).then_some(unit));
            tree.load_sorted(0, (0..N).map(|k| row(case, k)))?;
            drop(tree);
            let tree = Tree::open(dir.path(), 1)?;
            let mut view = tree.read_session(CachePolicy::Disabled)?;
            let mut n = 0;
            view.try_visit_range(&0, &u64::MAX, |k, v| {
                assert_eq!((k, v), row(case, n));
                n += 1;
                Ok(())
            })?;
            assert_eq!(n, N);
            actual[i] = view.page_file_len();
        }
        for (trial, method, block, ns, d, b) in estimates {
            println!(
                "{case},{trial},{method},{block},{N},{SAMPLE},{RESERVE},{unit},{ns},{d},{b},{},{}",
                actual[0], actual[1]
            );
        }
    }
    Ok(())
}
