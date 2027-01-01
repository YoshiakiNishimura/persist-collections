//! Compare identical fused integer range counts with two code generation targets.

#![expect(
    clippy::cast_precision_loss,
    reason = "timings and counts are averaged for the printed result"
)]
use persist_bench::cast;
#[cfg(target_arch = "x86_64")]
fn main() {
    use persist_collections::{Matching, count, restrict};
    use std::{hint::black_box, time::Instant};
    macro_rules! scan {
        ($xs:expr,$lo:expr,$hi:expr) => {
            $xs.iter()
                .map(|&v| u64::from((v >= $lo) & (v <= $hi)))
                .sum::<u64>()
        };
    }
    #[inline(never)]
    fn baseline(xs: &[u32], lo: u32, hi: u32) -> u64 {
        scan!(xs, lo, hi)
    }
    #[inline(never)]
    #[target_feature(enable = "avx2")]
    fn avx2(xs: &[u32], lo: u32, hi: u32) -> u64 {
        scan!(xs, lo, hi)
    }
    if !is_x86_feature_detected!("avx2") {
        eprintln!("AVX2 unavailable");
        return;
    }
    for n in [0, 1, 7, 8, 9, 31, 32, 33, 65539, 4_194_307] {
        let xs: Vec<u32> = (0..n)
            .map(|i| cast::low_u32(i as u64).wrapping_mul(2_654_435_761))
            .collect();
        for (lo, hi) in [(0, 0), (0, u32::MAX), (8, 7), (1 << 30, 3 << 30)] {
            let reference =
                count(restrict(&xs, Matching(|_, v: &u32| lo <= *v && *v <= hi))).unwrap();
            assert_eq!(baseline(&xs, lo, hi), reference);
            // SAFETY: CPU support checked before entering the loop.
            assert_eq!(unsafe { avx2(&xs, lo, hi) }, reference);
        }
        if n < 65536 {
            continue;
        }
        let reps = if n < 100_000 { 512 } else { 8 };
        for i in 0..7 {
            for accelerated in [i % 2 != 0, i % 2 == 0] {
                let mut times = Vec::new();
                for _ in 0..reps {
                    let t = Instant::now();
                    let args = (black_box(&xs), black_box(1 << 30), black_box(3 << 30));
                    let value = if accelerated {
                        // SAFETY: guarded by runtime detection above.
                        unsafe { avx2(args.0, args.1, args.2) }
                    } else {
                        baseline(args.0, args.1, args.2)
                    };
                    black_box(value);
                    times.push(cast::to_u64(t.elapsed().as_nanos()));
                }
                times.sort_unstable();
                let total = times.iter().sum::<u64>() as f64;
                println!(
                    "{},{n},{reps},{:.3},{:.1},{},{}",
                    if accelerated { "avx2" } else { "base" },
                    total / 1e6,
                    (n * reps) as f64 * 1e9 / total,
                    times[(reps - 1) / 2],
                    times[(reps * 95).div_ceil(100) - 1]
                );
            }
        }
    }
}
#[cfg(not(target_arch = "x86_64"))]
fn main() {
    eprintln!("requires x86_64");
}
