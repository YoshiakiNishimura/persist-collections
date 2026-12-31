//! Key sequences. A workload is a pure function of its seed and shape, so two
//! engines in different processes receive the same requests.
use crate::pyrandom::PyRandom;

/// Keys in the point-read tables. The stores hold 2^14 rows.
pub const KEYS: u64 = 16384;
/// One tenth of the keys receive nine tenths of the requests.
pub const HOT_SHARE: u64 = 10;
/// Writes per trace. Each write is followed by `width` reads.
pub const STEPS: usize = 128;
/// Reads drawn per step before truncation, so that a narrower trace is a
/// prefix of a wider one with the same seed.
pub const NESTED_READS: usize = 98;
/// Every tenth read revisits an earlier write when one exists.
pub const REVISIT_EVERY: usize = 10;

/// A skewed key: hot with probability 9/10, drawn with the archive's generator.
pub fn skewed(rng: &mut PyRandom, hot: u64, keys: u64) -> u64 {
    if rng.below(HOT_SHARE) != 0 {
        rng.below(hot)
    } else {
        rng.range(hot, keys)
    }
}

/// The mixed write/read trace: per step one written key, a read of it, then
/// `width - 1` reads that are skewed draws or revisits of earlier writes.
pub fn mixed_keys(seed: u64, width: usize) -> Vec<u64> {
    let mut rng = PyRandom::new(seed);
    let hot = KEYS / HOT_SHARE;
    let mut written: Vec<u64> = Vec::with_capacity(STEPS);
    let mut out = Vec::with_capacity(STEPS * (width + 1));
    for _ in 0..STEPS {
        let key = skewed(&mut rng, hot, KEYS);
        out.extend([key, key]);
        let reads = width.saturating_sub(1);
        for i in 0..NESTED_READS {
            let read = if !written.is_empty() && i % REVISIT_EVERY == 0 {
                *rng.choice(&written)
            } else {
                skewed(&mut rng, hot, KEYS)
            };
            if i < reads {
                out.push(read);
            }
        }
        written.push(key);
    }
    out
}

/// Space-separated keys, the form the point-read programs take on stdin.
pub fn payload(keys: &[u64]) -> String {
    keys.iter()
        .map(u64::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    // Values the Python generator this function replaced produced under CPython 3.14.
    include!("workload_expected.rs");

    #[test]
    fn replays_the_archived_trace() {
        assert_eq!(mixed_keys(3, 19)[..24], MIXED_3_19_HEAD);
        assert_eq!(mixed_keys(3, 19).len(), STEPS * 20);
        assert_eq!(mixed_keys(11, 99).iter().sum::<u64>(), MIXED_11_99_SUM);
        assert_eq!(mixed_keys(5, 1).iter().sum::<u64>(), MIXED_5_1_SUM);
        // A narrower trace is the wider one with the extra reads removed.
        let (narrow, wide) = (mixed_keys(7, 19), mixed_keys(7, 99));
        for step in 0..STEPS {
            assert_eq!(narrow[step * 20..][..20], wide[step * 100..][..20]);
        }
    }
}
