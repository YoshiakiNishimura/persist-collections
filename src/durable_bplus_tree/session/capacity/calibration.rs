//! Measurements are local to a scan until its callback completes.
use super::super::{Link, PageReader, ScanProbe};
use super::{Page, RangeCosts, RangeStrategy, ResidentBytes, Sizing};
use crate::SnapshotFormat;
use serde::de::DeserializeOwned;
use std::{io, num::NonZeroU64, time::Instant};

/// Last successful nonempty calibrated scan and predictions for the same
/// estimated cardinality. Payload counts exclude allocator and table overhead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Calibration {
    /// Estimated interval mass used to separate different range sizes.
    pub mass: u64,
    /// Physical path used for this observation.
    pub strategy: RangeStrategy,
    /// Leaf decoding and validation time, excluding reads and callbacks.
    pub decode_ns: u64,
    /// Number of leaf misses actually decoded.
    pub decoded: u64,
    /// Leaf hits on the borrowed path.
    pub leaf_hits: u64,
    /// Branch hits on the branch or borrowed path.
    pub branch_hits: u64,
    /// Decoded branch pages (including streamed pages).
    pub decoded_branches: u64,
    /// Actual retained decoded payload at completion.
    pub retained: ResidentBytes,
    /// Forecast of the cost of decoding all leaves without reuse.
    pub cold_ns: u64,
    /// Estimated working set, absent if any size was unknown.
    pub working_set: Option<u64>,
    /// Initial descent payload forecast in bytes.
    pub descent_bytes: Option<u64>,
    /// Predicted fraction of reusable work in parts per million.
    pub reuse_ppm: u64,
}

pub(super) const WHOLE: u64 = 1_000_000;
pub(super) fn scale(x: u64, n: u64, d: u64) -> u64 {
    u64::try_from(u128::from(x) * u128::from(n) / u128::from(d)).unwrap_or(u64::MAX)
}
pub(super) fn smooth(old: u64, new: u64, weight: NonZeroU64) -> u64 {
    let d = weight.get();
    if new >= old {
        old + (new - old).div_ceil(d)
    } else {
        old - (old - new).div_ceil(d)
    }
}

// Time spent in pool lookups and in admissions during one scan, with the
// number of each. `descent` is the part before the first leaf.
#[derive(Clone, Copy, Default)]
pub(super) struct Timing {
    pub(super) looked: Spans,
    pub(super) descent_looked: Spans,
    pub(super) admitted: Spans,
    pub(super) descent_admitted: Spans,
}

// The first spans of a scan are kept apart, so that one span stretched
// by an interruption does not pass for the cost of the operation.
#[derive(Clone, Copy, Default)]
pub(super) struct Spans {
    pub(super) first: [u64; 15],
    pub(super) count: u64,
}

impl Spans {
    fn add(&mut self, since: Instant) {
        let ns = u64::try_from(since.elapsed().as_nanos()).unwrap_or(u64::MAX);
        if let Some(slot) = usize::try_from(self.count)
            .ok()
            .and_then(|at| self.first.get_mut(at))
        {
            *slot = ns;
        }
        self.count = self.count.saturating_add(1);
    }
    /// The median of the spans kept, none if nothing was timed.
    pub(super) fn typical(&self) -> Option<u64> {
        let kept = usize::try_from(self.count)
            .unwrap_or(usize::MAX)
            .min(self.first.len());
        let mut spans = self.first;
        let spans = &mut spans[..kept];
        spans.sort_unstable();
        spans.get(kept / 2).copied()
    }
}

pub(super) struct Sample<K, V> {
    sizing: Sizing<K, V>,
    data: Calibration,
    descent: Option<u64>,
    // Addresses of the branches decoded before the first leaf, when a
    // buffered scan is asked what a branch cache would have held.
    trail: Option<Vec<u64>>,
    // Fraction of this scan's leaves that earlier scans left resident.
    // Absent: every miss after the first scan of a path counts against reuse.
    expected: Option<u64>,
    timing: Option<Timing>,
}

impl Calibration {
    pub(super) fn predict(self, mut seed: RangeCosts) -> RangeCosts {
        seed.decode_ns = self.cold_ns;
        seed.full_bytes = self.working_set.unwrap_or(u64::MAX);
        seed.branch_bytes = self.descent_bytes.unwrap_or(u64::MAX);
        match self.strategy {
            RangeStrategy::Leaves => seed.decode_ns = scale(seed.decode_ns, self.reuse_ppm, WHOLE),
            RangeStrategy::Branches => {
                seed.descent_ns = scale(seed.descent_ns, self.reuse_ppm, WHOLE)
            }
            RangeStrategy::Buffered => {}
        }
        seed
    }
}

impl<K, V> Sample<K, V> {
    pub(super) fn new(
        sizing: &Sizing<K, V>,
        mass: u64,
        strategy: RangeStrategy,
        seed: u64,
    ) -> Self {
        Self {
            sizing: Sizing {
                key: sizing.key,
                value: sizing.value,
            },
            descent: Some(0),
            trail: None,
            expected: None,
            timing: None,
            data: Calibration {
                mass,
                strategy,
                decode_ns: 0,
                decoded: 0,
                leaf_hits: 0,
                branch_hits: 0,
                decoded_branches: 0,
                retained: ResidentBytes(0),
                cold_ns: seed,
                working_set: Some(0),
                descent_bytes: None,
                reuse_ppm: WHOLE,
            },
        }
    }

    pub(super) fn follow(mut self, trail: bool, expected: Option<u64>) -> Self {
        self.trail = trail.then(Vec::new);
        self.expected = expected;
        self
    }

    pub(super) fn timed(mut self, timed: bool) -> Self {
        self.timing = timed.then(Timing::default);
        self
    }

    pub(super) fn timing(&mut self) -> Option<Timing> {
        self.timing.take()
    }

    fn descending(&self) -> bool {
        self.data.decoded == 0 && self.data.leaf_hits == 0
    }

    pub(super) fn trail(&mut self) -> Vec<u64> {
        self.trail.take().unwrap_or_default()
    }

    pub(super) fn finish(
        self,
        previous: Option<Calibration>,
        weight: NonZeroU64,
        retained: ResidentBytes,
        switched: bool,
        branch_misses: u64,
    ) -> Calibration {
        let mut c = self.data;
        c.retained = retained;
        let resident = u64::try_from(retained.0).unwrap_or(u64::MAX);
        let leaves = c.leaf_hits.saturating_add(c.decoded);
        // A warm hit is not a zero-cost decode. Extrapolate only actual misses.
        c.cold_ns = if c.decoded == 0 {
            previous.map_or(c.cold_ns, |p| p.cold_ns)
        } else {
            let observation = scale(c.decode_ns, leaves, c.decoded);
            previous.map_or(observation, |p| smooth(p.cold_ns, observation, weight))
        };
        let high_water = |observed: u64, old: u64| observed.max(smooth(old, observed, weight));
        let hit = c.leaf_hits != 0 || c.branch_hits != 0;
        c.working_set = c.working_set.map(|bytes| {
            let observed = if c.strategy == RangeStrategy::Branches && hit {
                bytes.saturating_add(resident)
            } else {
                bytes.max(resident)
            };
            if let Some(old) = previous.and_then(|p| p.working_set) {
                if hit {
                    old.max(observed)
                } else {
                    high_water(observed, old)
                }
            } else {
                observed
            }
        });
        c.descent_bytes = if c.branch_hits == 0 {
            self.descent
        } else {
            previous.and_then(|p| p.descent_bytes)
        };
        // Compulsory population after a switch is not evidence of thrashing.
        let (hits, total) = match c.strategy {
            RangeStrategy::Buffered => (0, 0),
            RangeStrategy::Branches => (c.branch_hits, c.branch_hits.saturating_add(branch_misses)),
            RangeStrategy::Leaves => (c.leaf_hits, leaves),
        };
        let same = previous.filter(|p| p.strategy == c.strategy);
        match self
            .expected
            .filter(|_| c.strategy == RangeStrategy::Leaves)
        {
            // A leaf that no earlier scan left in the pool is read to fill
            // it. Only the leaves expected to be resident can show eviction.
            Some(share) => {
                let due = u128::from(total) * u128::from(share) / u128::from(WHOLE);
                let old = same.map_or(WHOLE, |p| p.reuse_ppm);
                c.reuse_ppm = (u128::from(hits) * u128::from(WHOLE))
                    .checked_div(due)
                    .map_or(old, |ratio| {
                        smooth(old, ratio.min(u128::from(WHOLE)) as u64, weight)
                    });
            }
            None => {
                if !switched
                    && total > 0
                    && let Some(old) = same
                {
                    let ratio = scale(hits, WHOLE, total);
                    c.reuse_ppm = smooth(old.reuse_ppm, ratio, weight);
                }
            }
        }
        c
    }
}

impl<K: Ord + DeserializeOwned, V: DeserializeOwned> ScanProbe<K, V> for Sample<K, V> {
    fn decode<F: SnapshotFormat>(
        &mut self,
        link: &Link<K>,
        bytes: &[u8],
    ) -> io::Result<Page<K, V>> {
        let start = Instant::now();
        let page = PageReader::<F>::decode_page(link, bytes)?;
        let elapsed = start.elapsed();
        let charge = self.sizing.bytes(&page).and_then(|v| u64::try_from(v).ok());
        let c = &mut self.data;
        c.working_set = c.working_set.and_then(|n| n.checked_add(charge?));
        match &page {
            Page::Leaf(_) => {
                c.decoded = c.decoded.saturating_add(1);
                c.decode_ns = c
                    .decode_ns
                    .saturating_add(u64::try_from(elapsed.as_nanos()).unwrap_or(u64::MAX));
            }
            Page::Branch(_) => {
                c.decoded_branches = c.decoded_branches.saturating_add(1);
                if c.decoded == 0 && c.leaf_hits == 0 {
                    if let Some(trail) = &mut self.trail {
                        trail.push(link.address);
                    }
                    self.descent = self.descent.and_then(|n| n.checked_add(charge?));
                }
            }
        }
        Ok(page)
    }
    fn hit(&mut self, page: &Page<K, V>) {
        let n = match page {
            Page::Leaf(_) => &mut self.data.leaf_hits,
            Page::Branch(_) => &mut self.data.branch_hits,
        };
        *n = n.saturating_add(1);
    }
    fn clock(&self) -> Option<Instant> {
        self.timing.as_ref().map(|_| Instant::now())
    }
    fn looked(&mut self, since: Option<Instant>) {
        let descending = self.descending();
        if let (Some(timing), Some(since)) = (&mut self.timing, since) {
            timing.looked.add(since);
            if descending {
                timing.descent_looked.add(since);
            }
        }
    }
    fn admitted(&mut self, since: Option<Instant>) {
        // The first leaf is decoded before it is admitted, so only the
        // branches above it are admitted while descending.
        let descending = self.descending();
        if let (Some(timing), Some(since)) = (&mut self.timing, since) {
            timing.admitted.add(since);
            if descending {
                timing.descent_admitted.add(since);
            }
        }
    }
}
