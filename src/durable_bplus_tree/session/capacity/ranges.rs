//! Adaptive physical execution on one pinned session.
use super::{MemoryBudget, Plan, Sizing};
use crate::{
    CachePolicy, CostEstimate, CostVector, Objective, PageEviction, ReadSession, ScanBuffers,
    SnapshotFormat,
};
use serde::de::DeserializeOwned;
use std::{collections::VecDeque, io, num::NonZeroUsize};

/// Physical path selected for one inclusive scan.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangeStrategy {
    /// Buffered scan without admission.
    Buffered,
    /// Reuse the initial descent and stream the leaves.
    Branches,
    /// Probe the decoded pool at every level and borrow resident rows.
    Leaves,
}

impl RangeStrategy {
    fn plan(self, (pages, bytes): (usize, usize)) -> Plan {
        let policy = match self {
            Self::Buffered => CachePolicy::Disabled,
            Self::Branches => CachePolicy::Branches { pages, bytes },
            Self::Leaves => CachePolicy::All { pages, bytes },
        };
        Plan {
            policy,
            eviction: PageEviction::BranchPriority,
        }
    }
}

/// Calibrated estimates for the requested range, supplied per call.
/// Times are nanoseconds per scan. Exclude common callback costs.
#[derive(Clone, Copy, Debug)]
pub struct RangeCosts {
    /// Avoidable cost of the first branch descent.
    pub descent_ns: u64,
    /// Avoidable leaf decode cost for complete reuse.
    pub decode_ns: u64,
    /// Extra per-scan cost of probing branches.
    pub branch_probe_ns: u64,
    /// Extra per-scan cost of probing the full pool.
    pub full_probe_ns: u64,
    /// One-time extra cost to populate branches.
    pub branch_fill_ns: u64,
    /// One-time extra cost to populate the full pool.
    pub full_fill_ns: u64,
    /// Decoded branch working set in bytes.
    pub branch_bytes: u64,
    /// Decoded working set including branches, in bytes.
    pub full_bytes: u64,
}

/// Explain the executed path, including controller hysteresis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeDecision {
    /// Actual path after budget filtering and switch confirmation.
    pub strategy: RangeStrategy,
    /// Number of recent successful nonempty queries considered.
    pub observations: usize,
    /// How many of those queries intersected this range.
    pub repeats: usize,
    /// Estimated avoidable latency over the observation horizon, in order
    /// Buffered, Branches, Leaves, before memory filtering.
    pub latency_ns: [u64; 3],
}

/// A pinned session and its bounded history of successful query bounds.
/// The history and scratch buffers are outside the page payload budget.
pub struct AdaptiveRanges<K, V, F> {
    session: ReadSession<K, V, F>,
    history: VecDeque<(K, K)>,
    horizon: NonZeroUsize,
    active: RangeStrategy,
    limits: (usize, usize),
}

impl<K, V, F> AdaptiveRanges<K, V, F> {
    /// Start with an empty buffered plan. The horizon counts queries, not time.
    /// A previously enabled pool supplies the page and encoded byte limits.
    /// Otherwise only the new decoded payload budget limits admissions.
    pub fn new(
        mut session: ReadSession<K, V, F>,
        budget: MemoryBudget,
        sizing: Sizing<K, V>,
        horizon: NonZeroUsize,
    ) -> Self {
        let active = RangeStrategy::Buffered;
        let limits = match session.pool.policy {
            CachePolicy::Disabled => (usize::MAX, usize::MAX),
            CachePolicy::Branches { pages, bytes } | CachePolicy::All { pages, bytes } => {
                (pages, bytes)
            }
        };
        session.configure_cache(active.plan(limits), budget, sizing);
        Self {
            session,
            history: VecDeque::new(),
            horizon,
            active,
            limits,
        }
    }
    /// Inspect occupancy and probe counters without disturbing selection.
    pub fn session(&self) -> &ReadSession<K, V, F> {
        &self.session
    }
    /// Recover the session with its current cache.
    pub fn into_session(self) -> ReadSession<K, V, F> {
        self.session
    }
}

fn estimate(ns: u128, bytes: u64) -> CostEstimate {
    CostEstimate {
        latency_units: u64::try_from(ns).unwrap_or(u64::MAX),
        resources: CostVector {
            peak_memory_bytes: bytes,
            ..CostVector::default()
        },
    }
}

impl<K: Clone + Ord + DeserializeOwned, V: Clone + DeserializeOwned, F: SnapshotFormat>
    AdaptiveRanges<K, V, F>
{
    fn choose(
        &mut self,
        lo: &K,
        hi: &K,
        c: RangeCosts,
        mass: impl Fn(&K, &K) -> u64,
    ) -> io::Result<RangeDecision> {
        use RangeStrategy::{Branches, Buffered, Leaves};
        let observations = self.history.len();
        let units = mass(lo, hi);
        let mut repeats = 0;
        let mut saved = 0u128;
        for (a, b) in &self.history {
            let left = lo.max(a);
            let right = hi.min(b);
            if left <= right && units != 0 {
                let overlap = mass(left, right).min(units);
                if overlap != 0 {
                    repeats += 1;
                    saved += u128::from(c.decode_ns) * u128::from(overlap) / u128::from(units);
                }
            }
        }
        // Forecast a replay of the recent window. Charge cold population
        // once on entry and require a second proposal via Controller.
        let n = observations.max(1) as u128;
        let base = n.saturating_mul(u128::from(c.descent_ns) + u128::from(c.decode_ns));
        let descent = u128::from(c.descent_ns) * repeats as u128;
        let cost = |path, benefit, probe: u64, fill: u64, bytes: u64| {
            let cold = if self.active == path { 0 } else { fill };
            estimate(
                base.saturating_sub(benefit)
                    .saturating_add(n * u128::from(probe))
                    .saturating_add(u128::from(cold)),
                bytes,
            )
        };
        let paths = [
            (Buffered.plan(self.limits), estimate(base, 0)),
            (
                Branches.plan(self.limits),
                cost(
                    Branches,
                    descent,
                    c.branch_probe_ns,
                    c.branch_fill_ns,
                    c.branch_bytes.max(1),
                ),
            ),
            (
                Leaves.plan(self.limits),
                cost(
                    Leaves,
                    descent.saturating_add(saved),
                    c.full_probe_ns,
                    c.full_fill_ns,
                    c.full_bytes.max(c.branch_bytes).max(1),
                ),
            ),
        ];
        let plan = self
            .session
            .adapt_cache(Objective::Latency, &paths)
            .map_err(|_| io::Error::other("invalid adaptive range candidates"))?;
        self.active = match plan.policy {
            CachePolicy::Disabled => Buffered,
            CachePolicy::Branches { .. } => Branches,
            CachePolicy::All { .. } => Leaves,
        };
        Ok(RangeDecision {
            strategy: self.active,
            observations,
            repeats,
            latency_ns: paths.map(|(_, c)| c.latency_units),
        })
    }

    /// Choose and execute an inclusive range. Supply an estimated row count
    /// for any ordered interval, e.g. from a histogram. A zero estimate
    /// discounts reuse but never suppresses traversal. Only successful scans
    /// yielding rows enter history. Borrowed data must remain immutable.
    ///
    /// # Errors
    /// Stops on a planning, read or callback error. The selected cache and
    /// any already delivered prefix can survive a failed scan.
    pub fn try_visit<const PREFETCH: bool>(
        &mut self,
        lo: &K,
        hi: &K,
        buffers: &mut ScanBuffers<PREFETCH>,
        costs: RangeCosts,
        mass: impl Fn(&K, &K) -> u64,
        mut emit: impl FnMut(&K, &V) -> io::Result<()>,
    ) -> io::Result<RangeDecision> {
        if lo > hi {
            return Ok(RangeDecision {
                strategy: self.active,
                observations: self.history.len(),
                repeats: 0,
                latency_ns: [0; 3],
            });
        }
        let decision = self.choose(lo, hi, costs, mass)?;
        let mut seen = false;
        let mut visit = |k: &K, v: &V| {
            seen = true;
            emit(k, v)
        };
        match decision.strategy {
            RangeStrategy::Buffered => {
                self.session
                    .try_visit_range_buffered(lo, hi, buffers, |k, v| visit(&k, &v))?
            }
            RangeStrategy::Branches => {
                self.session
                    .try_visit_range_cached(lo, hi, buffers, |k, v| visit(&k, &v))?
            }
            RangeStrategy::Leaves => self
                .session
                .try_visit_range_borrowed(lo, hi, buffers, visit)?,
        }
        if seen {
            if self.history.len() == self.horizon.get() {
                self.history.pop_front();
            }
            self.history.push_back((lo.clone(), hi.clone()));
        }
        Ok(decision)
    }
}
