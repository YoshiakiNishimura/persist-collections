//! Adaptive physical execution on one pinned session.
use super::{
    BranchForecast, Calibration, MemoryBudget, Plan, Sizing,
    calibration::Sample,
    calibration::{WHOLE, scale, smooth},
};
use crate::{
    CachePolicy, CostEstimate, CostVector, Objective, PageEviction, ReadSession, ScanBuffers,
    SnapshotFormat,
};
use serde::de::DeserializeOwned;
use std::{
    collections::{HashSet, VecDeque},
    io,
    num::{NonZeroU64, NonZeroUsize},
};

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

/// What a change of path does to the pages already resident.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Retention {
    /// Every change of path starts an empty pool.
    #[default]
    Discard,
    /// A change of path keeps the pool, which only widens to what the new
    /// path admits. A path that uses fewer kinds of page than the pool holds
    /// gives the others back once it has run for a whole history of
    /// consecutive calls. Admission enforces the same limits throughout.
    ///
    /// The controller holds the first proposal of a path that costs more
    /// memory, so that a single request does not empty a pool. A kept pool
    /// is not emptied: a path whose pages are resident is taken at its
    /// first proposal, and a wider one at its second since the pool last
    /// narrowed, adjacent or not. Each wider path counts its own proposals.
    Keep,
}

/// Which scans a candidate's savings are counted over.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Evaluation {
    /// Savings count once per earlier query overlapping the request, probe
    /// costs once per query of the history.
    #[default]
    Recurrences,
    /// Every query of the history is taken to reuse what the request can:
    /// the widest part of it an earlier query covered. Savings and probe
    /// costs then span the same queries, for branches and for leaves. Leaf
    /// misses on pages no earlier scan left resident do not lower the
    /// measured reuse.
    Window,
}

// First-in first-out set of the branch addresses a buffered descent decoded.
struct Shadow {
    pages: usize,
    order: VecDeque<u64>,
    held: HashSet<u64>,
    ppm: Option<u64>,
}

impl Shadow {
    fn observe(&mut self, trail: &[u64], weight: NonZeroU64) {
        if trail.is_empty() {
            return;
        }
        let mut hits = 0u64;
        for &address in trail {
            if self.held.contains(&address) {
                hits += 1;
                continue;
            }
            while self.order.len() >= self.pages {
                if let Some(old) = self.order.pop_front() {
                    self.held.remove(&old);
                }
            }
            self.order.push_back(address);
            self.held.insert(address);
        }
        let ratio = scale(hits, WHOLE, trail.len() as u64);
        self.ppm = Some(self.ppm.map_or(ratio, |old| smooth(old, ratio, weight)));
    }
}

struct Past<K> {
    lo: K,
    hi: K,
    // Pool generation in which this query's leaves were offered for admission.
    leaves: Option<u64>,
}

struct Outlook {
    decision: RangeDecision,
    // Part of the request, in parts per million, that queries of the
    // current pool generation read through the leaf path.
    resident_ppm: u64,
}

impl RangeStrategy {
    fn level(self) -> u8 {
        match self {
            Self::Buffered => 0,
            Self::Branches => 1,
            Self::Leaves => 2,
        }
    }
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
    history: VecDeque<Past<K>>,
    horizon: NonZeroUsize,
    active: RangeStrategy,
    limits: (usize, usize),
    smoothing: Option<NonZeroU64>,
    feedback: Option<Calibration>,
    interval: NonZeroUsize,
    prior: Option<BranchForecast>,
    skip: usize,
    retention: Retention,
    evaluation: Evaluation,
    // Widest path whose pages the pool still holds.
    held: RangeStrategy,
    // Consecutive calls on a path narrower than the pool.
    idle: usize,
    // Advances whenever the pool gives up its leaves.
    generation: u64,
    shadow: Option<Shadow>,
    // By level: wider paths than the pool holds, proposed and not yet
    // taken since the pool last narrowed.
    suitors: [bool; 3],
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
            smoothing: None,
            feedback: None,
            interval: NonZeroUsize::MIN,
            prior: None,
            skip: 0,
            retention: Retention::Discard,
            evaluation: Evaluation::Recurrences,
            held: active,
            idle: 0,
            generation: 0,
            shadow: None,
            suitors: [false; 3],
        }
    }

    /// Choose what a change of path does to resident pages.
    /// The default discards them, as every earlier release did.
    pub fn with_retention(mut self, retention: Retention) -> Self {
        self.retention = retention;
        self
    }

    /// Choose the queries a candidate's savings are counted over.
    pub fn with_evaluation(mut self, evaluation: Evaluation) -> Self {
        self.evaluation = evaluation;
        self
    }

    /// While the buffered path runs, remember the addresses of up to this
    /// many branch pages its sampled descents decoded, first in first out,
    /// and count how many a branch cache of that size would have held. The
    /// smoothed fraction replaces a lower modelled or overlap-based branch
    /// rate under window evaluation, so a pessimistic estimate is revisited
    /// without trying the path. Needs calibration. Scans that are not
    /// sampled are not seen, which can only lower the fraction. The
    /// addresses are outside the payload budget: two machine words each.
    pub fn with_shadow_descents(mut self, pages: NonZeroUsize) -> Self {
        self.shadow = Some(Shadow {
            pages: pages.get(),
            order: VecDeque::new(),
            held: HashSet::new(),
            ppm: None,
        });
        self
    }

    /// Fraction of sampled buffered descents a branch cache would have
    /// served, in parts per million, once one was observed.
    pub fn shadow_ppm(&self) -> Option<u64> {
        self.shadow.as_ref()?.ppm
    }

    /// Widest path whose pages the pool may still hold.
    pub fn retained(&self) -> RangeStrategy {
        self.held
    }
    /// Estimate FIFO branch reuse before observing scans. Supply the number of
    /// distinct branch pages accessed per non-root level and mean page sizes.
    /// The estimates affect planning only. Admission checks actual charges.
    pub fn with_branch_prior(
        mut self,
        widths: &[std::num::NonZeroU32],
        resident: NonZeroUsize,
        encoded: NonZeroUsize,
    ) -> Self {
        let budget = self.session.pool.meter.as_ref().map_or(0, |m| m.budget.0);
        let pages = self
            .limits
            .0
            .min(self.limits.1 / encoded)
            .min(budget / resident);
        self.prior = Some(BranchForecast::fifo(pages, widths, self.horizon));
        self.feedback = None;
        self.skip = 0;
        self
    }

    /// Initial estimates, before observed hits correct the active strategy.
    pub fn branch_forecast(&self) -> Option<BranchForecast> {
        self.prior
    }

    /// Enable online calibration. Each new sample contributes 1/divisor
    /// to the moving average. One uses the latest sample. Calling this method
    /// discards the old estimates, without unpinning the session.
    pub fn with_calibration(mut self, divisor: NonZeroU64) -> Self {
        self.smoothing = Some(divisor);
        self.feedback = None;
        self.skip = 0;
        self
    }

    /// Measure one in every interval successful nonempty scans when calibrated.
    /// The first scan, a change of estimated mass or a change of strategy
    /// triggers an immediate sample. Default: measure every scan.
    pub fn with_sample_interval(mut self, interval: NonZeroUsize) -> Self {
        self.interval = interval;
        self.skip = 0;
        self
    }

    /// Last successfully committed observation, if enabled.
    pub fn calibration(&self) -> Option<Calibration> {
        self.feedback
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
        units: u64,
        mass: impl Fn(&K, &K) -> u64,
    ) -> io::Result<Outlook> {
        use RangeStrategy::{Branches, Buffered, Leaves};
        let observations = self.history.len();
        let window = self.evaluation == Evaluation::Window;

        let mut repeats = 0;
        let mut saved = 0u128;
        let mut widest = 0u64;
        let mut resident = 0u64;
        for past in &self.history {
            let left = lo.max(&past.lo);
            let right = hi.min(&past.hi);
            if left <= right && units != 0 {
                let overlap = mass(left, right).min(units);
                if overlap != 0 {
                    repeats += 1;
                    saved += u128::from(c.decode_ns) * u128::from(overlap) / u128::from(units);
                    widest = widest.max(overlap);
                    if past.leaves == Some(self.generation) {
                        resident = resident.max(overlap);
                    }
                }
            }
        }
        let resident_ppm = if units == 0 {
            0
        } else {
            scale(resident, WHOLE, units)
        };
        // Forecast a replay of the recent window. Charge cold population
        // once on entry and require a second proposal via Controller.
        let n = observations.max(1) as u128;
        let base = n.saturating_mul(u128::from(c.descent_ns) + u128::from(c.decode_ns));
        let mut descent = u128::from(c.descent_ns) * repeats as u128;
        if window {
            // One footing for both caches: all n queries reuse what this one can.
            descent = if repeats == 0 {
                0
            } else {
                n * u128::from(c.descent_ns)
            };
            saved = if units == 0 {
                0
            } else {
                n * (u128::from(c.decode_ns) * u128::from(widest) / u128::from(units))
            };
            let measured = self
                .feedback
                .filter(|p| self.active == Branches && p.mass == units && p.strategy == Branches)
                .map(|p| p.reuse_ppm);
            let modelled = self.prior.map(|p| {
                if self.held.level() >= Branches.level() {
                    p.steady_ppm
                } else {
                    p.starting_ppm
                }
            });
            let observed = self.shadow.as_ref().and_then(|s| s.ppm);
            let rate = |ppm| n * u128::from(scale(c.descent_ns, ppm, WHOLE));
            descent = match (measured, modelled.max(observed)) {
                (Some(ppm), _) if self.prior.is_some() => rate(ppm),
                (_, Some(ppm)) => descent.max(rate(ppm)),
                _ => descent,
            };
        }
        let kept = self.retention == Retention::Keep;
        let cost = |path: RangeStrategy, benefit, probe: u64, fill: u64, bytes: u64| {
            let warm = self.active == path || kept && self.held.level() >= path.level();
            let cold = if warm { 0 } else { fill };
            estimate(
                base.saturating_sub(benefit)
                    .saturating_add(n * u128::from(probe))
                    .saturating_add(u128::from(cold)),
                bytes,
            )
        };
        let mut branch = cost(
            Branches,
            descent,
            c.branch_probe_ns,
            c.branch_fill_ns,
            c.branch_bytes.max(1),
        );
        if let Some(prior) = self.prior.filter(|_| window) {
            if prior.pages == 0 {
                branch.resources.peak_memory_bytes = u64::MAX;
            }
        } else if let Some(prior) = self.prior {
            let active = self.active == Branches;
            let h = self.horizon.get() as u128;
            let rate = if active {
                prior.steady_ppm
            } else {
                prior.starting_ppm
            };
            let effective = self
                .feedback
                .filter(|p| active && p.mass == units && p.strategy == Branches)
                .map_or(rate, |p| p.reuse_ppm);
            let benefit = scale(c.descent_ns, effective, WHOLE);
            let fill = if active {
                0
            } else {
                (u128::from(c.branch_fill_ns) * n).div_ceil(h)
            };
            branch = estimate(
                base.saturating_sub(n * u128::from(benefit))
                    .saturating_add(n * u128::from(c.branch_probe_ns))
                    .saturating_add(fill),
                if prior.pages == 0 {
                    u64::MAX
                } else {
                    c.branch_bytes.max(1)
                },
            );
        }
        let paths = [
            (Buffered.plan(self.limits), estimate(base, 0)),
            (Branches.plan(self.limits), branch),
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
        let plan = if kept {
            // A path whose pages are still resident has nothing to refill,
            // and neither has one proposed before since the pool last
            // narrowed: the first proposal was the damping.
            let (held, suitors) = (self.held.level(), self.suitors);
            let mut asked = None;
            let plan = self
                .session
                .adapt_retained(Objective::Latency, &paths, |plan| {
                    let path = match plan.policy {
                        CachePolicy::Disabled => Buffered,
                        CachePolicy::Branches { .. } => Branches,
                        CachePolicy::All { .. } => Leaves,
                    };
                    asked = Some(path);
                    path.level() <= held || suitors[usize::from(path.level())]
                });
            // Each wider path keeps its own first proposal, so that two of
            // them proposed in turn do not keep displacing each other.
            if let Some(path) = asked.filter(|path| path.level() > held) {
                self.suitors[usize::from(path.level())] = true;
            }
            plan
        } else {
            self.session.adapt_cache(Objective::Latency, &paths)
        }
        .map_err(|_| io::Error::other("invalid adaptive range candidates"))?;
        let old = self.active;
        self.active = match plan.policy {
            CachePolicy::Disabled => Buffered,
            CachePolicy::Branches { .. } => Branches,
            CachePolicy::All { .. } => Leaves,
        };
        if !kept {
            if old != self.active {
                self.generation += 1;
            }
            self.held = self.active;
        } else if self.active.level() >= self.held.level() {
            self.suitors[usize::from(self.active.level())] = false;
            self.held = self.active;
            self.idle = 0;
        } else {
            // Discarding is decided apart from the path: by how long the
            // wider pages went unused, counted in calls like the history.
            self.idle += 1;
            if self.idle >= self.horizon.get() {
                if self.held == Leaves {
                    self.generation += 1;
                }
                self.session.narrow_cache(plan.policy);
                self.held = self.active;
                self.idle = 0;
                self.suitors = [false; 3];
            }
        }
        Ok(Outlook {
            decision: RangeDecision {
                strategy: self.active,
                observations,
                repeats,
                latency_ns: paths.map(|(_, c)| c.latency_units),
            },
            resident_ppm,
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
        let units = mass(lo, hi);
        let previous = self.feedback.filter(|p| p.mass == units);
        let mut forecast = previous.map_or(costs, |p| p.predict(costs));
        if self.prior.is_some() {
            forecast.descent_ns = costs.descent_ns;
        }
        let old = self.active;
        let Outlook {
            decision,
            resident_ppm,
        } = self.choose(lo, hi, forecast, units, mass)?;
        let window = self.evaluation == Evaluation::Window;
        let trail = self.shadow.is_some() && decision.strategy == RangeStrategy::Buffered;
        let before = self.session.scan_cache_stats().misses;
        let due = self.skip == 0
            || old != decision.strategy
            || previous.is_none_or(|p| p.strategy != decision.strategy);
        let mut sample = self.smoothing.filter(|_| due).and_then(|weight| {
            self.session.pool.meter.as_ref().map(|m| {
                (
                    weight,
                    Sample::new(&m.sizing, units, decision.strategy, costs.decode_ns)
                        .follow(trail, window.then_some(resident_ppm)),
                )
            })
        });
        let mut seen = false;
        let mut visit = |k: &K, v: &V| {
            seen = true;
            emit(k, v)
        };
        if let Some((_, probe)) = sample.as_mut() {
            match decision.strategy {
                RangeStrategy::Buffered => self.session.scan_buffers::<PREFETCH, false>(
                    lo,
                    hi,
                    buffers,
                    |k, v| visit(&k, &v),
                    |_| {},
                    probe,
                )?,
                RangeStrategy::Branches => self.session.scan_buffers::<PREFETCH, true>(
                    lo,
                    hi,
                    buffers,
                    |k, v| visit(&k, &v),
                    |_| {},
                    probe,
                )?,
                RangeStrategy::Leaves => {
                    self.session.borrowed_scan(lo, hi, buffers, visit, probe)?
                }
            }
        } else {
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
        }
        if seen {
            if self.smoothing.is_some() {
                self.skip = if due {
                    self.interval.get() - 1
                } else {
                    self.skip.saturating_sub(1)
                };
            }
            if let Some((weight, mut probe)) = sample
                && let Some(retained) = self.session.cache_usage().resident
            {
                if let Some(shadow) = &mut self.shadow {
                    shadow.observe(&probe.trail(), weight);
                }
                let mut learned = probe.finish(
                    previous,
                    weight,
                    retained,
                    old != decision.strategy,
                    self.session
                        .scan_cache_stats()
                        .misses
                        .saturating_sub(before),
                );
                if let Some(p) = self.prior
                    && decision.strategy == RangeStrategy::Branches
                    && (old != decision.strategy
                        || previous.is_none_or(|x| x.strategy != decision.strategy))
                {
                    // What the buffered descents showed is carried into the
                    // path it argued for, until its own hits are measured.
                    let seen = self.shadow.as_ref().and_then(|s| s.ppm);
                    learned.reuse_ppm = p.steady_ppm.max(seen.filter(|_| window).unwrap_or(0));
                }
                self.feedback = Some(learned);
            }
            if self.history.len() == self.horizon.get() {
                self.history.pop_front();
            }
            self.history.push_back(Past {
                lo: lo.clone(),
                hi: hi.clone(),
                leaves: (decision.strategy == RangeStrategy::Leaves).then_some(self.generation),
            });
        }
        Ok(decision)
    }
}
