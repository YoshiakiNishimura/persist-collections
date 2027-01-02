//! Adaptive physical execution on one pinned session.
use super::{
    BranchForecast, Calibration, MemoryBudget, Plan, Sizing,
    calibration::{Sample, Spans, Timing},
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
    time::Instant,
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

/// One cost as the dispatcher measured it on its own sampled scans.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MeasuredCost {
    /// No sampled scan has run the path that pays this cost, for the
    /// estimated mass of the last sample. The caller's value stands.
    #[default]
    Unobserved,
    /// The time measured, less what the clock itself takes, was smaller
    /// than what the clock takes: the cost lies between zero and the
    /// limit and cannot be told from either. The limit is planned with.
    BelowLimit {
        /// The clock's own time over the operations of one scan.
        limit_ns: u64,
    },
    /// Time per scan, less what the clock itself takes.
    Observed {
        /// Smoothed like every other calibrated value.
        ns: u64,
    },
}

impl MeasuredCost {
    /// What the dispatcher plans with in place of the caller's value.
    pub fn planned_ns(self) -> Option<u64> {
        match self {
            Self::Unobserved => None,
            Self::BelowLimit { limit_ns } => Some(limit_ns),
            Self::Observed { ns } => Some(ns),
        }
    }
}

/// Probe and fill costs measured by [`AdaptiveRanges::with_measured_costs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MeasuredCosts {
    /// Estimated mass of the scans these were measured on.
    pub mass: u64,
    /// What two adjacent readings of the clock differ by on this host,
    /// measured when measuring was enabled and on every sampled scan.
    pub clock_ns: u64,
    /// Lookups of a scan's initial descent.
    pub branch_probe: MeasuredCost,
    /// Lookups of every page of a scan on the leaf path.
    pub full_probe: MeasuredCost,
    /// Admitting the branches of one descent.
    pub branch_fill: MeasuredCost,
    /// Admitting every page of a scan on the leaf path.
    pub full_fill: MeasuredCost,
}

#[derive(Clone, Copy, Default)]
struct Cell {
    ns: u64,
    limit: u64,
    seen: bool,
}

impl Cell {
    // `spans` were timed over `per` of the operations a scan performs.
    fn observe(&mut self, spans: Spans, per: u64, clock: u64, weight: NonZeroU64) {
        let Some(typical) = spans.typical() else {
            return;
        };
        // Every span holds one reading of the clock besides the operation.
        let net = typical.saturating_sub(clock).saturating_mul(per);
        let limit = per.saturating_mul(clock);
        if self.seen {
            self.ns = smooth(self.ns, net, weight);
            self.limit = smooth(self.limit, limit, weight);
        } else {
            *self = Self {
                ns: net,
                limit,
                seen: true,
            };
        }
    }
    fn read(self) -> MeasuredCost {
        if !self.seen {
            MeasuredCost::Unobserved
        } else if self.ns < self.limit {
            MeasuredCost::BelowLimit {
                limit_ns: self.limit,
            }
        } else {
            MeasuredCost::Observed { ns: self.ns }
        }
    }
}

// Branch probe, full probe, branch fill, full fill.
struct Gauge {
    mass: u64,
    clock: u64,
    cells: [Cell; 4],
    // Calls since a sampled scan last paid the branch and the full costs.
    stale: [usize; 2],
}

// Two adjacent readings of the clock, at least one nanosecond apart.
fn reading() -> u64 {
    let since = Instant::now();
    u64::try_from(since.elapsed().as_nanos())
        .unwrap_or(u64::MAX)
        .max(1)
}

impl Gauge {
    fn new() -> Self {
        // The median of a few readings: the first ones pay for a cold path.
        let mut readings = [0u64; 33];
        for slot in &mut readings {
            *slot = reading();
        }
        readings.sort_unstable();
        Self {
            mass: 0,
            clock: readings[readings.len() / 2],
            cells: [Cell::default(); 4],
            stale: [0; 2],
        }
    }
    // A path that is not run is not measured, so what was measured on it
    // would stand for ever. After a whole history of calls without a new
    // sample it is forgotten and the caller's value stands again.
    fn age(&mut self, horizon: usize) {
        for (stale, cells) in self.stale.iter_mut().zip([[0, 2], [1, 3]]) {
            *stale = stale.saturating_add(1);
            if *stale >= horizon {
                for at in cells {
                    self.cells[at] = Cell::default();
                }
            }
        }
    }
    fn observe(&mut self, path: RangeStrategy, mass: u64, t: &Timing, weight: NonZeroU64) {
        if self.mass != mass {
            self.mass = mass;
            self.cells = [Cell::default(); 4];
        }
        if t.descent_looked.count != 0 {
            self.stale[0] = 0;
        }
        if path == RangeStrategy::Leaves {
            self.stale[1] = 0;
        }
        // The smaller of two readings: an interruption stretches one.
        self.clock = smooth(self.clock, reading().min(reading()), weight).max(1);
        let clock = self.clock;
        let [branch_probe, full_probe, branch_fill, full_fill] = &mut self.cells;
        // Filling is charged once for a scan's worth of pages, so a scan
        // that admitted some of its pages stands for one admitting all.
        branch_probe.observe(t.descent_looked, t.descent_looked.count, clock, weight);
        branch_fill.observe(t.descent_admitted, t.descent_looked.count, clock, weight);
        if path == RangeStrategy::Leaves {
            full_probe.observe(t.looked, t.looked.count, clock, weight);
            full_fill.observe(t.admitted, t.looked.count, clock, weight);
        }
    }
    fn read(&self) -> MeasuredCosts {
        let [branch_probe, full_probe, branch_fill, full_fill] = self.cells.map(Cell::read);
        MeasuredCosts {
            mass: self.mass,
            clock_ns: self.clock,
            branch_probe,
            full_probe,
            branch_fill,
            full_fill,
        }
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
    gauge: Option<Gauge>,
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
            gauge: None,
        }
    }

    /// Measure the probe and fill costs on the sampled scans instead of
    /// taking them from the caller. A sampled scan on the branch or leaf
    /// path reads the clock around every pool lookup and every admission;
    /// scans that are not sampled read no clock. Each measured cost
    /// replaces the caller's value for requests of the same estimated mass
    /// once a scan has paid it. Until then the caller's value stands, so a
    /// value of zero lets a path be tried and then judged by what it cost.
    ///
    /// A cost smaller than the clock's own time cannot be measured this
    /// way. It is reported as [`MeasuredCost::BelowLimit`] and planned with
    /// as that limit, not as zero. Needs calibration. The fill cost covers
    /// admission and eviction, not the reads and decoding a fill repeats.
    ///
    /// A scan's cost is the median of its first fifteen timed operations
    /// times their number, so that an interruption inside one of them is
    /// not taken for its cost. A path that is not run is not measured:
    /// what was measured on it is forgotten after a whole history of calls
    /// without a new sample.
    pub fn with_measured_costs(mut self) -> Self {
        self.gauge = Some(Gauge::new());
        self
    }

    /// What [`Self::with_measured_costs`] has measured so far.
    pub fn measured_costs(&self) -> Option<MeasuredCosts> {
        self.gauge.as_ref().map(Gauge::read)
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
        if let Some(gauge) = &mut self.gauge {
            gauge.age(self.horizon.get());
        }
        if let Some(seen) = self.measured_costs().filter(|m| m.mass == units) {
            for (told, measured) in [
                (&mut forecast.branch_probe_ns, seen.branch_probe),
                (&mut forecast.full_probe_ns, seen.full_probe),
                (&mut forecast.branch_fill_ns, seen.branch_fill),
                (&mut forecast.full_fill_ns, seen.full_fill),
            ] {
                *told = measured.planned_ns().unwrap_or(*told);
            }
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
                        .follow(trail, window.then_some(resident_ppm))
                        .timed(self.gauge.is_some()),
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
                if let (Some(gauge), Some(timing)) = (&mut self.gauge, probe.timing()) {
                    gauge.observe(decision.strategy, units, &timing, weight);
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

#[cfg(test)]
mod tests {
    use super::{Cell, Gauge, MeasuredCost, RangeStrategy, Spans, Timing};
    use std::num::NonZeroU64;

    const LATEST: NonZeroU64 = NonZeroU64::MIN;

    // `count` spans of `each` nanoseconds.
    fn spans(each: u64, count: u64) -> Spans {
        let mut spans = Spans {
            count,
            ..Spans::default()
        };
        for slot in spans.first.iter_mut().take(count as usize) {
            *slot = each;
        }
        spans
    }

    #[test]
    fn a_cost_below_the_clock_is_not_zero() {
        let mut cell = Cell::default();
        assert_eq!(cell.read(), MeasuredCost::Unobserved);
        assert_eq!(cell.read().planned_ns(), None);
        // Nothing timed leaves the cost unobserved.
        cell.observe(spans(0, 0), 4, 25, LATEST);
        assert_eq!(cell.read(), MeasuredCost::Unobserved);
        // Four spans of 30 ns under a clock of 25 ns: 5 ns each remain,
        // less than the clock could have added or hidden.
        cell.observe(spans(30, 4), 4, 25, LATEST);
        assert_eq!(cell.read(), MeasuredCost::BelowLimit { limit_ns: 100 });
        assert_eq!(cell.read().planned_ns(), Some(100));
        // Spans shorter than the clock itself are below the limit too.
        cell.observe(spans(10, 4), 4, 25, LATEST);
        assert_eq!(cell.read(), MeasuredCost::BelowLimit { limit_ns: 100 });
        // 80 ns each: 55 ns remain, above the limit of 25.
        cell.observe(spans(80, 4), 4, 25, LATEST);
        assert_eq!(cell.read(), MeasuredCost::Observed { ns: 220 });
        // One span stretched by an interruption does not move the median.
        let mut stretched = spans(80, 4);
        stretched.first[1] = 1 << 30;
        cell.observe(stretched, 4, 25, LATEST);
        assert_eq!(cell.read(), MeasuredCost::Observed { ns: 220 });
    }

    #[test]
    fn a_partial_fill_stands_for_a_whole_scan() {
        let mut cell = Cell::default();
        // Two of eight pages admitted at 525 ns each, clock 25 ns.
        cell.observe(spans(525, 2), 8, 25, LATEST);
        assert_eq!(cell.read(), MeasuredCost::Observed { ns: 4000 });
    }

    #[test]
    fn samples_are_smoothed_and_kept_by_mass() {
        let quarter = NonZeroU64::new(4).unwrap();
        let mut gauge = Gauge::new();
        assert!(gauge.clock >= 1);
        let timing = |ns| Timing {
            looked: spans(ns, 8),
            descent_looked: spans(ns, 2),
            admitted: spans(ns, 8),
            descent_admitted: spans(ns, 2),
        };
        gauge.clock = 1;
        gauge.observe(RangeStrategy::Branches, 16, &timing(1 << 20), quarter);
        let first = gauge.read();
        assert_eq!(first.mass, 16);
        assert!(matches!(first.branch_probe, MeasuredCost::Observed { .. }));
        assert!(matches!(first.branch_fill, MeasuredCost::Observed { .. }));
        // The branch path pays nothing for leaves.
        assert_eq!(first.full_probe, MeasuredCost::Unobserved);
        assert_eq!(first.full_fill, MeasuredCost::Unobserved);
        gauge.observe(RangeStrategy::Leaves, 16, &timing(1 << 21), quarter);
        let second = gauge.read();
        let ns = |cost| match cost {
            MeasuredCost::Observed { ns } => ns,
            other => panic!("{other:?}"),
        };
        // A quarter of the way from the first sample to the second.
        assert!(ns(second.branch_probe) > ns(first.branch_probe));
        assert!(ns(second.branch_probe) < 2 * ns(first.branch_probe) * 3 / 4);
        assert!(ns(second.full_probe) > ns(second.branch_probe));
        // Another mass starts again.
        gauge.observe(RangeStrategy::Branches, 64, &timing(1 << 20), quarter);
        assert_eq!(gauge.read().mass, 64);
        assert_eq!(gauge.read().full_probe, MeasuredCost::Unobserved);
        // A cost not paid for a whole history of calls is forgotten.
        gauge.observe(RangeStrategy::Leaves, 64, &timing(1 << 20), quarter);
        gauge.observe(RangeStrategy::Branches, 64, &timing(1 << 20), quarter);
        for _ in 0..3 {
            gauge.age(4);
        }
        assert_ne!(gauge.read().full_probe, MeasuredCost::Unobserved);
        gauge.observe(RangeStrategy::Branches, 64, &timing(1 << 20), quarter);
        gauge.age(4);
        let aged = gauge.read();
        assert_eq!(aged.full_probe, MeasuredCost::Unobserved);
        assert_eq!(aged.full_fill, MeasuredCost::Unobserved);
        assert_ne!(aged.branch_probe, MeasuredCost::Unobserved);
    }
}
