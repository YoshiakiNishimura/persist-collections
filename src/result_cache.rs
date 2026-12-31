//! Point results for one pinned COW snapshot. Readers borrow the group, so
//! neither positive nor negative entries can migrate to a different version.
//! Keys must have stable ordering and values must clone as immutable snapshots.
//! Budgets count entries, not heap bytes. Bypass leaves the session page policy intact.
use crate::{CostEstimate, Objective, ReadSession, SnapshotFormat, adaptive::Controller};
use serde::de::DeserializeOwned;
use std::{collections::BTreeMap, io, sync::Mutex};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Replacement {
    Fifo,
    Lru,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plan {
    Bypass,
    Local(Replacement),
    Shared(Replacement),
}
#[derive(Clone, Copy, Debug, Default)]
pub struct Sample {
    pub hits: u64,
    pub misses: u64,
    pub bypasses: u64,
    pub evictions: u64,
}
struct Store<K, V> {
    capacity: usize,
    rows: BTreeMap<K, (Option<V>, u128)>,
    order: BTreeMap<u128, K>,
    clock: u128,
}
impl<K: Clone + Ord, V: Clone> Store<K, V> {
    fn new(capacity: usize) -> Self {
        Self {
            capacity,
            rows: BTreeMap::new(),
            order: BTreeMap::new(),
            clock: 0,
        }
    }
    fn clear(&mut self) {
        self.rows.clear();
        self.order.clear();
        self.clock = 0;
    }
    fn tick(&mut self) -> u128 {
        if self.clock == u128::MAX {
            self.clear();
        }
        self.clock += 1;
        self.clock
    }
    fn probe(&mut self, key: &K, mode: Replacement) -> Option<Option<V>> {
        let stamp = if mode == Replacement::Lru {
            Some(self.tick())
        } else {
            None
        };
        let (value, old) = self.rows.get_mut(key)?;
        if let Some(next) = stamp {
            self.order.remove(old);
            self.order.insert(next, key.clone());
            *old = next;
        }
        Some(value.clone())
    }
    fn admit(&mut self, key: &K, value: &Option<V>) -> bool {
        if self.capacity == 0 || self.rows.contains_key(key) {
            return false;
        }
        let stamp = self.tick();
        let evict = self.rows.len() == self.capacity;
        if evict {
            let (_, victim) = self.order.pop_first().unwrap();
            self.rows.remove(&victim);
        }
        self.order.insert(stamp, key.clone());
        self.rows.insert(key.clone(), (value.clone(), stamp));
        evict
    }
}
/// Only source misses serialize on the session. No store lock spans I/O.
/// One shared budget per group plus one local budget per live reader.
pub struct Group<K, V, F> {
    sources: Vec<Mutex<ReadSession<K, V, F>>>,
    shared: Mutex<Store<K, V>>,
}
impl<K: Clone + Ord, V: Clone, F> Group<K, V, F> {
    pub fn new(session: ReadSession<K, V, F>, shared_entries: usize) -> Self {
        Self {
            sources: vec![Mutex::new(session)],
            shared: Mutex::new(Store::new(shared_entries)),
        }
    }
    pub fn reader(&self, plan: Plan, local_entries: usize) -> Reader<'_, K, V, F> {
        self.reader_on(0, plan, local_entries)
    }
    /// Assign a worker to a pinned source modulo the lane count.
    pub fn reader_on(
        &self,
        worker: usize,
        plan: Plan,
        local_entries: usize,
    ) -> Reader<'_, K, V, F> {
        Reader {
            lane: worker % self.sources.len(),
            group: self,
            control: Controller::new(plan),
            timings: Vec::new(),
            local: Store::new(local_entries),
            sample: Sample::default(),
        }
    }
    pub fn clear_shared(&self) -> io::Result<()> {
        self.shared
            .lock()
            .map_err(|_| io::Error::other("shared cache poisoned"))?
            .clear();
        Ok(())
    }
}
impl<
    K: Clone + Ord + DeserializeOwned + serde::Serialize,
    V: Clone + DeserializeOwned + serde::Serialize,
    F: SnapshotFormat,
> Group<K, V, F>
{
    /// Pin every lane against the same tree handle. A concurrent publication
    /// during setup may return WouldBlock; completed lanes keep their own pins.
    /// The page-cache budget is per lane, result storage is shared.
    pub fn parallel(
        tree: &crate::DurableBPlusTree<K, V, F>,
        policy: crate::CachePolicy,
        lanes: std::num::NonZeroUsize,
        shared_entries: usize,
    ) -> io::Result<Self> {
        let sources = (0..lanes.get())
            .map(|_| tree.read_session(policy).map(Mutex::new))
            .collect::<io::Result<Vec<_>>>()?;
        Ok(Self {
            sources,
            shared: Mutex::new(Store::new(shared_entries)),
        })
    }
}
pub struct Reader<'a, K, V, F> {
    group: &'a Group<K, V, F>,
    lane: usize,
    local: Store<K, V>,
    control: Controller<Plan>,
    timings: Vec<(Plan, u64)>,
    sample: Sample,
}
impl<K: Ord + Clone + DeserializeOwned, V: Clone + DeserializeOwned, F: SnapshotFormat>
    Reader<'_, K, V, F>
{
    pub fn plan(&self) -> Plan {
        self.control.active()
    }
    pub fn sample(&self) -> Sample {
        self.sample
    }
    /// Manual override resets controller history. Shared entries belong to the group.
    pub fn switch(&mut self, plan: Plan) {
        self.control = Controller::new(plan);
        self.sample = Sample::default();
        self.timings.clear();
        self.local.clear();
    }
    /// Supply elapsed time for this reader's completed lookup window only.
    /// Explore every eligible plan once, then rank the last observed ns/op
    /// with a caller-calibrated switching penalty per operation. Call
    /// switch(self.plan()) to restart exploration on a workload phase change.
    pub fn adapt_latency(&mut self, elapsed: std::time::Duration, penalty_ns: u64) -> Plan {
        let n = self
            .sample
            .hits
            .saturating_add(self.sample.misses)
            .saturating_add(self.sample.bypasses);
        let old = self.plan();
        if n == 0 {
            return old;
        }
        let ns = u64::try_from(elapsed.as_nanos() / u128::from(n)).unwrap_or(u64::MAX);
        let mut times = std::mem::take(&mut self.timings);
        times.retain(|(p, _)| *p != old);
        times.push((old, ns));
        let mut scout = None;
        let mut candidates = vec![Plan::Bypass];
        candidates.extend(self.alternatives());
        for p in candidates {
            if !times.iter().any(|(q, _)| *q == p) {
                scout = Some(p);
                break;
            }
        }
        let next = if let Some(p) = scout {
            self.switch(p);
            p
        } else {
            self.optimize(Objective::Latency, |p, current, _| {
                let cost = times
                    .iter()
                    .find(|(q, _)| *q == p)
                    .map_or(u64::MAX, |x| x.1);
                CostEstimate {
                    latency_units: cost.saturating_add(if p == current { 0 } else { penalty_ns }),
                    ..Default::default()
                }
            })
        };
        self.timings = times;
        next
    }
    /// End an observation window. The caller supplies calibrated counterfactual
    /// costs (including contention, memory and switching) for each eligible plan.
    /// Two consecutive winning proposals are needed to change a valid incumbent.
    pub fn optimize(
        &mut self,
        objective: Objective,
        estimate: impl Fn(Plan, Plan, Sample) -> CostEstimate,
    ) -> Plan {
        let old = self.plan();
        let sample = std::mem::take(&mut self.sample);
        let alternatives = self.alternatives();
        self.control.set_objective(objective);
        let result: Result<(), std::convert::Infallible> = self.control.step_costs(
            (Plan::Bypass, estimate(Plan::Bypass, old, sample)),
            alternatives
                .into_iter()
                .map(|p| (p, estimate(p, old, sample))),
            |_| Ok(()),
        );
        result.unwrap();
        if old != self.plan() {
            self.local.clear();
        }
        self.plan()
    }
    fn alternatives(&self) -> Vec<Plan> {
        let mut alternatives = Vec::new();
        let shared = self.group.shared.lock().is_ok_and(|s| s.capacity > 0);
        for r in [Replacement::Fifo, Replacement::Lru] {
            if self.local.capacity > 0 {
                alternatives.push(Plan::Local(r));
            }
            if shared {
                alternatives.push(Plan::Shared(r));
            }
        }
        alternatives
    }
    fn with_store<T>(
        &mut self,
        op: impl FnOnce(&mut Store<K, V>, Replacement) -> T,
    ) -> io::Result<T> {
        match self.plan() {
            Plan::Local(r) => Ok(op(&mut self.local, r)),
            Plan::Shared(r) => {
                let mut s = self
                    .group
                    .shared
                    .lock()
                    .map_err(|_| io::Error::other("shared cache poisoned"))?;
                Ok(op(&mut s, r))
            }
            Plan::Bypass => unreachable!(),
        }
    }
    pub fn get(&mut self, key: &K) -> io::Result<Option<V>> {
        self.get_with_admission(key, |_, _| true)
    }

    /// Read the pinned value regardless of the admission decision. Only a
    /// successful cache miss invokes the predicate, outside all cache locks.
    /// Returning false skips insertion, including for a verified absence.
    /// Existing shared entries remain visible. Hits and bypasses never call it.
    pub fn get_with_admission(
        &mut self,
        key: &K,
        admit: impl FnOnce(&K, Option<&V>) -> bool,
    ) -> io::Result<Option<V>> {
        self.fetch(key, |session| session.get(key), admit)
    }

    // The loader is private: only equivalent decoders of this pinned key
    // may populate entries subsequently visible to other readers.
    fn fetch(
        &mut self,
        key: &K,
        load: impl FnOnce(&mut ReadSession<K, V, F>) -> io::Result<Option<V>>,
        admit: impl FnOnce(&K, Option<&V>) -> bool,
    ) -> io::Result<Option<V>> {
        let cache = self.plan() != Plan::Bypass;
        if cache {
            if let Some(hit) = self.with_store(|s, r| s.probe(key, r))? {
                self.sample.hits = self.sample.hits.saturating_add(1);
                return Ok(hit);
            }
            self.sample.misses = self.sample.misses.saturating_add(1);
        } else {
            self.sample.bypasses = self.sample.bypasses.saturating_add(1);
        }
        let value = {
            let mut source = self.group.sources[self.lane]
                .lock()
                .map_err(|_| io::Error::other("snapshot poisoned"))?;
            load(&mut source)?
        };
        if cache && admit(key, value.as_ref()) && self.with_store(|s, _| s.admit(key, &value))? {
            self.sample.evictions = self.sample.evictions.saturating_add(1);
        }
        Ok(value)
    }
}

#[cfg(feature = "postcard")]
impl<K: Ord + Clone + DeserializeOwned> Reader<'_, K, crate::BinaryValue, crate::Postcard> {
    /// Probe the same pinned result cache as [Self::get]. On a miss use
    /// [ReadSession::get_binary] with the host page size as the prefix hint.
    /// Only the owned result enters the store, including a verified absence.
    pub fn get_binary(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
    ) -> io::Result<Option<crate::BinaryValue>> {
        self.get_binary_with_admission(key, unit, |_, _| true)
    }

    /// Use [ReadSession::get_binary_streaming] on misses in the pinned snapshot.
    pub fn get_binary_streaming(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
    ) -> io::Result<Option<crate::BinaryValue>> {
        self.fetch(
            key,
            |session| session.get_binary_streaming(key, unit),
            |_, _| true,
        )
    }

    /// Same admission contract as [Self::get_with_admission]. The predicate
    /// receives the payload length, with None for absence and Some(0) for
    /// an empty value. It cannot supply a replacement value.
    pub fn get_binary_with_admission(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
        admit: impl FnOnce(&K, Option<usize>) -> bool,
    ) -> io::Result<Option<crate::BinaryValue>> {
        self.fetch(
            key,
            |session| session.get_binary(key, unit),
            |k, value| admit(k, value.map(|v| v.0.len())),
        )
    }
}

/// Sample reuse within one pinned binary snapshot. Discard the sample on
/// a generation change. Storage grows with distinct sampled keys and pages.
pub struct Locality<K> {
    keys: BTreeMap<K, u64>,
    pages: BTreeMap<u64, u64>,
    key_pairs: u128,
    page_pairs: u128,
    count: u64,
}
impl<K> Default for Locality<K> {
    fn default() -> Self {
        Self {
            keys: BTreeMap::new(),
            pages: BTreeMap::new(),
            key_pairs: 0,
            page_pairs: 0,
            count: 0,
        }
    }
}
impl<K: Ord + Clone> Locality<K> {
    /// Distinct keys and pages retained by this locality sample.
    pub fn distinct_counts(&self) -> (usize, usize) {
        (self.keys.len(), self.pages.len())
    }
    #[cfg(feature = "postcard")]
    fn record(&mut self, key: &K, page: u64) {
        if self.count == u64::MAX {
            return;
        }
        let n = self.keys.entry(key.clone()).or_default();
        self.key_pairs += u128::from(*n);
        *n += 1;
        let n = self.pages.entry(page).or_default();
        self.page_pairs += u128::from(*n);
        *n += 1;
        self.count += 1;
    }
    /// Approximate useful hits by equal-pair probability times available
    /// slots. Compare capped scores without rounding. The page model counts
    /// the first page of each leaf; wide or unaligned leaves can skew it.
    pub fn prefers_values(&self, page_slots: usize, value_slots: usize) -> bool {
        let n = u128::from(self.count);
        let pairs = n * n.saturating_sub(1) / 2;
        let coverage =
            |matches: u128, slots: usize| matches.saturating_mul(slots as u128).min(pairs);
        coverage(self.key_pairs, value_slots) > coverage(self.page_pairs, page_slots)
    }
}

#[cfg(feature = "postcard")]
impl<K: Ord + Clone + DeserializeOwned> Reader<'_, K, crate::BinaryValue, crate::Postcard> {
    /// Bypass the result store for this probe to observe page locality even
    /// on repeated keys. No key representation or ordering density assumed.
    pub fn sample_binary(
        &mut self,
        key: &K,
        unit: std::num::NonZeroU64,
        window: &mut Locality<K>,
    ) -> io::Result<Option<crate::BinaryValue>> {
        let leaf = std::cell::Cell::new(None);
        let value = self.group.sources[self.lane]
            .lock()
            .map_err(|_| io::Error::other("snapshot poisoned"))?
            .binary_observed(key, unit, |offset| leaf.set(Some(offset / unit)))?;
        if let Some(page) = leaf.get() {
            window.record(key, page);
        }
        self.sample.bypasses = self.sample.bypasses.saturating_add(1);
        Ok(value)
    }
    /// Submit a completed window to the common controller. Use two consecutive
    /// windows for confirmation. Pass the estimated OS page budget without
    /// the result store. Ties favor bypass. This is a heuristic for equal-size
    /// values and approximately stationary point reads, not a memory limit.
    pub fn adapt_locality(
        &mut self,
        window: Locality<K>,
        page_slots: usize,
        replacement: Replacement,
    ) -> Plan {
        let preferred = if window.prefers_values(page_slots, self.local.capacity) {
            Plan::Local(replacement)
        } else {
            Plan::Bypass
        };
        self.optimize(Objective::Latency, |p, _, _| CostEstimate {
            latency_units: u64::from(p != preferred),
            ..Default::default()
        })
    }
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn pair_coverage_depends_on_pages_even_with_identical_key_reuse() {
    let mut dense = Locality::default();
    let mut sparse = Locality::default();
    assert!(!dense.prefers_values(1, 4));
    for key in [1, 2, 3, 4, 1, 2, 3, 4] {
        dense.record(&key, 0);
        sparse.record(&key, key);
    }
    assert_eq!((dense.key_pairs, dense.page_pairs), (4, 28));
    assert_eq!((sparse.key_pairs, sparse.page_pairs), (4, 4));
    assert!(!dense.prefers_values(1, 4));
    assert!(sparse.prefers_values(1, 4));
    assert!(!sparse.prefers_values(1, 1));
    assert!(!sparse.prefers_values(0, 0));
}

/// Local value payload allowance. Indexes, allocation overhead and other
/// readers are additional. This is not a process memory limit.
#[derive(Clone, Copy, Debug)]
pub struct PayloadBudget {
    pub available: usize,
    pub reserve: usize,
    pub bytes_per_entry: std::num::NonZeroUsize,
}
impl PayloadBudget {
    pub fn entries(self) -> usize {
        self.available.saturating_sub(self.reserve) / self.bytes_per_entry
    }
}

/// Actions after a local cache is emptied. The optional hook runs without
/// store/session locks. Process-wide allocator effects are caller policy.
#[cfg(target_os = "linux")]
pub struct PageHandoff {
    pub release: Option<fn()>,
    pub bypass_access: crate::AccessPattern,
    pub cached_access: crate::AccessPattern,
}

#[cfg(all(target_os = "linux", feature = "postcard"))]
impl<K: Ord + Clone + DeserializeOwned> Reader<'_, K, crate::BinaryValue, crate::Postcard> {
    /// As adapt_locality, with a caller-selected Linux read hint on each
    /// completed window. File advice affects all users of this lane.
    /// Hint failures do not roll back the decision or change the data.
    pub fn adapt_pages(
        &mut self,
        window: Locality<K>,
        page_slots: usize,
        replacement: Replacement,
        policy: &PageHandoff,
    ) -> (Plan, io::Result<()>) {
        let old = self.plan();
        let plan = self.adapt_locality(window, page_slots, replacement);
        if matches!(old, Plan::Local(_))
            && old != plan
            && let Some(release) = policy.release
        {
            release();
        }
        let hint = if plan == Plan::Bypass {
            policy.bypass_access
        } else {
            policy.cached_access
        };
        let result = self.group.sources[self.lane]
            .lock()
            .map_err(|_| io::Error::other("snapshot poisoned"))
            .and_then(|session| session.advise_access(hint));
        (plan, result)
    }
}

/// Key-only FIFO sampled by a caller-supplied, stable key predicate.
/// Size the shadow in sampled keys (e.g. capacity / sampling divisor).
/// Each completed window recommends local FIFO when estimated saved work
/// exceeds the cost of admission and misses. Costs use the same unit.
/// The shadow never supplies answers. Sampling bias affects only planning.
pub struct ShadowFifo<K> {
    keys: std::collections::HashSet<K>,
    order: std::collections::VecDeque<K>,
    capacity: std::num::NonZeroUsize,
    window: std::num::NonZeroUsize,
    hits: usize,
    misses: usize,
}

impl<K: Clone + Eq + std::hash::Hash> ShadowFifo<K> {
    pub fn new(capacity: std::num::NonZeroUsize, window: std::num::NonZeroUsize) -> Self {
        Self {
            keys: Default::default(),
            order: Default::default(),
            capacity,
            window,
            hits: 0,
            misses: 0,
        }
    }

    /// Call once per sampled request, including during bypass. Ties retain the plan.
    pub fn observe(&mut self, key: &K, hit_saving: u64, miss_cost: u64) -> Option<Plan> {
        if self.keys.contains(key) {
            self.hits += 1;
        } else {
            self.misses += 1;
            if self.order.len() == self.capacity.get() {
                self.keys.remove(&self.order.pop_front().unwrap());
            }
            self.keys.insert(key.clone());
            self.order.push_back(key.clone());
        }
        if self.hits + self.misses < self.window.get() {
            return None;
        }
        let saving = self.hits as u128 * u128::from(hit_saving);
        let cost = self.misses as u128 * u128::from(miss_cost);
        self.hits = 0;
        self.misses = 0;
        match saving.cmp(&cost) {
            std::cmp::Ordering::Greater => Some(Plan::Local(Replacement::Fifo)),
            std::cmp::Ordering::Less => Some(Plan::Bypass),
            std::cmp::Ordering::Equal => None,
        }
    }
}
