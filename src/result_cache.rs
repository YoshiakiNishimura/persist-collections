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
        self.fetch(key, |session| session.get(key))
    }

    // The loader is private: only equivalent decoders of this pinned key
    // may populate entries subsequently visible to other readers.
    fn fetch(
        &mut self,
        key: &K,
        load: impl FnOnce(&mut ReadSession<K, V, F>) -> io::Result<Option<V>>,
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
        if cache && self.with_store(|s, _| s.admit(key, &value))? {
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
        self.fetch(key, |session| session.get_binary(key, unit))
    }
}
