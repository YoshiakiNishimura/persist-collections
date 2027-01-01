//! One local consumer. Separate queues for blind puts and typed transformations.
mod transactions;
use super::{DurableBPlusTree, SnapshotFormat};
use crate::SaveOutcomeUnknown;
use serde::{Serialize, de::DeserializeOwned};
use std::{
    io,
    num::NonZeroUsize,
    sync::mpsc::{self, Receiver, Sender, SyncSender},
    time::{Duration, Instant},
};
pub use transactions::{CertificationWindow, ConflictReply, CowTransactionInbox, CowTransactions};

type Request<K, V> = (K, V, Reply);

fn stopped() -> io::Error {
    io::Error::new(
        io::ErrorKind::BrokenPipe,
        "COW writer stopped before submission",
    )
}

fn unknown(e: io::Error) -> io::Error {
    io::Error::other(SaveOutcomeUnknown::new(e))
}

struct Reply<R = u64> {
    tx: Sender<io::Result<R>>,
    attempted: bool,
}

impl<R> Drop for Reply<R> {
    fn drop(&mut self) {
        if !self.attempted {
            let _ = self.tx.send(Err(stopped()));
        }
    }
}

/// Cloneable synchronous client for blind puts. Each call waits for local
/// durable publication. No replica acknowledgement or automatic retry.
pub struct CowPuts<K, V>(SyncSender<Request<K, V>>);

impl<K, V> Clone for CowPuts<K, V> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

/// Single consumer for [CowPuts]. Run it on a thread separate from producers.
pub struct CowPutInbox<K, V>(Receiver<Request<K, V>>);

impl<K, V> CowPuts<K, V> {
    /// Bound the waiting queue by request count. Zero means rendezvous.
    pub fn channel(capacity: usize) -> (Self, CowPutInbox<K, V>) {
        let (tx, rx) = mpsc::sync_channel(capacity);
        (Self(tx), CowPutInbox(rx))
    }

    /// Returns the committed generation, shared by every member of the group.
    /// BrokenPipe means not submitted. On [SaveOutcomeUnknown], reopen and
    /// reconcile before retrying. Concurrent callers can replace a value.
    pub fn put(&self, key: K, value: V) -> io::Result<u64> {
        let (tx, rx) = mpsc::channel();
        self.0
            .send((
                key,
                value,
                Reply {
                    tx,
                    attempted: false,
                },
            ))
            .map_err(|_| stopped())?;
        rx.recv()
            .unwrap_or_else(|_| Err(unknown(io::Error::other("lost COW acknowledgement"))))
    }
}

impl<K: Clone + Ord + DeserializeOwned + Serialize, V: DeserializeOwned + Serialize>
    CowPutInbox<K, V>
{
    /// Drain in channel order. A duplicate key starts the next group.
    /// The window bounds waiting for more arrivals, not commit latency.
    /// A zero window only drains ready requests. Dropping all clients
    /// flushes the final group. Any commit error stops this consumer.
    pub fn serve<F: SnapshotFormat>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
    ) -> io::Result<()> {
        self.serve_history(tree, limit, window, crate::HistoryPlacement::Sidecar)
    }

    /// As serve, choosing history placement once per consumer.
    pub fn serve_history<F: SnapshotFormat>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        placement: crate::HistoryPlacement,
    ) -> io::Result<()> {
        let mut pending = None;
        let mut replies = Vec::new();
        while let Some((key, value, reply)) = pending.take().or_else(|| self.0.recv().ok()) {
            let start = Instant::now();
            let mut batch = tree.begin_write();
            batch.put(key, value);
            replies.push(reply);
            while replies.len() < limit.get() {
                let request = next_request(&self.0, start, window);
                let Some((key, value, reply)) = request else {
                    break;
                };
                if batch.changes.contains_key(&key) {
                    pending = Some((key, value, reply));
                    break;
                }
                batch.put(key, value);
                replies.push(reply);
            }
            for r in &mut replies {
                r.attempted = true;
            }
            match batch.commit_with_history(placement) {
                Ok(generation) => {
                    for r in replies.drain(..) {
                        let _ = r.tx.send(Ok(generation));
                    }
                }
                Err(e) => {
                    for r in replies.drain(..) {
                        let _ =
                            r.tx.send(Err(unknown(io::Error::new(e.kind(), e.to_string()))));
                    }
                    return Err(unknown(e));
                }
            }
        }
        Ok(())
    }
}

fn next_request<T>(rx: &Receiver<T>, start: Instant, window: Duration) -> Option<T> {
    if window.is_zero() {
        return rx.try_recv().ok();
    }
    let left = window.saturating_sub(start.elapsed());
    if left.is_zero() {
        return None;
    }
    rx.recv_timeout(left).ok()
}

type Update<K, A, R> = (K, A, Reply<(u64, R)>);

/// Bounded clients for one server-defined, per-key transformation.
pub struct CowUpdates<K, A, R>(SyncSender<Update<K, A, R>>);

impl<K, A, R> Clone for CowUpdates<K, A, R> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

/// When ordered updates join the same publication.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum UpdateGathering {
    /// Process the first command immediately. Processing consumes the wait window.
    #[default]
    DuringStaging,
    /// Gather up to the group limit before taking the snapshot. Zero wait
    /// drains only ready commands. The window does not bound processing time.
    BeforeStaging,
}

/// One consumer for [CowUpdates]. Run separately from producers.
pub struct CowUpdateInbox<K, A, R>(Receiver<Update<K, A, R>>, UpdateGathering);

impl<K, A, R> CowUpdateInbox<K, A, R> {
    /// Choose when to gather. BeforeStaging can retain a full group of
    /// arguments in addition to the channel capacity.
    pub fn with_gathering(mut self, policy: UpdateGathering) -> Self {
        self.1 = policy;
        self
    }
}

impl<K, A, R> CowUpdates<K, A, R> {
    /// Bound queued requests. Zero requests a rendezvous.
    pub fn channel(capacity: usize) -> (Self, CowUpdateInbox<K, A, R>) {
        let (tx, rx) = mpsc::sync_channel(capacity);
        (Self(tx), CowUpdateInbox(rx, UpdateGathering::default()))
    }

    /// Wait for the local durable generation and this operation's result.
    /// Intermediate values within a generation have no separate snapshot.
    /// BrokenPipe means not submitted for commit. On [SaveOutcomeUnknown]
    /// reconcile before retrying; transformations need not be idempotent.
    pub fn apply(&self, key: K, arg: A) -> io::Result<(u64, R)> {
        let (tx, rx) = mpsc::channel();
        self.0
            .send((
                key,
                arg,
                Reply {
                    tx,
                    attempted: false,
                },
            ))
            .map_err(|_| stopped())?;
        rx.recv()
            .unwrap_or_else(|_| Err(unknown(io::Error::other("lost update acknowledgement"))))
    }
}

impl<K: Clone + Ord + Serialize + DeserializeOwned, A, R> CowUpdateInbox<K, A, R> {
    /// Process commands in receive order, reading staged values even for
    /// repeated keys. Use a pure, total transform with no external effects.
    /// A zero window drains ready commands. Errors stop the consumer.
    /// No replication acknowledgement or automatic retry is performed.
    pub fn serve<V: Clone + Serialize + DeserializeOwned, F: SnapshotFormat>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        transform: impl Fn(Option<V>, A) -> (V, R),
    ) -> io::Result<()> {
        self.serve_history(tree, limit, window, None, transform)
    }

    /// As serve, with bounded PCDELTA2 history in the arena for pinned readers.
    /// Upgrade all readers before use. Larger segments retain sidecar storage.
    pub fn serve_inline_history<V: Clone + Serialize + DeserializeOwned, F: SnapshotFormat>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        bytes: NonZeroUsize,
        transform: impl Fn(Option<V>, A) -> (V, R),
    ) -> io::Result<()> {
        self.serve_history(tree, limit, window, Some(bytes), transform)
    }

    /// As serve, choosing the placement of each complete group's history.
    pub fn serve_history<V: Clone + Serialize + DeserializeOwned, F: SnapshotFormat>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        bytes: impl Into<crate::HistoryPlacement>,
        transform: impl Fn(Option<V>, A) -> (V, R),
    ) -> io::Result<()> {
        self.serve_core(tree, limit, window, bytes, |batch, key, arg| {
            Ok(transform(batch.get(key)?, arg))
        })
    }

    fn serve_core<V: Clone + Serialize + DeserializeOwned, F: SnapshotFormat>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        bytes: impl Into<crate::HistoryPlacement>,
        stage: impl Fn(&mut super::WriteBatch<'_, K, V, F>, &K, A) -> io::Result<(V, R)>,
    ) -> io::Result<()> {
        self.serve_state(
            tree,
            limit,
            window,
            bytes,
            |(): &mut (), batch, key, arg, _| stage(batch, key, arg),
        )
    }

    fn serve_state<V: Clone + Serialize + DeserializeOwned, F: SnapshotFormat, S: Default>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        bytes: impl Into<crate::HistoryPlacement>,
        mut stage: impl FnMut(
            &mut S,
            &mut super::WriteBatch<'_, K, V, F>,
            &K,
            A,
            Option<&[Update<K, A, R>]>,
        ) -> io::Result<(V, R)>,
    ) -> io::Result<()> {
        let placement = bytes.into();
        let mut replies = Vec::new();
        let mut buffered = Vec::new();
        while let Ok(first) = self.0.recv() {
            let start = Instant::now();
            if self.1 == UpdateGathering::BeforeStaging {
                while buffered.len() < limit.get() - 1 {
                    let Some(req) = next_request(&self.0, start, window) else {
                        break;
                    };
                    buffered.push(req);
                }
            }
            let mut pending = buffered.drain(..);
            let mut batch = tree.begin_snapshot_write(super::CachePolicy::Disabled)?;
            let mut state = S::default();
            let mut current = first;
            loop {
                let (key, arg, reply) = current;
                let ready =
                    (self.1 == UpdateGathering::BeforeStaging).then_some(pending.as_slice());
                let (value, result) = stage(&mut state, &mut batch, &key, arg, ready)?;
                batch.put(key, value);
                replies.push((reply, result));
                if replies.len() == limit.get() {
                    break;
                }
                let next = match self.1 {
                    UpdateGathering::BeforeStaging => pending.next(),
                    UpdateGathering::DuringStaging => next_request(&self.0, start, window),
                };
                let Some(next) = next else {
                    break;
                };
                current = next;
            }
            for (r, _) in &mut replies {
                r.attempted = true;
            }
            let committed = batch.commit_with_history(placement);
            match committed {
                Ok(g) => {
                    for (reply, result) in replies.drain(..) {
                        let _ = reply.tx.send(Ok((g, result)));
                    }
                }
                Err(e) => {
                    for (reply, _) in replies.drain(..) {
                        let _ = reply
                            .tx
                            .send(Err(unknown(io::Error::new(e.kind(), e.to_string()))));
                    }
                    return Err(unknown(e));
                }
            }
        }
        Ok(())
    }
}

/// Commands for an ordered, server-defined inclusive range read and one upsert.
pub struct CowRangeUpdates<K, A, R>(CowUpdates<K, (K, K, A), R>);

impl<K, A, R> Clone for CowRangeUpdates<K, A, R> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

/// Single consumer of [CowRangeUpdates]. Run separately from producers.
pub struct CowRangeUpdateInbox<K, A, R>(CowUpdateInbox<K, (K, K, A), R>);

impl<K, A, R> CowRangeUpdateInbox<K, A, R> {
    /// Select gathering separately from range materialization and folding.
    pub fn with_gathering(self, policy: UpdateGathering) -> Self {
        Self(self.0.with_gathering(policy))
    }
}

impl<K: Ord, A, R> CowRangeUpdates<K, A, R> {
    /// Bound queued commands, not the memory used by each interval.
    pub fn channel(capacity: usize) -> (Self, CowRangeUpdateInbox<K, A, R>) {
        let (tx, rx) = CowUpdates::channel(capacity);
        (Self(tx), CowRangeUpdateInbox(rx))
    }

    /// Wait for local publication and the result at this position in the group.
    /// A missing target may be inserted. Invalid bounds are rejected locally.
    /// On SaveOutcomeUnknown reconcile before retrying.
    pub fn apply(&self, lo: K, hi: K, target: K, arg: A) -> io::Result<(u64, R)> {
        if target < lo || target > hi {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "target outside inclusive range",
            ));
        }
        self.0.apply(target, (lo, hi, arg))
    }
}

/// Pure, ordered left fold for a range command. Steps run in ascending key
/// order, including earlier commands in the group. No algebraic laws required.
/// Keep the accumulator bounded for scans larger than memory.
pub trait RangeFold<K, V, A> {
    type Acc;
    type Reply;
    fn seed(&self, target: &K, arg: &A) -> Self::Acc;
    fn step(&self, acc: &mut Self::Acc, key: &K, value: &V);
    /// Produce the value to upsert and the command's response, even for an empty interval.
    fn finish(&self, target: &K, acc: Self::Acc, arg: A) -> (V, Self::Reply);
}

/// A range aggregate with an exact single-key replacement law. Starting
/// from empty, adding all rows must be independent of their order. Removing
/// an existing contribution and adding the replacement must equal a rescan.
/// Contributions must respect key equality under Ord. Use RangeFold instead
/// for order-sensitive computations or when these laws do not hold.
pub trait IntervalSummary<K, V, A> {
    type Summary;
    type Reply;
    fn empty(&self) -> Self::Summary;
    fn add(&self, sum: &mut Self::Summary, key: &K, value: &V);
    fn remove(&self, sum: &mut Self::Summary, key: &K, value: &V);
    /// Return the new target value and reply from the pre-update summary.
    /// All methods must be pure with respect to the database and caller.
    fn finish(&self, target: &K, old: Option<&V>, sum: &Self::Summary, arg: A) -> (V, Self::Reply);
}

/// How to evaluate an IntervalSummary in a publication.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SummaryStrategy {
    Rescan,
    Incremental,
}

/// Local staging-time planner. A group always starts without cached data.
/// Adaptive planners compare group mean staging costs per command
/// using the latest observations or rolling windows. Timing excludes queueing, publication and acknowledgement.
pub struct SummaryPlanner {
    read_ahead: usize,
    probe: Option<NonZeroUsize>,
    controller: crate::adaptive::Controller<SummaryStrategy>,
    costs: [Option<u64>; 2],
    groups: [u64; 2],
    since_probe: usize,
    sliding: bool,
    samples: Option<NonZeroUsize>,
    history: [std::collections::VecDeque<u64>; 2],
}
impl SummaryPlanner {
    /// Permit incremental plans to reuse the intersection of consecutive
    /// Requires remove alone to yield the summary of the remaining rows.
    /// ranges within a publication. Best when the changed edges are small.
    pub fn with_sliding(mut self) -> Self {
        self.sliding = true;
        self
    }
    pub fn fixed(read_ahead: usize, strategy: SummaryStrategy) -> Self {
        let mut controller = crate::adaptive::Controller::new(strategy);
        controller.set_objective(crate::Objective::Latency);
        Self {
            read_ahead,
            probe: None,
            controller,
            costs: [None, None],
            groups: [0, 0],
            since_probe: 0,
            sliding: false,
            samples: None,
            history: Default::default(),
        }
    }
    /// Sample both strategies, then probe the alternative every supplied
    /// number of groups. Probes do not force a controller switch.
    pub fn adaptive(read_ahead: usize, probe_every: NonZeroUsize) -> Self {
        Self {
            probe: Some(probe_every),
            ..Self::fixed(read_ahead, SummaryStrategy::Rescan)
        }
    }
    /// Sample both paths until each has a full window. Prefer the incumbent
    /// when their empirical middle halves overlap. With BeforeStaging, skip
    /// maintenance when no adjacent intervals match; these groups do not
    /// train the comparison. The sample count bounds history per path.
    pub fn stable(read_ahead: usize, probe_every: NonZeroUsize, samples: NonZeroUsize) -> Self {
        Self {
            samples: Some(samples),
            ..Self::adaptive(read_ahead, probe_every)
        }
    }

    fn observe(&mut self, plan: SummaryStrategy, cost: u64, first: bool) {
        self.costs[plan as usize] = Some(cost);
        if let Some(cap) = self.samples {
            let h = &mut self.history[plan as usize];
            if !first {
                h.pop_back();
            }
            if h.len() == cap.get() {
                h.pop_front();
            }
            h.push_back(cost);
        }
    }

    fn middle_half(h: &std::collections::VecDeque<u64>) -> (u64, u64) {
        let mut sorted: Vec<_> = h.iter().copied().collect();
        sorted.sort_unstable();
        let end = sorted.len() - 1;
        (sorted[end / 4], sorted[end - end / 4])
    }

    pub fn groups(&self, strategy: SummaryStrategy) -> u64 {
        self.groups[strategy as usize]
    }
    pub fn switches(&self) -> u64 {
        self.controller.switches()
    }
    fn choose(&mut self) -> SummaryStrategy {
        use SummaryStrategy::*;
        let Some(probe) = self.probe else {
            return self.controller.active();
        };
        let [Some(scan), Some(delta)] = self.costs else {
            return if self.costs[0].is_some() {
                Incremental
            } else {
                Rescan
            };
        };
        let (scan, delta) = if let Some(n) = self.samples {
            let [a, b] = &self.history;
            if a.len().min(b.len()) < n.get() {
                return if a.len() <= b.len() {
                    Rescan
                } else {
                    Incremental
                };
            }
            let (al, ah) = Self::middle_half(a);
            let (bl, bh) = Self::middle_half(b);
            if ah < bl {
                (ah, bl)
            } else if bh < al {
                (al, bh)
            } else {
                (0, 0)
            }
        } else {
            (scan, delta)
        };
        let cost = |latency_units| crate::CostEstimate {
            latency_units,
            ..Default::default()
        };
        self.controller
            .step_costs((Rescan, cost(scan)), [(Incremental, cost(delta))], |_| {
                Ok::<_, std::convert::Infallible>(())
            })
            .unwrap();
        self.since_probe += 1;
        let plan = self.controller.active();
        if self.since_probe >= probe.get() {
            self.since_probe = 0;
            if plan == Rescan { Incremental } else { Rescan }
        } else {
            plan
        }
    }
}

struct SummaryGroup<K, S> {
    plan: SummaryStrategy,
    cache: Option<(K, K, S)>,
    elapsed: u128,
    commands: u128,
    observe: bool,
}

impl<K: Clone + Ord + Serialize + DeserializeOwned, A, R> CowRangeUpdateInbox<K, A, R> {
    /// Reuse only the immediately preceding inclusive interval, within one
    /// publication. A different interval always scans the current overlay.
    /// The same sync and error rules as serve apply, including PCDELTA2
    /// reader compatibility when inline history is enabled.
    pub fn serve_summary<
        V: Clone + Serialize + DeserializeOwned,
        F: SnapshotFormat,
        S: IntervalSummary<K, V, A, Reply = R>,
    >(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        inline: impl Into<crate::HistoryPlacement>,
        read_ahead_bytes: usize,
        summary: S,
    ) -> io::Result<()> {
        self.serve_planned_summary(
            tree,
            limit,
            window,
            inline,
            &mut SummaryPlanner::fixed(read_ahead_bytes, SummaryStrategy::Incremental),
            summary,
        )
    }

    /// Choose a fixed or adaptive strategy independently of group formation.
    /// Measurements affect future plans only. Group counters include attempts.
    pub fn serve_planned_summary<
        V: Clone + Serialize + DeserializeOwned,
        F: SnapshotFormat,
        S: IntervalSummary<K, V, A, Reply = R>,
    >(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        inline: impl Into<crate::HistoryPlacement>,
        planner: &mut SummaryPlanner,
        summary: S,
    ) -> io::Result<()> {
        self.0.serve_state(
            tree,
            limit,
            window,
            inline,
            |group: &mut Option<SummaryGroup<K, S::Summary>>, batch, key, (lo, hi, arg), ready| {
                let state = group.get_or_insert_with(|| {
                    let reusable = planner.samples.is_none()
                        || ready.is_none_or(|rest| {
                            let mut previous = (&lo, &hi);
                            rest.iter().any(|(_, (a, b, _), _)| {
                                let hit = previous == (a, b)
                                    || (planner.sliding && previous.0 <= b && a <= previous.1);
                                previous = (a, b);
                                hit
                            })
                        });
                    let plan = if reusable {
                        planner.choose()
                    } else {
                        SummaryStrategy::Rescan
                    };
                    let count = &mut planner.groups[plan as usize];
                    *count = count.saturating_add(1);
                    SummaryGroup {
                        plan,
                        cache: None,
                        elapsed: 0,
                        commands: 0,
                        observe: reusable,
                    }
                });
                let started = planner
                    .probe
                    .filter(|_| state.observe)
                    .map(|_| Instant::now());
                let (mut sum, old) = match state.cache.take() {
                    Some((a, b, s)) if a == lo && b == hi => (s, batch.get(key)?),
                    Some((a, b, mut s)) if planner.sliding && a <= hi && lo <= b => {
                        // Remove both old fringes before extending the intersection.
                        // Closed scans skip the shared endpoint, even for sparse keys.
                        for (start, end, skip) in [(&a, &lo, &lo), (&hi, &b, &hi)] {
                            if start < end {
                                batch.try_visit_range_with_window(
                                    start,
                                    end,
                                    planner.read_ahead,
                                    |k, v| {
                                        if &k != skip {
                                            summary.remove(&mut s, &k, &v);
                                        }
                                        Ok(())
                                    },
                                )?;
                            }
                        }
                        for (start, end, skip) in [(&lo, &a, &a), (&b, &hi, &b)] {
                            if start < end {
                                batch.try_visit_range_with_window(
                                    start,
                                    end,
                                    planner.read_ahead,
                                    |k, v| {
                                        if &k != skip {
                                            summary.add(&mut s, &k, &v);
                                        }
                                        Ok(())
                                    },
                                )?;
                            }
                        }
                        (s, batch.get(key)?)
                    }
                    _ => {
                        let mut s = summary.empty();
                        let mut old = None;
                        batch.try_visit_range_with_window(
                            &lo,
                            &hi,
                            planner.read_ahead,
                            |k, v| {
                                summary.add(&mut s, &k, &v);
                                if old.is_none() && &k == key {
                                    old = Some(v);
                                }
                                Ok(())
                            },
                        )?;
                        (s, old)
                    }
                };
                let (value, result) = summary.finish(key, old.as_ref(), &sum, arg);
                if state.plan == SummaryStrategy::Incremental {
                    if let Some(v) = old.as_ref() {
                        summary.remove(&mut sum, key, v);
                    }
                    summary.add(&mut sum, key, &value);
                    state.cache = Some((lo, hi, sum));
                }
                if let Some(start) = started {
                    state.elapsed += start.elapsed().as_nanos();
                    state.commands += 1;
                    planner.observe(
                        state.plan,
                        (state.elapsed / state.commands)
                            .try_into()
                            .unwrap_or(u64::MAX),
                        state.commands == 1,
                    );
                }
                Ok((value, result))
            },
        )
    }

    /// As serve, streaming the interval through a fresh accumulator per command.
    /// Choose read-ahead bytes explicitly (zero disables read-ahead). The
    /// accumulator is discarded on scan failure. Use side-effect-free folds.
    /// Set inline only if all readers support PCDELTA2.
    pub fn serve_fold<V: Clone + Serialize + DeserializeOwned, F: SnapshotFormat>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        inline: impl Into<crate::HistoryPlacement>,
        read_ahead_bytes: usize,
        fold: impl RangeFold<K, V, A, Reply = R>,
    ) -> io::Result<()> {
        self.0
            .serve_core(tree, limit, window, inline, |batch, key, (lo, hi, arg)| {
                let mut acc = fold.seed(key, &arg);
                batch.try_visit_range_with_window(&lo, &hi, read_ahead_bytes, |k, v| {
                    fold.step(&mut acc, &k, &v);
                    Ok(())
                })?;
                Ok(fold.finish(key, acc, arg))
            })
    }

    /// Invoke a pure, total transform with the target, ordered rows including
    /// preceding edits, and the argument. Return the new target value and reply.
    /// Intervals are materialized: callers should bound their size. Only the
    /// final state is published. Errors stop the consumer. Enable inline
    /// history only after upgrading all readers to PCDELTA2.
    pub fn serve<V: Clone + Serialize + DeserializeOwned, F: SnapshotFormat>(
        self,
        tree: &mut DurableBPlusTree<K, V, F>,
        limit: NonZeroUsize,
        window: Duration,
        inline: impl Into<crate::HistoryPlacement>,
        transform: impl Fn(&K, Vec<(K, V)>, A) -> (V, R),
    ) -> io::Result<()> {
        self.0
            .serve_core(tree, limit, window, inline, |batch, key, (lo, hi, arg)| {
                Ok(transform(key, batch.range(&lo, &hi)?, arg))
            })
    }
}

#[cfg(target_os = "linux")]
pub use redo_updates::{RedoUpdateInbox, RedoUpdates};

#[cfg(target_os = "linux")]
mod redo_updates {
    use super::*;
    use crate::{CachePolicy, PipelinedRedo, RedoTree};
    use std::collections::BTreeMap;

    type Command<K, A, R> = (K, A, Reply<R>);

    /// Ordered, independent read-modify-write operations on one local redo log.
    /// An interrupted group may recover any complete prefix, including duplicate keys.
    pub struct RedoUpdates<K, A, R>(SyncSender<Command<K, A, R>>);

    impl<K, A, R> Clone for RedoUpdates<K, A, R> {
        fn clone(&self) -> Self {
            Self(self.0.clone())
        }
    }

    /// Single local consumer for [RedoUpdates].
    pub struct RedoUpdateInbox<K, A, R>(Receiver<Command<K, A, R>>);

    impl<K, A, R> RedoUpdates<K, A, R> {
        /// Bounded queue. Run the consumer separately.
        pub fn channel(capacity: usize) -> (Self, RedoUpdateInbox<K, A, R>) {
            let (tx, rx) = mpsc::sync_channel(capacity);
            (Self(tx), RedoUpdateInbox(rx))
        }

        /// Wait for a locally durable reply. BrokenPipe means not submitted.
        /// Reconcile SaveOutcomeUnknown before retrying. No replica acknowledgement.
        pub fn apply(&self, key: K, arg: A) -> io::Result<R> {
            let (tx, rx) = mpsc::channel();
            self.0
                .send((
                    key,
                    arg,
                    Reply {
                        tx,
                        attempted: false,
                    },
                ))
                .map_err(|_| stopped())?;
            rx.recv()
                .unwrap_or_else(|_| Err(unknown(io::Error::other("lost redo acknowledgement"))))
        }
    }

    trait Backend<K, V> {
        fn current(&mut self, policy: CachePolicy, key: &K) -> io::Result<Option<V>>;
        fn append(&mut self, rows: Vec<(K, V)>) -> io::Result<()>;
    }

    impl<
        K: Clone + Ord + Serialize + DeserializeOwned,
        V: Clone + Serialize + DeserializeOwned,
        F: SnapshotFormat,
    > Backend<K, V> for RedoTree<K, V, F>
    {
        fn current(&mut self, policy: CachePolicy, key: &K) -> io::Result<Option<V>> {
            self.lookup_reused(policy)?(key)
        }
        fn append(&mut self, rows: Vec<(K, V)>) -> io::Result<()> {
            self.put_group(rows)
        }
    }

    impl<
        K: Clone + Ord + Serialize + DeserializeOwned + Send + 'static,
        V: Clone + Serialize + DeserializeOwned + Send + 'static,
        F: SnapshotFormat + Send + 'static,
    > Backend<K, V> for PipelinedRedo<K, V, F>
    {
        fn current(&mut self, policy: CachePolicy, key: &K) -> io::Result<Option<V>> {
            self.update_value(policy, key)
        }
        fn append(&mut self, rows: Vec<(K, V)>) -> io::Result<()> {
            self.put_group(rows)
        }
    }

    impl<K: Clone + Ord + Serialize + DeserializeOwned, A, R> RedoUpdateInbox<K, A, R> {
        /// Apply a pure, total transformation in receive order. The group must
        /// fit one fresh log segment. Stop on any failure. Return the number
        /// of successful groups (saturating), without a final checkpoint.
        pub fn serve<V: Clone + Serialize + DeserializeOwned, F: SnapshotFormat>(
            self,
            tree: &mut RedoTree<K, V, F>,
            limit: NonZeroUsize,
            window: Duration,
            policy: CachePolicy,
            transform: impl Fn(Option<V>, A) -> (V, R),
        ) -> io::Result<u64> {
            self.process(tree, limit, window, policy, transform)
        }

        /// Same ordered local log acknowledgement as serve, overlapping the
        /// previous checkpoint. Call checkpoint after serving to join the worker
        /// and surface publication errors. Frozen views bypass the cache.
        pub fn serve_pipelined<
            V: Clone + Serialize + DeserializeOwned + Send + 'static,
            F: SnapshotFormat + Send + 'static,
        >(
            self,
            tree: &mut PipelinedRedo<K, V, F>,
            limit: NonZeroUsize,
            window: Duration,
            policy: CachePolicy,
            transform: impl Fn(Option<V>, A) -> (V, R),
        ) -> io::Result<u64>
        where
            K: Send + 'static,
        {
            self.process(tree, limit, window, policy, transform)
        }

        fn process<V: Clone>(
            self,
            tree: &mut impl Backend<K, V>,
            limit: NonZeroUsize,
            window: Duration,
            policy: CachePolicy,
            transform: impl Fn(Option<V>, A) -> (V, R),
        ) -> io::Result<u64> {
            let mut groups = 0u64;
            let mut replies = Vec::new();
            while let Ok(first) = self.0.recv() {
                let start = Instant::now();
                let mut rows: Vec<(K, V)> = Vec::new();
                {
                    let mut latest = BTreeMap::<K, usize>::new();
                    let mut current = first;
                    loop {
                        let (key, arg, reply) = current;
                        let old = match latest.get(&key) {
                            Some(&i) => Some(rows[i].1.clone()),
                            None => tree.current(policy, &key)?,
                        };
                        let (value, result) = transform(old, arg);
                        latest.insert(key.clone(), rows.len());
                        rows.push((key, value));
                        replies.push((reply, result));
                        if rows.len() == limit.get() {
                            break;
                        }
                        let Some(next) = next_request(&self.0, start, window) else {
                            break;
                        };
                        current = next;
                    }
                }
                for (r, _) in &mut replies {
                    r.attempted = true;
                }
                // Preserve every intermediate value for prefix recovery.
                if let Err(e) = tree.append(rows) {
                    for (reply, _) in replies.drain(..) {
                        let _ = reply
                            .tx
                            .send(Err(unknown(io::Error::new(e.kind(), e.to_string()))));
                    }
                    return Err(unknown(e));
                }
                groups = groups.saturating_add(1);
                for (reply, result) in replies.drain(..) {
                    let _ = reply.tx.send(Ok(result));
                }
            }
            Ok(groups)
        }
    }
    #[cfg(all(test, feature = "postcard"))]
    mod tests {
        use super::*;
        type Tree = RedoTree<u64, u64, crate::Postcard>;
        fn queue(tx: &RedoUpdates<u64, u64, u64>, key: u64) -> Receiver<io::Result<u64>> {
            let (sender, rx) = mpsc::channel();
            tx.0.send((
                key,
                1,
                Reply {
                    tx: sender,
                    attempted: false,
                },
            ))
            .unwrap();
            rx
        }
        fn increment(old: Option<u64>, delta: u64) -> (u64, u64) {
            let n = old.unwrap_or_default() + delta;
            (n, n)
        }
        #[test]
        fn pipeline_reads_active_frozen_and_base_across_rotations() -> io::Result<()> {
            crate::durable_bplus_tree::redo::isolated_test(
                "durable_bplus_tree::session::group::redo_updates::tests::pipeline_reads_active_frozen_and_base_across_rotations",
                check_pipeline_reads_active_frozen_and_base_across_rotations,
            )
        }
        fn check_pipeline_reads_active_frozen_and_base_across_rotations() -> io::Result<()> {
            let dir = tempfile::tempdir()?;
            let open = || {
                PipelinedRedo::<u64, u64, crate::Postcard>::open(
                    dir.path(),
                    17,
                    crate::RedoLimits {
                        keys: 1,
                        bytes: 4096,
                    },
                )
            };
            let mut db = open()?.with_preparation();
            db.load_sorted([(1, 10), (2, 20), (3, 30)])?;
            let (tx, inbox) = RedoUpdates::channel(7);
            let replies = [1, 2, 2, 1, 3, 1, 2].map(|k| queue(&tx, k));
            drop(tx);
            assert_eq!(
                inbox.serve_pipelined(
                    &mut db,
                    1.try_into().unwrap(),
                    Duration::ZERO,
                    CachePolicy::Disabled,
                    increment
                )?,
                7
            );
            for (rx, val) in replies.into_iter().zip([11, 21, 22, 12, 31, 13, 23]) {
                assert_eq!(rx.recv().unwrap()?, val);
            }
            drop(db);
            let mut db = open()?;
            let mut get = db.lookup(CachePolicy::Disabled)?;
            for (k, v) in [(1, 13), (2, 23), (3, 31)] {
                assert_eq!(get(&k)?, Some(v));
            }
            Ok(())
        }

        #[test]
        fn repeated_updates_survive_rotation() -> io::Result<()> {
            crate::durable_bplus_tree::redo::isolated_test(
                "durable_bplus_tree::session::group::redo_updates::tests::repeated_updates_survive_rotation",
                check_repeated_updates_survive_rotation,
            )
        }
        fn check_repeated_updates_survive_rotation() -> io::Result<()> {
            let dir = tempfile::tempdir()?;
            let open = || {
                Tree::open_bounded(
                    dir.path(),
                    17,
                    crate::RedoLimits {
                        keys: 2,
                        bytes: 4096,
                    },
                )
            };
            let mut db = open()?;
            db.put(9, 11)?;
            db.put(1, 20)?;
            let (tx, inbox) = RedoUpdates::channel(4);
            let replies = [1, 2, 1, 1].map(|k| queue(&tx, k));
            drop(tx);
            assert_eq!(
                inbox.serve(
                    &mut db,
                    3.try_into().unwrap(),
                    Duration::ZERO,
                    CachePolicy::Disabled,
                    increment
                )?,
                2
            );
            for (rx, want) in replies.into_iter().zip([21, 1, 22, 23]) {
                assert_eq!(rx.recv().unwrap()?, want);
            }
            drop(db);
            let db = open()?;
            let mut get = db.lookup(CachePolicy::Disabled)?;
            for (key, value) in [(9, 11), (1, 23), (2, 1)] {
                assert_eq!(get(&key)?, Some(value));
            }
            Ok(())
        }

        #[test]
        fn failed_log_write_stops_and_marks_only_attempted_commands_unknown() -> io::Result<()> {
            crate::durable_bplus_tree::redo::isolated_test(
                "durable_bplus_tree::session::group::redo_updates::tests::failed_log_write_stops_and_marks_only_attempted_commands_unknown",
                check_failed_log_write_stops_and_marks_only_attempted_commands_unknown,
            )
        }
        fn check_failed_log_write_stops_and_marks_only_attempted_commands_unknown() -> io::Result<()>
        {
            let dir = tempfile::tempdir()?;
            let mut db = Tree::open(dir.path(), 17)?;
            db.put(1, 41)?;
            let _guard =
                db.replace_log_for_test(std::fs::File::options().write(true).open("/dev/full")?);
            let (tx, inbox) = RedoUpdates::channel(3);
            let [a, b, c] = [1, 1, 2].map(|k| queue(&tx, k));
            let error = inbox
                .serve(
                    &mut db,
                    2.try_into().unwrap(),
                    Duration::ZERO,
                    CachePolicy::Disabled,
                    increment,
                )
                .unwrap_err();
            assert!(error.get_ref().unwrap().is::<SaveOutcomeUnknown>());
            for rx in [a, b] {
                assert!(
                    rx.recv()
                        .unwrap()
                        .unwrap_err()
                        .get_ref()
                        .unwrap()
                        .is::<SaveOutcomeUnknown>()
                );
            }
            assert_eq!(
                c.recv().unwrap().unwrap_err().kind(),
                io::ErrorKind::BrokenPipe
            );
            assert_eq!(
                tx.apply(1, 1).unwrap_err().kind(),
                io::ErrorKind::BrokenPipe
            );
            assert!(db.pending_usage().is_err());
            drop(db);
            drop(_guard);
            let db = Tree::open(dir.path(), 17)?;
            assert_eq!(db.lookup(CachePolicy::Disabled)?(&1)?, Some(41));
            Ok(())
        }

        #[test]
        fn rejected_group_stops_before_next_request() -> io::Result<()> {
            let dir = tempfile::tempdir()?;
            let mut db = Tree::open_bounded(
                dir.path(),
                17,
                crate::RedoLimits {
                    keys: 1,
                    bytes: 4096,
                },
            )?;
            let (tx, inbox) = RedoUpdates::channel(3);
            let [a, b, c] = [1, 2, 3].map(|k| queue(&tx, k));
            drop(tx);
            assert!(
                inbox
                    .serve(
                        &mut db,
                        2.try_into().unwrap(),
                        Duration::ZERO,
                        CachePolicy::Disabled,
                        increment
                    )
                    .is_err()
            );
            for rx in [a, b] {
                assert!(
                    rx.recv()
                        .unwrap()
                        .unwrap_err()
                        .get_ref()
                        .unwrap()
                        .is::<SaveOutcomeUnknown>()
                );
            }
            assert_eq!(
                c.recv().unwrap().unwrap_err().kind(),
                io::ErrorKind::BrokenPipe
            );
            assert_eq!(db.pending_usage()?, (0, 0));
            Ok(())
        }
    }
}

#[cfg(all(test, feature = "postcard"))]
mod tests {
    use super::*;
    use crate::Postcard;
    type Tree = DurableBPlusTree<u64, u64, Postcard>;

    fn queued(tx: &CowPuts<u64, u64>, k: u64, v: u64) -> Receiver<io::Result<u64>> {
        let (reply, rx) = mpsc::channel();
        tx.0.send((
            k,
            v,
            Reply {
                tx: reply,
                attempted: false,
            },
        ))
        .unwrap();
        rx
    }

    #[test]
    fn duplicate_starts_next_generation_and_close_drains_tail() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        let (tx, rx) = CowPuts::channel(8);
        let replies = [3, 1, 3, 2, 4, 5]
            .into_iter()
            .enumerate()
            .map(|(i, k)| queued(&tx, k, i as u64))
            .collect::<Vec<_>>();
        drop(tx);
        rx.serve(&mut tree, 3.try_into().unwrap(), Duration::from_secs(1))?;
        let ids = replies
            .into_iter()
            .map(|r| r.recv().unwrap())
            .collect::<io::Result<Vec<_>>>()?;
        assert_eq!(ids, [1, 1, 2, 2, 2, 3]);
        drop(tree);
        assert_eq!(
            Tree::open(dir.path(), 1)?.range(&0, &9)?,
            [(1, 1), (2, 3), (3, 2), (4, 4), (5, 5)]
        );
        Ok(())
    }

    #[test]
    fn failed_group_stops_before_duplicate_and_queued_tail() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        let (tx, rx) = CowPuts::channel(8);
        let first = queued(&tx, 1, 1);
        let second = queued(&tx, 2, 2);
        let duplicate = queued(&tx, 1, 3);
        let tail = queued(&tx, 4, 4);
        let mut other = Tree::open(dir.path(), 1)?;
        other.load_sorted(0, [(9, 9)])?;
        let e = rx
            .serve(&mut tree, 8.try_into().unwrap(), Duration::ZERO)
            .unwrap_err();
        assert!(e.get_ref().unwrap().is::<SaveOutcomeUnknown>());
        for r in [first, second] {
            assert!(
                r.recv()
                    .unwrap()
                    .unwrap_err()
                    .get_ref()
                    .unwrap()
                    .is::<SaveOutcomeUnknown>()
            );
        }
        for r in [duplicate, tail] {
            assert_eq!(
                r.recv().unwrap().unwrap_err().kind(),
                io::ErrorKind::BrokenPipe
            );
        }
        assert_eq!(tx.put(6, 6).unwrap_err().kind(), io::ErrorKind::BrokenPipe);
        assert_eq!(Tree::open(dir.path(), 1)?.range(&0, &9)?, [(9, 9)]);
        Ok(())
    }

    #[test]
    fn summary_hits_only_consecutive_intervals_in_this_publication() -> io::Result<()> {
        use std::cell::Cell;
        struct Sum<'a>(&'a Cell<usize>);
        impl IntervalSummary<u64, u64, u64> for Sum<'_> {
            type Summary = u64;
            type Reply = (u64, Option<u64>);
            fn empty(&self) -> u64 {
                self.0.set(self.0.get() + 1);
                0
            }
            fn add(&self, s: &mut u64, k: &u64, v: &u64) {
                *s = s.wrapping_add(k.wrapping_mul(*v));
            }
            fn remove(&self, s: &mut u64, k: &u64, v: &u64) {
                *s = s.wrapping_sub(k.wrapping_mul(*v));
            }
            fn finish(
                &self,
                _: &u64,
                old: Option<&u64>,
                sum: &u64,
                arg: u64,
            ) -> (u64, Self::Reply) {
                (arg, (*sum, old.copied()))
            }
        }
        for mode in 0..5 {
            for limit in [1usize, 2, 7] {
                for policy in [
                    UpdateGathering::BeforeStaging,
                    UpdateGathering::DuringStaging,
                ] {
                    let dir = tempfile::tempdir()?;
                    let mut db = Tree::open(dir.path(), 1)?;
                    db.load_sorted(0, [(1, 10), (5, 50)])?;
                    let mut reader = Tree::open(dir.path(), 1)?;
                    let mut pin = reader.begin_transaction(
                        crate::ConcurrencyControl::VersionHistory,
                        crate::CachePolicy::Disabled,
                    )?;
                    assert!(pin.range(&2, &4)?.is_empty());
                    let mut oracle = std::collections::BTreeMap::from([(1u64, 10u64), (5, 50)]);
                    let commands = [
                        (2, 4, 2, 9),
                        (2, 4, 2, u64::MAX),
                        (2, 4, 4, 8),
                        (1, 4, 1, 1),
                        (2, 4, 2, 3),
                        (2, 5, 5, 2),
                        (2, 5, 3, 8),
                        (1, 6, 6, 7),
                        (3, 4, 3, 4),
                        (4, 6, 6, 2),
                        (1, 2, 1, 5),
                        (2, 2, 2, 7),
                    ];
                    let (tx, rx) =
                        CowRangeUpdates::<u64, u64, (u64, Option<u64>)>::channel(commands.len());
                    let mut replies = Vec::new();
                    for (lo, hi, key, arg) in commands {
                        let sum = oracle
                            .range(lo..=hi)
                            .fold(0u64, |s, (k, v)| s.wrapping_add(k.wrapping_mul(*v)));
                        let old = oracle.insert(key, arg);
                        let (sender, r) = mpsc::channel();
                        tx.0.0
                            .send((
                                key,
                                (lo, hi, arg),
                                Reply {
                                    tx: sender,
                                    attempted: false,
                                },
                            ))
                            .unwrap();
                        replies.push((r, (sum, old)));
                    }
                    drop(tx);
                    let scans = Cell::new(0);
                    let inbox = rx.with_gathering(policy);
                    let cap = limit.try_into().unwrap();
                    let inline = Some(4096.try_into().unwrap());
                    if mode == 0 {
                        inbox.serve_summary(
                            &mut db,
                            cap,
                            Duration::ZERO,
                            inline,
                            0,
                            Sum(&scans),
                        )?;
                    } else {
                        let mut planner = if mode == 4 {
                            SummaryPlanner::fixed(0, SummaryStrategy::Incremental).with_sliding()
                        } else if mode == 1 {
                            SummaryPlanner::fixed(0, SummaryStrategy::Rescan)
                        } else if mode == 3 {
                            SummaryPlanner::stable(0, 2.try_into().unwrap(), 1.try_into().unwrap())
                        } else {
                            SummaryPlanner::adaptive(0, 2.try_into().unwrap())
                        };
                        inbox.serve_planned_summary(
                            &mut db,
                            cap,
                            Duration::ZERO,
                            inline,
                            &mut planner,
                            Sum(&scans),
                        )?;
                        assert_eq!(
                            planner.groups(SummaryStrategy::Rescan)
                                + planner.groups(SummaryStrategy::Incremental),
                            commands.len().div_ceil(limit) as u64
                        );
                    }
                    let expected = commands
                        .chunks(limit)
                        .map(|chunk| {
                            1 + chunk
                                .windows(2)
                                .filter(|p| p[0].0 != p[1].0 || p[0].1 != p[1].1)
                                .count()
                        })
                        .sum::<usize>();
                    match mode {
                        4 => assert_eq!(
                            scans.get(),
                            commands
                                .chunks(limit)
                                .map(|c| 1 + c
                                    .windows(2)
                                    .filter(|w| w[0].1 < w[1].0 || w[1].1 < w[0].0)
                                    .count())
                                .sum::<usize>()
                        ),
                        0 => assert_eq!(scans.get(), expected),
                        1 => assert_eq!(scans.get(), commands.len()),
                        _ => assert!((expected..=commands.len()).contains(&scans.get())),
                    }
                    for (i, (r, expected)) in replies.into_iter().enumerate() {
                        assert_eq!(r.recv().unwrap()?, (2 + (i / limit) as u64, expected));
                    }
                    assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
                    assert_eq!(
                        Tree::open(dir.path(), 1)?.range(&0, &6)?,
                        oracle.into_iter().collect::<Vec<_>>()
                    );
                }
            }
        }
        Ok(())
    }

    #[test]
    fn stable_summary_ignores_outliers_then_adopts_separated_costs() {
        use SummaryStrategy::*;
        let mut p = SummaryPlanner::stable(0, 32.try_into().unwrap(), 5.try_into().unwrap());
        for _ in 0..5 {
            for strategy in [Rescan, Incremental] {
                assert_eq!(p.choose(), strategy);
                p.observe(strategy, 999, true);
                p.observe(strategy, 10, false);
            }
        }
        p.observe(Incremental, 1, true);
        for _ in 0..3 {
            assert_eq!(p.choose(), Rescan);
        }
        assert_eq!(p.switches(), 0);
        for _ in 0..5 {
            p.observe(Incremental, 2, true);
        }
        assert_eq!(p.choose(), Rescan);
        assert_eq!(p.choose(), Incremental);
        assert_eq!(p.switches(), 1);
        assert_eq!(p.history[1].len(), 5);
        assert_eq!(SummaryPlanner::middle_half(&p.history[0]), (10, 10));
    }

    #[test]
    fn summary_controller_probes_and_reverses_after_cost_change() {
        use SummaryStrategy::*;
        let mut planner = SummaryPlanner::adaptive(0, 4.try_into().unwrap());
        assert_eq!(planner.choose(), Rescan);
        planner.costs = [Some(100), None];
        assert_eq!(planner.choose(), Incremental);
        planner.costs[1] = Some(10);
        assert_eq!(planner.choose(), Rescan);
        assert_eq!(planner.choose(), Incremental);
        assert_eq!(planner.choose(), Incremental);
        assert_eq!(planner.choose(), Rescan);
        assert_eq!(planner.switches(), 1);
        planner.costs = [Some(1), Some(100)];
        assert_eq!(planner.choose(), Incremental);
        assert_eq!(planner.choose(), Rescan);
        assert_eq!(planner.switches(), 2);
    }

    struct Digits;
    impl RangeFold<u64, u64, u64> for Digits {
        type Acc = u64;
        type Reply = u64;
        fn seed(&self, _: &u64, _: &u64) -> u64 {
            0
        }
        fn step(&self, a: &mut u64, _: &u64, v: &u64) {
            *a = *a * 10 + v;
        }
        fn finish(&self, _: &u64, a: u64, d: u64) -> (u64, u64) {
            (d, a)
        }
    }

    #[test]
    fn range_fold_restarts_accumulator_and_observes_staged_order() -> io::Result<()> {
        for window in [0, 1, 4096] {
            for inline in [None, Some(4096.try_into().unwrap())] {
                let dir = tempfile::tempdir()?;
                let mut db = Tree::open(dir.path(), 1)?;
                db.load_sorted(0, [(1, 1), (3, 3)])?;
                let mut reader = Tree::open(dir.path(), 1)?;
                let mut pin = reader.begin_transaction(
                    crate::ConcurrencyControl::VersionHistory,
                    crate::CachePolicy::Disabled,
                )?;
                assert!(pin.range(&2, &2)?.is_empty());
                let (tx, rx) = CowRangeUpdates::<u64, u64, u64>::channel(3);
                let mut replies = Vec::new();
                for (key, lo, hi, d) in [(2, 2, 2, 2), (1, 1, 3, 4), (2, 1, 3, 5)] {
                    let (sender, r) = mpsc::channel();
                    tx.0.0
                        .send((
                            key,
                            (lo, hi, d),
                            Reply {
                                tx: sender,
                                attempted: false,
                            },
                        ))
                        .unwrap();
                    replies.push(r);
                }
                drop(tx);
                rx.serve_fold(
                    &mut db,
                    3.try_into().unwrap(),
                    Duration::ZERO,
                    inline,
                    window,
                    Digits,
                )?;
                for (r, d) in replies.into_iter().zip([0, 123, 423]) {
                    assert_eq!(r.recv().unwrap()?, (2, d));
                }
                assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
                assert_eq!(
                    Tree::open(dir.path(), 1)?.range(&1, &3)?,
                    [(1, 4), (2, 5), (3, 3)]
                );
            }
        }
        Ok(())
    }

    #[test]
    fn range_fold_aborts_unpublished_group_on_panic() -> io::Result<()> {
        struct Abort;
        impl RangeFold<u64, u64, ()> for Abort {
            type Acc = ();
            type Reply = ();
            fn seed(&self, _: &u64, (): &()) {}
            fn step(&self, (): &mut (), k: &u64, _: &u64) {
                assert_ne!(*k, 2);
            }
            fn finish(&self, _: &u64, (): (), (): ()) -> (u64, ()) {
                (5, ())
            }
        }
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        db.load_sorted(0, [(1, 1), (2, 2)])?;
        let (tx, rx) = CowRangeUpdates::<u64, (), ()>::channel(2);
        let mut replies = Vec::new();
        for key in [1, 2] {
            let (sender, r) = mpsc::channel();
            tx.0.0
                .send((
                    key,
                    (key, key, ()),
                    Reply {
                        tx: sender,
                        attempted: false,
                    },
                ))
                .unwrap();
            replies.push(r);
        }
        drop(tx);
        let worker = std::thread::spawn(move || {
            rx.serve_fold(
                &mut db,
                2.try_into().unwrap(),
                Duration::ZERO,
                None,
                0,
                Abort,
            )
        });
        assert!(worker.join().is_err());
        for r in replies {
            assert_eq!(
                r.recv().unwrap().unwrap_err().kind(),
                io::ErrorKind::BrokenPipe
            );
        }
        assert_eq!(Tree::open(dir.path(), 1)?.range(&1, &2)?, [(1, 1), (2, 2)]);
        Ok(())
    }

    #[test]
    fn ordered_range_sees_staged_inserts_and_replacements() -> io::Result<()> {
        for limit in [1usize, 3] {
            for inline in [None, Some(4096.try_into().unwrap())] {
                let dir = tempfile::tempdir()?;
                let mut db = Tree::open(dir.path(), 1)?;
                db.load_sorted(0, [(1, 10), (4, 40)])?;
                let mut reader = Tree::open(dir.path(), 1)?;
                let mut pin = reader.begin_transaction(
                    crate::ConcurrencyControl::VersionHistory,
                    crate::CachePolicy::Disabled,
                )?;
                assert!(pin.range(&2, &3)?.is_empty());
                let (tx, rx) = CowRangeUpdates::<u64, u64, u64>::channel(3);
                for (lo, hi, key) in [(3, 2, 2), (2, 3, 1), (2, 3, 4)] {
                    assert_eq!(
                        tx.apply(lo, hi, key, 0).unwrap_err().kind(),
                        io::ErrorKind::InvalidInput
                    );
                }
                let mut replies = Vec::new();
                for (key, lo, hi, d) in [(2, 2, 3, 5), (1, 1, 2, 1), (2, 1, 2, 2)] {
                    let (sender, r) = mpsc::channel();
                    tx.0.0
                        .send((
                            key,
                            (lo, hi, d),
                            Reply {
                                tx: sender,
                                attempted: false,
                            },
                        ))
                        .unwrap();
                    replies.push(r);
                }
                drop(tx);
                rx.serve(
                    &mut db,
                    limit.try_into().unwrap(),
                    Duration::ZERO,
                    inline,
                    |_, rows, d| {
                        if limit == 3 {
                            assert!(matches!(
                                replies[0].try_recv(),
                                Err(mpsc::TryRecvError::Empty)
                            ));
                        }
                        assert!(rows.windows(2).all(|w| w[0].0 < w[1].0));
                        let sum = rows.iter().map(|r| r.1).sum::<u64>();
                        (sum + d, sum)
                    },
                )?;
                for (i, r) in replies.into_iter().enumerate() {
                    assert_eq!(r.recv().unwrap()?, (2 + (i / limit) as u64, [0, 15, 21][i]));
                }
                assert!(pin.range(&2, &3)?.is_empty());
                assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
                assert_eq!(
                    Tree::open(dir.path(), 1)?.range(&1, &4)?,
                    [(1, 16), (2, 23), (4, 40)]
                );
            }
        }
        Ok(())
    }

    #[test]
    fn ordered_range_publication_failure_stops_consumer() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        db.load_sorted(0, [(1, 10)])?;
        let (tx, rx) = CowRangeUpdates::<u64, (), ()>::channel(0);
        std::thread::scope(|scope| {
            let worker = scope.spawn(|| {
                rx.serve(
                    &mut db,
                    1.try_into().unwrap(),
                    Duration::ZERO,
                    None,
                    |_, _, ()| {
                        let mut other = Tree::open(dir.path(), 1).unwrap();
                        let mut batch = other.begin_write();
                        batch.put(1, 20);
                        batch.commit().unwrap();
                        (30, ())
                    },
                )
            });
            let err = tx.apply(1, 1, 1, ()).unwrap_err();
            assert!(err.get_ref().unwrap().is::<SaveOutcomeUnknown>());
            assert!(worker.join().unwrap().is_err());
            assert_eq!(
                tx.apply(1, 1, 1, ()).unwrap_err().kind(),
                io::ErrorKind::BrokenPipe
            );
        });
        assert_eq!(Tree::open(dir.path(), 1)?.get(&1)?, Some(20));
        Ok(())
    }

    fn command(
        tx: &CowUpdates<u64, u64, u64>,
        k: u64,
        delta: u64,
    ) -> Receiver<io::Result<(u64, u64)>> {
        let (reply, rx) = mpsc::channel();
        tx.0.send((
            k,
            delta,
            Reply {
                tx: reply,
                attempted: false,
            },
        ))
        .unwrap();
        rx
    }

    #[test]
    fn gather_first_preserves_fifo_limit_and_partial_shutdown() -> io::Result<()> {
        for limit in [1usize, 2, 4] {
            for window in [Duration::ZERO, Duration::from_secs(1)] {
                let dir = tempfile::tempdir()?;
                let mut db = Tree::open(dir.path(), 1)?;
                let (tx, rx) = CowUpdates::channel(5);
                let replies: Vec<_> = (1..=5).map(|d| command(&tx, 1, d)).collect();
                drop(tx);
                rx.with_gathering(UpdateGathering::BeforeStaging).serve(
                    &mut db,
                    limit.try_into().unwrap(),
                    window,
                    |v, d| {
                        let next = v.unwrap_or(0) * 10 + d;
                        (next, next)
                    },
                )?;
                for (i, r) in replies.into_iter().enumerate() {
                    assert_eq!(
                        r.recv().unwrap()?,
                        (1 + (i / limit) as u64, [1, 12, 123, 1234, 12345][i])
                    );
                }
                assert_eq!(Tree::open(dir.path(), 1)?.get(&1)?, Some(12345));
            }
        }
        Ok(())
    }

    #[test]
    fn gather_first_discards_entire_buffer_on_stage_error() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        let (tx, rx) = CowUpdates::channel(4);
        let replies: Vec<_> = (1..=4).map(|d| command(&tx, 1, d)).collect();
        drop(tx);
        let err = rx
            .with_gathering(UpdateGathering::BeforeStaging)
            .serve_core(
                &mut db,
                3.try_into().unwrap(),
                Duration::ZERO,
                None,
                |_, _, arg| {
                    if arg == 2 {
                        return Err(io::Error::other("failed stage"));
                    }
                    Ok((arg, arg))
                },
            )
            .unwrap_err();
        assert_eq!(err.to_string(), "failed stage");
        for r in replies {
            assert_eq!(
                r.recv().unwrap().unwrap_err().kind(),
                io::ErrorKind::BrokenPipe
            );
        }
        assert_eq!(Tree::open(dir.path(), 1)?.generation(), 0);
        Ok(())
    }

    #[test]
    fn gather_first_commit_error_marks_only_attempted_group_unknown() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut db = Tree::open(dir.path(), 1)?;
        let (tx, rx) = CowUpdates::channel(3);
        let replies: Vec<_> = (1..=3).map(|d| command(&tx, 1, d)).collect();
        drop(tx);
        let err = rx
            .with_gathering(UpdateGathering::BeforeStaging)
            .serve(&mut db, 2.try_into().unwrap(), Duration::ZERO, |_, arg| {
                if arg == 2 {
                    let mut other = Tree::open(dir.path(), 1).unwrap();
                    let mut w = other.begin_write();
                    w.put(1, 42);
                    w.commit().unwrap();
                }
                (arg, arg)
            })
            .unwrap_err();
        assert!(err.get_ref().unwrap().is::<SaveOutcomeUnknown>());
        for (i, r) in replies.into_iter().enumerate() {
            let err = r.recv().unwrap().unwrap_err();
            if i < 2 {
                assert!(err.get_ref().unwrap().is::<SaveOutcomeUnknown>());
            } else {
                assert_eq!(err.kind(), io::ErrorKind::BrokenPipe);
            }
        }
        assert_eq!(Tree::open(dir.path(), 1)?.get(&1)?, Some(42));
        Ok(())
    }

    #[test]
    fn ordered_updates_reply_only_after_group_commit() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        let (tx, rx) = CowUpdates::channel(5);
        let first = command(&tx, 1, 2);
        let second = command(&tx, 2, 5);
        let third = command(&tx, 1, 7);
        let fourth = command(&tx, 1, 3);
        drop(tx);
        rx.serve(&mut tree, 3.try_into().unwrap(), Duration::ZERO, |v, d| {
            if d == 7 {
                assert!(matches!(first.try_recv(), Err(mpsc::TryRecvError::Empty)));
            }
            let next = v.unwrap_or(0) * 10 + d;
            (next, next)
        })?;
        assert_eq!(first.recv().unwrap()?, (1, 2));
        assert_eq!(second.recv().unwrap()?, (1, 5));
        assert_eq!(third.recv().unwrap()?, (1, 27));
        assert_eq!(fourth.recv().unwrap()?, (2, 273));
        assert_eq!(
            Tree::open(dir.path(), 1)?.range(&0, &3)?,
            [(1, 273), (2, 5)]
        );
        Ok(())
    }

    #[test]
    #[ignore = "release: fixed ready groups with a live history reader"]
    fn grouped_placement() -> io::Result<()> {
        const GROUPS: usize = 96;
        const WIDTH: usize = 4;
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        let mut reader = Tree::open(dir.path(), 1)?;
        let mut pin = reader.begin_transaction(
            crate::ConcurrencyControl::VersionHistory,
            crate::CachePolicy::Disabled,
        )?;
        assert_eq!(pin.get(&0)?, None);
        let (tx, rx) = CowUpdates::channel(GROUPS * WIDTH);
        let replies: Vec<_> = (0..GROUPS * WIDTH)
            .map(|i| command(&tx, (i % WIDTH) as u64, 1))
            .collect();
        drop(tx);
        let ceiling = std::env::var("GROUP_CEILING")
            .ok()
            .map(|s| s.parse::<u64>().unwrap());
        let placement = match ceiling {
            None => crate::HistoryPlacement::Sidecar,
            Some(ceiling) => crate::HistoryPlacement::Inline {
                limit: 1024.try_into().unwrap(),
                ceiling,
            },
        };
        let mut times = Vec::with_capacity(GROUPS);
        let start = Instant::now();
        rx.serve_history(
            &mut tree,
            WIDTH.try_into().unwrap(),
            Duration::ZERO,
            placement,
            |v, d| {
                let next = v.unwrap_or(0) + d;
                (next, next)
            },
        )?;
        let service = start.elapsed();
        for (i, r) in replies.into_iter().enumerate() {
            let g = (i / WIDTH + 1) as u64;
            assert_eq!(r.recv().unwrap()?, (g, g));
        }
        assert_eq!(pin.get(&0)?, None);
        assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        let stats = tree.collect_history_with(
            crate::HistoryGcStrategy::Watermark,
            crate::HistoryGcPolicy::Eager,
        )?;
        let total = start.elapsed();
        let db = Tree::open(dir.path(), 1)?;
        assert_eq!(db.generation(), GROUPS as u64);
        for k in 0..WIDTH {
            assert_eq!(db.get(&(k as u64))?, Some(GROUPS as u64));
        }
        let data = std::fs::read(dir.path().join("pages.0"))?;
        let marker = b"PCDELTA2";
        for (i, w) in data.windows(marker.len()).enumerate() {
            if w == marker {
                times.push(i + marker.len());
            }
        }
        assert_eq!(stats.files_removed as usize + times.len(), GROUPS);
        assert!(times.iter().all(|&end| end as u64 <= ceiling.unwrap_or(0)));
        println!(
            "placement,{},{},{},{},{}",
            service.as_nanos(),
            total.as_nanos(),
            data.len(),
            stats.files_removed,
            times.get(GROUPS / 2 - 1).unwrap_or(&0)
        );
        Ok(())
    }

    #[test]
    fn increment_replies_at_counter_limit() -> io::Result<()> {
        let count = 7usize;
        let base = u64::MAX - count as u64;
        for width in [1usize, 3, count] {
            let dir = tempfile::tempdir()?;
            let mut tree = Tree::open(dir.path(), 1)?;
            tree.load_sorted(0, [(1, base)])?;
            let mut reader = Tree::open(dir.path(), 1)?;
            let mut pin = reader.begin_transaction(
                crate::ConcurrencyControl::VersionHistory,
                crate::CachePolicy::Disabled,
            )?;
            assert_eq!(pin.get(&1)?, Some(base));
            let (tx, rx) = CowUpdates::channel(count);
            let replies: Vec<_> = (0..count).map(|_| command(&tx, 1, 1)).collect();
            drop(tx);
            rx.serve_inline_history(
                &mut tree,
                width.try_into().unwrap(),
                Duration::ZERO,
                4096.try_into().unwrap(),
                |value, delta| {
                    let next = value.unwrap().checked_add(delta).unwrap();
                    (next, next)
                },
            )?;
            for (i, reply) in replies.into_iter().enumerate() {
                let generation = 2 + (i / width) as u64;
                assert_eq!(reply.recv().unwrap()?, (generation, base + i as u64 + 1));
            }
            assert_eq!(pin.get(&1)?, Some(base));
            assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            assert_eq!(Tree::open(dir.path(), 1)?.get(&1)?, Some(u64::MAX));
        }
        Ok(())
    }

    #[test]
    fn pinned_group_history_covers_all_commands() -> io::Result<()> {
        for bytes in [1usize, 4096] {
            let dir = tempfile::tempdir()?;
            let mut tree = Tree::open(dir.path(), 1)?;
            tree.load_sorted(0, [(1, 0)])?;
            let mut reader = Tree::open(dir.path(), 1)?;
            let mut pin = reader.begin_transaction(
                crate::ConcurrencyControl::VersionHistory,
                crate::CachePolicy::Disabled,
            )?;
            assert_eq!(pin.get(&1)?, Some(0));
            let (tx, rx) = CowUpdates::channel(4);
            let a = command(&tx, 1, 2);
            let b = command(&tx, 1, 3);
            let c = command(&tx, 2, 9);
            drop(tx);
            rx.serve_inline_history(
                &mut tree,
                2.try_into().unwrap(),
                Duration::ZERO,
                bytes.try_into().unwrap(),
                |v, d| {
                    if d == 3 {
                        assert!(matches!(a.try_recv(), Err(mpsc::TryRecvError::Empty)));
                    }
                    let next = v.unwrap_or(0) * 10 + d;
                    (next, next)
                },
            )?;
            assert_eq!(a.recv().unwrap()?, (2, 2));
            assert_eq!(b.recv().unwrap()?, (2, 23));
            assert_eq!(c.recv().unwrap()?, (3, 9));
            assert_eq!(pin.get(&1)?, Some(0));
            assert_eq!(pin.commit().unwrap_err().kind(), io::ErrorKind::WouldBlock);
            assert_eq!(Tree::open(dir.path(), 1)?.range(&0, &3)?, [(1, 23), (2, 9)]);
            assert_eq!(dir.path().join("history/1.delta").exists(), bytes == 1);
        }
        Ok(())
    }

    #[test]
    fn competing_publication_never_acknowledges_staged_results() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        tree.load_sorted(0, [(1, 0)])?;
        let (tx, rx) = CowUpdates::channel(3);
        let a = command(&tx, 1, 1);
        let b = command(&tx, 1, 2);
        let c = command(&tx, 2, 3);
        let result = rx.serve_inline_history(
            &mut tree,
            2.try_into().unwrap(),
            Duration::ZERO,
            4096.try_into().unwrap(),
            |v, d| {
                if d == 2 {
                    let mut other = Tree::open(dir.path(), 1).unwrap();
                    let mut batch = other.begin_write();
                    batch.put(1, 99);
                    batch.commit().unwrap();
                }
                (v.unwrap_or(0) + d, d)
            },
        );
        assert!(
            result
                .unwrap_err()
                .get_ref()
                .unwrap()
                .is::<SaveOutcomeUnknown>()
        );
        for r in [a, b] {
            assert!(
                r.recv()
                    .unwrap()
                    .unwrap_err()
                    .get_ref()
                    .unwrap()
                    .is::<SaveOutcomeUnknown>()
            );
        }
        assert_eq!(
            c.recv().unwrap().unwrap_err().kind(),
            io::ErrorKind::BrokenPipe
        );
        assert_eq!(Tree::open(dir.path(), 1)?.get(&1)?, Some(99));
        Ok(())
    }

    #[test]
    fn concurrent_increments_return_every_position_once() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        let (tx, rx) = CowUpdates::channel(4);
        let mut answers = std::thread::scope(|scope| {
            let server = scope.spawn(|| {
                rx.serve(
                    &mut tree,
                    8.try_into().unwrap(),
                    Duration::ZERO,
                    |v, d: u64| {
                        let n = v.unwrap_or_default() + d;
                        (n, n)
                    },
                )
            });
            let jobs: Vec<_> = vec![tx; 4]
                .into_iter()
                .map(|client| {
                    scope.spawn(move || {
                        (0..16)
                            .map(|_| client.apply(1, 1).unwrap().1)
                            .collect::<Vec<_>>()
                    })
                })
                .collect();
            let results: Vec<_> = jobs.into_iter().flat_map(|j| j.join().unwrap()).collect();
            server.join().unwrap().unwrap();
            results
        });
        answers.sort_unstable();
        assert_eq!(answers, (1..=64).collect::<Vec<_>>());
        assert_eq!(Tree::open(dir.path(), 1)?.get(&1)?, Some(64));
        Ok(())
    }
}
