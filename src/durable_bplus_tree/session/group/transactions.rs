use super::super::*;
use super::{Reply, next_request, stopped, unknown};
use std::{
    collections::BTreeSet,
    num::NonZeroUsize,
    sync::mpsc::{self, Receiver, SyncSender},
    time::{Duration, Instant},
};

/// When to notify definitely rejected requests. Neither option retries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConflictReply {
    Immediate,
    /// Start client backoff after the group releases the publication lock.
    AfterPublication,
}

/// Maximum gather delay. This is not a deadline on validation or I/O.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CertificationWindow {
    Fixed(Duration),
    /// After a conflict drain only ready requests. Resume waiting after
    /// a conflict-free group. The first group uses the supplied maximum.
    ConflictAware(Duration),
}

impl CertificationWindow {
    fn admission_delay(self, conflict: bool, previous: Option<usize>, blocked: usize) -> Duration {
        if previous.is_some_and(|old| old != blocked) {
            Duration::ZERO
        } else {
            self.delay(conflict)
        }
    }

    fn delay(self, conflict: bool) -> Duration {
        match self {
            Self::ConflictAware(_) if conflict => Duration::ZERO,
            Self::Fixed(d) | Self::ConflictAware(d) => d,
        }
    }
}

// Dropping a known rejection must never turn it into an unknown outcome,
// even when publication fails or validation of another request unwinds.
struct Rejected<K>(Reply<State<K>>);
impl<K> Drop for Rejected<K> {
    fn drop(&mut self) {
        self.0.attempted = true;
        let _ = self.0.tx.send(Err(io::Error::new(
            io::ErrorKind::WouldBlock,
            "transaction conflict",
        )));
    }
}

struct Request<K, V> {
    base: State<K>,
    points: BTreeSet<K>,
    ranges: Vec<(K, K)>,
    changes: BTreeMap<K, Option<V>>,
    reply: Reply<State<K>>,
}

/// Bounded local queue for VersionHistory transactions.
/// Share the sender by reference. Each caller waits for durable publication.
pub struct CowTransactions<K, V, F> {
    directory: PathBuf,
    schema: u64,
    tx: SyncSender<Request<K, V>>,
    format: PhantomData<fn() -> F>,
}

/// Exclusive consumer. The owned handle determines publication and sync settings.
pub struct CowTransactionInbox<K, V, F> {
    tree: DurableBPlusTree<K, V, F>,
    rx: Receiver<Request<K, V>>,
}

impl<K, V, F> CowTransactions<K, V, F> {
    /// Bind to one database. Use stable absolute paths and do not replace the
    /// directory. Run the consumer separately from submitting clients.
    pub fn channel(
        tree: DurableBPlusTree<K, V, F>,
        capacity: usize,
    ) -> (Self, CowTransactionInbox<K, V, F>) {
        let (tx, rx) = mpsc::sync_channel(capacity);
        (
            Self {
                directory: tree.directory.clone(),
                schema: tree.schema,
                tx,
                format: PhantomData,
            },
            CowTransactionInbox { tree, rx },
        )
    }
}

impl<K: Clone + Ord, V, F> Transaction<'_, K, V, F> {
    /// Submit a point transaction. Retry WouldBlock from a new snapshot.
    /// Lost acknowledgements require reconciliation. Accepted transactions
    /// share a generation; read-only requests can join the same group.
    pub fn commit_grouped(self, client: &CowTransactions<K, V, F>) -> io::Result<u64> {
        if self.strategy != ConcurrencyControl::VersionHistory || !self.ranges.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "point VersionHistory transactions only",
            ));
        }
        self.commit_grouped_ranges(client)
    }

    /// Submit a VersionHistory transaction including inclusive range reads.
    /// An earlier edit within a read interval (even a deletion or insertion
    /// into an empty gap) rejects this request. Retry on a fresh snapshot.
    pub fn commit_grouped_ranges(self, client: &CowTransactions<K, V, F>) -> io::Result<u64> {
        if self.strategy != ConcurrencyControl::VersionHistory {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "VersionHistory transactions only",
            ));
        }
        let WriteBatch {
            tree,
            snapshot,
            changes,
        } = self.batch;
        if tree.directory.as_os_str() != client.directory.as_os_str()
            || tree.schema != client.schema
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "different COW database",
            ));
        }
        let mut points = self.points;
        points.extend(changes.keys().cloned());
        let (tx, rx) = mpsc::channel();
        client
            .tx
            .send(Request {
                base: snapshot.as_ref().unwrap().state.clone(),
                points,
                ranges: self.ranges,
                changes,
                reply: Reply {
                    tx,
                    attempted: false,
                },
            })
            .map_err(|_| stopped())?;
        let result = rx.recv().unwrap_or_else(|_| {
            Err(unknown(io::Error::other(
                "lost transaction acknowledgement",
            )))
        });
        drop(snapshot);
        drop(self._subscription);
        tree.state = result?;
        Ok(tree.state.generation)
    }
}

impl<
    K: Clone + Ord + Serialize + DeserializeOwned,
    V: Clone + Eq + Serialize + DeserializeOwned,
    F: SnapshotFormat,
> CowTransactionInbox<K, V, F>
{
    /// Gather before locking. Earlier writes invalidate later reads and blind
    /// writes of the same key. Set inline only with PCDELTA2-capable readers.
    /// On publication failure stop, leaving attempted outcomes unknown.
    pub fn serve(
        self,
        limit: NonZeroUsize,
        window: Duration,
        inline: impl Into<crate::HistoryPlacement>,
    ) -> io::Result<()> {
        self.serve_with(
            limit,
            CertificationWindow::Fixed(window),
            ConflictReply::Immediate,
            inline,
        )
    }

    /// Choose gathering and conflict notification independently. The same
    /// validation and local durability rules as serve apply to every group.
    pub fn serve_with(
        self,
        limit: NonZeroUsize,
        window: CertificationWindow,
        notify: ConflictReply,
        inline: impl Into<crate::HistoryPlacement>,
    ) -> io::Result<()> {
        self.serve_inner::<false>(limit, (window, None), notify, inline, || 0)
            .map(|_| ())
    }

    /// Sample a process-local cumulative count of blocked admissions once
    /// per group. When it changes, drain ready requests without waiting.
    /// The first group uses the normal window. Stale hints affect batching
    /// only. Use a fast nonblocking counter, never acquire an admission permit
    /// here. Returns cumulative gathering time, excluding validation and I/O.
    pub fn serve_with_admission(
        self,
        limit: NonZeroUsize,
        window: CertificationWindow,
        notify: ConflictReply,
        inline: impl Into<crate::HistoryPlacement>,
        blocked: impl FnMut() -> usize,
    ) -> io::Result<Duration> {
        self.serve_inner::<true>(limit, (window, None), notify, inline, blocked)
    }

    /// Gather with a conflict-aware initial window. After a second request
    /// arrives, allow up to the last successful publication time divided by
    /// the group limit, capped by maximum. Both deadlines are measured from
    /// the first arrival. The initial window is also clamped to maximum.
    /// A changed admission counter or previous conflict drains only ready
    /// work. Returns time spent gathering, excluding validation and publication.
    /// As with serve_with_admission, the counter must never block.
    pub fn serve_adaptive(
        self,
        limit: NonZeroUsize,
        initial: Duration,
        maximum: Duration,
        notify: ConflictReply,
        inline: impl Into<crate::HistoryPlacement>,
        blocked: impl FnMut() -> usize,
    ) -> io::Result<Duration> {
        self.serve_inner::<true>(
            limit,
            (
                CertificationWindow::ConflictAware(initial.min(maximum)),
                Some(maximum),
            ),
            notify,
            inline,
            blocked,
        )
    }

    fn serve_inner<const OBSERVE: bool>(
        mut self,
        limit: NonZeroUsize,
        (window, adaptive): (CertificationWindow, Option<Duration>),
        notify: ConflictReply,
        inline: impl Into<crate::HistoryPlacement>,
        mut blocked: impl FnMut() -> usize,
    ) -> io::Result<Duration> {
        let placement = inline.into();
        let mut publication = Duration::ZERO;
        let mut previous = None;
        let mut gathering = Duration::ZERO;
        let mut rejected = Vec::new();
        let mut conflict_seen = false;
        let tree = &mut self.tree;
        let mut group = Vec::new();
        let mut accepted = Vec::new();
        while let Ok(first) = self.rx.recv() {
            let start = Instant::now();
            let count = blocked();
            let mut delay = window.admission_delay(conflict_seen, previous, count);
            previous = Some(count);
            conflict_seen = false;
            group.push(first);
            while group.len() < limit.get() {
                let Some(next) = next_request(&self.rx, start, delay) else {
                    break;
                };
                group.push(next);
                if group.len() == 2
                    && let Some(maximum) = adaptive
                {
                    delay = burst_deadline(delay, maximum, publication, limit);
                }
            }
            if OBSERVE {
                gathering = gathering.saturating_add(start.elapsed());
            }
            let lock = open_lock(&tree.directory)?;
            lock.lock()?;
            tree.state = read_snapshot::<K, V, F>(&tree.directory, tree.schema)?.state;
            let generation = tree.state.generation;
            let mut merged = BTreeMap::new();
            for Request {
                base,
                points,
                ranges,
                changes,
                reply,
            } in group.drain(..)
            {
                if base.generation > generation {
                    return Err(invalid("durable generation regressed"));
                }
                let valid = if base.generation < generation {
                    history::validate(tree, &base, &points, &ranges)
                } else {
                    Ok(())
                };
                let conflict = match valid {
                    Ok(()) => {
                        points.iter().any(|k| merged.contains_key(k))
                            || ranges.iter().any(|(lo, hi)| {
                                // Transaction::range omits inverted intervals. Include
                                // both endpoints and tombstones in the pending map.
                                debug_assert!(lo <= hi);
                                merged.range(lo..=hi).next().is_some()
                            })
                    }
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => true,
                    Err(e) => return Err(e),
                };
                if conflict {
                    conflict_seen = true;
                    let rejection = Rejected(reply);
                    match notify {
                        ConflictReply::Immediate => drop(rejection),
                        ConflictReply::AfterPublication => rejected.push(rejection),
                    }
                    continue;
                }
                merged.extend(changes);
                accepted.push(reply);
            }
            if !merged.is_empty() {
                let budget = tree.leaf_budget;
                for r in &mut accepted {
                    r.attempted = true;
                }
                let started = adaptive.map(|_| Instant::now());
                tree.publish_locked(
                    lock,
                    tree.state.clone(),
                    generation,
                    |pages, state, journal| {
                        journal.inline_limit(placement.bounds());
                        apply_changes(pages, state, journal, merged, budget)
                    },
                )
                .map_err(unknown)?;
                if let Some(started) = started {
                    publication = started.elapsed();
                }
            } else {
                drop(lock);
            }
            rejected.clear();
            for mut r in accepted.drain(..) {
                r.attempted = true;
                let _ = r.tx.send(Ok(tree.state.clone()));
            }
        }
        Ok(gathering)
    }
}

#[test]
fn only_conflict_aware_gathering_skips_the_wait() {
    let cap = Duration::from_millis(1);
    for conflict in [false, true, false] {
        assert_eq!(CertificationWindow::Fixed(cap).delay(conflict), cap);
        assert_eq!(
            CertificationWindow::ConflictAware(cap).delay(conflict),
            if conflict { Duration::ZERO } else { cap }
        );
    }
}

#[test]
fn admission_changes_skip_one_wait_then_resume() {
    let cap = Duration::from_millis(1);
    let w = CertificationWindow::ConflictAware(cap);
    assert_eq!(w.admission_delay(false, None, 7), cap);
    assert_eq!(w.admission_delay(false, Some(7), 8), Duration::ZERO);
    assert_eq!(w.admission_delay(false, Some(8), 8), cap);
    assert_eq!(w.admission_delay(true, Some(8), 8), Duration::ZERO);
    assert_eq!(
        w.admission_delay(false, Some(usize::MAX), 0),
        Duration::ZERO
    );
}

fn burst_deadline(
    initial: Duration,
    maximum: Duration,
    publication: Duration,
    limit: NonZeroUsize,
) -> Duration {
    if initial.is_zero() {
        return Duration::ZERO;
    }
    let share = u32::try_from(limit.get()).map_or(Duration::ZERO, |n| publication / n);
    maximum.min(initial.max(share))
}

#[test]
fn burst_deadline_respects_pressure_and_cap() {
    let us = Duration::from_micros;
    let n = NonZeroUsize::new(4).unwrap();
    assert_eq!(burst_deadline(us(0), us(500), us(4000), n), us(0));
    assert_eq!(burst_deadline(us(100), us(500), us(0), n), us(100));
    assert_eq!(burst_deadline(us(100), us(500), us(1200), n), us(300));
    assert_eq!(burst_deadline(us(100), us(500), us(4000), n), us(500));
}
