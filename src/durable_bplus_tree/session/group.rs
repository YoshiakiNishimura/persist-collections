//! One local consumer. Separate queues for blind puts and typed transformations.
use super::{DurableBPlusTree, SnapshotFormat};
use crate::SaveOutcomeUnknown;
use serde::{Serialize, de::DeserializeOwned};
use std::{
    io,
    num::NonZeroUsize,
    sync::mpsc::{self, Receiver, Sender, SyncSender},
    time::{Duration, Instant},
};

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
            match batch.commit() {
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

/// One consumer for [CowUpdates]. Run separately from producers.
pub struct CowUpdateInbox<K, A, R>(Receiver<Update<K, A, R>>);

impl<K, A, R> CowUpdates<K, A, R> {
    /// Bound queued requests. Zero requests a rendezvous.
    pub fn channel(capacity: usize) -> (Self, CowUpdateInbox<K, A, R>) {
        let (tx, rx) = mpsc::sync_channel(capacity);
        (Self(tx), CowUpdateInbox(rx))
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
        let mut replies = Vec::new();
        while let Ok(first) = self.0.recv() {
            let start = Instant::now();
            let mut batch = tree.begin_snapshot_write(super::CachePolicy::Disabled)?;
            let mut current = first;
            loop {
                let (key, arg, reply) = current;
                let (value, result) = transform(batch.get(&key)?, arg);
                batch.put(key, value);
                replies.push((reply, result));
                if replies.len() == limit.get() {
                    break;
                }
                let Some(next) = next_request(&self.0, start, window) else {
                    break;
                };
                current = next;
            }
            for (r, _) in &mut replies {
                r.attempted = true;
            }
            match batch.commit() {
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
    fn competing_publication_never_acknowledges_staged_results() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut tree = Tree::open(dir.path(), 1)?;
        tree.load_sorted(0, [(1, 0)])?;
        let (tx, rx) = CowUpdates::channel(3);
        let a = command(&tx, 1, 1);
        let b = command(&tx, 1, 2);
        let c = command(&tx, 2, 3);
        let result = rx.serve(&mut tree, 2.try_into().unwrap(), Duration::ZERO, |v, d| {
            if d == 2 {
                let mut other = Tree::open(dir.path(), 1).unwrap();
                let mut batch = other.begin_write();
                batch.put(1, 99);
                batch.commit().unwrap();
            }
            (v.unwrap_or(0) + d, d)
        });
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
