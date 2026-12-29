//! One local consumer. Only unconditional puts can share a generation.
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

struct Reply {
    tx: Sender<io::Result<u64>>,
    attempted: bool,
}

impl Drop for Reply {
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
                let request = if window.is_zero() {
                    self.0.try_recv().ok()
                } else {
                    let left = window.saturating_sub(start.elapsed());
                    if left.is_zero() {
                        break;
                    }
                    self.0.recv_timeout(left).ok()
                };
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
}
