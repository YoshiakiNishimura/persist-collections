use super::super::*;
use super::{Reply, next_request, stopped, unknown};
use std::{
    collections::BTreeSet,
    num::NonZeroUsize,
    sync::mpsc::{self, Receiver, SyncSender},
    time::{Duration, Instant},
};

struct Request<K, V> {
    base: State<K>,
    points: BTreeSet<K>,
    changes: BTreeMap<K, Option<V>>,
    reply: Reply<State<K>>,
}

/// Bounded local queue for point-only VersionHistory transactions.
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
        mut self,
        limit: NonZeroUsize,
        window: Duration,
        inline: Option<NonZeroUsize>,
    ) -> io::Result<()> {
        let tree = &mut self.tree;
        let mut group = Vec::new();
        let mut accepted = Vec::new();
        while let Ok(first) = self.rx.recv() {
            let start = Instant::now();
            group.push(first);
            while group.len() < limit.get() {
                let Some(next) = next_request(&self.rx, start, window) else {
                    break;
                };
                group.push(next);
            }
            let lock = open_lock(&tree.directory)?;
            lock.lock()?;
            tree.state = read_snapshot::<K, V, F>(&tree.directory, tree.schema)?.state;
            let generation = tree.state.generation;
            let mut merged = BTreeMap::new();
            for Request {
                base,
                points,
                changes,
                mut reply,
            } in group.drain(..)
            {
                if base.generation > generation {
                    return Err(invalid("durable generation regressed"));
                }
                let valid = if base.generation < generation {
                    history::validate(tree, &base, &points, &[])
                } else {
                    Ok(())
                };
                let conflict = match valid {
                    Ok(()) => points.iter().any(|k| merged.contains_key(k)),
                    Err(e) if e.kind() == io::ErrorKind::WouldBlock => true,
                    Err(e) => return Err(e),
                };
                if conflict {
                    reply.attempted = true;
                    let _ = reply.tx.send(Err(io::Error::new(
                        io::ErrorKind::WouldBlock,
                        "transaction conflict",
                    )));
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
                tree.publish_locked(
                    lock,
                    tree.state.clone(),
                    generation,
                    |pages, state, journal| {
                        journal.inline_limit(inline);
                        apply_changes(pages, state, journal, merged, budget)
                    },
                )
                .map_err(unknown)?;
            } else {
                drop(lock);
            }
            for mut r in accepted.drain(..) {
                r.attempted = true;
                let _ = r.tx.send(Ok(tree.state.clone()));
            }
        }
        Ok(())
    }
}
