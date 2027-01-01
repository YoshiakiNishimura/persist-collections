//! Single local writer, independent durable replies, no collection timer.
use super::{IndexedWal, SaveOutcomeUnknown, WalFormat, io};
use std::sync::mpsc::{self, Receiver, Sender, SyncSender};

struct Request {
    text: String,
    reply: Sender<io::Result<u64>>,
    attempted: bool,
}

fn stopped() -> io::Error {
    io::Error::new(
        io::ErrorKind::BrokenPipe,
        "WAL writer stopped before submission",
    )
}

impl Drop for Request {
    fn drop(&mut self) {
        if !self.attempted {
            let _ = self.reply.send(Err(stopped()));
        }
    }
}

/// Cloneable synchronous client for one local WAL writer.
#[derive(Clone)]
pub struct WalInserts(SyncSender<Request>);

/// The single consumer. Serve on a separate thread from clients.
pub struct WalInbox(Receiver<Request>);

impl WalInserts {
    /// Bound queued requests by count. A zero capacity uses rendezvous.
    pub fn channel(capacity: usize) -> (Self, WalInbox) {
        let (tx, rx) = mpsc::sync_channel(capacity);
        (Self(tx), WalInbox(rx))
    }

    /// Wait for local durability. On SaveOutcomeUnknown reopen and reconcile
    /// before retrying. There is no deduplication or replica acknowledgement.
    pub fn insert(&self, text: String) -> io::Result<u64> {
        let (reply, result) = mpsc::channel();
        self.0
            .send(Request {
                text,
                reply,
                attempted: false,
            })
            .map_err(|_| stopped())?;
        result.recv().unwrap_or_else(|_| {
            Err(io::Error::other(SaveOutcomeUnknown::new(io::Error::other(
                "lost WAL acknowledgement",
            ))))
        })
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Waiting {
    Fixed,
    Adaptive,
    Demand,
    Prompt,
}

impl WalInbox {
    /// Drain up to 16 waiting requests in receive order per durability barrier.
    /// Drop all clients to finish. A poisoned WAL stops the server and
    /// unblocks waiters. No acknowledged write depends on a later flush.
    pub fn serve<F: WalFormat>(self, db: &mut IndexedWal<F>) -> io::Result<()> {
        const DEFAULT_LIMIT: std::num::NonZeroUsize = std::num::NonZeroUsize::new(16).unwrap();
        self.serve_with_limit(db, DEFAULT_LIMIT)
    }

    /// Bound requests drained per group independently of queue capacity.
    /// Only the first receive blocks. A larger limit can increase throughput
    /// and the number of uncertain replies after a failed local sync.
    /// Preflight may split a group to enforce the 16 MiB encoded size limit.
    pub fn serve_with_limit<F: WalFormat>(
        self,
        db: &mut IndexedWal<F>,
        limit: std::num::NonZeroUsize,
    ) -> io::Result<()> {
        self.serve_with_window(db, limit, std::time::Duration::ZERO)
    }

    /// Optionally wait for more inserts after receiving the first request.
    /// The window is shared by the whole group and never resets on arrival.
    /// A full group or disconnection ends collection immediately. Scheduling,
    /// queueing and local durability can add time beyond this window.
    /// Zero preserves the nonblocking drain used by serve_with_limit.
    pub fn serve_with_window<F: WalFormat>(
        self,
        db: &mut IndexedWal<F>,
        limit: std::num::NonZeroUsize,
        window: std::time::Duration,
    ) -> io::Result<()> {
        self.serve_policy(db, limit, window, Waiting::Fixed)
    }

    /// After the first group, wait only when this drain or the preceding group shows concurrency.
    /// Bound the shared wait by half the previous local submission time
    /// (including replies), up to max_window.
    /// The first group uses max_window to learn initial demand.
    /// Collection timing never substitutes for the local durability barrier.
    pub fn serve_adaptive<F: WalFormat>(
        self,
        db: &mut IndexedWal<F>,
        limit: std::num::NonZeroUsize,
        max_window: std::time::Duration,
    ) -> io::Result<()> {
        self.serve_policy(db, limit, max_window, Waiting::Adaptive)
    }

    /// Adaptive waiting for stable groups of synchronous clients. Always
    /// drain ready requests up to the hard limit, but stop timed collection
    /// once the preceding multi-request group's size is reached. A burst
    /// may split across more syncs when demand grows.
    pub fn serve_demand<F: WalFormat>(
        self,
        db: &mut IndexedWal<F>,
        limit: std::num::NonZeroUsize,
        max_window: std::time::Duration,
    ) -> io::Result<()> {
        self.serve_policy(db, limit, max_window, Waiting::Demand)
    }

    /// As serve_demand, but never wait for additional arrivals when
    /// the first drain is a singleton. Also skip the timer after a lone
    /// submission. Bursts may need more barriers when concurrency rises.
    pub fn serve_prompt<F: WalFormat>(
        self,
        db: &mut IndexedWal<F>,
        limit: std::num::NonZeroUsize,
        max_window: std::time::Duration,
    ) -> io::Result<()> {
        self.serve_policy(db, limit, max_window, Waiting::Prompt)
    }

    fn serve_policy<F: WalFormat>(
        self,
        db: &mut IndexedWal<F>,
        limit: std::num::NonZeroUsize,
        cap: std::time::Duration,
        waiting: Waiting,
    ) -> io::Result<()> {
        db.records()?;
        let adaptive = waiting != Waiting::Fixed;
        let mut previous = (0, std::time::Duration::ZERO);
        let mut batch = Vec::new();
        while let Ok(first) = self.0.recv() {
            let start = (!cap.is_zero()).then(std::time::Instant::now);
            batch.push(first);
            batch.extend(self.0.try_iter().take(limit.get().saturating_sub(1)));
            let window = if waiting == Waiting::Prompt
                && (previous.0 == 1 || (previous.0 == 0 && batch.len() == 1))
            {
                std::time::Duration::ZERO
            } else if !adaptive || previous.0 == 0 {
                cap
            } else if previous.0 > 1 || batch.len() > 1 {
                cap.min(previous.1.checked_div(2).unwrap_or_default())
            } else {
                std::time::Duration::ZERO
            };
            if let Some(start) = start.filter(|_| !window.is_zero()) {
                let target =
                    if matches!(waiting, Waiting::Demand | Waiting::Prompt) && previous.0 > 1 {
                        previous.0.min(limit.get())
                    } else {
                        limit.get()
                    };
                while batch.len() < target {
                    let remaining = window.saturating_sub(start.elapsed());
                    if remaining.is_zero() {
                        break;
                    }
                    match self.0.recv_timeout(remaining) {
                        Ok(request) => batch.push(request),
                        Err(_) => break,
                    }
                }
            }
            let timer = adaptive.then(std::time::Instant::now);
            Self::submit(db, &mut batch)?;
            if let Some(timer) = timer {
                previous = (batch.len(), timer.elapsed());
            }
            batch.clear();
        }
        Ok(())
    }

    fn submit<F: WalFormat>(db: &mut IndexedWal<F>, batch: &mut [Request]) -> io::Result<()> {
        for request in batch.iter_mut() {
            request.attempted = true;
        }
        match db.insert_group_with(
            batch.iter_mut().map(|r| &mut r.text),
            std::mem::take,
            std::convert::identity,
        ) {
            Ok(ids) => {
                for (r, id) in batch.iter().zip(ids) {
                    let _ = r.reply.send(Ok(id));
                }
            }
            Err(error) if db.failed => {
                for r in batch {
                    let _ = r.reply.send(Err(io::Error::other(SaveOutcomeUnknown::new(
                        io::Error::new(error.kind(), error.to_string()),
                    ))));
                }
                return Err(error);
            }
            Err(error) if batch.len() == 1 => {
                if let [request] = batch {
                    let _ = request.reply.send(Err(error));
                }
            }
            Err(_) => {
                // Only preflight errors leave failed=false. Isolate invalid
                // requests without replaying a possibly published prefix.
                for request in batch.iter_mut() {
                    request.attempted = false;
                }
                let (left, right) = batch.split_at_mut(batch.len() / 2);
                Self::submit(db, left)?;
                Self::submit(db, right)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Collection, IndexRecovery, Json};

    fn request(text: String) -> (Request, Receiver<io::Result<u64>>) {
        let (reply, rx) = mpsc::channel();
        (
            Request {
                text,
                reply,
                attempted: false,
            },
            rx,
        )
    }

    #[test]
    fn poisoned_group_releases_every_waiter_without_retry() -> io::Result<()> {
        for limit in [None, Some(1), Some(5), Some(64)] {
            check_poisoned(limit)?;
        }
        Ok(())
    }

    #[test]
    fn timed_writer_drains_full_then_disconnected_partial_in_order() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::Rebuild)?;
        let (client, inbox) = WalInserts::channel(3);
        let mut replies = Vec::new();
        for text in ["a", "b", "c"] {
            let (r, rx) = request(text.into());
            client.0.send(r).unwrap();
            replies.push(rx);
        }
        drop(client);
        inbox.serve_with_window(
            &mut db,
            std::num::NonZeroUsize::new(2).unwrap(),
            std::time::Duration::from_secs(1),
        )?;
        for (i, rx) in replies.into_iter().enumerate() {
            assert_eq!(rx.try_recv().unwrap()?, i as u64 + 1);
        }
        Ok(())
    }

    fn check_poisoned(limit: Option<usize>) -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::Rebuild)?;
        std::fs::create_dir(dir.path().join("changes.wal"))?;
        let (client, inbox) = WalInserts::channel(20);
        let mut replies = Vec::new();
        for _ in 0..20 {
            let (req, rx) = request("x".into());
            client.0.send(req).unwrap();
            replies.push(rx);
        }
        drop(client);
        let result = match limit {
            None => inbox.serve(&mut db),
            Some(n) => inbox.serve_with_window(
                &mut db,
                std::num::NonZeroUsize::new(n).unwrap(),
                std::time::Duration::from_micros(200),
            ),
        };
        assert!(result.is_err());
        assert!(db.records().is_err());
        for (i, rx) in replies.into_iter().enumerate() {
            let e = rx.try_recv().unwrap().unwrap_err();
            if i < limit.unwrap_or(16) {
                assert!(e.get_ref().unwrap().is::<SaveOutcomeUnknown>());
            } else {
                assert_eq!(e.kind(), io::ErrorKind::BrokenPipe);
            }
        }
        Ok(())
    }

    #[test]
    fn preflight_split_keeps_order_and_isolates_bad_request() -> io::Result<()> {
        let dir = tempfile::tempdir()?;
        let mut db = IndexedWal::<Json>::open(dir.path(), IndexRecovery::Rebuild)?;
        let (a, ra) = request("left".into());
        let (b, rb) = request("x".repeat(16 * 1024 * 1024));
        let (c, rc) = request("right".into());
        let mut batch = [a, b, c];
        WalInbox::submit(&mut db, &mut batch)?;
        assert!(batch[0].text.is_empty() && batch[2].text.is_empty());
        assert_eq!(batch[1].text.len(), 16 * 1024 * 1024);
        assert_eq!(db.records()?.at(1).unwrap().text(), "left");
        assert_eq!(db.records()?.at(2).unwrap().text(), "right");
        assert_eq!(ra.try_recv().unwrap()?, 1);
        assert_eq!(
            rb.try_recv().unwrap().unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
        assert_eq!(rc.try_recv().unwrap()?, 2);
        assert_eq!(db.records()?.source().next_id(), 3);
        Ok(())
    }
}
