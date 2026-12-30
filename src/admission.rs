//! Optional process-local scheduling before taking an MVCC snapshot.
//! Share one queue between participating writers. Hints do not replace
//! validation, durability or coordination with other processes.
use std::sync::{Arc, Condvar, Mutex};
use std::{
    io,
    marker::PhantomData,
    rc::Rc,
    sync::{
        PoisonError,
        atomic::{AtomicUsize, Ordering::Relaxed},
    },
    thread::{self, ThreadId},
};

/// One inclusive read interval and the key updated by a deterministic
/// range command. A declaration is a scheduling hint, not a validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeAccess<K> {
    low: K,
    high: K,
    write: K,
}

impl<K: Ord> RangeAccess<K> {
    /// Range commands read their update key as part of the interval.
    pub fn new(low: K, high: K, write: K) -> io::Result<Self> {
        if write < low || high < write {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        Ok(Self { low, high, write })
    }

    /// Read/read overlap alone is compatible. Both endpoints are included.
    pub fn conflicts(&self, other: &Self) -> bool {
        self.write == other.write
            || (self.low <= other.write && other.write <= self.high)
            || (other.low <= self.write && self.write <= other.high)
    }
}

/// Select once before submitting work. Drain the previous writer before
/// changing plans. Both implementations must support the same command;
/// use normal MVCC for arbitrary client transactions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RangePlan {
    /// Independent snapshots with admission and commit-time certification.
    GroupedMvcc,
    /// Serialize deterministic range commands within a shared commit.
    Ordered,
}

impl RangePlan {
    /// For a finite cohort, prefer ordered evaluation on the first pair
    /// with a write conflict. No allocation; quadratic worst-case time.
    /// Never use this decision to skip validation or a durability barrier.
    pub fn choose<K: Ord>(clients: &[RangeAccess<K>]) -> Self {
        for (i, a) in clients.iter().enumerate() {
            if clients[i + 1..].iter().any(|b| a.conflicts(b)) {
                return Self::Ordered;
            }
        }
        Self::GroupedMvcc
    }
}

struct Request<K> {
    owner: ThreadId,
    access: RangeAccess<K>,
}
impl<K: Ord> Request<K> {
    fn conflicts(&self, other: &Self) -> bool {
        self.access.conflicts(&other.access)
    }
}

/// Earlier incompatible requests take precedence, including queued waiters.
/// Disjoint requests can pass. Scans the queue linearly under a mutex.
/// Key comparisons must be pure and must never call back into this queue.
///
/// ```
/// use persist_collections::admission::Admission;
/// let queue = Admission::default();
/// let permit = queue.enter(1, 10, 4)?;
/// // Begin a fresh transaction here. Read 1..=10 and write key 4.
/// // Keep the permit until commit returns or the transaction is aborted.
/// drop(permit);
/// # Ok::<(), std::io::Error>(())
/// ```
pub struct Admission<K> {
    blocked: AtomicUsize,
    queue: Mutex<Vec<Arc<Request<K>>>>,
    changed: Condvar,
}

impl<K> Default for Admission<K> {
    fn default() -> Self {
        Self {
            blocked: AtomicUsize::new(0),
            queue: Mutex::default(),
            changed: Condvar::new(),
        }
    }
}

/// Thread-bound reservation. Release before retrying or sleeping for backoff.
#[must_use]
pub struct Permit<'a, K> {
    gate: &'a Admission<K>,
    request: Arc<Request<K>>,
    local: PhantomData<Rc<()>>,
    probes: usize,
    depth: usize,
}

impl<K> Permit<'_, K> {
    /// Number of preceding requests checked, including checks after wakeups.
    pub fn comparisons(&self) -> usize {
        self.probes
    }
    /// Active and waiting requests, including this request, at enqueue time.
    pub fn depth(&self) -> usize {
        self.depth
    }
}

impl<K: Ord> Admission<K> {
    /// Cumulative admissions that had to wait, wrapping at usize::MAX.
    /// Pass `|| gate.blocked()` to `serve_with_admission` as a batching hint.
    pub fn blocked(&self) -> usize {
        self.blocked.load(Relaxed)
    }

    /// Reserve one inclusive read interval and one write key before beginning
    /// a fresh transaction. Blocks until no earlier incompatible request remains.
    /// Reversed ranges return InvalidInput. Recursive entry returns WouldBlock.
    /// Avoid nested queues and do not hold a permit across an async suspension.
    pub fn enter(&self, low: K, high: K, write: K) -> io::Result<Permit<'_, K>> {
        if low > high {
            return Err(io::Error::from(io::ErrorKind::InvalidInput));
        }
        let owner = thread::current().id();
        let req = Arc::new(Request {
            owner,
            // General transactions can write outside the read range.
            access: RangeAccess { low, high, write },
        });
        // Declare before the lock so unwinding releases the mutex first.
        // Only complete Arc entries are exposed to fallible user comparisons.
        let mut permit;
        let mut queue = self.queue.lock().unwrap_or_else(PoisonError::into_inner);
        if queue.iter().any(|r| r.owner == owner) {
            return Err(io::Error::from(io::ErrorKind::WouldBlock));
        }
        queue.push(req.clone());
        permit = Permit {
            gate: self,
            request: req.clone(),
            local: PhantomData,
            depth: queue.len(),
            probes: 0,
        };
        let mut waited = false;
        while queue.iter().take_while(|r| !Arc::ptr_eq(r, &req)).any(|r| {
            permit.probes = permit.probes.saturating_add(1);
            r.conflicts(&req)
        }) {
            waited = true;
            queue = self
                .changed
                .wait(queue)
                .unwrap_or_else(PoisonError::into_inner);
        }
        drop(queue);
        if waited {
            self.blocked.fetch_add(1, Relaxed);
        }
        Ok(permit)
    }
}
impl<K> Drop for Permit<'_, K> {
    fn drop(&mut self) {
        self.gate
            .queue
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .retain(|r| !Arc::ptr_eq(r, &self.request));
        self.gate.changed.notify_all();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn range_planner_checks_closed_intervals() {
        use RangePlan::*;
        assert_eq!(RangePlan::choose::<u8>(&[]), GroupedMvcc);
        assert!(RangeAccess::new(2, 1, 2).is_err());
        assert!(RangeAccess::new(1, 2, 0).is_err());
        assert!(RangeAccess::new(1, 2, 3).is_err());
        let a = RangeAccess::new(0, 2, 0).unwrap();
        let b = RangeAccess::new(2, 4, 4).unwrap();
        let c = RangeAccess::new(2, 2, 2).unwrap();
        assert_eq!(RangePlan::choose(&[a]), GroupedMvcc);
        assert_eq!(RangePlan::choose(&[a, b]), GroupedMvcc);
        for clients in [[a, b, c], [c, a, b], [a, b, a]] {
            assert_eq!(RangePlan::choose(&clients), Ordered);
        }
        assert!(a.conflicts(&c) && c.conflicts(&a));
        assert!(b.conflicts(&c) && c.conflicts(&b));
        assert!(Admission::default().enter(0, 1, 3).is_ok());
    }
    #[test]
    fn earlier_waiters_prevent_overtaking() {
        let gate = Admission::default();
        let first = gate.enter(0, 5, 1).unwrap();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                let _second = gate.enter(1, 10, 9).unwrap();
                tx.send(2).unwrap();
            });
            while gate.queue.lock().unwrap().len() < 2 {
                std::thread::yield_now();
            }
            s.spawn(|| {
                let _third = gate.enter(9, 12, 11).unwrap();
                tx.send(3).unwrap();
            });
            while gate.queue.lock().unwrap().len() < 3 {
                std::thread::yield_now();
            }
            s.spawn(|| {
                let _independent = gate.enter(12, 14, 14).unwrap();
            })
            .join()
            .unwrap();
            assert!(rx.try_recv().is_err());
            drop(first);
            assert_eq!(rx.recv().unwrap(), 2);
            assert_eq!(rx.recv().unwrap(), 3);
        });
    }
    #[test]
    fn panic_releases_permit() {
        let gate = Admission::default();
        assert!(
            std::panic::catch_unwind(|| {
                let _p = gate.enter(1, 2, 1).unwrap();
                panic!()
            })
            .is_err()
        );
        assert!(gate.queue.lock().unwrap().is_empty());
    }

    #[test]
    fn invalid_or_recursive_requests_do_not_queue() {
        let gate = Admission::default();
        assert_eq!(
            gate.enter(3, 1, 2).err().unwrap().kind(),
            io::ErrorKind::InvalidInput
        );
        let _first = gate.enter(0, 1, 1).unwrap();
        assert_eq!(
            gate.enter(2, 3, 3).err().unwrap().kind(),
            io::ErrorKind::WouldBlock
        );
        assert_eq!(gate.queue.lock().unwrap().len(), 1);
    }

    #[test]
    fn comparison_panic_cleans_waiter_and_allows_recovery() {
        #[derive(PartialEq, Eq)]
        struct Key(u8);
        impl Ord for Key {
            fn cmp(&self, other: &Self) -> std::cmp::Ordering {
                assert_ne!((self.0, other.0), (0, 3));
                self.0.cmp(&other.0)
            }
        }
        impl PartialOrd for Key {
            fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
                Some(self.cmp(other))
            }
        }
        let gate = Admission::default();
        let first = gate.enter(Key(0), Key(1), Key(1)).unwrap();
        std::thread::scope(|s| {
            assert!(
                s.spawn(|| {
                    let _p = gate.enter(Key(2), Key(4), Key(3)).unwrap();
                })
                .join()
                .is_err()
            );
        });
        drop(first);
        let last = gate.enter(Key(1), Key(2), Key(2)).unwrap();
        assert_eq!(last.depth(), 1);
    }
}
