//! Process-local scheduling experiment. MVCC validation remains mandatory.
use std::sync::{Arc, Condvar, Mutex};

struct Request<K> {
    low: K,
    high: K,
    write: K,
}
impl<K: Ord> Request<K> {
    fn conflicts(&self, other: &Self) -> bool {
        self.write == other.write
            || (self.low <= other.write && other.write <= self.high)
            || (other.low <= self.write && self.write <= other.high)
    }
}

/// Earlier incompatible requests take precedence, including queued waiters.
/// Disjoint requests can pass. Do not acquire recursively on the same queue.
#[derive(Default)]
pub(super) struct Admission<K> {
    probes: std::sync::atomic::AtomicUsize,
    blocked: std::sync::atomic::AtomicUsize,
    peak: std::sync::atomic::AtomicUsize,
    queue: Mutex<Vec<Arc<Request<K>>>>,
    changed: Condvar,
}

#[must_use]
pub(super) struct Permit<'a, K>(&'a Admission<K>, Arc<Request<K>>);

impl<K: Ord> Admission<K> {
    pub(super) fn stats(&self) -> [usize; 3] {
        [&self.probes, &self.blocked, &self.peak]
            .map(|n| n.load(std::sync::atomic::Ordering::Relaxed))
    }
    pub(super) fn enter(&self, low: K, high: K, write: K) -> Permit<'_, K> {
        assert!(low <= high);
        let req = Arc::new(Request { low, high, write });
        let mut queue = self.queue.lock().unwrap();
        queue.push(req.clone());
        let mut probes = 0;
        let mut waited = false;
        let depth = queue.len();
        while queue.iter().take_while(|r| !Arc::ptr_eq(r, &req)).any(|r| {
            probes += 1;
            r.conflicts(&req)
        }) {
            waited = true;
            queue = self.changed.wait(queue).unwrap();
        }
        drop(queue);
        use std::sync::atomic::Ordering::Relaxed;
        self.probes.fetch_add(probes, Relaxed);
        self.blocked.fetch_add(usize::from(waited), Relaxed);
        self.peak.fetch_max(depth, Relaxed);
        Permit(self, req)
    }
}
impl<K> Drop for Permit<'_, K> {
    fn drop(&mut self) {
        self.0
            .queue
            .lock()
            .unwrap()
            .retain(|r| !Arc::ptr_eq(r, &self.1));
        self.0.changed.notify_all();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn earlier_waiters_prevent_overtaking() {
        let gate = Admission::default();
        let first = gate.enter(0, 5, 1);
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::scope(|s| {
            s.spawn(|| {
                let _second = gate.enter(1, 10, 9);
                tx.send(2).unwrap();
            });
            while gate.queue.lock().unwrap().len() < 2 {
                std::thread::yield_now();
            }
            s.spawn(|| {
                let _third = gate.enter(9, 12, 11);
                tx.send(3).unwrap();
            });
            while gate.queue.lock().unwrap().len() < 3 {
                std::thread::yield_now();
            }
            let _independent = gate.enter(12, 14, 14);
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
                let _p = gate.enter(1, 2, 1);
                panic!()
            })
            .is_err()
        );
        assert!(gate.queue.lock().unwrap().is_empty());
    }
}
