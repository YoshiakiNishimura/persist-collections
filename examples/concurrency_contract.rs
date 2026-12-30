//! End-to-end durable increment. No batching, no retry of non-conflict errors.
use persist_collections::{DurableBPlusTree, Postcard, concurrency::*};
use std::{
    io,
    sync::{Barrier, Mutex, mpsc},
    thread,
    time::Instant,
};
type Tree = DurableBPlusTree<u64, u64, Postcard>;
const OPS: usize = 128;
const KEYS: usize = 64;
const ROUNDS: usize = 8;
type Reply = mpsc::SyncSender<io::Result<u64>>;
fn inc(c: &mut impl ConcurrencyContract<u64, u64>, key: u64) -> io::Result<u64> {
    c.update(key, |n| Some(n.unwrap_or_default() + 1))
}
fn trial(mode: usize, n: usize, hot: bool, round: usize) -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut tree = open()?;
    tree.load_sorted(0, (0..KEYS as u64).map(|k| (k, 0)))?;
    let start_generation = tree.generation();
    let mut owner = SingleOwner(tree);
    let external = Mutex::new(open()?);
    let internal = InternalLock::new(open()?);
    let barrier = Barrier::new(n + 1);
    let (tx, rx) = mpsc::channel::<(u64, Reply)>();
    let mut durations = vec![];
    let mut conflicts = 0;
    let mut elapsed = 0.;
    thread::scope(|scope| -> io::Result<()> {
        let actors = mode == 0 && n > 1;
        let mut direct = (mode == 0).then_some(&mut owner);
        if actors {
            let writer = direct.take().unwrap();
            scope.spawn(move || {
                for (k, ack) in rx {
                    let _ = ack.send(inc(writer, k));
                }
            });
        }
        let mut workers = Vec::new();
        for id in 0..n {
            let mut local = direct.take();
            let (barrier, external, mut internal) = (&barrier, &external, &internal);
            let tx = tx.clone();
            let mut mvcc = Mvcc(open().expect("open benchmark handle"));
            workers.push(scope.spawn(move || -> io::Result<_> {
                let (send, done) = mpsc::sync_channel(1);
                let mut times = Vec::with_capacity(OPS / n);
                let mut retries = 0;
                barrier.wait();
                barrier.wait();
                for i in 0..OPS / n {
                    let k = if hot { 0 } else { ((i * n + id) % KEYS) as u64 };
                    let t = Instant::now();
                    match mode {
                        0 if actors => {
                            tx.send((k, send.clone())).unwrap();
                            done.recv().unwrap()?;
                        }
                        0 => {
                            inc(local.as_deref_mut().unwrap(), k)?;
                        }
                        1 => {
                            let mut guard = external.lock().unwrap();
                            inc(&mut ExternalExclusive::new(&mut *guard), k)?;
                        }
                        2 => {
                            inc(&mut internal, k)?;
                        }
                        _ => {
                            let mut attempts = 0;
                            loop {
                                match inc(&mut mvcc, k) {
                                    Ok(_) => break,
                                    Err(e)
                                        if e.kind() == io::ErrorKind::WouldBlock
                                            && attempts < OPS =>
                                    {
                                        attempts += 1;
                                        retries += 1;
                                        thread::yield_now();
                                    }
                                    Err(e) => return Err(e),
                                }
                            }
                        }
                    }
                    times.push(t.elapsed().as_nanos());
                }
                Ok((times, retries, Instant::now()))
            }));
        }
        drop(tx);
        barrier.wait();
        let start = Instant::now();
        barrier.wait();
        for worker in workers {
            let (times, retries, end) = worker.join().unwrap()?;
            elapsed = f64::max(elapsed, end.duration_since(start).as_secs_f64());
            durations.extend(times);
            conflicts += retries;
        }
        Ok(())
    })?;
    let check = open()?;
    assert_eq!(check.generation(), start_generation + OPS as u64);
    for k in 0..KEYS {
        let want = if hot {
            if k == 0 { OPS } else { 0 }
        } else {
            OPS / KEYS
        };
        assert_eq!(check.get(&(k as u64))?, Some(want as u64));
    }
    for ns in durations {
        println!("{round},{n},{hot},{mode},{elapsed},{conflicts},{ns}");
    }
    Ok(())
}
fn main() -> io::Result<()> {
    for round in 0..ROUNDS {
        for (n, hot) in [(1, false), (4, false), (4, true)] {
            for i in 0..4 {
                trial((round + i) % 4, n, hot, round)?;
            }
        }
    }
    Ok(())
}
