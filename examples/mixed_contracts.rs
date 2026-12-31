//! Mixed point reads and durable increments. No batching, no retry of non-conflict errors.
use persist_collections::{DurableBPlusTree, Postcard, concurrency::*};
use std::{
    io,
    sync::{Barrier, Mutex, mpsc},
    thread,
    time::Instant,
};
type Tree = DurableBPlusTree<u64, u64, Postcard>;
const RETRY_LIMIT: usize = 160;
const KEYS: usize = 64;
const ROUNDS: usize = 4;
type Reply = mpsc::SyncSender<io::Result<u64>>;
fn run_op(c: &mut impl ConcurrencyContract<u64, u64>, key: u64, read: bool) -> io::Result<u64> {
    if read {
        return c.read(&key)?.ok_or_else(|| io::Error::other("missing key"));
    }
    c.update(key, |n| Some(n.unwrap_or_default() + 1))
}
// Ten operations per block (100 for 99% reads), two blocks form a balanced hot/cold pair.
fn op(i: usize, id: usize, n: usize, reads: usize, hot: usize) -> (u64, bool) {
    let period = if reads == 99 { 100 } else { 10 };
    let slot = (i + id * 3) % period;
    let shared = hot == 100 || (hot == 50 && (i / period + id + slot).is_multiple_of(2));
    let key = if shared {
        0
    } else {
        1 + id + n * (i % ((KEYS - 1) / n))
    };
    (key as u64, slot < reads * period / 100)
}
fn trial(
    mode: usize,
    n: usize,
    hot: usize,
    reads: usize,
    round: usize,
    ops: usize,
) -> io::Result<()> {
    let dir = tempfile::tempdir()?;
    let open = || Tree::open(dir.path(), 1);
    let mut tree = open()?;
    tree.load_sorted(0, (0..KEYS as u64).map(|k| (k, 0)))?;
    let start_generation = tree.generation();
    let mut owner = SingleOwner(tree);
    let external = Mutex::new(open()?);
    let internal = InternalLock::new(open()?);
    let barrier = Barrier::new(n + 1);
    let (tx, rx) = mpsc::channel::<(u64, bool, Reply)>();
    let mut durations = vec![];
    let mut conflicts = 0;
    let mut elapsed = 0.;
    thread::scope(|scope| -> io::Result<()> {
        let actors = mode == 0 && n > 1;
        let mut direct = (mode == 0).then_some(&mut owner);
        if actors {
            let writer = direct.take().unwrap();
            scope.spawn(move || {
                for (k, read, ack) in rx {
                    let _ = ack.send(run_op(writer, k, read));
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
                let mut times = Vec::with_capacity(ops / n);
                let mut retries = 0;
                barrier.wait();
                barrier.wait();
                for i in 0..ops / n {
                    let (k, read) = op(i, id, n, reads, hot);
                    let t = Instant::now();
                    match mode {
                        0 if actors => {
                            tx.send((k, read, send.clone())).unwrap();
                            done.recv().unwrap()?;
                        }
                        0 => {
                            run_op(local.as_deref_mut().unwrap(), k, read)?;
                        }
                        1 => {
                            let mut guard = external.lock().unwrap();
                            run_op(&mut ExternalExclusive::new(&mut *guard), k, read)?;
                        }
                        2 => {
                            run_op(&mut internal, k, read)?;
                        }
                        _ => {
                            let mut attempts = 0;
                            loop {
                                match run_op(&mut mvcc, k, read) {
                                    Ok(_) => break,
                                    Err(e)
                                        if e.kind() == io::ErrorKind::WouldBlock
                                            && attempts < RETRY_LIMIT =>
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
                    times.push((read, t.elapsed().as_nanos()));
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
    let mut expected = [0u64; KEYS];
    for id in 0..n {
        for i in 0..ops / n {
            let (k, read) = op(i, id, n, reads, hot);
            if !read {
                expected[k as usize] += 1;
            }
        }
    }
    assert_eq!(
        check.generation(),
        start_generation + expected.iter().sum::<u64>()
    );
    for (k, want) in expected.into_iter().enumerate() {
        assert_eq!(check.get(&(k as u64))?, Some(want));
    }
    for (read, ns) in durations {
        println!("{round},{n},{hot},{reads},{mode},{elapsed},{conflicts},{read},{ns}");
    }
    Ok(())
}
fn main() -> io::Result<()> {
    let extended = std::env::args().any(|v| v == "--read-heavy");
    let mixes: &[(usize, usize)] = if extended {
        &[(99, 1600), (100, 16000)]
    } else {
        &[(0, 160), (50, 160), (90, 160), (100, 160)]
    };
    for round in 0..ROUNDS {
        for n in [1, 4, 8] {
            for hot in [0, 50, 100] {
                for &(reads, ops) in mixes {
                    for i in 0..4 {
                        trial((round + i) % 4, n, hot, reads, round, ops)?;
                    }
                }
            }
        }
    }
    Ok(())
}
