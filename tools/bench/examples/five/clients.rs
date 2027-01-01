use std::time::Instant;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
// Identical FIFO owner for every engine. Input is indexed by dequeue order,
// so scheduling cannot change the sequence of keys written to storage.
pub(crate) fn clients_run(
    mut put: impl FnMut(usize, usize) -> Result<bool>,
    len: usize,
    clients: usize,
    limit: usize,
) -> Result<()> {
    use std::{
        io::Write,
        sync::{Barrier, mpsc},
        thread,
    };
    const WARM: usize = 32;
    assert!(clients > 0 && limit > 0 && len > WARM);
    let count = len - WARM;
    assert!(count.is_multiple_of(clients));
    for i in 0..WARM {
        assert!(put(i, i + 1)?);
    }
    let gate = Barrier::new(clients + 1);
    let (tx, rx) = mpsc::channel::<usize>();
    let mut ack = Vec::with_capacity(clients);
    let mut groups = Vec::with_capacity(count);
    let clock = Instant::now();
    let samples = thread::scope(|scope| -> Result<_> {
        let mut jobs = Vec::new();
        for id in 0..clients {
            let (reply, done) = mpsc::channel::<()>();
            ack.push(reply);
            let tx = tx.clone();
            let gate = &gate;
            jobs.push(scope.spawn(move || {
                let mut samples = Vec::with_capacity(count / clients);
                gate.wait();
                for _ in 0..count / clients {
                    let start = clock.elapsed().as_nanos();
                    tx.send(id).unwrap();
                    done.recv().unwrap();
                    samples.push((start, clock.elapsed().as_nanos()));
                }
                samples
            }));
        }
        drop(tx);
        let mut pending = Vec::with_capacity(clients);
        let mut pos = WARM;
        gate.wait();
        // Drop reply handles before scoped joins on all failure paths.
        let reply = ack;
        while pos < len {
            pending.clear();
            pending.push(rx.recv()?);
            while pending.len() < limit {
                let Ok(id) = rx.try_recv() else { break };
                pending.push(id);
            }
            let end = pos + pending.len();
            assert!(put(pos, end)?);
            groups.push(pending.len());
            for &id in &pending {
                reply[id].send(())?;
            }
            pos = end;
        }
        Ok(jobs
            .into_iter()
            .map(|job| job.join().unwrap())
            .collect::<Vec<_>>())
    })?;
    for n in groups {
        print!("{n} ");
    }
    println!();
    for times in samples {
        for (start, end) in times {
            println!("{start} {end}");
        }
    }
    println!("ready");
    std::io::stdout().flush()?;
    loop {
        thread::park();
    }
}
