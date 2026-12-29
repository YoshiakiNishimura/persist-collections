#![cfg(all(feature = "json", feature = "checksum"))]
use persist_collections::{IndexRecovery::Rebuild, IndexedWal, Json, WalInserts};
use std::{
    io,
    sync::{Barrier, Mutex},
    time::Instant,
};

fn exercise(mode: &str, n: usize) -> io::Result<()> {
    run_clients(mode, n, 8, 16)
}

fn run_clients(mode: &str, n: usize, clients: usize, limit: usize) -> io::Result<()> {
    timed_clients(mode, n, clients, limit, 0)
}
fn timed_clients(mode: &str, n: usize, clients: usize, limit: usize, wait: u64) -> io::Result<()> {
    let pool = std::env::var("WAL_POOL").as_deref() == Ok("on");
    run_with_pool(mode, n, clients, limit, wait, pool)
}

fn run_with_pool(
    mode: &str,
    n: usize,
    clients: usize,
    limit: usize,
    wait: u64,
    pool: bool,
) -> io::Result<()> {
    let limit = std::num::NonZeroUsize::new(limit).unwrap();
    let payload = std::env::var("WAL_BENCH_BYTES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(0);
    let dir = tempfile::tempdir()?;
    let db = Mutex::new(IndexedWal::<Json>::open(dir.path(), Rebuild)?);
    #[cfg(unix)]
    db.lock().unwrap().reuse_sync_workers(pool);
    #[cfg(not(unix))]
    assert!(!pool, "reusable sync workers require Unix");
    db.lock().unwrap().insert("warm".into())?;
    let (client, inbox) = WalInserts::channel(clients);
    let gate = Barrier::new(clients);
    let start = Instant::now();
    let mut replies = std::thread::scope(|scope| {
        let db = &db;
        let gate = &gate;
        let server = (mode != "mutex").then(|| {
            scope.spawn(move || {
                if mode == "prompt" {
                    return inbox.serve_prompt(
                        &mut db.lock().unwrap(),
                        limit,
                        std::time::Duration::from_micros(wait),
                    );
                }
                if mode == "demand" {
                    return inbox.serve_demand(
                        &mut db.lock().unwrap(),
                        limit,
                        std::time::Duration::from_micros(wait),
                    );
                }
                if mode == "adaptive" {
                    return inbox.serve_adaptive(
                        &mut db.lock().unwrap(),
                        limit,
                        std::time::Duration::from_micros(wait),
                    );
                }
                inbox.serve_with_window(
                    &mut db.lock().unwrap(),
                    limit,
                    std::time::Duration::from_micros(wait),
                )
            })
        });
        let threads: Vec<_> = (0..clients)
            .map(|worker| {
                let sender = client.clone();
                scope.spawn(move || {
                    let mut rows = Vec::new();
                    gate.wait();
                    for i in 0..n {
                        let text = format!("{worker}-{i:03}{}", "x".repeat(payload));
                        let t = Instant::now();
                        let id = if mode != "mutex" {
                            sender.insert(text.clone())
                        } else {
                            db.lock().unwrap().insert(text.clone())
                        }
                        .unwrap();
                        rows.push((id, text, t.elapsed().as_micros()));
                    }
                    rows
                })
            })
            .collect();
        drop(client);
        let rows = threads
            .into_iter()
            .flat_map(|t| t.join().unwrap())
            .collect::<Vec<_>>();
        if let Some(server) = server {
            server.join().unwrap().unwrap();
        }
        rows
    });
    let total = start.elapsed().as_secs_f64();
    drop(db);
    let reopened = IndexedWal::<Json>::open(dir.path(), Rebuild)?;
    let rows = reopened.records()?.source().restrict(..);
    replies.sort_by_key(|x| x.0);
    assert_eq!(rows.len(), clients * n + 1);
    for (row, (id, text, _)) in rows[1..].iter().zip(&replies) {
        assert_eq!((row.id(), row.text()), (*id, text.as_str()));
    }
    replies.sort_by_key(|x| x.2);
    let count = replies.len();
    if std::env::var_os("WAL_WAIT_US").is_some() {
        println!(
            "{mode},{count},{:.3},{:.1},{},{},{},{}",
            total * 1000.,
            count as f64 / total,
            replies[count / 2 - 1].2,
            replies[(count * 95).div_ceil(100) - 1].2,
            replies[(count * 99).div_ceil(100) - 1].2,
            replies[count - 1].2
        );
        return Ok(());
    }
    println!(
        "{mode},{count},{:.3},{:.1},{},{},{}",
        total * 1000.,
        count as f64 / total,
        replies[count / 2 - 1].2,
        replies[(count * 95).div_ceil(100) - 1].2,
        replies[count - 1].2
    );
    Ok(())
}

#[test]
fn queued_replies_match_reopened_rows() -> io::Result<()> {
    exercise("queued", 4)
}

#[test]
fn stopped_writer_rejects_before_submission() {
    let (client, inbox) = WalInserts::channel(1);
    drop(inbox);
    assert_eq!(
        client.insert("x".into()).unwrap_err().kind(),
        io::ErrorKind::BrokenPipe
    );
}

#[test]
#[ignore = "concurrent durable insert benchmark"]
fn concurrent_wal_latency() -> io::Result<()> {
    let mode = std::env::var("WAL_MODE").unwrap();
    assert!(matches!(mode.as_str(), "queued" | "mutex"));
    exercise(&mode, 16)
}

#[test]
#[ignore = "release: compare group limits"]
fn wide_wal_latency() -> io::Result<()> {
    let limit = std::env::var("WAL_LIMIT").unwrap().parse().unwrap();
    run_clients("queued", 8, 48, limit)
}

#[test]
fn custom_limits_preserve_reopened_rows() -> io::Result<()> {
    for limit in [1, 3, usize::MAX] {
        run_clients("queued", 2, 5, limit)?;
    }
    Ok(())
}

#[test]
#[ignore = "release: WAL queue collection window"]
fn window_wal_latency() -> io::Result<()> {
    let wait = std::env::var("WAL_WAIT_US").unwrap().parse().unwrap();
    for clients in [1, 8] {
        let policy = std::env::var("WAL_POLICY").unwrap_or_else(|_| "queued".into());
        assert!(matches!(
            policy.as_str(),
            "mutex" | "queued" | "fixed" | "adaptive" | "demand" | "prompt"
        ));
        timed_clients(&policy, 16, clients, 16, wait)?;
    }
    Ok(())
}

#[test]
fn optional_window_flushes_partial_and_full_groups() -> io::Result<()> {
    timed_clients("queued", 2, 1, 4, 200)?;
    timed_clients("queued", 2, 4, 2, 200)
}

#[test]
fn adaptive_replies_match_reopened_rows() -> io::Result<()> {
    for clients in [1, 8] {
        timed_clients("adaptive", 4, clients, 4, 200)?;
    }
    Ok(())
}

#[test]
fn demand_replies_match_reopened_rows() -> io::Result<()> {
    for clients in [1, 8] {
        for limit in [3, 16] {
            timed_clients("demand", 4, clients, limit, 200)?;
            timed_clients("prompt", 4, clients, limit, 200)?;
        }
    }
    Ok(())
}

#[cfg(unix)]
#[test]
fn reused_workers_preserve_prompt_replies_after_reopen() -> io::Result<()> {
    run_with_pool("prompt", 4, 1, 16, 2000, true)?;
    run_with_pool("prompt", 4, 8, 16, 2000, true)
}
