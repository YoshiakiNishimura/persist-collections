#![cfg(feature = "postcard")]

use persist_collections::{
    CachePolicy, ConcurrencyControl::VersionHistory, DurableBPlusTree, Postcard,
};
use std::{io, time::Instant};

#[test]
#[ignore = "manual release-mode MVCC measurement"]
fn history_validation_latency() -> io::Result<()> {
    const ROWS: u64 = 8192;
    const REPEATS: usize = 25;
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, u64, Postcard>::open(dir.path(), 1);
    let mut writer = open()?;
    let mut readers = (0..2 * (REPEATS + 1))
        .map(|_| open())
        .collect::<io::Result<Vec<_>>>()?;
    let mut transactions = Vec::new();
    for (i, reader) in readers.iter_mut().enumerate() {
        let mut tx = reader.begin_transaction(VersionHistory, CachePolicy::Disabled)?;
        if i % 2 == 0 {
            assert_eq!(tx.get(&(ROWS / 2))?, None);
        } else {
            assert!(tx.range(&0, &(ROWS - 1))?.is_empty());
        }
        transactions.push(tx);
    }
    writer.load_sorted(0, (0..ROWS).map(|k| (k, k * 31 + 7)))?;
    let mut times = [Vec::new(), Vec::new()];
    for (i, tx) in transactions.into_iter().enumerate() {
        let start = Instant::now();
        let result = tx.commit();
        let elapsed = start.elapsed();
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::WouldBlock);
        if i >= 2 {
            times[i % 2].push(elapsed);
        }
    }
    for (case, mut samples) in ["point", "range"].into_iter().zip(times) {
        samples.sort_unstable();
        println!(
            "history {case} median_ns={}",
            samples[REPEATS / 2].as_nanos()
        );
    }
    Ok(())
}
