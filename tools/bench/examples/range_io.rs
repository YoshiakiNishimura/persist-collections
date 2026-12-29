use persist_collections::{CachePolicy, DurableBPlusTree, Postcard};
use std::{env, io, time::Instant};
fn main() -> io::Result<()> {
    let args: Vec<_> = env::args().collect();
    let mut db = DurableBPlusTree::<u64, u64, Postcard>::open(&args[1], 1)?;
    const N: u64 = 16_000_000;
    if args[2] == "build" {
        return db
            .load_sorted(0, (0..N).map(|i| (i, i * 31 + 7)))
            .map(|_| ());
    }
    assert_eq!(db.len(), N);
    let mut session = db.read_session(CachePolicy::Disabled)?;
    let mut lat = Vec::new();
    let start = Instant::now();
    for i in 0..64 {
        let lo = ((i * 37) % 64) * 250_000 + 128;
        let hi = lo + 16383;
        let t = Instant::now();
        let rows = match args[2].as_str() {
            "direct" => session.range(&lo, &hi)?,
            "window" => session.range_with_read_ahead(&lo, &hi)?,
            _ => panic!("unknown mode"),
        };
        lat.push(t.elapsed().as_micros());
        assert_eq!(rows.len(), 16384);
        for (j, (k, v)) in rows.into_iter().enumerate() {
            assert_eq!(k, lo + j as u64);
            assert_eq!(v, k * 31 + 7);
        }
    }
    let total = start.elapsed().as_secs_f64();
    lat.sort_unstable();
    println!(
        "{},64,{:.3},{:.1},{},{}",
        args[2],
        total * 1000.,
        1048576. / total,
        lat[31],
        lat[60]
    );
    Ok(())
}
