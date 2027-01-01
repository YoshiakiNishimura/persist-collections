//! Linux file-level control for the 128-update pinned benchmark. No DB recovery.
use persist_bench::cast;
#[cfg(target_os = "linux")]
fn main() -> std::io::Result<()> {
    use rustix::fs::{FallocateFlags, fallocate};
    use std::{
        fs::{self, File},
        io::{Seek, Write},
        time::Instant,
    };
    const N: usize = 128;
    const MODES: [&str; 5] = ["grow", "keep", "sparse", "reserve", "zero"];
    println!("round,bytes,mode,prep_ns,step,write_ns,sync_ns");
    for r in 0..2 * MODES.len() {
        // PCR1 header + two one-byte values + CRC, then double for a nonzero encoding.
        for size in if r % 2 == 0 { [34, 68] } else { [68, 34] } {
            let len = N * size;
            let data: Vec<_> = (0..N)
                .map(|i| vec![cast::low_u8(i as u64) + 1; size])
                .collect();
            for j in 0..MODES.len() {
                let idx = if r < MODES.len() {
                    j
                } else {
                    MODES.len() - 1 - j
                };
                let mode = MODES[(idx + r) % MODES.len()];
                let dir = tempfile::tempdir()?;
                let path = dir.path().join("log");
                let start = Instant::now();
                let mut f = File::create_new(&path)?;
                match mode {
                    "keep" => fallocate(&f, FallocateFlags::KEEP_SIZE, 0, len as u64)?,
                    "sparse" => f.set_len(len as u64)?,
                    "reserve" => fallocate(&f, FallocateFlags::empty(), 0, len as u64)?,
                    "zero" => {
                        f.write_all(&vec![0; len])?;
                        f.rewind()?;
                    }
                    "grow" => (),
                    _ => unreachable!(),
                }
                f.sync_all()?;
                File::open(dir.path())?.sync_all()?;
                let prep = start.elapsed().as_nanos();
                assert_eq!(
                    f.metadata()?.len(),
                    if matches!(mode, "grow" | "keep") {
                        0
                    } else {
                        len as u64
                    }
                );
                let mut samples = Vec::with_capacity(N);
                for frame in &data {
                    let t = Instant::now();
                    f.write_all(frame)?;
                    let write = t.elapsed();
                    let t = Instant::now();
                    f.sync_data()?;
                    samples.push((write.as_nanos(), t.elapsed().as_nanos()));
                }
                drop(f);
                assert_eq!(fs::read(path)?, data.concat());
                for (i, (write, sync)) in samples.into_iter().enumerate() {
                    println!("{},{size},{mode},{prep},{},{write},{sync}", r + 1, i + 1);
                }
            }
        }
    }
    Ok(())
}
#[cfg(not(target_os = "linux"))]
fn main() {
    panic!("Linux only")
}
