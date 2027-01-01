//! The default buffer hook models the original streaming page encoder.
#![cfg(all(feature = "checksum", feature = "postcard"))]
use persist_collections::{Checked, DurableBPlusTree, Postcard, SnapshotFormat};
use serde::{Serialize, de::DeserializeOwned};
use std::{fs, io, path::Path};

type Format = Checked<Postcard>;
struct Streaming;

impl SnapshotFormat for Streaming {
    fn encode<T: Serialize + ?Sized>(writer: impl io::Write, data: &T) -> io::Result<()> {
        Format::encode(writer, data)
    }

    fn decode<T: DeserializeOwned>(reader: impl io::Read) -> io::Result<T> {
        Format::decode(reader)
    }
}

fn populate<F: SnapshotFormat>(path: &Path) -> io::Result<()> {
    let mut tree = DurableBPlusTree::<u64, String, F>::open(path, 1)?;
    tree.load_sorted(0, (0..512).map(|i| (i, format!("old-{i}"))))?;
    let mut batch = tree.begin_write();
    for i in (0..600).step_by(3) {
        batch.put(i, format!("new-{i}"));
    }
    batch.remove(4);
    batch.commit()?;
    Ok(())
}

#[test]
fn checked_pages_match_streaming_in_both_directions() -> io::Result<()> {
    let tmp = tempfile::tempdir()?;
    let a = tmp.path().join("stream");
    let b = tmp.path().join("buffer");
    populate::<Streaming>(&a)?;
    populate::<Format>(&b)?;
    for entry in fs::read_dir(&a)? {
        let file = entry?;
        if file.file_type()?.is_file() {
            assert!(fs::read(file.path())? == fs::read(b.join(file.file_name()))?);
        }
    }
    let old = DurableBPlusTree::<u64, String, Format>::open(&a, 1)?;
    let new = DurableBPlusTree::<u64, String, Streaming>::open(&b, 1)?;
    assert_eq!(old.range(&0, &600)?, new.range(&0, &600)?);
    assert_eq!(new.get(&4)?, None);
    assert_eq!(old.get(&597)?.as_deref(), Some("new-597"));
    Ok(())
}

#[test]
#[ignore = "release timing of encoding only, without filesystem calls"]
fn measure_checked_encoding() -> io::Result<()> {
    use std::{hint::black_box, time::Instant};
    let rows: Vec<_> = (0_u64..16)
        .map(|i| (i, format!("key-{i}"), vec![i; 24]))
        .collect();
    let mut reference = Vec::new();
    Format::encode(&mut reference, &rows)?;
    let mut out = Vec::with_capacity(reference.len());
    let mut samples = [Vec::new(), Vec::new()];
    for round in 0..32 {
        for i in [round % 2, 1 - round % 2] {
            let start = Instant::now();
            for _ in 0..1024 {
                out.clear();
                if i == 0 {
                    Format::encode(&mut out, black_box(&rows))?;
                } else {
                    Format::encode_into_vec(&mut out, black_box(&rows))?;
                }
                black_box(&out);
            }
            samples[i].push(start.elapsed().as_nanos() / 1024);
            assert_eq!(out, reference);
        }
    }
    for (name, mut times) in ["stream", "buffer"].into_iter().zip(samples) {
        times.sort_unstable();
        eprintln!("{name} ns/record p50={} p95={}", times[15], times[30]);
    }
    Ok(())
}
