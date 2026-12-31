//! Damaged input must end in an error or in a state that was really stored.
//!
//! Each test mutates valid bytes with a fixed seed and feeds them to a decoder.
//! A decoder may reject the input. It must not panic, and where a checksum
//! covers the data it must not return rows that no earlier write produced.
//! `CORRUPT_INPUT_CASES` scales the number of random mutations per input.
#![cfg(all(
    feature = "json",
    feature = "msgpack",
    feature = "postcard",
    feature = "checksum"
))]

use persist_collections::{
    CachePolicy, Checked, DurableBPlusTree, Json, MapChange, MessagePack, Postcard, SnapshotFormat,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    fs, io,
    panic::{AssertUnwindSafe, catch_unwind},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

fn cases(default: usize) -> usize {
    std::env::var("CORRUPT_INPUT_CASES")
        .ok()
        .and_then(|text| text.parse().ok())
        .unwrap_or(default)
}

/// One random edit: flipped bits, extreme integers, cuts, repeats and splices.
fn mutate(rng: &mut Rng, original: &[u8]) -> Vec<u8> {
    let mut bytes = original.to_vec();
    for _ in 0..=rng.below(3) {
        let len = bytes.len();
        let at = rng.below(len);
        match rng.below(9) {
            0 if len > 0 => bytes[at] ^= 1 << rng.below(8),
            1 if len > 0 => bytes[at] = rng.next() as u8,
            2 => bytes.truncate(at),
            3 => {
                let end = (at + 1 + rng.below(16)).min(len);
                bytes.drain(at..end);
            }
            4 => {
                let end = (at + 1 + rng.below(32)).min(len);
                let copy = bytes[at..end].to_vec();
                let to = rng.below(len + 1);
                bytes.splice(to..to, copy);
            }
            5 => {
                let noise: Vec<u8> = (0..1 + rng.below(12)).map(|_| rng.next() as u8).collect();
                bytes.splice(at..at, noise);
            }
            // Lengths, counts and offsets are the usual way to ask for too much.
            6 => {
                let end = (at + [1, 2, 4, 8][rng.below(4)]).min(len);
                bytes[at..end].fill(0xFF);
            }
            7 => {
                let end = (at + [1, 2, 4, 8][rng.below(4)]).min(len);
                bytes[at..end].fill(0);
            }
            8 => bytes.extend((0..1 + rng.below(40)).map(|_| rng.next() as u8)),
            _ => {}
        }
    }
    bytes
}

/// Every prefix and every single flipped bit, then random edits.
fn mutations(seed: u64, original: &[u8], random: usize) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = (0..original.len())
        .map(|n| original[..n].to_vec())
        .collect();
    for bit in 0..original.len() * 8 {
        let mut flipped = original.to_vec();
        flipped[bit / 8] ^= 1 << (bit % 8);
        out.push(flipped);
    }
    let mut rng = Rng(seed);
    out.extend((0..random).map(|_| mutate(&mut rng, original)));
    out
}

fn quiet<T>(run: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(run)).map_err(|panic| {
        panic
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| panic.downcast_ref::<&str>().map(|text| (*text).to_owned()))
            .unwrap_or_else(|| "panic".to_owned())
    })
}

// --- Snapshot formats, decoded in memory ------------------------------------

#[derive(Serialize, Deserialize, PartialEq, Debug, Clone)]
struct Row {
    id: u64,
    text: String,
    tags: Vec<String>,
    weight: Option<i32>,
}

#[derive(Serialize, Deserialize, PartialEq, Debug, Clone)]
struct Snapshot {
    next_id: u64,
    rows: Vec<Row>,
    index: BTreeMap<String, Vec<u64>>,
}

fn sample() -> Snapshot {
    let rows: Vec<Row> = (1..=6)
        .map(|id| Row {
            id,
            text: format!("row {id} \u{3042}"),
            tags: (0..id % 3).map(|n| format!("t{n}")).collect(),
            weight: (id % 2 == 0).then_some(-(id as i32) * 1000),
        })
        .collect();
    Snapshot {
        next_id: 7,
        index: rows
            .iter()
            .map(|row| (row.text.clone(), vec![row.id]))
            .collect(),
        rows,
    }
}

/// Returns how many damaged inputs decoded to a value other than the original.
fn snapshot_decoder<F: SnapshotFormat>(name: &str, checked: bool) -> usize {
    let value = sample();
    let mut bytes = Vec::new();
    F::encode(&mut bytes, &value).unwrap();
    assert_eq!(F::decode::<Snapshot>(&bytes[..]).unwrap(), value, "{name}");

    let mut changed = 0;
    for (case, input) in mutations(0x5EED, &bytes, cases(4000)).iter().enumerate() {
        if *input == bytes {
            continue;
        }
        let stream = quiet(|| F::decode::<Snapshot>(&input[..]))
            .unwrap_or_else(|panic| panic!("{name} case {case}: decode panicked: {panic}"));
        let slice = quiet(|| F::decode_slice::<Snapshot>(input))
            .unwrap_or_else(|panic| panic!("{name} case {case}: decode_slice panicked: {panic}"));
        // The trait promises that both entry points validate alike.
        assert_eq!(
            stream.as_ref().ok(),
            slice.as_ref().ok(),
            "{name} case {case}: decode and decode_slice disagree"
        );
        if let Ok(decoded) = stream {
            if checked {
                assert_eq!(
                    decoded, value,
                    "{name} case {case}: a checksum accepted damage"
                );
            }
            changed += usize::from(decoded != value);
        }
    }
    changed
}

#[test]
fn snapshot_decoders_reject_damage_without_panicking() {
    // Without a checksum a decoder can only reject what is not well formed.
    snapshot_decoder::<Json>("json", false);
    snapshot_decoder::<MessagePack>("msgpack", false);
    snapshot_decoder::<Postcard>("postcard", false);
    assert_eq!(snapshot_decoder::<Checked<Json>>("json-crc32", true), 0);
    assert_eq!(
        snapshot_decoder::<Checked<MessagePack>>("msgpack-crc32", true),
        0
    );
    assert_eq!(
        snapshot_decoder::<Checked<Postcard>>("postcard-crc32", true),
        0
    );
}

// --- Durable B+ trees, opened in process ------------------------------------

fn fixtures(commit: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(commit)
}

fn durable_history() -> [Vec<MapChange<u64, String>>; 3] {
    let put = |key: u64, text: &str| MapChange::Associate {
        key,
        value: format!("{text} {key}"),
    };
    [
        (1..=90).map(|key| put(key, "value")).collect(),
        (1..=90u64)
            .filter(|key| key % 7 == 0)
            .map(|key| MapChange::Remove { key })
            .chain(
                (1..=90)
                    .filter(|key| key % 40 == 1)
                    .map(|key| put(key, "updated")),
            )
            .collect(),
        (1000..=1010).map(|key| put(key, "late")).collect(),
    ]
}

/// Rows after each publication, starting with the empty tree.
fn durable_states() -> Vec<Vec<(u64, String)>> {
    let mut rows = BTreeMap::new();
    let mut states = vec![Vec::new()];
    for changes in durable_history() {
        for change in changes {
            match change {
                MapChange::Associate { key, value } => drop(rows.insert(key, value)),
                MapChange::Remove { key } => drop(rows.remove(&key)),
            }
        }
        states.push(rows.iter().map(|(k, v)| (*k, v.clone())).collect());
    }
    states
}

/// Page records carry no checksum of their own. With a plain format a changed
/// value can therefore decode, and only `Checked` formats promise detection.
fn durable_tree<F: SnapshotFormat>(name: &str, checked: bool) -> io::Result<()> {
    type Tree<F> = DurableBPlusTree<u64, String, F>;
    let states = durable_states();
    let dir = tempfile::tempdir()?;
    let source = dir.path().join("source");
    let mut tree = Tree::<F>::open(&source, 7)?;
    let mut generation = 0;
    for changes in durable_history() {
        generation = tree.publish(generation, changes)?;
    }
    assert_eq!(tree.range(&0, &u64::MAX)?, states[3], "{name}");
    drop(tree);
    let anchor = fs::read(source.join("anchor"))?;
    let pages = fs::read(source.join("pages.0"))?;
    let store = dir.path().join("tree");
    fs::create_dir(&store)?;

    let mut inputs = Vec::new();
    for damaged in mutations(0xA11C, &anchor, cases(150)) {
        inputs.push((damaged, pages.clone()));
    }
    let mut rng = Rng(0x9A6E5);
    for _ in 0..cases(250) {
        inputs.push((anchor.clone(), mutate(&mut rng, &pages)));
    }
    // The newest pages are the ones the current root reaches.
    for bit in 0..256 {
        let mut damaged = pages.clone();
        let at = damaged.len() - 1 - bit / 8 * 37 % damaged.len();
        damaged[at] ^= 1 << (bit % 8);
        inputs.push((anchor.clone(), damaged));
    }

    let (mut rejected, mut older) = (0, 0);
    for (case, (anchor, pages)) in inputs.iter().enumerate() {
        for entry in fs::read_dir(&store)? {
            fs::remove_file(entry?.path())?;
        }
        fs::write(store.join("anchor"), anchor)?;
        fs::write(store.join("pages.0"), pages)?;
        let read = quiet(|| -> io::Result<_> {
            let tree = Tree::<F>::open(&store, 7)?;
            let direct = tree.range(&0, &u64::MAX)?;
            let mut pin = tree.read_session(CachePolicy::Disabled)?;
            let pinned = pin.range(&0, &u64::MAX)?;
            Ok((tree.generation(), direct, pinned))
        })
        .unwrap_or_else(|panic| panic!("{name} case {case}: panicked: {panic}"));
        match read {
            Err(_) => rejected += 1,
            Ok((generation, direct, pinned)) => {
                assert_eq!(
                    direct, pinned,
                    "{name} case {case}: the two readers disagree"
                );
                assert!(
                    generation <= 3,
                    "{name} case {case}: generation {generation}"
                );
                if checked {
                    assert!(
                        states.get(generation as usize) == Some(&direct),
                        "{name} case {case}: generation {generation} returned rows that were never published"
                    );
                }
                older += usize::from(generation != 3);
            }
        }
    }
    // The mutations must reach both outcomes, or the test checks nothing.
    assert!(
        rejected > 0 && older > 0,
        "{name}: rejected {rejected}, older {older}"
    );
    Ok(())
}

#[test]
fn durable_trees_reject_damage_or_return_a_published_generation() -> io::Result<()> {
    durable_tree::<Json>("json", false)?;
    durable_tree::<MessagePack>("msgpack", false)?;
    durable_tree::<Postcard>("postcard", false)?;
    durable_tree::<Checked<Json>>("json-crc32", true)?;
    durable_tree::<Checked<MessagePack>>("msgpack-crc32", true)?;
    durable_tree::<Checked<Postcard>>("postcard-crc32", true)
}

// --- Command-line stores, read by the tool ----------------------------------

#[derive(Clone, Copy)]
enum Kind {
    Snapshot,
    WalLog,
    WalCheckpoint,
    Cow,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Snapshot => "snapshot",
            Kind::WalLog => "wal-log",
            Kind::WalCheckpoint => "wal-checkpoint",
            Kind::Cow => "cow",
        }
    }

    fn strategy(self) -> &'static str {
        match self {
            Kind::Snapshot => "snapshot",
            Kind::WalLog | Kind::WalCheckpoint => "wal",
            Kind::Cow => "cow-btree",
        }
    }

    /// Every row list the store held while the fixture was written.
    fn states(self) -> Vec<Value> {
        let names = |texts: &[&str]| texts.iter().map(|text| (*text).to_owned()).collect();
        let (inserts, deletes): (Vec<String>, Vec<u64>) = match self {
            Kind::Snapshot | Kind::WalLog => (names(&["first", "second", "third"]), vec![2]),
            Kind::WalCheckpoint => (names(&["first", "second", "third"]), vec![1]),
            Kind::Cow => (
                (1..=40).map(|i| format!("row {i}")).collect(),
                vec![2, 17, 40],
            ),
        };
        let mut rows: Vec<(u64, String)> = Vec::new();
        let mut states = vec![json!([])];
        let mut record = |rows: &[(u64, String)]| {
            states.push(
                rows.iter()
                    .map(|(id, text)| json!({"id": id, "text": text}))
                    .collect(),
            );
        };
        for (index, text) in inserts.into_iter().enumerate() {
            rows.push((index as u64 + 1, text));
            record(&rows);
        }
        for id in deletes {
            rows.retain(|row| row.0 != id);
            record(&rows);
        }
        states
    }
}

fn copy(from: &Path, to: &Path) -> io::Result<()> {
    if from.is_dir() {
        fs::create_dir_all(to)?;
        for entry in fs::read_dir(from)? {
            let entry = entry?;
            copy(&entry.path(), &to.join(entry.file_name()))?;
        }
        return Ok(());
    }
    fs::copy(from, to).map(drop)
}

/// Run `list` and report (success, stdout, stderr). A hang or a panic fails.
fn list(kind: Kind, format: &str, store: &Path, label: &str) -> (bool, Vec<u8>, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_persist-collections"))
        .args(["--strategy", kind.strategy(), "--format", format])
        .arg(store)
        .arg("list")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if started.elapsed() > Duration::from_secs(30) {
            child.kill().unwrap();
            panic!("{label}: list did not finish");
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    let output = child.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(
        output.status.code().is_some_and(|code| code != 101) && !stderr.contains("panicked"),
        "{label}: list crashed with {:?}: {stderr}",
        output.status
    );
    (output.status.success(), output.stdout, stderr)
}

fn command_line_store(kind: Kind, format: &str, checked: bool) -> io::Result<(usize, usize)> {
    let name = format!("{}.{format}", kind.name());
    let source = fixtures("e787f40").join(&name);
    let states = kind.states();
    let dir = tempfile::tempdir()?;
    let mut rng = Rng(0xC11 ^ name.len() as u64);
    let targets: Vec<PathBuf> = if source.is_dir() {
        let mut files: Vec<_> = fs::read_dir(&source)?
            .map(|entry| Ok(entry?.path()))
            .collect::<io::Result<_>>()?;
        files.sort();
        files
    } else {
        vec![source.clone()]
    };

    let (mut rejected, mut accepted) = (0, 0);
    for case in 0..cases(24) {
        let store = dir.path().join(format!("{case}"));
        copy(&source, &store)?;
        let target = &targets[case % targets.len()];
        let damaged = mutate(&mut rng, &fs::read(target)?);
        let path = if source.is_dir() {
            store.join(target.file_name().unwrap())
        } else {
            store.clone()
        };
        fs::write(&path, &damaged)?;
        let label = format!(
            "{name} case {case} ({})",
            path.file_name().unwrap().to_string_lossy()
        );

        let (success, stdout, stderr) = list(kind, format, &store, &label);
        if !success {
            assert!(
                !stderr.trim().is_empty(),
                "{label}: failed without a message"
            );
            rejected += 1;
            continue;
        }
        accepted += 1;
        let rows: Value = serde_json::from_slice(&stdout)
            .unwrap_or_else(|error| panic!("{label}: list printed invalid JSON: {error}"));
        if checked {
            assert!(
                states.contains(&rows),
                "{label}: list returned rows that were never stored: {rows}"
            );
        }
    }
    Ok((rejected, accepted))
}

#[test]
fn command_line_stores_reject_damage_or_list_a_stored_state() -> io::Result<()> {
    let formats = [
        "json",
        "msgpack",
        "postcard",
        "json-crc32",
        "msgpack-crc32",
        "postcard-crc32",
    ];
    let mut rejected = 0;
    for kind in [Kind::Snapshot, Kind::WalLog, Kind::WalCheckpoint, Kind::Cow] {
        for format in formats {
            // WAL frames, checkpoints and COW pages carry a checksum in every
            // format. A plain snapshot does not.
            let checked = !matches!(kind, Kind::Snapshot) || format.ends_with("crc32");
            rejected += command_line_store(kind, format, checked)?.0;
        }
    }
    assert!(rejected > 0);
    Ok(())
}
