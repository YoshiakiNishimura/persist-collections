mod optimizer;
pub use optimizer::{ReplicationCost, ReplicationPlan, ReplicationTuning};
mod units;
use crate::record_store::{StoreLock, lock};
use persist_collections_proof_kernel::replica::{self, Barrier, Outcome};
use serde::{Deserialize, Serialize};
use std::{
    fs::{self, File},
    io::{self, Read},
    path::{Path, PathBuf},
};
pub use units::ReplicationUnit;
fn invalid() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid replica set")
}
/// Strict byte majority for one immutable payload. Missing slots still count.
#[derive(Clone, Copy, Default, Debug, Serialize, Deserialize, PartialEq, Eq)]
pub enum Replication {
    /// Two identical copies out of three. Tolerates one faulty slot.
    #[default]
    Majority3,
    /// Three identical copies out of five. Tolerates two faulty slots.
    Majority5,
}

impl Replication {
    pub fn width(self) -> usize {
        match self {
            Self::Majority3 => 3,
            Self::Majority5 => 5,
        }
    }

    pub fn select(self, slots: &[Option<Vec<u8>>]) -> io::Result<&[u8]> {
        if slots.len() != self.width() {
            return Err(invalid());
        }
        slots
            .iter()
            .flatten()
            .find(|candidate| {
                slots
                    .iter()
                    .flatten()
                    .filter(|other| other == candidate)
                    .count()
                    > self.width() / 2
            })
            .map(Vec::as_slice)
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "no identical majority for replicated payload",
                )
            })
    }
}

// A published name is the commit record. Width is bound to each generation.
#[derive(Clone, Copy)]
struct Generation {
    unit: ReplicationUnit,
    number: u64,
    policy: Replication,
}
impl Generation {
    fn name(self) -> String {
        format!(
            "gen-{:020}-{}{}",
            self.number,
            self.policy.width(),
            self.unit.suffix()
        )
    }
    fn parse(name: &str) -> io::Result<Self> {
        let (number, width) = name
            .strip_prefix("gen-")
            .and_then(|s| s.split_once('-'))
            .ok_or_else(invalid)?;
        let (width, unit) = match width.split_once('-') {
            None => (width, ReplicationUnit::Whole),
            Some((w, "p")) => (w, ReplicationUnit::Page),
            Some((w, "l")) => (w, ReplicationUnit::Log),
            Some((w, "d")) => (w, ReplicationUnit::Differential),
            _ => return Err(invalid()),
        };
        let generation = Self {
            unit,
            number: number.parse().map_err(|_| invalid())?,
            policy: match width {
                "3" => Replication::Majority3,
                "5" => Replication::Majority5,
                _ => return Err(invalid()),
            },
        };
        if generation.name() != name || generation.number == 0 {
            return Err(invalid());
        }
        Ok(generation)
    }
}

/// Exclusive, generation-based replication of an opaque byte string (e.g. metadata).
/// Use a dedicated existing directory. One write publishes one complete generation.
pub struct ReplicatedBytes {
    _lock: StoreLock,
    root: PathBuf,
    current: Generation,
    failed: bool,
    optimizer: Option<optimizer::Optimizer>,
}

impl ReplicatedBytes {
    fn acquire(path: &Path) -> io::Result<(StoreLock, PathBuf, Option<Generation>)> {
        let root = fs::canonicalize(path)?;
        let guard = lock(&root.join("replicas"), false)?;
        File::open(&root)?.sync_all()?;
        let mut latest: Option<Generation> = None;
        for entry in fs::read_dir(&root)? {
            let entry = entry?;
            let name = entry.file_name();
            let name = name.to_str().ok_or_else(invalid)?;
            if name == "replicas.lock" || name.starts_with(".replica-") {
                continue;
            }
            if !entry.file_type()?.is_dir() {
                return Err(invalid());
            }
            let g = Generation::parse(name)?;
            if let Some(old) = latest
                && (old.policy != g.policy || old.number == g.number)
            {
                return Err(invalid());
            }
            if latest.is_none_or(|old| old.number < g.number) {
                latest = Some(g)
            }
        }
        Ok((guard, root, latest))
    }
    pub fn create(path: impl AsRef<Path>, policy: Replication, bytes: &[u8]) -> io::Result<Self> {
        Self::create_with_unit(path, policy, ReplicationUnit::Whole, bytes)
    }
    /// Choose the replication layout independently of the copy count.
    pub fn create_with_unit(
        path: impl AsRef<Path>,
        policy: Replication,
        unit: ReplicationUnit,
        bytes: &[u8],
    ) -> io::Result<Self> {
        let (guard, root, existing) = Self::acquire(path.as_ref())?;
        if existing.is_some() {
            return Err(io::ErrorKind::AlreadyExists.into());
        }
        let mut set = Self {
            _lock: guard,
            root,
            current: Generation {
                number: 0,
                policy,
                unit,
            },
            failed: false,
            optimizer: None,
        };
        set.write(bytes)?;
        Ok(set)
    }
    pub fn open(path: impl AsRef<Path>) -> io::Result<Self> {
        Self::open_with_bytes(path.as_ref()).map(|(store, _)| store)
    }
    pub(crate) fn open_with_bytes(path: &Path) -> io::Result<(Self, Vec<u8>)> {
        let (guard, root, current) = Self::acquire(path)?;
        let store = Self {
            _lock: guard,
            root,
            current: current.ok_or_else(invalid)?,
            failed: false,
            optimizer: None,
        };
        let bytes = store.read()?;
        Ok((store, bytes))
    }
    pub fn generation(&self) -> u64 {
        self.current.number
    }
    pub fn policy(&self) -> Replication {
        self.current.policy
    }
    pub fn unit(&self) -> ReplicationUnit {
        self.current.unit
    }
    pub fn read(&self) -> io::Result<Vec<u8>> {
        units::read(
            &self.root.join(self.current.name()),
            self.current,
            self.envelope()?,
        )
    }
    fn envelope(&self) -> io::Result<Vec<u8>> {
        if self.failed {
            return Err(io::Error::other("reopen after uncertain publication"));
        }
        let dir = self.root.join(self.current.name());
        // A single corrupt sparse file must not determine the allocation size.
        let sizes: Vec<_> = (0..self.policy().width())
            .map(|i| {
                let meta = fs::symlink_metadata(dir.join(i.to_string())).ok()?;
                meta.is_file().then_some(meta.len())
            })
            .collect();
        let size = *sizes
            .iter()
            .flatten()
            .find(|n| sizes.iter().flatten().filter(|m| m == n).count() > sizes.len() / 2)
            .ok_or_else(invalid)?;
        let slots: Vec<_> = sizes
            .into_iter()
            .enumerate()
            .map(|(i, n)| {
                if n != Some(size) {
                    return None;
                }
                let mut data = Vec::new();
                File::open(dir.join(i.to_string()))
                    .ok()?
                    .take(size)
                    .read_to_end(&mut data)
                    .ok()?;
                Some(data)
            })
            .collect();
        let envelope = self.policy().select(&slots)?;
        let (content, crc) = envelope.split_last_chunk::<4>().ok_or_else(invalid)?;
        if crc32fast::hash(content) != u32::from_le_bytes(*crc) {
            return Err(invalid());
        }
        Ok(content
            .strip_prefix(self.current.name().as_bytes())
            .ok_or_else(invalid)?
            .to_vec())
    }
    pub fn write(&mut self, bytes: &[u8]) -> io::Result<()> {
        let Some(mut optimizer) = self.optimizer.take() else {
            return self.publish(bytes, self.unit(), false);
        };
        let result = (|| {
            let sample = units::observe(
                &self.root.join(self.current.name()),
                self.current,
                self.envelope()?,
                bytes,
            )?;
            let available = optimizer.available(&self.root)?;
            optimizer.install(sample, self.policy().width(), available, |unit| {
                self.publish(bytes, unit, false)
            })
        })();
        self.optimizer = Some(optimizer);
        result
    }
    /// Start a fresh, session-local observation stream on subsequent writes.
    pub fn enable_adaptive(&mut self, tuning: ReplicationTuning) {
        self.optimizer = Some(optimizer::Optimizer::new(self.unit(), tuning));
    }
    pub fn disable_adaptive(&mut self) {
        self.optimizer = None;
    }
    /// The last successfully published plan. Scores are estimates.
    pub fn replication_plan(&self) -> Option<&ReplicationPlan> {
        self.optimizer.as_ref()?.plan.as_ref()
    }
    /// Publish a fresh, independent generation. Reopen discovers its layout.
    pub fn set_unit(&mut self, unit: ReplicationUnit) -> io::Result<()> {
        self.publish(&self.read()?, unit, true)?;
        self.disable_adaptive();
        Ok(())
    }
    fn publish(&mut self, bytes: &[u8], unit: ReplicationUnit, fresh: bool) -> io::Result<()> {
        if self.failed {
            return Err(io::Error::other("reopen after uncertain publication"));
        }
        let next = Generation {
            number: self.generation().checked_add(1).ok_or_else(invalid)?,
            policy: self.policy(),
            unit,
        };
        let staging = tempfile::Builder::new()
            .prefix(".replica-stage-")
            .tempdir_in(&self.root)?;
        let five = matches!(next.policy, Replication::Majority5);
        let mut files = PublicationFiles {
            db: self,
            next,
            fresh,
            staging: staging.path(),
            bytes,
            name: next.name(),
            manifest: None,
            trailer: [0; 4],
            parent: None,
            error: None,
        };
        match replica::publish(&mut files, five) {
            Outcome::Published => Ok(()),
            Outcome::Uncertain | Outcome::Rejected => Err(files.error.unwrap_or_else(invalid)),
        }
    }
    /// Repair lost copies by publishing a fresh generation, never by patching live slots.
    pub fn repair(&mut self) -> io::Result<()> {
        self.publish(&self.read()?, self.unit(), true)
    }
}

struct PublicationFiles<'a> {
    db: &'a mut ReplicatedBytes,
    next: Generation,
    fresh: bool,
    staging: &'a Path,
    bytes: &'a [u8],
    name: String,
    manifest: Option<Vec<u8>>,
    trailer: [u8; 4],
    parent: Option<File>,
    error: Option<io::Error>,
}
impl replica::Publication for PublicationFiles<'_> {
    fn run(&mut self, op: Barrier) -> bool {
        match self.perform(op) {
            Ok(()) => true,
            Err(e) => {
                self.error = Some(e);
                false
            }
        }
    }
}
impl PublicationFiles<'_> {
    fn perform(&mut self, op: Barrier) -> io::Result<()> {
        match op {
            Barrier::Stage => {
                if self.next.unit != ReplicationUnit::Whole {
                    let old = self.db.root.join(self.db.current.name());
                    let prior = if !self.fresh
                        && self.db.generation() > 0
                        && self.db.unit() == self.next.unit
                    {
                        Some((old.as_path(), self.db.current, self.db.envelope()?))
                    } else {
                        None
                    };
                    self.manifest = Some(units::stage(self.staging, self.next, prior, self.bytes)?);
                }
                let mut crc = crc32fast::Hasher::new();
                crc.update(self.name.as_bytes());
                crc.update(self.manifest.as_deref().unwrap_or(self.bytes));
                self.trailer = crc.finalize().to_le_bytes();
            }
            Barrier::Slot(i) => {
                let mut slot = File::create_new(self.staging.join(i.to_string()))?;
                crate::byte_writer::exact(&mut slot, self.name.as_bytes())?;
                #[cfg(test)]
                cut("partial");
                crate::byte_writer::exact(
                    &mut slot,
                    self.manifest.as_deref().unwrap_or(self.bytes),
                )?;
                crate::byte_writer::exact(&mut slot, &self.trailer)?;
                slot.sync_all()?;
            }
            Barrier::SyncStage => {
                File::open(self.staging)?.sync_all()?;
                #[cfg(test)]
                cut("staged");
            }
            Barrier::Rename => {
                self.parent = Some(File::open(&self.db.root)?);
                let target = self.db.root.join(&self.name);
                if target.try_exists()? {
                    return Err(invalid());
                }
                fs::rename(self.staging, target)?;
                self.db.failed = true;
                #[cfg(test)]
                cut("renamed");
            }
            Barrier::SyncParent => {
                self.parent
                    .as_ref()
                    .ok_or_else(invalid)?
                    .sync_all()
                    .map_err(|e| io::Error::other(crate::SaveOutcomeUnknown::new(e)))?;
                #[cfg(test)]
                cut("synced");
            }
            Barrier::Retire => {
                self.db.failed = false;
                let old = std::mem::replace(&mut self.db.current, self.next);
                if old.number != 0 {
                    fs::remove_dir_all(self.db.root.join(old.name()))?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
fn cut(point: &str) {
    if std::env::var("PC_REPLICA_CUT").as_deref() == Ok(point) {
        std::process::exit(82)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    #[test]
    fn child() {
        if let Some(root) = std::env::var_os("PC_REPLICA_PATH") {
            let mut db = ReplicatedBytes::open(root).unwrap();
            if std::env::var_os("PC_AUTO_REPLICA").is_some() {
                db.enable_adaptive(ReplicationTuning {
                    staging_limit: Some(18000),
                    ..Default::default()
                });
            }
            db.write(b"new").unwrap();
            panic!("missed crash");
        }
    }
    #[test]
    fn crash_during_automatic_switch() -> io::Result<()> {
        for (point, committed) in [
            ("partial", false),
            ("staged", false),
            ("renamed", true),
            ("synced", true),
        ] {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            drop(ReplicatedBytes::create_with_unit(
                root,
                Replication::Majority3,
                ReplicationUnit::Page,
                b"old",
            )?);
            let child = Command::new(std::env::current_exe()?)
                .args(["--exact", "replication::tests::child"])
                .env("PC_REPLICA_PATH", root)
                .env("PC_AUTO_REPLICA", "1")
                .env("PC_REPLICA_CUT", point)
                .output()?;
            assert_eq!(child.status.code(), Some(82));
            let db = ReplicatedBytes::open(root)?;
            assert_eq!(
                db.unit(),
                if committed {
                    ReplicationUnit::Whole
                } else {
                    ReplicationUnit::Page
                }
            );
            assert_eq!(db.read()?, if committed { b"new" } else { b"old" });
        }
        Ok(())
    }
    #[test]
    fn recovery_at_publication_barriers() -> io::Result<()> {
        for unit in [
            ReplicationUnit::Whole,
            ReplicationUnit::Page,
            ReplicationUnit::Log,
            ReplicationUnit::Differential,
        ] {
            for point in ["part", "partial", "staged", "renamed", "synced"] {
                if point == "part" && unit == ReplicationUnit::Whole {
                    continue;
                }
                for reverted in [false, true] {
                    if reverted && point != "renamed" {
                        continue;
                    }
                    let tmp = tempfile::tempdir()?;
                    let root = tmp.path();
                    drop(ReplicatedBytes::create_with_unit(
                        root,
                        Replication::Majority3,
                        unit,
                        b"old",
                    )?);
                    let status = Command::new(std::env::current_exe()?)
                        .args(["--exact", "replication::tests::child"])
                        .env("PC_REPLICA_PATH", root)
                        .env("PC_REPLICA_CUT", point)
                        .output()?;
                    assert_eq!(status.status.code(), Some(82));
                    let next = Generation {
                        number: 2,
                        unit,
                        policy: Replication::Majority3,
                    };
                    if reverted {
                        fs::rename(root.join(next.name()), root.join(".replica-stage-reverted"))?;
                    }
                    let published = matches!(point, "renamed" | "synced") && !reverted;
                    let head = Generation {
                        number: if published { 2 } else { 1 },
                        ..next
                    };
                    fs::remove_file(root.join(head.name()).join("1"))?;
                    let mut db = ReplicatedBytes::open(root)?;
                    assert_eq!(db.read()?, if published { b"new" } else { b"old" });
                    db.repair()?;
                    drop(db);
                    assert_eq!(ReplicatedBytes::open(root)?.generation(), head.number + 1);
                }
            }
        }
        Ok(())
    }
}
