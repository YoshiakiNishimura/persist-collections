use super::*;
use crate::{IdRecord, SaveOutcomeUnknown, logical::typed::modal::recovery::RecoveryGraph};
use Persistence::*;
use std::process::Command as Process;

const KINDS: [Persistence; 3] = [Snapshot, Wal, CowBTree];
type Db = RecordStore<Json>;
type View = (u64, Vec<(u64, String)>);
fn view(db: &Db) -> View {
    let rows = db.rows().unwrap().source();
    (
        rows.next_id(),
        rows.restrict(..)
            .iter()
            .map(|r: &IdRecord| (r.id(), r.text().into()))
            .collect(),
    )
}
fn seed(root: &Path, kind: Persistence) -> io::Result<View> {
    let mut db = Db::create_managed(root, StoreOptions::new(kind))?;
    for i in 1..=20 {
        assert_eq!(db.insert(format!("row {i}"))?, i);
    }
    assert!(db.delete(2)?);
    assert!(db.delete(20)?);
    Ok(view(&db))
}

// Faults affect only the private image, before read-back verification.
pub(super) fn inject_copy_fault(data: &Path, kind: Persistence) -> io::Result<()> {
    let path = match kind {
        Snapshot => data.to_path_buf(),
        Wal => data.join("checkpoint"),
        CowBTree => data.join("root"),
    };
    match std::env::var("PC_MIGRATION_STOP").as_deref() {
        Ok("partial-image") => {
            let file = fs::OpenOptions::new().write(true).open(path)?;
            file.set_len(file.metadata()?.len() / 2)?;
            std::process::exit(87)
        }
        Ok("mismatch") => {
            // Well-formed target, wrong logical contents.
            match kind {
                Snapshot => FileSnapshot::<Json>::new(path)?.save_value(&IdRecords::empty())?,
                Wal => crate::wal::Wal::<Json>::open(data, Json::CODEC)?
                    .0
                    .checkpoint(&IdRecords::empty())?,
                CowBTree => {
                    let file = SelectorFile::new(path)?;
                    let mut root: serde_json::Value = file.read_value()?;
                    root["next_id"] = serde_json::json!(999);
                    file.save_value(&root)?;
                }
            }
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn interrupt_before(c: Op) -> bool {
    if let Op::WriteTemp = c {
        crate::byte_writer::SELECTOR_FAULT.set(
            match std::env::var("PC_MIGRATION_STOP").as_deref() {
                Ok("selector-prefix") => Some("selector-prefix"),
                Ok("selector-eio") => Some("selector-eio"),
                _ => None,
            },
        );
    }
    matches!(
        (std::env::var("PC_MIGRATION_STOP").as_deref(), c),
        (Ok("copy-error"), Op::WriteImage)
            | (Ok("stage-error"), Op::SyncFiles)
            | (Ok("image-error"), Op::SyncImage)
            | (Ok("parent-error"), Op::SyncParent)
            | (Ok("temp-error"), Op::SyncTemp)
            | (Ok("removal-sync-error"), Op::SyncRemoval)
            | (Ok("rename-error"), Op::Rename)
    )
}

#[test]
fn child() {
    let Some(root) = std::env::var_os("PC_MIGRATION_ROOT") else {
        return;
    };
    let target = KINDS
        .into_iter()
        .find(|k| kind_name(*k) == std::env::var("PC_MIGRATION_TARGET").unwrap())
        .unwrap();
    let mut db = Db::open_managed(root).unwrap();
    let before = view(&db);
    let original = db.options().persistence;
    let result = db.migrate(target);
    match std::env::var("PC_MIGRATION_STOP").as_deref() {
        Ok("selector-eio") => {
            assert_eq!(
                result.unwrap_err().to_string(),
                "injected selector I/O error"
            );
            assert_eq!(db.options().persistence, original);
            assert_eq!(view(&db), before);
            std::process::exit(87);
        }
        Ok(
            "copy-error" | "stage-error" | "image-error" | "parent-error" | "temp-error"
            | "rename-error",
        ) => {
            assert_eq!(
                result.unwrap_err().to_string(),
                "injected before publication"
            );
            assert_eq!(db.options().persistence, original);
            assert_eq!(view(&db), before);
            std::process::exit(87);
        }
        Ok("cleanup-error" | "removal-sync-error") => {
            result.unwrap();
            assert_eq!(db.options().persistence, target);
            assert_eq!(view(&db), before);
            std::process::exit(87);
        }
        _ => {}
    }
    if std::env::var("PC_MIGRATION_STOP").as_deref() == Ok("mismatch") {
        assert_eq!(
            result.unwrap_err().to_string(),
            "migration verification failed"
        );
        assert_eq!(view(&db), before);
        std::process::exit(87);
    }
    if std::env::var("PC_MIGRATION_STOP").as_deref() == Ok("sync-error") {
        let err = result.unwrap_err();
        assert!(err.get_ref().unwrap().is::<SaveOutcomeUnknown>());
        assert!(db.insert("unsafe".into()).is_err());
        assert!(db.delete(1).is_err());
        assert!(db.checkpoint().is_err());
        assert!(db.migrate(Snapshot).is_err());
        std::process::exit(87);
    }
    result.unwrap();
    panic!("missed crash point");
}

fn stop(root: &Path, to: Persistence, cut: &str) {
    let mut cmd = Process::new(std::env::current_exe().unwrap());
    cmd.args(["--exact", "record_store::migration::tests::child"])
        .env("PC_MIGRATION_ROOT", root)
        .env("PC_MIGRATION_TARGET", kind_name(to))
        .env("PC_MIGRATION_STOP", cut);
    if cut == "partial-page" {
        cmd.env("COW_CRASH_STAGE", "frame-partial");
    }
    let out = cmd.output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(if cut == "partial-page" { 86 } else { 87 }),
        "{cut}/{to:?}: {out:?}"
    );
}

#[test]
fn all_directions_and_cuts() -> io::Result<()> {
    for from in KINDS {
        let base = tempfile::tempdir()?;
        let expected = seed(base.path(), from)?;
        let active = fs::read(base.path().join("active"))?;
        for to in KINDS.into_iter().filter(|k| *k != from) {
            let mut observations = vec![];
            let mut cuts = vec![
                "copy-error",
                "allocated",
                "partial-image",
                "mismatch",
                "copied",
                "verified",
                "stage-error",
                "files-synced",
                "image-error",
                "image-synced",
                "parent-error",
                "parent-synced",
                "selector-prefix",
                "selector-eio",
                "selector-written",
                "temp-error",
                "selector-synced",
                "rename-error",
                "published",
                "sync-error",
                "confirmed",
                "activated",
                "cleanup-error",
                "removed",
                "removal-sync-error",
                "cleaned",
            ];
            if to == CowBTree {
                cuts.insert(1, "partial-page");
            }
            for cut in cuts {
                let mut outcomes = vec![];
                let uncertain = matches!(cut, "published" | "sync-error");
                for keep_old in [false, true]
                    .into_iter()
                    .take(if uncertain { 2 } else { 1 })
                {
                    let tmp = tempfile::tempdir()?;
                    let root = tmp.path();
                    // Copy a quiescent fixture, keeping the active WAL tail.
                    fs::write(root.join("active"), &active)?;
                    fs::create_dir(root.join("images"))?;
                    for dir in fs::read_dir(base.path().join("images"))? {
                        let dir = dir?;
                        let dest = root.join("images").join(dir.file_name());
                        fs::create_dir(&dest)?;
                        for f in fs::read_dir(dir.path())? {
                            let f = f?;
                            fs::copy(f.path(), dest.join(f.file_name()))?;
                        }
                    }
                    stop(root, to, cut);
                    if keep_old {
                        fs::write(root.join("active"), &active)?;
                    }
                    if uncertain {
                        stop(root, to, "reopened");
                        stop(root, to, "pinned");
                    }
                    let mut db = Db::open_managed(root)?;
                    let switched = !keep_old
                        && matches!(
                            cut,
                            "published"
                                | "sync-error"
                                | "confirmed"
                                | "activated"
                                | "cleanup-error"
                                | "removed"
                                | "removal-sync-error"
                                | "cleaned"
                        );
                    assert_eq!(db.options().persistence, if switched { to } else { from });
                    assert_eq!(view(&db), expected, "{from:?}/{to:?}/{cut}");
                    outcomes.push(view(&db));
                    assert_eq!(fs::read_dir(root.join("images"))?.count(), 1);
                    assert_eq!(db.insert("after restart".into())?, 21);
                    db.migrate(if switched { from } else { to })?;
                    let result = view(&db);
                    drop(db);
                    assert_eq!(view(&Db::open_managed(root)?), result);
                }
                observations.push(outcomes);
            }
            assert!(
                RecoveryGraph::from_versions(
                    &observations,
                    std::slice::from_ref(&expected),
                    &vec![(0, 0); observations.len()]
                )
                .unwrap()
                .verified()
            );
        }
    }
    Ok(())
}

#[test]
fn session_and_cursor() -> io::Result<()> {
    let tmp = tempfile::tempdir()?;
    let path = tmp.path();
    let mut db = Db::create_managed(path, StoreOptions::new(Snapshot))?;
    assert_eq!(
        Db::open_managed(path).err().unwrap().kind(),
        io::ErrorKind::WouldBlock
    );
    for i in 1..=8 {
        assert_eq!(db.insert("removed".into())?, i);
        assert!(db.delete(i)?);
        for kind in [Wal, CowBTree, Snapshot] {
            db.migrate(kind)?;
        }
        drop(db);
        db = Db::open_managed(path)?;
        assert_eq!(view(&db), (i + 1, vec![]));
    }
    drop(db);
    fs::write(path.join("active"), b"torn")?;
    assert!(Db::open_managed(path).is_err());
    assert!(Db::create_managed(path, StoreOptions::new(Wal)).is_err());
    assert_eq!(fs::read_dir(path.join("images"))?.count(), 1);
    Ok(())
}

#[test]
fn adopt_and_keep_query_options() -> io::Result<()> {
    use crate::{RecordPredicate, SearchMode, StatisticsMode};
    let old = tempfile::tempdir()?;
    let managed = tempfile::tempdir()?;
    let mut options = StoreOptions::new(Wal);
    options.recovery = IndexRecovery::WalDelta;
    options.search = SearchMode::HashLookup;
    options.statistics = StatisticsMode::Histogram;
    let mut db = Db::open(old.path(), options)?;
    for _ in 0..273 {
        db.insert("same".into())?;
    }
    for i in [4, 16, 18, 273] {
        assert!(db.delete(i)?);
    }
    let expected = view(&db);
    let mut db = db.into_managed(managed.path())?;
    for kind in [CowBTree, Snapshot, Wal] {
        db.migrate(kind)?;
        assert_eq!(view(&db), expected);
        assert_eq!(db.options().recovery, IndexRecovery::Rebuild);
        assert_eq!(db.options().statistics, StatisticsMode::Histogram);
        assert_eq!(db.options().search, SearchMode::HashLookup);
        assert_eq!(db.restrict(RecordPredicate::TextEq("same"))?.len(), 269);
    }
    assert_eq!(db.insert("new".into())?, 274);
    assert_eq!(view(&Db::open(old.path(), options)?), expected);
    Ok(())
}

#[test]
fn missing_primary_never_bootstraps_empty() -> io::Result<()> {
    for (kind, name) in [
        (Wal, "checkpoint"),
        (Snapshot, "records"),
        (CowBTree, "root"),
    ] {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        seed(root, kind)?;
        let active: Selector = SelectorFile::new(root.join("active"))?.read_value()?;
        fs::remove_file(root.join("images").join(active.image).join(name))?;
        assert!(Db::open_managed(root).is_err());
    }
    Ok(())
}

#[cfg(all(feature = "msgpack", feature = "postcard"))]
#[test]
fn migration_codecs() -> io::Result<()> {
    fn check<F: WalFormat>() -> io::Result<()> {
        let tmp = tempfile::tempdir()?;
        let mut db = RecordStore::<F>::create_managed(tmp.path(), StoreOptions::new(Snapshot))?;
        db.insert("日本語".into())?;
        for kind in [Wal, CowBTree, Snapshot] {
            db.migrate(kind)?;
            drop(db);
            db = RecordStore::open_managed(tmp.path())?;
            assert_eq!(db.rows()?.source().restrict(..)[0].text(), "日本語");
        }
        Ok(())
    }
    check::<crate::MessagePack>()?;
    check::<crate::Postcard>()?;
    check::<Checked<Json>>()?;
    Ok(())
}
