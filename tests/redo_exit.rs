#![cfg(all(feature = "postcard", target_os = "linux"))]
// Process creation can transiently inherit other threads' file locks before
// exec. Isolate the exit tests from immediate-reopen tests, and serialize
// these two parent drivers. Child processes have their own mutex.
use persist_collections::{CachePolicy, Postcard};
use std::{io, sync::Mutex};
static DRIVER: Mutex<()> = Mutex::new(());

mod redo {
    use super::*;
    type Store = persist_collections::RedoTree<u64, u64, Postcard>;
    fn read(store: &Store, key: u64) -> io::Result<Option<u64>> {
        store.lookup(CachePolicy::Disabled)?(&key)
    }

    #[test]
    fn acknowledged_inserts_survive_exit_around_rotation() -> io::Result<()> {
        let _driver = DRIVER.lock().unwrap();
        use persist_collections::RedoLimits;
        const KEYS: u64 = 64;
        let open = |path: &std::path::Path| {
            Store::open_with_sync(
                path,
                17,
                RedoLimits {
                    keys: KEYS as usize,
                    bytes: 64 * 1024,
                },
                if std::env::var_os("PC_TEST_SYNC_WRITE").is_some() {
                    persist_collections::RedoSync::FileOnWrite
                } else {
                    persist_collections::RedoSync::Data
                },
            )
        };
        if let Some(path) = std::env::var_os("PC_TEST_ROTATION_DIR") {
            let count: u64 = std::env::var("PC_TEST_ROTATION_COUNT")
                .unwrap()
                .parse()
                .unwrap();
            let mut db = open(std::path::Path::new(&path))?;
            db.load_sorted((0..2 * KEYS).map(|i| (2 * i, i)))?;
            for i in 0..count {
                db.put(2 * i + 1, i + 1)?;
            }
            // Bypass destructors immediately after a successful durable put.
            std::process::exit(42);
        }
        for sync in [false, true] {
            for count in [KEYS - 1, KEYS, KEYS + 1, 2 * KEYS] {
                let dir = tempfile::tempdir()?;
                let mut command = std::process::Command::new(std::env::current_exe()?);
                if sync {
                    command.env("PC_TEST_SYNC_WRITE", "1");
                } else {
                    command.env_remove("PC_TEST_SYNC_WRITE");
                }
                let status = command
                    .args([
                        "--exact",
                        "redo::acknowledged_inserts_survive_exit_around_rotation",
                    ])
                    .env("PC_TEST_ROTATION_DIR", dir.path())
                    .env("PC_TEST_ROTATION_COUNT", count.to_string())
                    .status()?;
                assert_eq!(status.code(), Some(42));
                let mut db = open(dir.path())?;
                for i in 0..2 * KEYS {
                    assert_eq!(read(&db, 2 * i)?, Some(i));
                    assert_eq!(read(&db, 2 * i + 1)?, (i < count).then_some(i + 1));
                }
                let mut pinned = db.read_session(CachePolicy::Disabled)?;
                db.checkpoint()?;
                drop(db);
                let rows = pinned.range(&0, &(4 * KEYS))?;
                assert_eq!(rows.len() as u64, 2 * KEYS + count);
                for (k, v) in rows {
                    assert_eq!(v, k / 2 + k % 2);
                }
                let db = open(dir.path())?;
                assert_eq!(read(&db, 2 * count - 1)?, Some(count));
            }
        }
        Ok(())
    }
}
#[cfg(target_os = "linux")]
#[test]
fn pipeline_group_exit_and_order() -> io::Result<()> {
    let _driver = DRIVER.lock().unwrap();
    use persist_collections::{PipelinedRedo, RedoLimits};
    let open = |path: &std::path::Path, fixed: bool| {
        PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
            path,
            17,
            RedoLimits {
                keys: 3,
                bytes: 256,
            },
            if std::env::var_os("PC_PIPE_FILE_SYNC").is_some() {
                persist_collections::RedoSync::FileOnWrite
            } else {
                persist_collections::RedoSync::Data
            },
            if fixed {
                persist_collections::RedoLayout::Fixed
            } else {
                persist_collections::RedoLayout::Append
            },
        )
    };
    if let Some(path) = std::env::var_os("PC_PIPE_GROUP_EXIT") {
        let mut db = open(
            std::path::Path::new(&path),
            std::env::var_os("PC_PIPE_FIXED").is_some(),
        )?;
        if std::env::var_os("PC_PIPE_GROUP_SPARE").is_some() {
            db = db.with_preparation();
        }
        db.put_group(vec![])?;
        db.put_group(vec![(1, 10), (2, 20), (3, 30)])?;
        assert_eq!(
            db.put_group(vec![(4, 1), (5, 2), (6, 3), (7, 4)])
                .unwrap_err()
                .kind(),
            io::ErrorKind::InvalidInput
        );
        assert_eq!(
            db.put_group(vec![(1, 0); 10]).unwrap_err().kind(),
            io::ErrorKind::InvalidInput
        );
        db.put_group(vec![(4, 40), (1, 11), (1, 12)])?;
        db.put_group(vec![(5, 50)])?;
        {
            let mut get = db.lookup(CachePolicy::Disabled)?;
            assert_eq!(get(&1)?, Some(12));
            assert_eq!(get(&3)?, Some(30));
            assert_eq!(get(&5)?, Some(50));
        }
        db.put_group(vec![(6, 60), (2, 22)])?;
        std::process::exit(42);
    }
    for fixed in [false, true] {
        for on_write in [false, true] {
            for prepare in [false, true] {
                let dir = tempfile::tempdir()?;
                let mut command = std::process::Command::new(std::env::current_exe()?);
                if fixed {
                    command.env("PC_PIPE_FIXED", "1");
                } else {
                    command.env_remove("PC_PIPE_FIXED");
                }
                if on_write {
                    command.env("PC_PIPE_FILE_SYNC", "1");
                } else {
                    command.env_remove("PC_PIPE_FILE_SYNC");
                }
                if prepare {
                    command.env("PC_PIPE_GROUP_SPARE", "1");
                } else {
                    command.env_remove("PC_PIPE_GROUP_SPARE");
                }
                let status = command
                    .args(["--exact", "pipeline_group_exit_and_order"])
                    .env("PC_PIPE_GROUP_EXIT", dir.path())
                    .status()?;
                assert_eq!(status.code(), Some(42));
                for _ in 0..2 {
                    let mut db = open(dir.path(), fixed)?;
                    {
                        let mut get = db.lookup(CachePolicy::Disabled)?;
                        for (k, v) in [(1, 12), (2, 22), (3, 30), (4, 40), (5, 50), (6, 60)] {
                            assert_eq!(get(&k)?, Some(v));
                        }
                        assert_eq!(get(&7)?, None);
                    }
                    let mut view = db.read_session(CachePolicy::Disabled)?;
                    db.checkpoint()?;
                    assert_eq!(
                        view.range(&1, &7)?,
                        [(1, 12), (2, 22), (3, 30), (4, 40), (5, 50), (6, 60)]
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn early_successor_survives_exit() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync};
    let _driver = DRIVER.lock().unwrap();
    let open = |path: &std::path::Path, layout| {
        PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
            path,
            17,
            RedoLimits {
                keys: 2,
                bytes: 512,
            },
            RedoSync::Data,
            layout,
        )
    };
    if let Some(dir) = std::env::var_os("PC_PRIME_DIR") {
        let mode = std::env::var("PC_PRIME_MODE").unwrap();
        let layout = if mode.starts_with("fixed") {
            RedoLayout::Fixed
        } else {
            RedoLayout::Append
        };
        let mut db = open(std::path::Path::new(&dir), layout)?;
        if mode.contains("primed") {
            db = db.with_fixed_priming();
        }
        db.put(1, 10)?;
        if mode.contains("prefix") {
            assert!(db.start_fixed_preparation(513, vec![0; 11]).is_err());
            assert!(db.start_fixed_preparation(512, vec![]).is_err());
            db.start_fixed_preparation(511, vec![255; 11])?;
        } else {
            db.start_preparation()?;
        }
        if mode.ends_with("race") {
            std::process::exit(42);
        }
        assert_eq!(
            db.start_preparation().unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        db.wait_for_preparation()?;
        assert_eq!(
            db.start_preparation().unwrap_err().kind(),
            io::ErrorKind::WouldBlock
        );
        if mode.ends_with("ready") {
            std::process::exit(42);
        }
        db.put_group(vec![(2, 20), (3, 30)])?;
        std::process::exit(42);
    }
    for (name, layout) in [
        ("fixed", RedoLayout::Fixed),
        ("append", RedoLayout::Append),
        ("fixed-primed", RedoLayout::Fixed),
        ("fixed-prefix", RedoLayout::Fixed),
        ("append-primed", RedoLayout::Append),
    ] {
        for stage in ["race", "ready", "rotate"] {
            let dir = tempfile::tempdir()?;
            let status = std::process::Command::new(std::env::current_exe()?)
                .args(["--exact", "early_successor_survives_exit"])
                .env("PC_PRIME_DIR", dir.path())
                .env("PC_PRIME_MODE", format!("{name}-{stage}"))
                .status()?;
            assert_eq!(status.code(), Some(42));
            let mut db = open(dir.path(), layout)?;
            let mut view = db.read_session(CachePolicy::Disabled)?;
            assert_eq!(view.get(&1)?, Some(10));
            for k in 2..=3 {
                assert_eq!(view.get(&k)?, (stage == "rotate").then_some(10 * k));
            }
            db.put(4, 40)?;
            db.checkpoint()?;
            drop(db);
            assert_eq!(
                open(dir.path(), layout)?.lookup(CachePolicy::Disabled)?(&4)?,
                Some(40)
            );
        }
    }
    Ok(())
}

#[test]
fn exit_after_consuming_spare() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync};
    let _driver = DRIVER.lock().unwrap();
    let open = |path: &std::path::Path, layout, sync| {
        PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
            path,
            17,
            RedoLimits {
                keys: 2,
                bytes: 512,
            },
            sync,
            layout,
        )
    };
    if let Some(dir) = std::env::var_os("PC_SWAP_DIR") {
        let layout = if std::env::var_os("PC_SWAP_FIXED").is_some() {
            RedoLayout::Fixed
        } else {
            RedoLayout::Append
        };
        let mut db = open(std::path::Path::new(&dir), layout, RedoSync::FileOnWrite)?;
        db.start_preparation()?;
        db.put(1, 10)?;
        let mut pin = db.read_session(CachePolicy::Disabled)?;
        db.put(1, 20)?;
        assert!(db.checkpoint_prepared()?);
        assert_eq!(pin.get(&1)?, Some(10));
        if std::env::var_os("PC_SWAP_LATER").is_some() {
            db.put(1, 30)?;
            db.put(2, 40)?;
            db.put(3, 50)?;
            assert!(db.checkpoint_prepared()?);
            db.put(1, 60)?;
        }
        std::process::exit(42);
    }
    for layout in [RedoLayout::Fixed, RedoLayout::Append] {
        for later in [false, true] {
            let dir = tempfile::tempdir()?;
            let mut cmd = std::process::Command::new(std::env::current_exe()?);
            cmd.args(["--exact", "exit_after_consuming_spare"])
                .env("PC_SWAP_DIR", dir.path())
                .env_remove("PC_SWAP_FIXED")
                .env_remove("PC_SWAP_LATER");
            if layout == RedoLayout::Fixed {
                cmd.env("PC_SWAP_FIXED", "1");
            }
            if later {
                cmd.env("PC_SWAP_LATER", "1");
            }
            assert_eq!(cmd.status()?.code(), Some(42));
            let db = open(dir.path(), layout, RedoSync::Data)?;
            let mut view = db.read_session(CachePolicy::Disabled)?;
            assert_eq!(
                view.range(&1, &3)?,
                if later {
                    vec![(1, 60), (2, 40), (3, 50)]
                } else {
                    vec![(1, 20)]
                }
            );
        }
    }
    Ok(())
}
