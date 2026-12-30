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

#[test]
fn atomic_exit_after_rotation() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync};
    let _driver = DRIVER.lock().unwrap();
    let open = |dir: &std::path::Path| {
        PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
            dir,
            17,
            RedoLimits {
                keys: 2,
                bytes: 512,
            },
            RedoSync::Data,
            RedoLayout::Fixed,
        )
    };
    if let Some(path) = std::env::var_os("PC_ATOMIC_EXIT") {
        let mut db = open(std::path::Path::new(&path))?;
        db.put(1, 1)?;
        db.start_fixed_preparation(512, vec![0; 17])?;
        db.put_atomic(vec![(2, 2), (3, 3), (2, 20)])?;
        std::process::exit(42);
    }
    let dir = tempfile::tempdir()?;
    let status = std::process::Command::new(std::env::current_exe()?)
        .args(["--exact", "atomic_exit_after_rotation"])
        .env("PC_ATOMIC_EXIT", dir.path())
        .status()?;
    assert_eq!(status.code(), Some(42));
    let mut db = open(dir.path())?;
    assert_eq!(
        db.read_session(CachePolicy::Disabled)?.range(&1, &3)?,
        vec![(1, 1), (2, 20), (3, 3)]
    );
    db.checkpoint()?;
    Ok(())
}

#[test]
fn atomic_replay_every_physical_cut() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync};
    use std::fs;
    let _driver = DRIVER.lock().unwrap();
    type Db = PipelinedRedo<u64, u64, Postcard>;
    for layout in [RedoLayout::Append, RedoLayout::Fixed] {
        let dir = tempfile::tempdir()?;
        let open = || {
            Db::open_with_layout(
                dir.path(),
                9,
                RedoLimits {
                    keys: 3,
                    bytes: 256,
                },
                RedoSync::Data,
                layout,
            )
        };
        let mut db = open()?;
        db.put(1, 11)?;
        let path = fs::read_dir(dir.path())?
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .find(|e| e.file_name().to_string_lossy().starts_with("segment-"))
            .unwrap()
            .path();
        let used = || -> io::Result<usize> {
            let bytes = fs::read(&path)?;
            Ok(if layout == RedoLayout::Fixed {
                bytes.iter().take_while(|b| **b != 0).count()
            } else {
                bytes.len()
            })
        };
        let begin = used()?;
        db.put_atomic(vec![(1, 20), (2, 22), (1, 21)])?;
        let end = used()?;
        assert!(end > begin);
        drop(db);

        let original = fs::read(&path)?;
        for cut in begin..=end {
            let mut bytes = original.clone();
            if layout == RedoLayout::Fixed {
                bytes[cut..].fill(0);
            } else {
                bytes.truncate(cut);
            }
            fs::write(&path, bytes)?;
            let mut db = open()?;
            let expected = if cut == end {
                vec![(1, 21), (2, 22)]
            } else {
                vec![(1, 11)]
            };
            assert_eq!(
                db.read_session(CachePolicy::Disabled)?.range(&0, &3)?,
                expected
            );
            db.put(3, 33)?;
            drop(db);
            let mut db = open()?;
            assert_eq!(db.lookup(CachePolicy::Disabled)?(&3)?, Some(33));
        }
        let mut damaged = original.clone();
        // An interior bit flip cannot look like a truncated zero tail.
        damaged[end - 3] ^= 1;
        fs::write(&path, &damaged)?;
        assert_eq!(open().err().unwrap().kind(), io::ErrorKind::InvalidData);
        assert_eq!(fs::read(&path)?, damaged);
    }
    Ok(())
}

#[test]
fn explicit_checkpoint_exit() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync};
    let _driver = DRIVER.lock().unwrap();
    let open = |dir: &std::path::Path| {
        PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
            dir,
            23,
            RedoLimits {
                keys: 8,
                bytes: 4096,
            },
            RedoSync::Data,
            RedoLayout::Fixed,
        )
    };
    if let Some(path) = std::env::var_os("PC_EXPLICIT_EXIT") {
        let mut db = open(std::path::Path::new(&path))?;
        let stage = std::env::var("PC_EXPLICIT_STAGE").unwrap();
        assert!(!db.start_checkpoint()?);
        db.start_fixed_preparation(4096, vec![1; 31])?;
        for i in 1..=4 {
            db.put_atomic(vec![(0, i), (i, 10 * i)])?;
            assert!(db.start_checkpoint_preparing_fixed(4096, vec![255; 31])?);
        }
        if stage == "start" {
            std::process::exit(42);
        }
        db.put_atomic(vec![(0, 5), (5, 50)])?;
        let mut view = db.read_session(CachePolicy::Disabled)?;
        assert_eq!(view.get(&0)?, Some(5));
        if stage == "join" {
            db.wait_for_preparation()?;
        }
        if stage == "final" {
            assert!(db.start_checkpoint()?);
            db.checkpoint()?;
        }
        std::process::exit(42);
    }
    for stage in ["start", "active", "join", "final"] {
        let d = tempfile::tempdir()?;
        let status = std::process::Command::new(std::env::current_exe()?)
            .args(["--exact", "explicit_checkpoint_exit"])
            .env("PC_EXPLICIT_EXIT", d.path())
            .env("PC_EXPLICIT_STAGE", stage)
            .status()?;
        assert_eq!(status.code(), Some(42));
        let files = std::fs::read_dir(d.path())?.collect::<Result<Vec<_>, _>>()?;
        let count = files
            .iter()
            .filter(|e| e.file_name().to_string_lossy().starts_with("segment-"))
            .count();
        assert!((1..=2).contains(&count));
        let mut db = open(d.path())?;
        let n = if stage == "start" { 4 } else { 5 };
        let mut expected = vec![(0, n)];
        expected.extend((1..=n).map(|i| (i, 10 * i)));
        assert_eq!(
            db.read_session(CachePolicy::Disabled)?.range(&0, &6)?,
            expected
        );
        db.put(6, 60)?;
        db.checkpoint()?;
    }
    Ok(())
}

#[test]
fn deferred_checkpoint_exit() -> io::Result<()> {
    use persist_collections::{PipelinedRedo, RedoLayout, RedoLimits, RedoSync, RedoTree};
    let _driver = DRIVER.lock().unwrap();
    let limits = RedoLimits {
        keys: 2,
        bytes: 512,
    };
    let open = |dir: &std::path::Path| {
        PipelinedRedo::<u64, u64, Postcard>::open_with_layout(
            dir,
            31,
            limits,
            RedoSync::Data,
            RedoLayout::Fixed,
        )
    };
    if let Some(path) = std::env::var_os("PC_HINT_EXIT") {
        let mut db = open(std::path::Path::new(&path))?;
        assert!(!db.checkpoint_if(|_, _| panic!("empty"))?);
        db.start_fixed_preparation(512, vec![0; 32])?;
        db.put_atomic(vec![(1, 10), (1, 11)])?;
        assert!(!db.checkpoint_if(|keys, n| {
            assert_eq!(keys, 1);
            assert!(n > 0);
            false
        })?);
        db.put_atomic(vec![(2, 20), (1, 12)])?;
        let mut pin = db.read_session(CachePolicy::Disabled)?;
        assert!(!db.checkpoint_if(|_, _| false)?);
        if std::env::var_os("PC_HINT_FORCE").is_some() {
            db.put_atomic(vec![(3, 30), (1, 13)])?;
            assert!(!db.checkpoint_if(|_, _| false)?);
            assert_eq!(pin.get(&1)?, Some(12));
        }
        std::process::exit(42);
    }
    for force in [false, true] {
        let dir = tempfile::tempdir()?;
        let mut command = std::process::Command::new(std::env::current_exe()?);
        command
            .args(["--exact", "deferred_checkpoint_exit"])
            .env("PC_HINT_EXIT", dir.path())
            .env_remove("PC_HINT_FORCE");
        if force {
            command.env("PC_HINT_FORCE", "yes");
        }
        assert_eq!(command.status()?.code(), Some(42));
        let mut db = open(dir.path())?;
        let expected = if force {
            vec![(1, 13), (2, 20), (3, 30)]
        } else {
            vec![(1, 12), (2, 20)]
        };
        assert_eq!(
            db.read_session(CachePolicy::Disabled)?.range(&1, &3)?,
            expected
        );
        db.put(4, 40)?;
        assert!(db.checkpoint_if(|keys, _| keys >= 1)?);
        assert!(!db.checkpoint_if(|_, _| true)?);
    }
    let dir = tempfile::tempdir()?;
    let mut db = RedoTree::<u64, u64, Postcard>::open_bounded(dir.path(), 31, limits)?;
    db.put(1, 10)?;
    let n = db.pending_usage()?.1;
    assert!(!db.checkpoint_if(|_, bytes| bytes > n)?);
    assert!(db.checkpoint_if(|_, bytes| bytes >= n)?);
    assert_eq!(db.pending_usage()?, (0, 0));
    Ok(())
}
