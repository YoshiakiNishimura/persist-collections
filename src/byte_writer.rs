//! Shared exact writes for snapshots, WAL frames and COW pages.
//! A failed snapshot drain poisons the buffer to prevent prefix replay.
use persist_collections_proof_kernel::writing::{self, Attempt, Sink};
use std::io::{self, Write};

#[cfg(test)]
thread_local! {
    static LIMIT: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    pub(crate) static SELECTOR_FAULT: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

struct Device<'a, W>(&'a mut W, Option<io::Error>);

impl<W: Write> Sink for Device<'_, W> {
    fn attempt(&mut self, bytes: &[u8]) -> Attempt {
        #[cfg(test)]
        let bytes = match SELECTOR_FAULT.get() {
            Some("selector-prefix") => {
                SELECTOR_FAULT.set(Some("crash"));
                &bytes[..1]
            }
            Some("selector-eio") => {
                SELECTOR_FAULT.set(Some("error"));
                &bytes[..1]
            }
            Some("crash") => std::process::exit(87),
            Some("error") => {
                SELECTOR_FAULT.set(None);
                self.1 = Some(io::Error::other("injected selector I/O error"));
                return Attempt::Error;
            }
            _ => bytes,
        };
        #[cfg(test)]
        let bytes = match LIMIT.get() {
            Some(0) => {
                self.1 = Some(io::Error::other("injected partial write"));
                return Attempt::Error;
            }
            Some(n) => &bytes[..bytes.len().min(n)],
            None => bytes,
        };
        match self.0.write(bytes) {
            Ok(n) => {
                #[cfg(test)]
                LIMIT.set(LIMIT.get().map(|left| left - n));
                Attempt::Written(n)
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => Attempt::Interrupted,
            Err(e) => {
                self.1 = Some(e);
                Attempt::Error
            }
        }
    }
}

#[cfg(all(unix, feature = "json", feature = "checksum"))]
pub(crate) fn attempt(
    out: &mut impl Write,
    bytes: &[u8],
    error: &mut Option<io::Error>,
) -> Attempt {
    let mut device = Device(out, None);
    let result = device.attempt(bytes);
    *error = device.1;
    result
}

pub(crate) fn exact(out: &mut impl Write, bytes: &[u8]) -> io::Result<()> {
    let mut device = Device(out, None);
    if writing::complete(&mut device, bytes) {
        Ok(())
    } else {
        Err(device.1.unwrap_or_else(|| io::ErrorKind::WriteZero.into()))
    }
}

const BLOCK: usize = 8192;
pub(crate) struct Buffered<W> {
    out: W,
    pending: Vec<u8>,
    failed: bool,
}

impl<W: Write> Buffered<W> {
    pub(crate) fn new(out: W) -> Self {
        Self {
            out,
            pending: Vec::with_capacity(BLOCK),
            failed: false,
        }
    }

    pub(crate) fn drain_block(&mut self) -> io::Result<()> {
        if self.failed {
            return Err(io::Error::other("private write already failed"));
        }
        exact(&mut self.out, &self.pending).inspect_err(|_| self.failed = true)?;
        self.pending.clear();
        Ok(())
    }
}

impl<W: Write> Write for Buffered<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.failed || self.pending.len() == BLOCK {
            self.drain_block()?;
        }
        let n = bytes.len().min(BLOCK - self.pending.len());
        self.pending.extend_from_slice(&bytes[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.drain_block()?;
        self.out.flush().inspect_err(|_| self.failed = true)
    }
}

// Below Buffered so even a serializer emitting one byte at a time is cheap.
// Only mirror the prefix accepted by the device on a short write.
pub(crate) struct Capture<'a, W> {
    pub(crate) out: W,
    pub(crate) bytes: &'a mut Option<Vec<u8>>,
    pub(crate) limit: usize,
}

impl<W: Write> Write for Capture<'_, W> {
    fn write(&mut self, input: &[u8]) -> io::Result<usize> {
        let n = self.out.write(input)?;
        if let Some(bytes) = self.bytes {
            if n > self.limit - bytes.len() || bytes.try_reserve(n).is_err() {
                *self.bytes = None;
            } else {
                bytes.extend_from_slice(&input[..n]);
            }
        }
        Ok(n)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.out.flush()
    }
}

#[test]
fn capture_only_accepted_prefix() {
    let mut buf = [0; 3];
    let mut bytes = Some(Vec::new());
    let mut sink = Capture {
        out: &mut buf[..],
        bytes: &mut bytes,
        limit: 3,
    };
    assert_eq!(sink.write(b"abcdef").unwrap(), 3);
    assert!(sink.write_all(b"def").is_err());
    assert_eq!(bytes.unwrap(), b"abc");
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::ErrorKind::*;

    struct Script(Vec<u8>, std::vec::IntoIter<Result<usize, io::ErrorKind>>);
    impl Write for Script {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let n = self.1.next().unwrap_or(Ok(bytes.len()))?;
            self.0.extend_from_slice(&bytes[..n.min(bytes.len())]);
            Ok(n)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn short_and_interrupted_across_blocks() {
        let data: Vec<_> = (0..BLOCK * 2 + 3).map(|i| i as u8).collect();
        let mut w = Buffered::new(Script(
            vec![],
            vec![Ok(2), Err(Interrupted), Ok(BLOCK - 2), Ok(1)].into_iter(),
        ));
        w.write_all(&data).unwrap();
        w.flush().unwrap();
        assert_eq!(w.out.0, data);
    }

    #[test]
    fn errors_after_each_prefix_never_replay() {
        for n in 0..6 {
            for (event, kind) in [
                (Ok(0), WriteZero),
                (Err(PermissionDenied), PermissionDenied),
            ] {
                let script = (0..n).map(|_| Ok(1)).chain([event]).collect::<Vec<_>>();
                let mut w = Buffered::new(Script(vec![], script.into_iter()));
                w.write_all(b"abcdef").unwrap();
                assert_eq!(w.flush().unwrap_err().kind(), kind);
                assert!(w.flush().is_err());
                assert_eq!(w.out.0, &b"abcdef"[..n]);
            }
        }
    }
}

#[cfg(all(test, feature = "json", feature = "checksum"))]
#[test]
fn restart_after_partial_writes() -> io::Result<()> {
    use crate::{CliTree, Collection, IndexRecovery, IndexedWal, Json, JsonSnapshot};
    fn fail<T>(n: usize, f: impl FnOnce() -> io::Result<T>) {
        LIMIT.set(Some(n));
        let err = f().err().expect("write should fail");
        assert_eq!(LIMIT.replace(None), Some(0), "{err}");
    }
    for n in [0, 1, 3, 4, 5, 11, 12, 13, 17] {
        let dir = tempfile::tempdir()?;
        let snap = JsonSnapshot::new(dir.path().join("snap"))?;
        snap.save_value("old")?;
        fail(n, || snap.save_value("a sufficiently long replacement"));
        assert_eq!(snap.read_value::<String>()?, "old");
        snap.save_value("retry")?;
        assert_eq!(snap.read_value::<String>()?, "retry");

        let wal = tempfile::tempdir()?;
        let open = || IndexedWal::<Json>::open(wal.path(), IndexRecovery::Rebuild);
        let mut db = open()?;
        db.insert("old".into())?;
        fail(n, || db.insert("new".into()));
        drop(db);
        let mut db = open()?;
        assert_eq!(db.recovery().sequence, 1);
        assert_eq!(db.records()?.at(1).unwrap().text(), "old");
        assert!(db.records()?.at(2).is_none());
        assert_eq!(db.insert("retry".into())?, 2);
        drop(db);
        assert_eq!(open()?.recovery().sequence, 2);
        assert_eq!(open()?.records()?.at(2).unwrap().text(), "retry");

        let tree = tempfile::tempdir()?;
        let open = || CliTree::<Json>::open_locked(tree.path(), "json");
        open()?.insert("old".into())?;
        let t = open()?;
        fail(n, || t.insert("new".into()));
        assert_eq!(open()?.get(1)?.as_deref(), Some("old"));
        assert_eq!(open()?.get(2)?, None);
        assert_eq!(open()?.insert("retry".into())?, 2);
        assert_eq!(open()?.get(2)?.as_deref(), Some("retry"));
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn cow_buffer_failure_keeps_old_root_and_retry_replaces_tail() -> io::Result<()> {
    use crate::{DurableBPlusTree, Postcard};
    for cut in [0, 1, 3, 4, 17, 65536, 65539] {
        let dir = tempfile::tempdir()?;
        let open = || DurableBPlusTree::<u64, Vec<u8>, Postcard>::open(dir.path(), 1);
        let mut db = open()?;
        let rows = || (0..1024).map(|i| (i, vec![42; 128]));
        LIMIT.set(Some(cut));
        let result = db.load_sorted(0, rows());
        assert_eq!(LIMIT.replace(None), Some(0));
        assert!(result.is_err());
        drop(db);
        let mut db = open()?;
        assert_eq!(db.generation(), 0);
        assert!(db.is_empty());
        db.load_sorted(0, rows())?;
        drop(db);
        assert_eq!(open()?.range(&0, &1024)?, rows().collect::<Vec<_>>());
    }
    Ok(())
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn cow_buffer_preserves_order_across_large_record_bypass() -> io::Result<()> {
    use crate::{DurableBPlusTree, Postcard};
    let dir = tempfile::tempdir()?;
    let open = || DurableBPlusTree::<u64, Vec<u8>, Postcard>::open(dir.path(), 1);
    let rows: Vec<_> = (0..64)
        .map(|i| (i, vec![i as u8; if i == 20 { 70000 } else { 8 }]))
        .collect();
    open()?.load_sorted(0, rows.clone())?;
    assert_eq!(open()?.range(&0, &63)?, rows);
    Ok(())
}
