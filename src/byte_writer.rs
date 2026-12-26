//! Streaming staging for private snapshots. A failed drain poisons this
//! writer, so neither a later flush nor Drop can replay an accepted prefix.
use persist_collections_proof_kernel::writing::{self, Attempt, Sink};
use std::io::{self, Write};

#[cfg(test)]
thread_local! {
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
        match self.0.write(bytes) {
            Ok(n) => Attempt::Written(n),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => Attempt::Interrupted,
            Err(e) => {
                self.1 = Some(e);
                Attempt::Error
            }
        }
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

    fn drain_block(&mut self) -> io::Result<()> {
        if self.failed {
            return Err(io::Error::other("private write already failed"));
        }
        let mut device = Device(&mut self.out, None);
        if !writing::complete(&mut device, &self.pending) {
            self.failed = true;
            return Err(device.1.unwrap_or_else(|| io::ErrorKind::WriteZero.into()));
        }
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
