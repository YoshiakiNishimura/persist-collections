//! Warm a closed private database in a chosen physical order, report which
//! pages are then resident, and run the measured command.
//!
//! `preload_order <directory> <forward|rotate|prefix|cold> <command> [args...]`
//!
//! Run it inside the memory-capped group of the experiment, so warming and
//! the measured command share one budget. It prints
//! `touched,pivot,pages,missing,low_missing,warm_ns,probe_ns,total_ns`.
//! Linux only: residency is read with `mincore`.
#[cfg(target_os = "linux")]
mod probe {
    use persist_bench::{host::page_bytes, process::files};
    use std::{
        fs::File,
        io::{Read, Seek, SeekFrom},
        os::fd::AsRawFd,
        path::{Path, PathBuf},
        process::Command,
        ptr,
        time::Instant,
    };

    /// Pages per read. The archived runs used 32; with 4 KiB pages that is
    /// 128 KiB, the default Linux read-ahead window.
    const READ_PAGES: u64 = 32;
    /// The leading tenth of the bytes holds the hot keys of the workload, the
    /// same share as `workload::HOT_SHARE`. "rotate" reads it last.
    const HOT_SHARE: u64 = 10;

    /// Exit statuses, one per way the probe can fail.
    pub(crate) const USAGE: u8 = 2;
    const SHORT_WARM: u8 = 3;
    const OPEN: u8 = 4;
    const RESIDENCY: u8 = 5;
    const UNMAP: u8 = 6;
    const COMMAND: u8 = 7;

    #[derive(Clone, Copy, PartialEq)]
    enum Order {
        /// Read nothing.
        Cold,
        /// Read every byte from first to last.
        Forward,
        /// Read the tail first and the hot prefix last.
        Rotate,
        /// Read only the hot prefix.
        Prefix,
    }

    impl Order {
        fn parse(text: &str) -> Option<Self> {
            Some(match text {
                "cold" => Self::Cold,
                "forward" => Self::Forward,
                "rotate" => Self::Rotate,
                "prefix" => Self::Prefix,
                _ => return None,
            })
        }

        /// Byte ranges of the concatenated files to read, in order.
        fn segments(self, pivot: u64, total: u64) -> [(u64, u64); 2] {
            match self {
                Self::Cold => [(0, 0), (0, 0)],
                Self::Prefix => [(0, 0), (0, pivot)],
                Self::Forward | Self::Rotate => [(pivot, total), (0, pivot)],
            }
        }

        fn expected(self, pivot: u64, total: u64) -> u64 {
            let [a, b] = self.segments(pivot, total);
            (a.1 - a.0) + (b.1 - b.0)
        }
    }

    /// Where the hot prefix ends: a tenth of the bytes, cut to whole reads.
    /// Zero unless the order treats the prefix separately.
    fn pivot(order: Order, total: u64, width: u64) -> u64 {
        match order {
            Order::Rotate | Order::Prefix => (total / HOT_SHARE / width) * width,
            Order::Cold | Order::Forward => 0,
        }
    }

    /// Read `[begin, end)` of the files taken as one byte string. All regular
    /// files are joined, so an engine with many files has the same fraction
    /// moved to the end as an engine with one.
    fn read_segment(
        sized: &[(PathBuf, u64)],
        (begin, end): (u64, u64),
        buf: &mut [u8],
    ) -> std::io::Result<u64> {
        let (mut base, mut touched) = (0, 0);
        for (path, len) in sized {
            let next = base + len;
            let (mut lo, hi) = (base.max(begin), next.min(end));
            if lo < hi {
                let mut file = File::open(path)?;
                file.seek(SeekFrom::Start(lo - base))?;
                while lo < hi {
                    let n = (buf.len() as u64).min(hi - lo);
                    file.read_exact(&mut buf[..persist_bench::cast::to_usize(n)])?;
                    touched += n;
                    lo += n;
                }
            }
            base = next;
        }
        Ok(touched)
    }

    /// Residency of one file: one byte per page, bit 0 set when cached.
    fn residency(path: &Path, len: u64, page: u64) -> Result<Vec<u8>, u8> {
        let file = File::open(path).map_err(|_| OPEN)?;
        let mut bits = vec![0u8; persist_bench::cast::to_usize(len.div_ceil(page))];
        // SAFETY: the mapping has no access rights and is never dereferenced;
        // `mincore` only inspects the page cache. `bits` has one byte per
        // page of the mapped length, and the mapping is released below.
        unsafe {
            let map = libc::mmap(
                ptr::null_mut(),
                persist_bench::cast::to_usize(len),
                libc::PROT_NONE,
                libc::MAP_PRIVATE,
                file.as_raw_fd(),
                0,
            );
            drop(file);
            if map == libc::MAP_FAILED
                || libc::mincore(map, persist_bench::cast::to_usize(len), bits.as_mut_ptr()) != 0
            {
                return Err(RESIDENCY);
            }
            if libc::munmap(map, persist_bench::cast::to_usize(len)) != 0 {
                return Err(UNMAP);
            }
        }
        Ok(bits)
    }

    pub(crate) fn run(args: &[String]) -> Result<String, u8> {
        let [directory, order, command @ ..] = args else {
            return Err(USAGE);
        };
        if command.is_empty() {
            return Err(USAGE);
        }
        let start = Instant::now();
        let order = Order::parse(order).ok_or(USAGE)?;
        let page = page_bytes();
        let width = READ_PAGES * page;
        let mut buf = vec![0u8; persist_bench::cast::to_usize(width)];
        let mut sized: Vec<(PathBuf, u64)> = files(Path::new(directory))
            .map_err(|_| OPEN)?
            .into_iter()
            .filter_map(|path| {
                let len = path.metadata().ok()?.len();
                (len > 0).then_some((path, len))
            })
            .collect();
        sized.sort();
        let total: u64 = sized.iter().map(|(_, len)| len).sum();
        let pivot = pivot(order, total, width);
        let mut touched = 0;
        for segment in order.segments(pivot, total) {
            touched += read_segment(&sized, segment, &mut buf).map_err(|_| SHORT_WARM)?;
        }
        if touched != order.expected(pivot, total) {
            return Err(SHORT_WARM);
        }
        let warm = Instant::now();
        let (mut missing, mut low_missing, mut pages, mut offset) = (0u64, 0u64, 0u64, 0u64);
        for (path, len) in &sized {
            let bits = residency(path, *len, page)?;
            for (i, bit) in bits.iter().enumerate() {
                if bit & 1 == 0 {
                    missing += 1;
                    if offset + i as u64 * page < total / HOT_SHARE {
                        low_missing += 1;
                    }
                }
            }
            offset += len;
            pages += bits.len() as u64;
        }
        let ready = Instant::now();
        let status = Command::new(&command[0]).args(&command[1..]).status();
        if !status.is_ok_and(|s| s.success()) {
            return Err(COMMAND);
        }
        let end = Instant::now();
        Ok(format!(
            "{touched},{pivot},{pages},{missing},{low_missing},{},{},{}",
            (warm - start).as_nanos(),
            (ready - warm).as_nanos(),
            (end - start).as_nanos()
        ))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn orders_cover_the_expected_bytes() {
            let (width, total) = (32 * 4096, 3_000_000);
            assert_eq!(pivot(Order::Rotate, total, width), 262_144);
            assert_eq!(pivot(Order::Forward, total, width), 0);
            assert_eq!(
                Order::Rotate.segments(262_144, total),
                [(262_144, total), (0, 262_144)]
            );
            assert_eq!(Order::Rotate.expected(262_144, total), total);
            assert_eq!(Order::Prefix.expected(262_144, total), 262_144);
            assert_eq!(Order::Cold.expected(0, total), 0);
            assert_eq!(Order::Forward.expected(0, total), total);
        }

        #[test]
        fn segments_span_file_boundaries() {
            let dir = tempfile::tempdir().unwrap();
            let sized: Vec<_> = [("a", 5u64), ("b", 7)]
                .into_iter()
                .map(|(name, len)| {
                    let path = dir.path().join(name);
                    std::fs::write(&path, vec![1u8; persist_bench::cast::to_usize(len)]).unwrap();
                    (path, len)
                })
                .collect();
            let mut buf = [0u8; 4];
            assert_eq!(read_segment(&sized, (3, 9), &mut buf).unwrap(), 6);
            assert_eq!(read_segment(&sized, (0, 12), &mut buf).unwrap(), 12);
            assert_eq!(read_segment(&sized, (5, 5), &mut buf).unwrap(), 0);
        }
    }
}

#[cfg(target_os = "linux")]
fn main() -> std::process::ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match probe::run(&args) {
        Ok(line) => {
            println!("{line}");
            std::process::ExitCode::SUCCESS
        }
        Err(code) => std::process::ExitCode::from(code),
    }
}

#[cfg(not(target_os = "linux"))]
fn main() -> std::process::ExitCode {
    eprintln!("preload_order reads page-cache residency with mincore and runs only on Linux");
    std::process::ExitCode::FAILURE
}
