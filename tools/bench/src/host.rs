//! Facts about the machine, and operations that only some systems offer.
//!
//! Everything specific to a CPU, an operating system or a filesystem is read
//! here and handed to an experiment as a value. An experiment states which
//! facts it needs; it does not probe the machine itself.
use std::{collections::BTreeMap, fs, io, path::Path};

/// How large a leaf should be, chosen by the caller and resolved here.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum LeafPolicy {
    /// The size of a virtual-memory page.
    OsPage,
    /// The preferred I/O block of the filesystem that holds the data.
    FsBlock,
    /// A fixed number of bytes.
    Bytes(u64),
}

impl LeafPolicy {
    /// A policy from its name: `os-page`, `fs-block` or a number of bytes.
    ///
    /// # Errors
    ///
    /// On any other text.
    pub fn parse(text: &str) -> Result<Self, String> {
        match text {
            "os-page" => Ok(Self::OsPage),
            "fs-block" => Ok(Self::FsBlock),
            other => other.parse().map(Self::Bytes).map_err(|_| {
                format!("leaf policy {other:?} is not os-page, fs-block or a byte count")
            }),
        }
    }

    pub fn name(self) -> String {
        match self {
            Self::OsPage => "os-page".into(),
            Self::FsBlock => "fs-block".into(),
            Self::Bytes(n) => n.to_string(),
        }
    }

    /// The leaf budget in bytes on a host with these sizes.
    ///
    /// # Errors
    ///
    /// When the budget is zero.
    pub fn bytes(self, page: u64, block: u64) -> Result<u64, String> {
        let size = match self {
            Self::OsPage => page,
            Self::FsBlock => block,
            Self::Bytes(n) => n,
        };
        if size == 0 {
            return Err("leaf budget must be positive".into());
        }
        Ok(size)
    }
}

/// The measurement context recorded beside results.
#[derive(Clone, Debug, PartialEq)]
pub struct Profile {
    pub os: String,
    pub kernel: String,
    pub arch: String,
    /// CPUs this process may run on.
    pub affinity: Vec<usize>,
    /// Distinct cache line sizes sysfs reports for each of those CPUs.
    pub line_bytes: BTreeMap<usize, Vec<u64>>,
    pub page_bytes: u64,
    pub block_bytes: u64,
}

#[cfg(target_os = "linux")]
mod linux {
    use super::{BTreeMap, Path, Profile, fs, io};
    use std::{ffi::CStr, os::unix::ffi::OsStrExt};

    fn text(field: &[libc::c_char]) -> String {
        // SAFETY: `uname` fills each field with a NUL-terminated string.
        unsafe { CStr::from_ptr(field.as_ptr()) }
            .to_string_lossy()
            .into_owned()
    }

    /// The processors this process may run on, by `sched_getaffinity`.
    ///
    /// # Errors
    ///
    /// When the operating system refuses the call.
    pub fn affinity() -> io::Result<Vec<usize>> {
        // SAFETY: `cpu_set_t` is a bit set, valid when zeroed, and the call
        // writes at most the size it is given.
        let set = unsafe {
            let mut set: libc::cpu_set_t = std::mem::zeroed();
            if libc::sched_getaffinity(0, size_of::<libc::cpu_set_t>(), &raw mut set) != 0 {
                return Err(io::Error::last_os_error());
            }
            set
        };
        Ok((0..libc::CPU_SETSIZE as usize)
            // SAFETY: the index is below CPU_SETSIZE.
            .filter(|&cpu| unsafe { libc::CPU_ISSET(cpu, &set) })
            .collect())
    }

    pub fn page_bytes() -> u64 {
        // SAFETY: `sysconf` takes an integer and returns one.
        unsafe { crate::cast::to_u64(libc::sysconf(libc::_SC_PAGESIZE)) }
    }

    /// The preferred I/O block of the filesystem that holds `directory`, by `statvfs`.
    ///
    /// # Errors
    ///
    /// When the path contains a NUL byte or the operating system refuses the call.
    pub fn block_bytes(directory: &Path) -> io::Result<u64> {
        let path = std::ffi::CString::new(directory.as_os_str().as_bytes())?;
        // SAFETY: the path is NUL-terminated and `statvfs` is plain integers.
        unsafe {
            let mut stat: libc::statvfs = std::mem::zeroed();
            if libc::statvfs(path.as_ptr(), &raw mut stat) != 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(stat.f_bsize as u64)
        }
    }

    /// The kernel, the processors and the sizes a measurement depends on.
    ///
    /// # Errors
    ///
    /// When `uname`, `sched_getaffinity` or `statvfs` fails.
    pub fn profile(directory: &Path) -> io::Result<Profile> {
        // SAFETY: `utsname` is character arrays, valid when zeroed.
        let names = unsafe {
            let mut names: libc::utsname = std::mem::zeroed();
            if libc::uname(&raw mut names) != 0 {
                return Err(io::Error::last_os_error());
            }
            names
        };
        let affinity = affinity()?;
        let mut line_bytes = BTreeMap::new();
        for &cpu in &affinity {
            let Ok(entries) = fs::read_dir(format!("/sys/devices/system/cpu/cpu{cpu}/cache"))
            else {
                continue;
            };
            let mut sizes: Vec<u64> = entries
                .flatten()
                .filter(|e| e.file_name().to_string_lossy().starts_with("index"))
                .filter_map(|e| fs::read_to_string(e.path().join("coherency_line_size")).ok())
                .filter_map(|text| text.trim().parse().ok())
                .collect();
            sizes.sort_unstable();
            sizes.dedup();
            if !sizes.is_empty() {
                line_bytes.insert(cpu, sizes);
            }
        }
        Ok(Profile {
            os: text(&names.sysname),
            kernel: text(&names.release),
            arch: text(&names.machine),
            affinity,
            line_bytes,
            page_bytes: page_bytes(),
            block_bytes: block_bytes(directory)?,
        })
    }
}

#[cfg(target_os = "linux")]
pub use linux::{affinity, block_bytes, page_bytes, profile};

/// File-cache control for private temporary files. Only Linux exposes
/// residency and eviction per file, so cold-start experiments run only there.
#[cfg(target_os = "linux")]
pub mod cache {
    use crate::process::files;
    use std::{fs::File, io, os::fd::AsRawFd, path::Path, ptr};

    /// Pages of `file` now in the page cache, by `mincore` on a private map.
    ///
    /// # Errors
    ///
    /// When the file cannot be mapped or `mincore` fails.
    pub fn resident(file: &File) -> io::Result<u64> {
        let len = crate::cast::to_usize(file.metadata()?.len());
        if len == 0 {
            return Ok(0);
        }
        let page = crate::cast::to_usize(super::page_bytes());
        let mut bits = vec![0u8; len.div_ceil(page)];
        // SAFETY: the mapping is private, covers `len` bytes of an open file,
        // is never read through, and is unmapped before returning. `bits`
        // has one byte per page as `mincore` requires.
        unsafe {
            let map = libc::mmap(
                ptr::null_mut(),
                len,
                libc::PROT_READ,
                libc::MAP_PRIVATE,
                file.as_raw_fd(),
                0,
            );
            if map == libc::MAP_FAILED {
                return Err(io::Error::last_os_error());
            }
            let status = libc::mincore(map, len, bits.as_mut_ptr());
            let error = io::Error::last_os_error();
            libc::munmap(map, len);
            if status != 0 {
                return Err(error);
            }
        }
        Ok(bits.iter().map(|b| u64::from(b & 1)).sum())
    }

    /// What eviction found and left: bytes, pages, resident before and after.
    #[derive(Clone, Copy, Debug, Default, PartialEq)]
    pub struct Evicted {
        pub bytes: u64,
        pub pages: u64,
        pub before: u64,
        pub after: u64,
    }

    /// The kernel may keep pages that were dirty at the first request, so the
    /// sync-and-drop pair is tried once more before the remainder is reported.
    const ATTEMPTS: usize = 2;

    /// Drop every non-empty file below `directory` from the page cache.
    ///
    /// # Errors
    ///
    /// When a file below `directory` cannot be listed, opened, synced or advised.
    pub fn evict(directory: &Path) -> io::Result<Evicted> {
        let page = super::page_bytes();
        let mut total = Evicted::default();
        for path in files(directory)? {
            let file = File::open(&path)?;
            let len = file.metadata()?.len();
            if len == 0 {
                continue;
            }
            total.bytes += len;
            total.pages += len.div_ceil(page);
            total.before += resident(&file)?;
            let mut left = 0;
            for _ in 0..ATTEMPTS {
                file.sync_all()?;
                rustix::fs::fadvise(&file, 0, None, rustix::fs::Advice::DontNeed)?;
                left = resident(&file)?;
                if left == 0 {
                    break;
                }
            }
            total.after += left;
        }
        Ok(total)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leaf_policy_resolves_against_the_host() {
        assert_eq!(
            LeafPolicy::parse("os-page").unwrap().bytes(4096, 512),
            Ok(4096)
        );
        assert_eq!(
            LeafPolicy::parse("fs-block").unwrap().bytes(4096, 512),
            Ok(512)
        );
        assert_eq!(
            LeafPolicy::parse("8192").unwrap().bytes(4096, 512),
            Ok(8192)
        );
        assert!(LeafPolicy::parse("0").unwrap().bytes(4096, 512).is_err());
        assert!(LeafPolicy::parse("large").is_err());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reads_the_host_and_the_page_cache() {
        let dir = tempfile::tempdir().unwrap();
        let host = profile(dir.path()).unwrap();
        assert_eq!(host.os, "Linux");
        assert!(!host.affinity.is_empty() && host.page_bytes.is_power_of_two());
        fs::write(
            dir.path().join("data"),
            vec![7u8; 3 * crate::cast::to_usize(host.page_bytes) + 1],
        )
        .unwrap();
        let found = cache::evict(dir.path()).unwrap();
        assert_eq!((found.bytes, found.pages), (3 * host.page_bytes + 1, 4));
        assert!(found.before <= 4 && found.after <= found.before);
    }
}
