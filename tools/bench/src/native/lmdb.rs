//! LMDB through `lmdb.h`. One wrapper call is one LMDB call.
use std::{
    ffi::{CStr, CString, c_char, c_int, c_uint, c_void},
    io,
    marker::PhantomData,
    mem::MaybeUninit,
    os::unix::ffi::OsStrExt,
    path::Path,
    ptr, slice,
};

/// Flags of `mdb_env_open` and `mdb_txn_begin`, with the values of `lmdb.h`.
pub const RDONLY: c_uint = 0x20000;
/// Let one thread hold several read transactions at once.
pub const NOTLS: c_uint = 0x20_0000;
/// Do not ask the kernel to read ahead in the map.
pub const NORDAHEAD: c_uint = 0x80_0000;
/// `mdb_put` flag: the key is larger than every stored key.
pub const APPEND: c_uint = 0x20000;

const NOTFOUND: c_int = -30798;
/// `MDB_cursor_op` values used here.
const NEXT: c_uint = 8;
const SET_RANGE: c_uint = 17;
/// Permissions of a created data file: owner read and write, as the earlier
/// C++ adapters passed.
const MODE: c_uint = 0o600;

#[repr(C)]
struct Val {
    size: usize,
    data: *mut c_void,
}

impl Val {
    #[inline]
    fn of(bytes: &[u8]) -> Self {
        Self {
            size: bytes.len(),
            data: bytes.as_ptr() as *mut c_void,
        }
    }

    const fn empty() -> Self {
        Self {
            size: 0,
            data: ptr::null_mut(),
        }
    }

    /// # Safety
    /// The value must have been filled by LMDB and the caller must choose a
    /// lifetime within which the transaction makes no update and does not end.
    #[inline]
    unsafe fn bytes<'a>(&self) -> &'a [u8] {
        // SAFETY: LMDB returned `size` readable bytes at `data` inside its map.
        unsafe { slice::from_raw_parts(self.data as *const u8, self.size) }
    }
}

#[repr(C)]
struct RawEnv {
    _opaque: [u8; 0],
}
#[repr(C)]
struct RawTxn {
    _opaque: [u8; 0],
}
#[repr(C)]
struct RawCursor {
    _opaque: [u8; 0],
}

#[link(name = "lmdb")]
unsafe extern "C" {
    fn mdb_strerror(err: c_int) -> *const c_char;
    fn mdb_env_create(env: *mut *mut RawEnv) -> c_int;
    fn mdb_env_set_mapsize(env: *mut RawEnv, size: usize) -> c_int;
    fn mdb_env_open(env: *mut RawEnv, path: *const c_char, flags: c_uint, mode: c_uint) -> c_int;
    fn mdb_env_close(env: *mut RawEnv);
    fn mdb_txn_begin(
        env: *mut RawEnv,
        parent: *mut RawTxn,
        flags: c_uint,
        txn: *mut *mut RawTxn,
    ) -> c_int;
    fn mdb_txn_commit(txn: *mut RawTxn) -> c_int;
    fn mdb_txn_abort(txn: *mut RawTxn);
    fn mdb_dbi_open(
        txn: *mut RawTxn,
        name: *const c_char,
        flags: c_uint,
        dbi: *mut c_uint,
    ) -> c_int;
    fn mdb_get(txn: *mut RawTxn, dbi: c_uint, key: *mut Val, data: *mut Val) -> c_int;
    fn mdb_put(
        txn: *mut RawTxn,
        dbi: c_uint,
        key: *mut Val,
        data: *mut Val,
        flags: c_uint,
    ) -> c_int;
    fn mdb_cursor_open(txn: *mut RawTxn, dbi: c_uint, cursor: *mut *mut RawCursor) -> c_int;
    fn mdb_cursor_close(cursor: *mut RawCursor);
    fn mdb_cursor_get(cursor: *mut RawCursor, key: *mut Val, data: *mut Val, op: c_uint) -> c_int;
    fn mdb_cmp(txn: *mut RawTxn, dbi: c_uint, a: *const Val, b: *const Val) -> c_int;
}

/// The success test is inlined into every caller; the failure is out of line.
#[expect(
    clippy::inline_always,
    reason = "the C++ programs this replaces inline the same test; a call here would be a difference between the two"
)]
#[inline(always)]
fn check(code: c_int) -> io::Result<()> {
    if code == 0 {
        Ok(())
    } else {
        Err(failure(code))
    }
}

#[cold]
#[inline(never)]
fn failure(code: c_int) -> io::Error {
    // SAFETY: `mdb_strerror` returns a static NUL-terminated string.
    let text = unsafe { CStr::from_ptr(mdb_strerror(code)) };
    io::Error::other(text.to_string_lossy().into_owned())
}

/// An open environment. Closed when dropped.
pub struct Env {
    raw: *mut RawEnv,
}

// SAFETY: an LMDB environment may be used from any thread, and from several
// at once; transactions, not the environment, are tied to a thread.
unsafe impl Send for Env {}
// SAFETY: as above.
unsafe impl Sync for Env {}

impl Env {
    /// `mdb_env_create`, `mdb_env_set_mapsize`, `mdb_env_open`.
    ///
    /// # Errors
    ///
    /// When the path contains a NUL byte, and with the error LMDB reports, by its code.
    #[inline]
    pub fn open(path: &Path, map_bytes: usize, flags: c_uint) -> io::Result<Self> {
        let path = CString::new(path.as_os_str().as_bytes())?;
        let mut raw = ptr::null_mut();
        // SAFETY: `raw` receives a fresh environment. On any later failure
        // the `Env` built here closes it, which LMDB requires even then.
        unsafe {
            check(mdb_env_create(&raw mut raw))?;
            let env = Self { raw };
            check(mdb_env_set_mapsize(raw, map_bytes))?;
            check(mdb_env_open(raw, path.as_ptr(), flags, MODE))?;
            Ok(env)
        }
    }

    /// `mdb_txn_begin` for a read-only transaction.
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code.
    #[inline]
    pub fn read(&self) -> io::Result<Txn<'_>> {
        self.begin(RDONLY)
    }

    /// `mdb_txn_begin` for a write transaction.
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code.
    #[inline]
    pub fn write(&self) -> io::Result<Txn<'_>> {
        self.begin(0)
    }

    #[inline]
    fn begin(&self, flags: c_uint) -> io::Result<Txn<'_>> {
        let mut raw = ptr::null_mut();
        // SAFETY: the environment is open and the transaction borrows it.
        check(unsafe { mdb_txn_begin(self.raw, ptr::null_mut(), flags, &raw mut raw) })?;
        Ok(Txn {
            raw,
            env: PhantomData,
            thread: PhantomData,
        })
    }
}

impl Drop for Env {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: every transaction borrows the environment, so none is live.
        unsafe { mdb_env_close(self.raw) }
    }
}

/// The handle of the unnamed database of an environment.
#[derive(Clone, Copy)]
pub struct Dbi(c_uint);

/// A transaction. Dropping it aborts it; `commit` consumes it.
///
/// It is neither `Send` nor `Sync`: LMDB ties a transaction to the thread
/// that began it.
pub struct Txn<'env> {
    raw: *mut RawTxn,
    env: PhantomData<&'env Env>,
    thread: PhantomData<*mut ()>,
}

impl Txn<'_> {
    /// `mdb_dbi_open` of the unnamed database.
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code.
    #[inline]
    pub fn dbi(&self) -> io::Result<Dbi> {
        let mut dbi = 0;
        // SAFETY: the transaction is live; a null name is the main database.
        check(unsafe { mdb_dbi_open(self.raw, ptr::null(), 0, &raw mut dbi) })?;
        Ok(Dbi(dbi))
    }

    /// `mdb_get`. The bytes are the stored bytes inside the map, not a copy.
    /// They stay valid while this transaction is borrowed: an update needs
    /// `&mut self`, and ending the transaction consumes it.
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code. A key that is absent is `None`, not an error.
    #[inline]
    pub fn get(&self, dbi: Dbi, key: &[u8]) -> io::Result<Option<&[u8]>> {
        let (mut key, mut data) = (Val::of(key), Val::empty());
        // SAFETY: both values are valid for the call; LMDB only reads the key.
        match unsafe { mdb_get(self.raw, dbi.0, &raw mut key, &raw mut data) } {
            NOTFOUND => Ok(None),
            // SAFETY: filled by LMDB; the lifetime is the borrow of `self`.
            code => check(code).map(|()| Some(unsafe { data.bytes() })),
        }
    }

    /// `mdb_put` with the given flags (0 or [`APPEND`]).
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code.
    #[inline]
    pub fn put(&mut self, dbi: Dbi, key: &[u8], value: &[u8], flags: c_uint) -> io::Result<()> {
        let (mut key, mut data) = (Val::of(key), Val::of(value));
        // SAFETY: without `MDB_RESERVE` LMDB only reads both values.
        check(unsafe { mdb_put(self.raw, dbi.0, &raw mut key, &raw mut data, flags) })
    }

    /// `mdb_cmp`: the database's key order.
    #[inline]
    pub fn cmp(&self, dbi: Dbi, a: &[u8], b: &[u8]) -> std::cmp::Ordering {
        // SAFETY: both values are valid for the call and only read.
        unsafe { mdb_cmp(self.raw, dbi.0, &Val::of(a), &Val::of(b)) }.cmp(&0)
    }

    /// `mdb_cursor_open`.
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code.
    #[inline]
    pub fn cursor(&self, dbi: Dbi) -> io::Result<Cursor<'_>> {
        let mut raw = ptr::null_mut();
        // SAFETY: the transaction is live and the cursor borrows it.
        check(unsafe { mdb_cursor_open(self.raw, dbi.0, &raw mut raw) })?;
        Ok(Cursor {
            raw,
            txn: PhantomData,
        })
    }

    /// `mdb_txn_commit`.
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code.
    #[inline]
    pub fn commit(self) -> io::Result<()> {
        let raw = self.raw;
        std::mem::forget(self);
        // SAFETY: the transaction is live and is not used again; commit
        // frees it whether or not it succeeds.
        check(unsafe { mdb_txn_commit(raw) })
    }
}

impl Drop for Txn<'_> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: the transaction is live; cursors borrow it and are gone.
        unsafe { mdb_txn_abort(self.raw) }
    }
}

/// A cursor over the unnamed database. Closed when dropped.
pub struct Cursor<'txn> {
    raw: *mut RawCursor,
    txn: PhantomData<&'txn Txn<'txn>>,
}

impl<'txn> Cursor<'txn> {
    /// `mdb_cursor_get(MDB_SET_RANGE)`: the first entry at or after `key`.
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code. The end of the database is `None`, not an error.
    #[inline]
    pub fn seek(&mut self, key: &[u8]) -> io::Result<Option<(&'txn [u8], &'txn [u8])>> {
        let (mut key, mut data) = (MaybeUninit::new(Val::of(key)), MaybeUninit::uninit());
        // SAFETY: LMDB reads the key and, on success, writes both values.
        let code =
            unsafe { mdb_cursor_get(self.raw, key.as_mut_ptr(), data.as_mut_ptr(), SET_RANGE) };
        Self::entry(code, key, data)
    }

    /// `mdb_cursor_get(MDB_NEXT)`.
    ///
    /// # Errors
    ///
    /// With the error LMDB reports, by its code. The end of the database is `None`, not an error.
    #[inline]
    pub fn next_entry(&mut self) -> io::Result<Option<(&'txn [u8], &'txn [u8])>> {
        // `MDB_NEXT` reads neither value, so neither is initialized first,
        // as when a C caller passes values left from the previous call.
        let (mut key, mut data) = (MaybeUninit::uninit(), MaybeUninit::uninit());
        // SAFETY: LMDB only writes both values, and only on success.
        let code = unsafe { mdb_cursor_get(self.raw, key.as_mut_ptr(), data.as_mut_ptr(), NEXT) };
        Self::entry(code, key, data)
    }

    #[expect(
        clippy::inline_always,
        reason = "the C++ programs this replaces inline the same test; a call here would be a difference between the two"
    )]
    #[inline(always)]
    fn entry(
        code: c_int,
        key: MaybeUninit<Val>,
        data: MaybeUninit<Val>,
    ) -> io::Result<Option<(&'txn [u8], &'txn [u8])>> {
        if code == NOTFOUND {
            return Ok(None);
        }
        check(code)?;
        // SAFETY: on success LMDB filled both values with bytes inside the
        // map. The cursor borrows the transaction for `'txn`, so no update
        // can intervene while the bytes are in use.
        Ok(Some(unsafe {
            (key.assume_init().bytes(), data.assume_init().bytes())
        }))
    }
}

impl Drop for Cursor<'_> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: the cursor is open and its transaction is still live.
        unsafe { mdb_cursor_close(self.raw) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stores_reads_in_place_and_scans() {
        let dir = tempfile::tempdir().unwrap();
        let env = Env::open(dir.path(), 16 << 20, 0).unwrap();
        let mut txn = env.write().unwrap();
        let dbi = txn.dbi().unwrap();
        for k in 0u64..100 {
            txn.put(dbi, &k.to_be_bytes(), &(k * 3).to_be_bytes(), APPEND)
                .unwrap();
        }
        assert!(txn.put(dbi, &5u64.to_be_bytes(), b"x", APPEND).is_err());
        txn.commit().unwrap();

        let txn = env.read().unwrap();
        let dbi = txn.dbi().unwrap();
        let seven = txn.get(dbi, &7u64.to_be_bytes()).unwrap().unwrap();
        assert_eq!(seven, 21u64.to_be_bytes());
        assert!(txn.get(dbi, &100u64.to_be_bytes()).unwrap().is_none());
        // Two reads of one key return the same address: the map, not a copy.
        let again = txn.get(dbi, &7u64.to_be_bytes()).unwrap().unwrap();
        assert_eq!(seven.as_ptr(), again.as_ptr());
        let mut cursor = txn.cursor(dbi).unwrap();
        let mut seen = Vec::new();
        let mut entry = cursor.seek(&97u64.to_be_bytes()).unwrap();
        while let Some((key, _)) = entry {
            seen.push(u64::from_be_bytes(key.try_into().unwrap()));
            entry = cursor.next_entry().unwrap();
        }
        assert_eq!(seen, [97, 98, 99]);
        assert!(
            txn.cmp(dbi, &1u64.to_be_bytes(), &2u64.to_be_bytes())
                .is_lt()
        );
        drop(cursor);
        drop(txn);

        // An aborted write leaves no trace; a reopened file keeps the rest.
        let mut txn = env.write().unwrap();
        txn.put(dbi, &500u64.to_be_bytes(), b"gone", 0).unwrap();
        drop(txn);
        drop(env);
        let env = Env::open(dir.path(), 16 << 20, RDONLY).unwrap();
        let txn = env.read().unwrap();
        let dbi = txn.dbi().unwrap();
        assert!(txn.get(dbi, &500u64.to_be_bytes()).unwrap().is_none());
        assert!(txn.get(dbi, &99u64.to_be_bytes()).unwrap().is_some());
    }
}
