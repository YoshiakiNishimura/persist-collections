//! RocksDB through `rocksdb/c.h`, the C interface RocksDB ships.
//!
//! Each wrapper is one C function, and each C function forwards to the C++
//! method named in its comment. Reads use the pinning forms: they hand out
//! the engine's own bytes, and a caller that keeps a value copies it once,
//! as `DB::Get(…, std::string*)` does.
use std::{
    ffi::{CStr, CString, c_char, c_int, c_uchar, c_void},
    fmt, io,
    marker::PhantomData,
    os::unix::ffi::OsStrExt,
    path::Path,
    ptr, slice,
};

/// `rocksdb_no_compression` of `c.h`.
const NO_COMPRESSION: c_int = 0;
/// How `Status::ToString` begins for `Status::Busy` and `Status::TryAgain`.
/// The C interface reports a status only as this text.
const BUSY: &str = "Resource busy";
const TRY_AGAIN: &str = "Operation failed. Try again.";

macro_rules! opaque {
    ($($name:ident)*) => {$(
        #[repr(C)]
        struct $name {
            _opaque: [u8; 0],
        }
    )*};
}
opaque!(RawDb RawOptions RawTable RawCache RawRead RawWrite RawBatch RawFlush RawSnapshot RawIter
    RawPinned RawFamily RawOptimistic RawOptimisticOptions RawTxn);

type Errptr = *mut *mut c_char;

#[link(name = "rocksdb")]
unsafe extern "C" {
    fn rocksdb_free(ptr: *mut c_void);
    fn rocksdb_options_create() -> *mut RawOptions;
    fn rocksdb_options_destroy(options: *mut RawOptions);
    fn rocksdb_options_set_create_if_missing(options: *mut RawOptions, value: c_uchar);
    fn rocksdb_options_set_compression(options: *mut RawOptions, value: c_int);
    fn rocksdb_options_set_block_based_table_factory(
        options: *mut RawOptions,
        table: *mut RawTable,
    );
    fn rocksdb_block_based_options_create() -> *mut RawTable;
    fn rocksdb_block_based_options_destroy(table: *mut RawTable);
    fn rocksdb_block_based_options_set_block_cache(table: *mut RawTable, cache: *mut RawCache);
    fn rocksdb_cache_create_lru(capacity: usize) -> *mut RawCache;
    fn rocksdb_cache_destroy(cache: *mut RawCache);
    fn rocksdb_open(options: *const RawOptions, name: *const c_char, err: Errptr) -> *mut RawDb;
    fn rocksdb_close(db: *mut RawDb);
    fn rocksdb_get_default_column_family_handle(db: *mut RawDb) -> *mut RawFamily;
    fn rocksdb_readoptions_create() -> *mut RawRead;
    fn rocksdb_readoptions_destroy(options: *mut RawRead);
    fn rocksdb_readoptions_set_snapshot(options: *mut RawRead, snapshot: *const RawSnapshot);
    fn rocksdb_writeoptions_create() -> *mut RawWrite;
    fn rocksdb_writeoptions_destroy(options: *mut RawWrite);
    fn rocksdb_writeoptions_set_sync(options: *mut RawWrite, value: c_uchar);
    fn rocksdb_writebatch_create() -> *mut RawBatch;
    fn rocksdb_writebatch_destroy(batch: *mut RawBatch);
    fn rocksdb_writebatch_put(
        batch: *mut RawBatch,
        key: *const c_char,
        key_len: usize,
        value: *const c_char,
        value_len: usize,
    );
    fn rocksdb_write(db: *mut RawDb, options: *const RawWrite, batch: *mut RawBatch, err: Errptr);
    fn rocksdb_get_pinned(
        db: *mut RawDb,
        options: *const RawRead,
        key: *const c_char,
        key_len: usize,
        err: Errptr,
    ) -> *mut RawPinned;
    fn rocksdb_pinnableslice_destroy(value: *mut RawPinned);
    fn rocksdb_pinnableslice_value(value: *const RawPinned, len: *mut usize) -> *const c_char;
    fn rocksdb_batched_multi_get_cf(
        db: *mut RawDb,
        options: *const RawRead,
        family: *mut RawFamily,
        count: usize,
        keys: *const *const c_char,
        key_lens: *const usize,
        values: *mut *mut RawPinned,
        errs: *mut *mut c_char,
        sorted_input: bool,
    );
    fn rocksdb_create_snapshot(db: *mut RawDb) -> *const RawSnapshot;
    fn rocksdb_release_snapshot(db: *mut RawDb, snapshot: *const RawSnapshot);
    fn rocksdb_create_iterator(db: *mut RawDb, options: *const RawRead) -> *mut RawIter;
    fn rocksdb_iter_destroy(iter: *mut RawIter);
    fn rocksdb_iter_valid(iter: *const RawIter) -> c_uchar;
    fn rocksdb_iter_seek(iter: *mut RawIter, key: *const c_char, len: usize);
    fn rocksdb_iter_next(iter: *mut RawIter);
    fn rocksdb_iter_key(iter: *const RawIter, len: *mut usize) -> *const c_char;
    fn rocksdb_iter_value(iter: *const RawIter, len: *mut usize) -> *const c_char;
    fn rocksdb_iter_get_error(iter: *const RawIter, err: Errptr);
    fn rocksdb_flushoptions_create() -> *mut RawFlush;
    fn rocksdb_flushoptions_destroy(options: *mut RawFlush);
    fn rocksdb_flushoptions_set_wait(options: *mut RawFlush, value: c_uchar);
    fn rocksdb_flush(db: *mut RawDb, options: *const RawFlush, err: Errptr);
    fn rocksdb_compact_range(
        db: *mut RawDb,
        start: *const c_char,
        start_len: usize,
        limit: *const c_char,
        limit_len: usize,
    );
    fn rocksdb_optimistictransactiondb_open(
        options: *const RawOptions,
        name: *const c_char,
        err: Errptr,
    ) -> *mut RawOptimistic;
    fn rocksdb_optimistictransactiondb_close(db: *mut RawOptimistic);
    fn rocksdb_optimistictransactiondb_get_base_db(db: *mut RawOptimistic) -> *mut RawDb;
    fn rocksdb_optimistictransactiondb_close_base_db(base: *mut RawDb);
    fn rocksdb_optimistictransaction_options_create() -> *mut RawOptimisticOptions;
    fn rocksdb_optimistictransaction_options_destroy(options: *mut RawOptimisticOptions);
    fn rocksdb_optimistictransaction_options_set_set_snapshot(
        options: *mut RawOptimisticOptions,
        value: c_uchar,
    );
    fn rocksdb_optimistictransaction_begin(
        db: *mut RawOptimistic,
        write: *const RawWrite,
        options: *const RawOptimisticOptions,
        old: *mut RawTxn,
    ) -> *mut RawTxn;
    fn rocksdb_transaction_get_snapshot(txn: *mut RawTxn) -> *const RawSnapshot;
    fn rocksdb_transaction_get_pinned_for_update(
        txn: *mut RawTxn,
        options: *const RawRead,
        key: *const c_char,
        key_len: usize,
        exclusive: c_uchar,
        err: Errptr,
    ) -> *mut RawPinned;
    fn rocksdb_transaction_put(
        txn: *mut RawTxn,
        key: *const c_char,
        key_len: usize,
        value: *const c_char,
        value_len: usize,
        err: Errptr,
    );
    fn rocksdb_transaction_commit(txn: *mut RawTxn, err: Errptr);
    fn rocksdb_transaction_destroy(txn: *mut RawTxn);
}

/// A failed `rocksdb::Status`, as its text.
#[derive(Debug)]
pub struct Error(String);

impl Error {
    /// `Status::IsBusy`: a conflicting write was detected.
    #[inline]
    pub fn is_busy(&self) -> bool {
        self.0.starts_with(BUSY)
    }

    /// `Status::IsTryAgain`: the conflict check could not be made.
    #[inline]
    pub fn is_try_again(&self) -> bool {
        self.0.starts_with(TRY_AGAIN)
    }
}

impl fmt::Display for Error {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Error {}

impl From<Error> for io::Error {
    #[inline]
    fn from(error: Error) -> Self {
        io::Error::other(error.0)
    }
}

/// Take ownership of an error string the C interface allocated. The success
/// test is inlined into every caller; the failure is out of line.
#[expect(
    clippy::inline_always,
    reason = "the C++ programs this replaces inline the same test; a call here would be a difference between the two"
)]
#[inline(always)]
fn taken(err: *mut c_char) -> Result<(), Error> {
    if err.is_null() {
        Ok(())
    } else {
        Err(failure(err))
    }
}

#[cold]
#[inline(never)]
fn failure(err: *mut c_char) -> Error {
    // SAFETY: a non-null error is a NUL-terminated string allocated by
    // RocksDB for the caller, freed here exactly once.
    unsafe {
        let text = CStr::from_ptr(err).to_string_lossy().into_owned();
        rocksdb_free(err.cast());
        Error(text)
    }
}

/// Run a C function that reports through an error pointer.
#[expect(
    clippy::inline_always,
    reason = "the C++ programs this replaces inline the same test; a call here would be a difference between the two"
)]
#[inline(always)]
fn status<T>(call: impl FnOnce(Errptr) -> T) -> Result<T, Error> {
    let mut err = ptr::null_mut();
    let result = call(&raw mut err);
    taken(err).map(|()| result)
}

#[inline]
fn chars(bytes: &[u8]) -> *const c_char {
    bytes.as_ptr().cast()
}

#[inline]
fn c_path(path: &Path) -> io::Result<CString> {
    Ok(CString::new(path.as_os_str().as_bytes())?)
}

/// `rocksdb::Options` with the settings the comparisons use.
pub struct Options {
    raw: *mut RawOptions,
}

impl Options {
    /// Default options without compression, the setting of every comparison.
    #[inline]
    pub fn uncompressed() -> Self {
        // SAFETY: creates an options object owned by the result.
        let raw = unsafe { rocksdb_options_create() };
        // SAFETY: `raw` is a live options object.
        unsafe { rocksdb_options_set_compression(raw, NO_COMPRESSION) };
        Self { raw }
    }

    /// `Options::create_if_missing`.
    #[inline]
    #[must_use]
    pub fn create_if_missing(self, create: bool) -> Self {
        // SAFETY: `raw` is a live options object.
        unsafe { rocksdb_options_set_create_if_missing(self.raw, create.into()) };
        self
    }

    /// A block-based table whose block cache is an LRU cache of `bytes`:
    /// `BlockBasedTableOptions::block_cache = NewLRUCache(bytes)`.
    #[inline]
    #[must_use]
    pub fn block_cache(self, bytes: usize) -> Self {
        // SAFETY: the options take shared ownership of the cache and copy the
        // table settings, so both temporaries are released here.
        unsafe {
            let cache = rocksdb_cache_create_lru(bytes);
            let table = rocksdb_block_based_options_create();
            rocksdb_block_based_options_set_block_cache(table, cache);
            rocksdb_options_set_block_based_table_factory(self.raw, table);
            rocksdb_block_based_options_destroy(table);
            rocksdb_cache_destroy(cache);
        }
        self
    }
}

impl Drop for Options {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: owned and not used again. An open database keeps its own copy.
        unsafe { rocksdb_options_destroy(self.raw) }
    }
}

/// `rocksdb::WriteOptions`. Create it outside a timed region.
pub struct WriteOptions {
    raw: *mut RawWrite,
}

impl WriteOptions {
    /// `WriteOptions::sync = sync`.
    #[inline]
    pub fn new(sync: bool) -> Self {
        // SAFETY: creates an object owned by the result and sets one field.
        unsafe {
            let raw = rocksdb_writeoptions_create();
            rocksdb_writeoptions_set_sync(raw, sync.into());
            Self { raw }
        }
    }
}

impl Drop for WriteOptions {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: owned and not used again.
        unsafe { rocksdb_writeoptions_destroy(self.raw) }
    }
}

/// `rocksdb::ReadOptions`, optionally reading at a snapshot it borrows.
/// Create it outside a timed region.
pub struct ReadOptions<'snapshot> {
    raw: *mut RawRead,
    snapshot: PhantomData<&'snapshot ()>,
}

impl ReadOptions<'static> {
    /// Default read options: the latest committed state.
    #[inline]
    pub fn latest() -> Self {
        // SAFETY: creates an object owned by the result.
        let raw = unsafe { rocksdb_readoptions_create() };
        Self {
            raw,
            snapshot: PhantomData,
        }
    }
}

impl<'snapshot> ReadOptions<'snapshot> {
    /// `ReadOptions::snapshot = snapshot`.
    #[inline]
    pub fn at(snapshot: &'snapshot impl AsSnapshot) -> Self {
        ReadOptions::latest().retarget(snapshot)
    }

    /// Point existing options at another snapshot. This stores one pointer
    /// and allocates nothing, so a timed region that takes a snapshot costs
    /// what assigning `ReadOptions::snapshot` costs in C++.
    #[inline]
    pub fn retarget(self, snapshot: &impl AsSnapshot) -> ReadOptions<'_> {
        // SAFETY: both are live, and the result borrows the snapshot.
        unsafe { rocksdb_readoptions_set_snapshot(self.raw, snapshot.raw().cast()) };
        ReadOptions {
            raw: std::mem::ManuallyDrop::new(self).raw,
            snapshot: PhantomData,
        }
    }

    /// Stop reading at a snapshot: `ReadOptions::snapshot = nullptr`.
    #[inline]
    pub fn detach(self) -> ReadOptions<'static> {
        // SAFETY: the options are live; null means the latest state.
        unsafe { rocksdb_readoptions_set_snapshot(self.raw, ptr::null()) };
        ReadOptions {
            raw: std::mem::ManuallyDrop::new(self).raw,
            snapshot: PhantomData,
        }
    }
}

impl Drop for ReadOptions<'_> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: owned and not used again.
        unsafe { rocksdb_readoptions_destroy(self.raw) }
    }
}

/// `rocksdb::WriteBatch`.
pub struct WriteBatch {
    raw: *mut RawBatch,
}

impl WriteBatch {
    #[allow(clippy::new_without_default)]
    #[inline]
    pub fn new() -> Self {
        // SAFETY: creates a batch owned by the result.
        let raw = unsafe { rocksdb_writebatch_create() };
        Self { raw }
    }

    /// `WriteBatch::Put`.
    #[inline]
    pub fn put(&mut self, key: &[u8], value: &[u8]) {
        // SAFETY: the batch copies both byte strings during the call.
        unsafe {
            rocksdb_writebatch_put(self.raw, chars(key), key.len(), chars(value), value.len());
        }
    }
}

impl Drop for WriteBatch {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: owned and not used again.
        unsafe { rocksdb_writebatch_destroy(self.raw) }
    }
}

/// A value the engine keeps pinned: a `rocksdb::PinnableSlice`.
pub struct Pinned<'a> {
    raw: *mut RawPinned,
    owner: PhantomData<&'a ()>,
}

impl Pinned<'_> {
    /// The engine's bytes, without a copy.
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        let mut len = 0;
        // SAFETY: the slice is live until `self` is dropped, and RocksDB
        // returns `len` readable bytes.
        unsafe {
            let data = rocksdb_pinnableslice_value(self.raw, &raw mut len);
            if data.is_null() {
                return &[];
            }
            slice::from_raw_parts(data.cast(), len)
        }
    }
}

impl Drop for Pinned<'_> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: owned and not used again.
        unsafe { rocksdb_pinnableslice_destroy(self.raw) }
    }
}

#[inline]
fn pinned<'a>(raw: *mut RawPinned) -> Option<Pinned<'a>> {
    (!raw.is_null()).then_some(Pinned {
        raw,
        owner: PhantomData,
    })
}

/// Something `ReadOptions` can read at.
pub trait AsSnapshot {
    #[doc(hidden)]
    fn raw(&self) -> *const c_void;
}

/// A snapshot from `DB::GetSnapshot`, released when dropped.
pub struct Snapshot<'db> {
    db: &'db Handle,
    raw: *const RawSnapshot,
}

impl AsSnapshot for Snapshot<'_> {
    #[inline]
    fn raw(&self) -> *const c_void {
        self.raw.cast()
    }
}

impl Drop for Snapshot<'_> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: taken from this database and released once.
        unsafe { rocksdb_release_snapshot(self.db.raw, self.raw) }
    }
}

/// A snapshot together with read options that read at it.
///
/// It is made from options that already exist, so taking one inside a timed
/// region costs `DB::GetSnapshot` and one pointer store, as in C++.
pub struct View<'db> {
    // Declared first so that the options stop naming the snapshot before
    // the snapshot is released.
    read: ReadOptions<'db>,
    snapshot: Snapshot<'db>,
}

impl<'db> View<'db> {
    /// Read options whose snapshot is this view.
    #[inline]
    pub fn options(&self) -> &ReadOptions<'db> {
        &self.read
    }

    /// `DB::ReleaseSnapshot`, handing the options back for the next view.
    #[inline]
    pub fn release(self) -> ReadOptions<'static> {
        let Self { read, snapshot } = self;
        let read = read.detach();
        drop(snapshot);
        read
    }
}

/// A `rocksdb::Iterator`, destroyed when dropped.
///
/// `Iterator::Valid` is called once after each move, as a C++ loop does, and
/// its answer is kept so that reading the key or value of an exhausted
/// iterator is refused without another call into the engine.
pub struct Iter<'a> {
    raw: *mut RawIter,
    valid: bool,
    owner: PhantomData<&'a ()>,
}

impl Iter<'_> {
    /// `Iterator::Seek`, then `Iterator::Valid`.
    #[inline]
    pub fn seek(&mut self, key: &[u8]) {
        // SAFETY: the iterator is live; the key is read during the call.
        unsafe {
            rocksdb_iter_seek(self.raw, chars(key), key.len());
            self.valid = rocksdb_iter_valid(self.raw) != 0;
        }
    }

    /// The answer of `Iterator::Valid` after the last move.
    #[inline]
    pub fn valid(&self) -> bool {
        self.valid
    }

    /// `Iterator::Next`, then `Iterator::Valid`.
    ///
    /// # Panics
    ///
    /// When the iterator is not valid: RocksDB leaves `Next` undefined there.
    #[inline]
    pub fn step(&mut self) {
        assert!(self.valid);
        // SAFETY: the iterator is live and valid.
        unsafe {
            rocksdb_iter_next(self.raw);
            self.valid = rocksdb_iter_valid(self.raw) != 0;
        }
    }

    /// `Iterator::key`, without a copy. Only for a valid iterator. The bytes
    /// last until the iterator moves, which needs `&mut self`.
    #[inline]
    pub fn key(&self) -> &[u8] {
        self.part(rocksdb_iter_key)
    }

    /// `Iterator::value`, without a copy. Only for a valid iterator.
    #[inline]
    pub fn value(&self) -> &[u8] {
        self.part(rocksdb_iter_value)
    }

    #[expect(
        clippy::inline_always,
        reason = "the C++ programs this replaces inline the same test; a call here would be a difference between the two"
    )]
    #[inline(always)]
    fn part(&self, of: unsafe extern "C" fn(*const RawIter, *mut usize) -> *const c_char) -> &[u8] {
        assert!(self.valid);
        let mut len = 0;
        // SAFETY: a valid iterator returns `len` readable bytes that stay in
        // place until it moves or is destroyed.
        unsafe {
            let data = of(self.raw, &raw mut len);
            slice::from_raw_parts(data.cast(), len)
        }
    }

    /// `Iterator::status`.
    ///
    /// # Errors
    ///
    /// With the status RocksDB reports.
    #[inline]
    pub fn status(&self) -> Result<(), Error> {
        // SAFETY: the iterator is live.
        status(|err| unsafe { rocksdb_iter_get_error(self.raw, err) })
    }
}

impl Drop for Iter<'_> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: owned and not used again.
        unsafe { rocksdb_iter_destroy(self.raw) }
    }
}

/// The operations of an open `rocksdb::DB`. [`Db`] and [`OptimisticDb`]
/// dereference to it.
pub struct Handle {
    raw: *mut RawDb,
}

// SAFETY: every `rocksdb::DB` method used here is documented as safe to call
// from several threads without external synchronization.
unsafe impl Send for Handle {}
// SAFETY: as above.
unsafe impl Sync for Handle {}

impl Handle {
    /// `DB::Get` into a `PinnableSlice`. `None` is `Status::NotFound`.
    ///
    /// # Errors
    ///
    /// With the status RocksDB reports. A key that is absent is `None`, not an error.
    #[inline]
    pub fn get(&self, options: &ReadOptions, key: &[u8]) -> Result<Option<Pinned<'_>>, Error> {
        // SAFETY: all handles are live; the key is read during the call.
        status(|err| unsafe {
            rocksdb_get_pinned(self.raw, options.raw, chars(key), key.len(), err)
        })
        .map(pinned)
    }

    /// `DB::MultiGet` for the default column family into pinned values, in
    /// the order of `keys`. `None` is `Status::NotFound`.
    ///
    /// This is the batched form that takes `PinnableSlice` outputs. The
    /// `std::vector<std::string>` form a C++ caller may use calls the same
    /// batched lookup and then copies each value into its string.
    ///
    /// # Errors
    ///
    /// With the first error RocksDB reports for a key.
    #[inline]
    pub fn multi_get(
        &self,
        options: &ReadOptions,
        keys: &[&[u8]],
    ) -> Result<Vec<Option<Pinned<'_>>>, Error> {
        let pointers: Vec<_> = keys.iter().map(|key| chars(key)).collect();
        let lens: Vec<_> = keys.iter().map(|key| key.len()).collect();
        let mut values = vec![ptr::null_mut(); keys.len()];
        let mut errs = vec![ptr::null_mut(); keys.len()];
        // SAFETY: the four arrays have one element per key, and RocksDB fills
        // one value or one error for each.
        unsafe {
            rocksdb_batched_multi_get_cf(
                self.raw,
                options.raw,
                rocksdb_get_default_column_family_handle(self.raw),
                keys.len(),
                pointers.as_ptr(),
                lens.as_ptr(),
                values.as_mut_ptr(),
                errs.as_mut_ptr(),
                false,
            );
        }
        // Take every value and every error before reporting, so none leaks.
        let values: Vec<_> = values.into_iter().map(pinned).collect();
        let mut first = Ok(());
        for err in errs {
            first = first.and(taken(err));
        }
        first.map(|()| values)
    }

    /// `DB::Write`.
    ///
    /// # Errors
    ///
    /// With the status RocksDB reports.
    #[inline]
    pub fn write(&self, options: &WriteOptions, batch: &mut WriteBatch) -> Result<(), Error> {
        // SAFETY: all handles are live.
        status(|err| unsafe { rocksdb_write(self.raw, options.raw, batch.raw, err) })
    }

    /// `DB::Flush` with `FlushOptions::wait = true`, its default.
    ///
    /// # Errors
    ///
    /// With the status RocksDB reports.
    #[inline]
    pub fn flush(&self) -> Result<(), Error> {
        // SAFETY: the options live for the call only.
        unsafe {
            let options = rocksdb_flushoptions_create();
            rocksdb_flushoptions_set_wait(options, 1);
            let result = status(|err| rocksdb_flush(self.raw, options, err));
            rocksdb_flushoptions_destroy(options);
            result
        }
    }

    /// `DB::CompactRange` over every key with default options. The C
    /// function discards the status.
    #[inline]
    pub fn compact_all(&self) {
        // SAFETY: null bounds mean the whole key space.
        unsafe { rocksdb_compact_range(self.raw, ptr::null(), 0, ptr::null(), 0) }
    }

    /// `DB::GetSnapshot`.
    ///
    /// # Panics
    ///
    /// When the database returns no snapshot, which it does only if it was
    /// opened without support for them.
    #[inline]
    pub fn snapshot(&self) -> Snapshot<'_> {
        // SAFETY: the database is live and the snapshot borrows it.
        let raw = unsafe { rocksdb_create_snapshot(self.raw) };
        assert!(!raw.is_null(), "snapshots are not supported");
        Snapshot { db: self, raw }
    }

    /// `DB::GetSnapshot`, with `options` set to read at it.
    #[inline]
    pub fn view(&self, options: ReadOptions<'static>) -> View<'_> {
        let snapshot = self.snapshot();
        // SAFETY: the snapshot stays live until the view is dropped or
        // released, and the options are detached or destroyed before that.
        unsafe { rocksdb_readoptions_set_snapshot(options.raw, snapshot.raw) };
        View {
            read: options,
            snapshot,
        }
    }

    /// `DB::NewIterator`. The iterator may not outlive the database or the
    /// snapshot its options read at.
    #[inline]
    pub fn new_iterator<'a>(&'a self, options: &ReadOptions<'a>) -> Iter<'a> {
        // SAFETY: both handles are live; the iterator copies the options.
        let raw = unsafe { rocksdb_create_iterator(self.raw, options.raw) };
        Iter {
            raw,
            valid: false,
            owner: PhantomData,
        }
    }
}

/// `rocksdb::DB::Open`. Closed when dropped.
pub struct Db(Handle);

impl Db {
    /// `DB::Open` at `path`.
    ///
    /// # Errors
    ///
    /// When the path contains a NUL byte, and with the status RocksDB reports.
    #[inline]
    pub fn open(options: &Options, path: &Path) -> io::Result<Self> {
        let path = c_path(path)?;
        // SAFETY: the options are live and the path is NUL-terminated.
        let raw = status(|err| unsafe { rocksdb_open(options.raw, path.as_ptr(), err) })?;
        Ok(Self(Handle { raw }))
    }
}

impl std::ops::Deref for Db {
    type Target = Handle;

    #[inline]
    fn deref(&self) -> &Handle {
        &self.0
    }
}

impl Drop for Db {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: snapshots, iterators and pinned values borrow the database,
        // so none is live.
        unsafe { rocksdb_close(self.0.raw) }
    }
}

/// `rocksdb::OptimisticTransactionDB::Open`. Closed when dropped.
pub struct OptimisticDb {
    raw: *mut RawOptimistic,
    base: Handle,
}

// SAFETY: `OptimisticTransactionDB` is safe to use from several threads; each
// thread works through its own transaction.
unsafe impl Send for OptimisticDb {}
// SAFETY: as above.
unsafe impl Sync for OptimisticDb {}

impl OptimisticDb {
    /// `OptimisticTransactionDB::Open` at `path`.
    ///
    /// # Errors
    ///
    /// When the path contains a NUL byte, and with the status RocksDB reports.
    #[inline]
    pub fn open(options: &Options, path: &Path) -> io::Result<Self> {
        let path = c_path(path)?;
        // SAFETY: the options are live and the path is NUL-terminated.
        let raw = status(|err| unsafe {
            rocksdb_optimistictransactiondb_open(options.raw, path.as_ptr(), err)
        })?;
        // SAFETY: `raw` is open; the base handle is released in `Drop`.
        let base = unsafe { rocksdb_optimistictransactiondb_get_base_db(raw) };
        Ok(Self {
            raw,
            base: Handle { raw: base },
        })
    }

    /// `OptimisticTransactionDB::BeginTransaction`.
    #[inline]
    pub fn begin<'a>(&'a self, write: &'a WriteOptions, mode: &'a TxnOptions) -> Txn<'a> {
        // SAFETY: all handles are live; a null old transaction asks for a new one.
        let raw = unsafe {
            rocksdb_optimistictransaction_begin(self.raw, write.raw, mode.raw, ptr::null_mut())
        };
        Txn {
            raw,
            owner: PhantomData,
        }
    }
}

impl std::ops::Deref for OptimisticDb {
    type Target = Handle;

    #[inline]
    fn deref(&self) -> &Handle {
        &self.base
    }
}

impl Drop for OptimisticDb {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: transactions and snapshots borrow the database, so none is
        // live. The base handle is a wrapper that must go first.
        unsafe {
            rocksdb_optimistictransactiondb_close_base_db(self.base.raw);
            rocksdb_optimistictransactiondb_close(self.raw);
        }
    }
}

/// `rocksdb::OptimisticTransactionOptions`. Create it outside a timed region.
pub struct TxnOptions {
    raw: *mut RawOptimisticOptions,
}

// SAFETY: an immutable options object that RocksDB only reads.
unsafe impl Send for TxnOptions {}
// SAFETY: as above.
unsafe impl Sync for TxnOptions {}
// SAFETY: an immutable options object that RocksDB only reads.
unsafe impl Send for WriteOptions {}
// SAFETY: as above.
unsafe impl Sync for WriteOptions {}

impl TxnOptions {
    /// `set_snapshot = true` takes the transaction's snapshot when it begins,
    /// which is `Transaction::SetSnapshot` called right after
    /// `BeginTransaction`.
    #[inline]
    pub fn new(set_snapshot: bool) -> Self {
        // SAFETY: creates an object owned by the result and sets one field.
        unsafe {
            let raw = rocksdb_optimistictransaction_options_create();
            rocksdb_optimistictransaction_options_set_set_snapshot(raw, set_snapshot.into());
            Self { raw }
        }
    }
}

impl Drop for TxnOptions {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: owned and not used again.
        unsafe { rocksdb_optimistictransaction_options_destroy(self.raw) }
    }
}

/// The snapshot of a transaction, from `Transaction::GetSnapshot`.
pub struct TxnSnapshot<'txn> {
    raw: *const RawSnapshot,
    txn: PhantomData<&'txn ()>,
}

impl AsSnapshot for TxnSnapshot<'_> {
    #[inline]
    fn raw(&self) -> *const c_void {
        self.raw.cast()
    }
}

impl Drop for TxnSnapshot<'_> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: the C interface allocates a small holder for the caller;
        // the snapshot itself belongs to the transaction.
        unsafe { rocksdb_free(self.raw as *mut c_void) }
    }
}

/// A `rocksdb::Transaction`. Dropping it without `commit` discards it.
pub struct Txn<'db> {
    raw: *mut RawTxn,
    owner: PhantomData<&'db ()>,
}

impl Txn<'_> {
    /// `Transaction::GetSnapshot`. Meaningful only for a transaction begun
    /// with [`TxnOptions::new`]`(true)`: the C interface does not say whether
    /// a transaction has a snapshot, and reading at the snapshot of one that
    /// has none reads the latest state.
    #[inline]
    pub fn snapshot(&self) -> TxnSnapshot<'_> {
        // SAFETY: the transaction is live and the result borrows it.
        let raw = unsafe { rocksdb_transaction_get_snapshot(self.raw) };
        TxnSnapshot {
            raw,
            txn: PhantomData,
        }
    }

    /// `Transaction::GetForUpdate` (exclusive) into a `PinnableSlice`.
    ///
    /// # Errors
    ///
    /// With the status RocksDB reports. A key that is absent is `None`, not an error.
    #[inline]
    pub fn get_for_update(
        &self,
        options: &ReadOptions,
        key: &[u8],
    ) -> Result<Option<Pinned<'_>>, Error> {
        // SAFETY: all handles are live; the key is read during the call.
        status(|err| unsafe {
            rocksdb_transaction_get_pinned_for_update(
                self.raw,
                options.raw,
                chars(key),
                key.len(),
                1,
                err,
            )
        })
        .map(pinned)
    }

    /// `Transaction::Put`.
    ///
    /// # Errors
    ///
    /// With the status RocksDB reports.
    #[inline]
    pub fn put(&mut self, key: &[u8], value: &[u8]) -> Result<(), Error> {
        // SAFETY: the transaction copies both byte strings during the call.
        status(|err| unsafe {
            rocksdb_transaction_put(
                self.raw,
                chars(key),
                key.len(),
                chars(value),
                value.len(),
                err,
            );
        })
    }

    /// `Transaction::Commit`.
    ///
    /// # Errors
    ///
    /// With the status RocksDB reports. A conflict with another transaction is such a status.
    #[inline]
    pub fn commit(self) -> Result<(), Error> {
        // SAFETY: the transaction is live; `Drop` destroys it afterwards.
        status(|err| unsafe { rocksdb_transaction_commit(self.raw, err) })
    }
}

impl Drop for Txn<'_> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: owned and not used again; pinned values and its snapshot
        // holder borrow it and are gone.
        unsafe { rocksdb_transaction_destroy(self.raw) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(k: u64) -> [u8; 8] {
        k.to_be_bytes()
    }

    #[test]
    fn writes_reads_scans_and_keeps_a_snapshot() {
        let dir = tempfile::tempdir().unwrap();
        let options = Options::uncompressed()
            .create_if_missing(true)
            .block_cache(4 << 20);
        let db = Db::open(&options, dir.path()).unwrap();
        let sync = WriteOptions::new(true);
        let mut batch = WriteBatch::new();
        for k in 0..100 {
            batch.put(&key(k), &key(k * 3));
        }
        db.write(&sync, &mut batch).unwrap();
        let latest = ReadOptions::latest();
        assert_eq!(db.get(&latest, &key(7)).unwrap().unwrap().bytes(), key(21));
        assert!(db.get(&latest, &key(100)).unwrap().is_none());

        let snapshot = db.snapshot();
        let mut batch = WriteBatch::new();
        batch.put(&key(7), b"new");
        db.write(&sync, &mut batch).unwrap();
        let old = ReadOptions::at(&snapshot);
        assert_eq!(db.get(&old, &key(7)).unwrap().unwrap().bytes(), key(21));
        assert_eq!(db.get(&latest, &key(7)).unwrap().unwrap().bytes(), b"new");

        db.flush().unwrap();
        db.compact_all();
        let mut iter = db.new_iterator(&old);
        let mut seen = Vec::new();
        iter.seek(&key(97));
        while iter.valid() {
            seen.push((iter.key().to_vec(), iter.value().to_vec()));
            iter.step();
        }
        iter.status().unwrap();
        assert_eq!(seen.len(), 3);
        assert_eq!(seen[0], (key(97).to_vec(), key(291).to_vec()));

        let keys = [key(3), key(500), key(7)];
        let keys: Vec<&[u8]> = keys.iter().map(<[u8; 8]>::as_slice).collect();
        let got: Vec<_> = db
            .multi_get(&old, &keys)
            .unwrap()
            .iter()
            .map(|v| v.as_ref().map(|v| v.bytes().to_vec()))
            .collect();
        assert_eq!(got, [Some(key(9).to_vec()), None, Some(key(21).to_vec())]);
        drop(iter);
        drop(old);
        drop(snapshot);
        drop(db);
        let closed = Options::uncompressed().create_if_missing(false);
        assert!(Db::open(&closed, &dir.path().join("absent")).is_err());
    }

    #[test]
    fn a_conflicting_commit_reports_busy() {
        let dir = tempfile::tempdir().unwrap();
        let options = Options::uncompressed().create_if_missing(true);
        let db = OptimisticDb::open(&options, dir.path()).unwrap();
        let sync = WriteOptions::new(true);
        let mut batch = WriteBatch::new();
        batch.put(&key(1), &key(0));
        db.write(&sync, &mut batch).unwrap();
        for set_snapshot in [false, true] {
            let mode = TxnOptions::new(set_snapshot);
            let mut first = db.begin(&sync, &mode);
            let mut second = db.begin(&sync, &mode);
            for txn in [&mut first, &mut second] {
                let snapshot = set_snapshot.then(|| txn.snapshot());
                let options = match &snapshot {
                    Some(snapshot) => ReadOptions::at(snapshot),
                    None => ReadOptions::latest(),
                };
                let value = txn.get_for_update(&options, &key(1)).unwrap().unwrap();
                assert_eq!(value.bytes().len(), 8);
                drop(value);
                drop(options);
                drop(snapshot);
                txn.put(&key(1), &key(9)).unwrap();
            }
            first.commit().unwrap();
            let lost = second.commit().unwrap_err();
            assert!(lost.is_busy() && !lost.is_try_again(), "{lost}");
        }
        assert_eq!(
            db.get(&ReadOptions::latest(), &key(1))
                .unwrap()
                .unwrap()
                .bytes(),
            key(9)
        );
    }
}
