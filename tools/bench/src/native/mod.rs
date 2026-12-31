//! RocksDB and LMDB as the compared engines, called through their C
//! interfaces.
//!
//! The comparison must measure the engines and not a binding. These modules
//! therefore declare only the functions the measured programs call, link the
//! same shared libraries a C or C++ program would, and add no buffering,
//! caching or conversion of their own:
//!
//! * LMDB is a C library. Each wrapper is one call, and a read hands out the
//!   bytes inside the memory map without copying them.
//! * RocksDB is a C++ library with an official C interface (`rocksdb/c.h`).
//!   Each C function forwards to the C++ method of the same name. Where the C
//!   interface offers a copying and a pinning form, the wrapper says which it
//!   uses, because that choice is part of a comparison's conditions.
//!
//! Option objects (`ReadOptions`, `WriteOptions`, …) are heap objects in the
//! C interface and plain stack values in C++. Create them outside a timed
//! region and reuse them, so that a timed region contains the same engine
//! calls as before.
//!
//! All `unsafe` of the native engines is in these two files. Every wrapper
//! type owns exactly one engine handle, frees it once in `Drop`, and borrows
//! from the handle it depends on, so the borrow checker enforces the engines'
//! lifetime rules.
//!
//! The module is compiled only with the `native-engines` feature, which makes
//! the linker require `librocksdb` and `liblmdb`.
pub mod lmdb;
pub mod rocks;
