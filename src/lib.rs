#![doc = include_str!("../README.md")]
// Safety lints required for the whole library, outside tests. Modules that are
// already free of the stricter ones require those at their top; docs/ci.md
// gives the order in which the remaining modules follow.
#![cfg_attr(not(test), deny(clippy::panic, clippy::string_slice))]

pub mod concurrency;
pub mod representation;
pub use representation::{ContentAddressed, Direct, External, Internal, ValueRepresentation};
mod binary_value;
pub use binary_value::BinaryValue;

use serde::{Serialize, de::DeserializeOwned};
use std::{
    fs::File,
    io::{self, BufRead, BufReader, Read, Write},
    marker::PhantomData,
    path::{Path, PathBuf},
};

#[cfg(all(feature = "json", feature = "checksum"))]
mod bptree;
#[cfg(all(feature = "json", feature = "checksum"))]
mod cow_btree;
#[cfg(all(feature = "json", feature = "checksum"))]
#[doc(hidden)]
pub use cow_btree::Tree as CliTree;
#[cfg(all(feature = "json", feature = "checksum"))]
mod record_store;
#[cfg(all(feature = "json", feature = "checksum"))]
pub use record_store::{Persistence, RecordStore, SearchMode, StatisticsMode, StoreOptions};
pub mod adaptive;
pub mod admission;
mod aggregate_plan;
mod aggregation;
mod byte_writer;
pub mod result_cache;
#[cfg(all(unix, feature = "json", feature = "checksum"))]
mod sector;
pub use aggregate_plan::{
    AdaptiveAggregate, AggregateInput, AggregatePlan, AggregateSpec, AggregateStrategy,
    AggregateView, AggregateWorkload, MappedSum,
};
pub use aggregation::{Aggregation, AggregationTree, Maximum, Minimum, Rope, ViaMonoid};
#[cfg(all(unix, feature = "json", feature = "checksum"))]
pub use sector::UndoStrategy;
#[cfg(all(unix, feature = "json", feature = "checksum"))]
pub mod receipt_codec;
#[cfg(all(unix, feature = "json", feature = "checksum"))]
mod replication;
#[cfg(all(unix, feature = "json", feature = "checksum"))]
pub use record_store::ReplicatedStore;
#[cfg(all(unix, feature = "json", feature = "checksum"))]
pub use replication::{
    ReplicatedBytes, Replication, ReplicationCost, ReplicationPlan, ReplicationTuning,
    ReplicationUnit, StaleGeneration,
};
mod cost;
mod database;
mod durable_bplus_tree;
#[cfg(all(target_os = "linux", feature = "postcard"))]
pub use durable_bplus_tree::BinaryBatch;
#[cfg(all(target_os = "linux", feature = "mmap"))]
pub use durable_bplus_tree::FrozenPrefault;
#[cfg(target_os = "linux")]
pub use durable_bplus_tree::{
    AccessPattern, EncodedRedo, PipelinedRedo, PrefixPlan, RedoLayerCache, RedoLayout, RedoLimits,
    RedoReadSession, RedoRecovery, RedoSync, RedoTree, RedoUpdateInbox, RedoUpdates,
    SharedRedoReadSession,
};
#[cfg(all(feature = "postcard", feature = "mmap", target_os = "linux"))]
pub use durable_bplus_tree::{IndexAccess, MappedBinaryIndex, MappedLeafIndex};
mod covering;
pub mod egraph;
pub use covering::build_covering_index;
mod folding;
mod hash_index;
mod incremental;
pub use incremental::{DeltaSource, Incremental};
mod joining;
pub mod logical;
mod maintenance;
mod mapping;
mod operations;
mod optimization;
pub use optimization::{argmin_by_key, pareto};
mod optimizer;
mod ordered_map;
mod persistent_bplus_tree;
mod persistent_buffered_tree;
mod persistent_pac_tree;
mod persistent_packed_map;
mod persistent_red_black_tree;
mod persistent_zip_zip_tree;
mod predicate;
mod ranking;
mod records;
mod restricted_apply;
pub mod rewrite;
mod shape;
mod sorting;
mod statistics;
#[cfg(all(feature = "json", feature = "checksum"))]
mod wal;
#[cfg(all(feature = "json", feature = "checksum"))]
#[doc(hidden)]
pub use wal::Wal as CliWal;
#[cfg(all(feature = "json", feature = "checksum"))]
pub use wal::{IndexRecovery, IndexedWal, RecoveryReport, WalFormat, WalInbox, WalInserts};

pub use cost::{
    Constraints, CostEstimate, CostFormula, CostModelError, CostRatio, CostSample, CostVariable,
    CostVector, Objective, ParetoComparison, PlanningMode, StrategyCostModel, Weights,
    WorkloadScale, cow_bplus_tree_cost_model, full_serialization_cost_model,
};
pub use database::{
    CollectionFamily, CollectionInstance, CollectionSchema, CompleteConstraintRule,
    CompleteConstraintRuleSet, CompleteIncrementalConstraint, ConstrainedDatabaseSystem,
    ConstraintDependencies, Database, DatabaseChange, DatabaseConstraint, DatabaseOperation,
    HeterogeneousDatabase, HeterogeneousDatabaseChange, HeterogeneousDatabaseSystem,
    NoDatabaseConstraint,
};
#[cfg(unix)]
pub use durable_bplus_tree::LeafHeat;
pub use durable_bplus_tree::cache_capacity;
pub use durable_bplus_tree::{
    AdaptiveHistoryGc, AnchorSync, BatchSplit, CachePolicy, CacheStats, CertificationWindow,
    CompactionStats, ConcurrencyControl, ConflictReply, CowPutInbox, CowPuts, CowRangeUpdateInbox,
    CowRangeUpdates, CowTransactionInbox, CowTransactions, CowUpdateInbox, CowUpdates,
    DurableBPlusTree, DurableCollectionFamily, DurableCollectionReader, DurableCollectionWriter,
    DurableDatabaseSystem, DurableHeterogeneousDatabaseSystem, HistoryDecision, HistoryGc,
    HistoryGcPolicy, HistoryGcStrategy, HistoryPlacement, HistoryRamp, HistoryReleaseGate,
    HistorySample, HistoryThrottle, IntervalSummary, LeafDensity, LeafPlacement, PageEviction,
    RangeBatch, RangeFold, ReadSession, ScanBuffers, ScanCacheStats, ScanMemo, SecondTouchFilter,
    StoredCollectionRoot, SummaryPlanner, SummaryStrategy, Transaction, UpdateGathering,
    WarmPolicy, WholeValueDurableDatabaseSystem, WriteBatch, stratified_blocks,
};
pub use folding::{FoldOverflow, count, fold, max, min, sum};
pub use hash_index::HashIndex;
pub use joining::{
    GraphError, GraphPlan, JoinGraph, JoinOrder, JoinOrderError, JoinPlan, JoinProperties,
    JoinStep, JoinStrategy, JoinTable, JoinTree, UnsupportedJoin, choose_join, join, join_with,
};
pub use maintenance::{Maintained, Maintenance};
pub use mapping::map;
pub use operations::{
    All, AppendPosition, ApplyBatch, ApplyRule, ArrayChange, Associate, AssociateBatch,
    AssociateKey, AssociateMany, Between, Collection, InsertAllocated, InsertAllocatedKey,
    InsertAt, InsertPosition, MapChange, Matching, One, OrderedAddresses, PushBack, RemoveAt,
    RemoveBatch, RemoveByKey, RemoveKey, RemoveMany, RemovePosition, ReplaceAt, ReplacePosition,
    Selection, VecChange, apply, restrict,
};
pub use optimizer::{
    AccessPath, Auto, HashLookup, HashUnavailable, JoinCosts, QueryPlan, QueryStats, WithStatistics,
};
pub use ordered_map::FiniteOrderedMap;
pub use persistent_bplus_tree::{BPlusTreeIter, BPlusTreeStats, PersistentBPlusTree};
pub use persistent_buffered_tree::{BufferedTreeIter, BufferedTreeStats, PersistentBufferedTree};
pub use persistent_pac_tree::{PaCTreeIter, PaCTreeStats, PersistentPaCTree};
pub use persistent_packed_map::{
    PackedMemoryMapIter, PackedMemoryMapStats, PersistentPackedMemoryMap,
};
pub use persistent_red_black_tree::{PersistentRedBlackTree, RedBlackTreeIter};
pub use persistent_zip_zip_tree::{PersistentZipZipTree, ZipZipTreeIter, ZipZipTreeStats};
pub use predicate::{FullScan, OrderedRange, RecordPredicate, Search, SearchStrategy};
pub use ranking::{Grouped, frequencies, group_by, top_k};
pub use records::{IdChange, IdRecord, IdRecords};
pub use shape::{Addressing, CollectionShape, IdAllocation, IterationOrder, Length, Shape};
pub use sorting::{sort, sort_by};
pub use statistics::{Estimate, Histogram, NoStatistics, Statistics};

/// A standard collection paired with a storage backend.
pub struct Stored<C, B = Memory> {
    data: C,
    backend: B,
}

/// A backend that keeps everything in memory.
pub struct Memory;

/// A backend that writes full snapshots using format `F`.
pub struct FileSnapshot<F> {
    path: PathBuf,
    format: PhantomData<fn() -> F>,
}

struct ValueSnapshot<F>(FileSnapshot<F>);

/// Encodes and decodes snapshot values. Decoding must consume one complete snapshot.
pub trait SnapshotFormat {
    /// Optional concatenative encoding. On true, append exactly the bytes
    /// this value contributes inside a sequence (independent of context).
    /// Unit values and tuple framing must contribute zero bytes. Other
    /// formats keep the default and serialize whole pages.
    fn append_element<T: Serialize>(_out: &mut Vec<u8>, _value: &T) -> io::Result<bool> {
        Ok(false)
    }

    /// Decode an already materialized record. Implementations must accept
    /// the same bytes and enforce the same validation as `decode(bytes)`.
    fn decode_slice<T: DeserializeOwned>(bytes: &[u8]) -> io::Result<T> {
        Self::decode(bytes)
    }

    /// Decode from a slice and advance it by the bytes consumed on success.
    /// Wrappers use this to detect unread payloads, including for formats
    /// whose ordinary decoder accepts a prefix. Preserve reader validation.
    fn decode_advancing<T: DeserializeOwned>(bytes: &mut &[u8]) -> io::Result<T> {
        Self::decode(bytes)
    }

    fn decode<T: DeserializeOwned>(reader: impl Read) -> io::Result<T>;
    fn encode<T: Serialize + ?Sized>(writer: impl Write, data: &T) -> io::Result<()>;

    /// Append the same bytes as [Self::encode] to an unpublished buffer.
    /// Implementations may use the contiguous payload for checksums. The
    /// caller must discard the buffer if encoding fails.
    fn encode_into_vec<T: Serialize + ?Sized>(out: &mut Vec<u8>, data: &T) -> io::Result<()> {
        Self::encode(out, data)
    }
}

/// Coalesce small writes from a streaming encoder without changing its decoder.
///
/// With `Checked<BufferedFormat<Postcard>>`, buffering happens **before** the
/// checksum calculation. This reduces per-token overhead for large snapshots.
/// Use the plain format for small values that do not benefit from buffering.
/// A failed drain is never retried on drop. No extra durability barrier is added.
pub struct BufferedFormat<F>(PhantomData<fn() -> F>);

impl<F: SnapshotFormat> SnapshotFormat for BufferedFormat<F> {
    fn decode_advancing<T: DeserializeOwned>(bytes: &mut &[u8]) -> io::Result<T> {
        F::decode_advancing(bytes)
    }

    fn append_element<T: Serialize>(out: &mut Vec<u8>, value: &T) -> io::Result<bool> {
        F::append_element(out, value)
    }

    fn decode_slice<T: DeserializeOwned>(bytes: &[u8]) -> io::Result<T> {
        F::decode_slice(bytes)
    }

    fn decode<T: DeserializeOwned>(reader: impl Read) -> io::Result<T> {
        F::decode(reader)
    }

    fn encode<T: Serialize + ?Sized>(writer: impl Write, data: &T) -> io::Result<()> {
        let mut buffer = byte_writer::Buffered::new(writer);
        F::encode(&mut buffer, data)?;
        buffer.drain_block()
    }
}

#[cfg(feature = "checksum")]
mod checksum;
#[cfg(feature = "checksum")]
pub use checksum::Checked;

#[cfg(unix)]
pub mod daemon;
#[cfg(unix)]
pub use daemon::DaemonSnapshot;

#[cfg(feature = "json")]
/// JSON snapshot format.
pub struct Json;

#[cfg(feature = "json")]
/// File backend for JSON snapshots.
pub type JsonSnapshot = FileSnapshot<Json>;

#[cfg(feature = "json")]
impl SnapshotFormat for Json {
    fn decode<T: DeserializeOwned>(reader: impl Read) -> io::Result<T> {
        Ok(serde_json::from_reader(reader)?)
    }

    fn encode<T: Serialize + ?Sized>(writer: impl Write, data: &T) -> io::Result<()> {
        Ok(serde_json::to_writer(writer, data)?)
    }
}

#[cfg(feature = "msgpack")]
/// MessagePack snapshot format.
pub struct MessagePack;

#[cfg(feature = "msgpack")]
/// File backend for MessagePack snapshots.
pub type MessagePackSnapshot = FileSnapshot<MessagePack>;

#[cfg(feature = "msgpack")]
impl SnapshotFormat for MessagePack {
    fn decode<T: DeserializeOwned>(reader: impl Read) -> io::Result<T> {
        rmp_serde::from_read(reader).map_err(|error| match error {
            rmp_serde::decode::Error::InvalidMarkerRead(error)
            | rmp_serde::decode::Error::InvalidDataRead(error) => error,
            error => io::Error::new(io::ErrorKind::InvalidData, error),
        })
    }

    fn encode<T: Serialize + ?Sized>(mut writer: impl Write, data: &T) -> io::Result<()> {
        rmp_serde::encode::write_named(&mut writer, data).map_err(|error| match error {
            rmp_serde::encode::Error::InvalidValueWrite(error) => error.into(),
            error => io::Error::new(io::ErrorKind::InvalidData, error),
        })
    }
}

#[cfg(feature = "postcard")]
const POSTCARD_HEADER: &[u8; 5] = b"PCSN\x01";

#[cfg(feature = "postcard")]
/// Postcard snapshot format with a versioned file header.
pub struct Postcard;

#[cfg(feature = "postcard")]
/// File backend for Postcard snapshots.
pub type PostcardSnapshot = FileSnapshot<Postcard>;

#[cfg(feature = "postcard")]
impl Postcard {
    fn read_header(mut reader: impl Read) -> io::Result<()> {
        let mut header = [0; POSTCARD_HEADER.len()];
        reader.read_exact(&mut header)?;
        if &header != POSTCARD_HEADER {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "invalid Postcard snapshot header or version",
            ));
        }

        Ok(())
    }

    fn body<'de, T: serde::Deserialize<'de>>(bytes: &'de [u8]) -> io::Result<T> {
        let (value, remaining) = postcard::take_from_bytes(bytes)
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
        if !remaining.is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "trailing snapshot data",
            ));
        }
        Ok(value)
    }
}

#[cfg(feature = "postcard")]
impl SnapshotFormat for Postcard {
    fn decode_advancing<T: DeserializeOwned>(bytes: &mut &[u8]) -> io::Result<T> {
        // body rejects any remainder before we report full consumption.
        let value = Self::decode_slice(bytes)?;
        *bytes = &[];
        Ok(value)
    }

    fn append_element<T: Serialize>(out: &mut Vec<u8>, value: &T) -> io::Result<bool> {
        postcard::to_io(value, out).map_err(io::Error::other)?;
        Ok(true)
    }

    fn decode_slice<T: DeserializeOwned>(mut bytes: &[u8]) -> io::Result<T> {
        Self::read_header(&mut bytes)?;
        Self::body(bytes)
    }

    fn decode<T: DeserializeOwned>(mut reader: impl Read) -> io::Result<T> {
        Self::read_header(&mut reader)?;
        let mut bytes = Vec::new();
        reader.read_to_end(&mut bytes)?;
        Self::body(&bytes)
    }

    fn encode<T: Serialize + ?Sized>(mut writer: impl Write, data: &T) -> io::Result<()> {
        writer.write_all(POSTCARD_HEADER)?;
        postcard::to_io(data, writer).map_err(io::Error::other)?;
        Ok(())
    }
}

/// A backend that can save a collection on demand.
///
/// Each backend defines what state a successful save confirms.
pub trait Save<C> {
    fn save(&self, data: &C) -> io::Result<()>;
}

/// An I/O error after a write may have taken effect.
///
/// Reopen and inspect the store before retrying the operation.
#[derive(Debug)]
pub struct SaveOutcomeUnknown(io::Error);

impl SaveOutcomeUnknown {
    pub fn new(error: io::Error) -> Self {
        Self(error)
    }
}

impl std::fmt::Display for SaveOutcomeUnknown {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "save outcome unknown. Reopen and inspect the store before retrying ({})",
            self.0
        )
    }
}

impl std::error::Error for SaveOutcomeUnknown {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.0)
    }
}

/// Capture one complete snapshot and write it to a backup destination.
///
/// The source provides a consistent snapshot. The destination defines how
/// that snapshot is encoded and saved. The destination runs only after a
/// successful read, so the source can release any lock before writing starts.
pub fn backup_once<T>(
    read_snapshot: impl FnOnce() -> io::Result<T>,
    write_backup: impl FnOnce(&T) -> io::Result<()>,
) -> io::Result<()> {
    let snapshot = read_snapshot()?;
    write_backup(&snapshot)
}

impl<C> Stored<C, Memory> {
    /// Wrap a collection without requiring serialization.
    pub fn memory(data: C) -> Self {
        Self::with_backend(data, Memory)
    }
}

impl<C, B> Stored<C, B> {
    /// Pair an existing collection with a backend without loading any data.
    pub fn with_backend(data: C, backend: B) -> Self {
        Self { data, backend }
    }

    pub fn get(&self) -> &C {
        &self.data
    }

    pub fn get_mut(&mut self) -> &mut C {
        &mut self.data
    }

    pub fn into_inner(self) -> C {
        self.data
    }
}

impl<C, B: Save<C>> Stored<C, B> {
    /// Save the current collection using its backend.
    pub fn save(&self) -> io::Result<()> {
        self.backend.save(&self.data)
    }
}

impl<C> Save<C> for Memory {
    fn save(&self, _: &C) -> io::Result<()> {
        Ok(())
    }
}

impl<F: SnapshotFormat> FileSnapshot<F> {
    /// Bind a snapshot path. Relative paths are resolved against the current directory.
    pub fn new(path: impl AsRef<Path>) -> io::Result<Self> {
        Ok(Self {
            path: std::path::absolute(path)?,
            format: PhantomData,
        })
    }

    /// Load a vector, or use the supplied vector if the file is missing.
    pub fn open_vec<T: DeserializeOwned>(
        self,
        fallback: Vec<T>,
    ) -> io::Result<Stored<Vec<T>, Self>> {
        let data = self.load()?.unwrap_or(fallback);
        Ok(Stored::with_backend(data, self))
    }

    /// Load an array of exactly N elements, or use the supplied array if the file is missing.
    pub fn open_array<T: DeserializeOwned, const N: usize>(
        self,
        fallback: [T; N],
    ) -> io::Result<Stored<[T; N], Self>> {
        let data = match self.load::<Vec<T>>()? {
            Some(values) => values.try_into().map_err(|values: Vec<T>| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("expected {N} array elements, found {}", values.len()),
                )
            })?,
            None => fallback,
        };
        Ok(Stored::with_backend(data, self))
    }

    /// Load a Serde value, or use the supplied value if the file is missing.
    pub fn open_value<T: Serialize + DeserializeOwned>(
        self,
        fallback: T,
    ) -> io::Result<Stored<T, impl Save<T>>> {
        let data = self.load()?.unwrap_or(fallback);
        Ok(Stored::with_backend(data, ValueSnapshot(self)))
    }

    /// Read an existing snapshot. A missing file returns an error.
    pub fn read_value<T: DeserializeOwned>(&self) -> io::Result<T> {
        self.load()?.ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::NotFound,
                format!("snapshot does not exist: {}", self.path.display()),
            )
        })
    }

    /// Save a value to a new snapshot, failing if the destination already exists.
    pub fn create_value<T: Serialize + ?Sized>(&self, data: &T) -> io::Result<()> {
        self.write_with(data, false, |_| Ok(()))
    }

    /// Save a complete value, replacing any existing snapshot.
    pub fn save_value<T: Serialize + ?Sized>(&self, data: &T) -> io::Result<()> {
        self.write(data)
    }

    /// Save once and return the exact published encoding for a caller's cache.
    ///
    /// If the encoding exceeds `limit`, saving continues and returns `Ok(None)`.
    /// A failed or uncertain publication never returns captured bytes. As with
    /// [Self::save_value], another writer may immediately replace the snapshot.
    pub fn save_value_captured<T: Serialize + ?Sized>(
        &self,
        data: &T,
        limit: usize,
    ) -> io::Result<Option<Vec<u8>>> {
        let mut bytes = Some(Vec::new());
        self.publish_temp(
            true,
            |_| Ok(()),
            |parent| {
                let mut temp = tempfile::NamedTempFile::new_in(parent)?;
                let sink = byte_writer::Capture {
                    out: temp.as_file_mut(),
                    bytes: &mut bytes,
                    limit,
                };
                Self::encode_temp(sink, data)?;
                Ok(temp)
            },
        )?;
        Ok(bytes)
    }

    fn load<T: DeserializeOwned>(&self) -> io::Result<Option<T>> {
        let file = match File::open(&self.path) {
            Ok(file) => file,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(error),
        };
        decode_complete::<F, T>(BufReader::new(file)).map(Some)
    }

    fn write<T: Serialize + ?Sized>(&self, data: &T) -> io::Result<()> {
        self.write_with(data, true, |_| Ok(()))
    }

    // Migration separates writing the temporary selector from its barrier.
    fn write_temp<T: Serialize + ?Sized>(
        parent: &Path,
        data: &T,
    ) -> io::Result<tempfile::NamedTempFile> {
        let mut temp = tempfile::NamedTempFile::new_in(parent)?;
        Self::encode_temp(temp.as_file_mut(), data)?;
        Ok(temp)
    }

    fn encode_temp<T: Serialize + ?Sized>(out: impl Write, data: &T) -> io::Result<()> {
        let mut writer = byte_writer::Buffered::new(out);
        F::encode(&mut writer, data)?;
        writer.flush()
    }

    fn write_with<T: Serialize + ?Sized>(
        &self,
        data: &T,
        replace: bool,
        checkpoint: impl FnMut(SavePoint) -> io::Result<()>,
    ) -> io::Result<()> {
        self.publish_temp(replace, checkpoint, |parent| Self::write_temp(parent, data))
    }

    fn publish_temp(
        &self,
        replace: bool,
        mut checkpoint: impl FnMut(SavePoint) -> io::Result<()>,
        prepare: impl FnOnce(&Path) -> io::Result<tempfile::NamedTempFile>,
    ) -> io::Result<()> {
        let parent = self.path.parent().ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "snapshot path needs a parent directory",
            )
        })?;
        #[cfg(unix)]
        let directory = File::open(parent)?;
        let temp = prepare(parent)?;
        checkpoint(SavePoint::Written)?;
        temp.as_file().sync_all()?;
        checkpoint(SavePoint::FileSynced)?;
        if replace {
            temp.persist(&self.path).map_err(|error| error.error)?;
        } else {
            temp.persist_noclobber(&self.path)
                .map_err(|error| error.error)?;
        }
        let mut confirm_publication = || -> io::Result<()> {
            checkpoint(SavePoint::Published)?;
            #[cfg(unix)]
            directory.sync_all()?;
            Ok(())
        };
        confirm_publication().map_err(|error| io::Error::other(SaveOutcomeUnknown::new(error)))
    }
}

fn decode_complete<F: SnapshotFormat, T: DeserializeOwned>(
    mut reader: impl BufRead,
) -> io::Result<T> {
    let value = F::decode(&mut reader)?;
    if !reader.fill_buf()?.is_empty() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "trailing snapshot data",
        ));
    }
    Ok(value)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SavePoint {
    Written,
    FileSynced,
    Published,
}

#[cfg(all(test, feature = "json"))]
mod recovery_tests;

impl<T: Serialize, F: SnapshotFormat> Save<Vec<T>> for FileSnapshot<F> {
    fn save(&self, data: &Vec<T>) -> io::Result<()> {
        self.write(data)
    }
}

impl<T: Serialize, const N: usize, F: SnapshotFormat> Save<[T; N]> for FileSnapshot<F> {
    fn save(&self, data: &[T; N]) -> io::Result<()> {
        self.write(data.as_slice())
    }
}

impl<T: Serialize, F: SnapshotFormat> Save<T> for ValueSnapshot<F> {
    fn save(&self, data: &T) -> io::Result<()> {
        self.0.write(data)
    }
}

#[cfg(all(test, feature = "postcard"))]
#[test]
fn postcard_slice_matches_stream() -> io::Result<()> {
    type Row = (u64, Option<String>, Option<String>);
    let row: Row = (999, Some("日本語".into()), None);
    let mut bytes = Vec::new();
    Postcard::encode(&mut bytes, &row)?;
    let check = |data: &[u8]| {
        assert_eq!(
            Postcard::decode_slice::<Row>(data).map_err(|e| e.kind()),
            Postcard::decode::<Row>(data).map_err(|e| e.kind())
        );
    };
    for n in 0..=bytes.len() {
        check(&bytes[..n]);
    }
    assert_eq!(Postcard::decode_slice::<Row>(&bytes)?, row);
    bytes.push(0);
    check(&bytes);
    assert!(Postcard::decode_slice::<Row>(&bytes).is_err());
    bytes.pop();
    bytes[0] ^= 1;
    check(&bytes);
    assert!(Postcard::decode_slice::<Row>(&bytes).is_err());
    Ok(())
}
