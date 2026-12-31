# Lean model

From this directory, check the models with the Lean 4.19.0 toolchain in
`lean-toolchain` (POSIX shell). The models need no Mathlib.

```sh
./check.sh
```

`lakefile.toml` lists the model roots once. The script checks that each
top-level Lean file is listed, then runs `lake build` for the library and its
import graph. Add new models to the roots list before running the script.

These handwritten models specify the wider design. The separate
[`verification`](../verification/README.md) project extracts selected
production Rust functions with Aeneas and proves properties of the generated
Lean definitions.

The state consists of rows in strictly ascending ID order and the next ID to
allocate. IDs are modeled as natural numbers with the Rust `u64` bound.
Insertion returns `none` when advancing the next ID would overflow. Deletion
returns `none` for a missing ID and preserves the allocation counter.

## Physical page round trip

`Physical.lean` models the byte file in [cow_btree.rs](../src/cow_btree.rs)
and the [checked envelope](../src/checksum.rs). Each record starts with a
four-byte little-endian payload length. The payload contains the five-byte
PCSC version header, encoded page body, and a little-endian CRC-32 over the
body. The model limits payloads to 16 MiB and the file end to the u64 range.

`writeTree` writes children before parents and uses the byte length of the
file as each new offset. `writeTree_roundtrip` proves that a successful
write preserves the existing byte prefix and root key. Reading from the
returned root using the published end restores the entire input tree even
with arbitrary bytes appended later. `Stored` also permits a parent to
reference previously written subtrees. Strict backward links justify a
read recursion budget of the root offset plus one.

The proof assumes the chosen page codec decodes its own complete encoding.
It models successful file operations on lists of bytes. The Rust JSON
fixture checks one frame including its CRC. General Serde correctness,
CRC collision detection, and physical I/O failures are outside this proof.

## Byte-level recovery

`ByteRecovery.lean` pairs each publication in the integrated history with
a physical manifest and a synced byte prefix. The physical reader follows
byte offsets and compares the decoded tree, format, codec and next ID with
the logical generation selected by recovery. A generation index is proof
bookkeeping. It does not require an on-disk manifest archive.

| Theorem | Guarantee |
| --- | --- |
| `ByteRun.invariant` | Every confirmed or pending candidate remains backed by readable bytes across repeated writes, syncs, confirmations and restarts |
| `recover_partial_write` | Cutting a write at any byte, including inside a header or CRC, still yields a complete candidate at or above the confirmed floor |
| `recover_bytes` | Any suffix beyond the synced prefix is harmless, including corrupt or orphaned bytes. Both readers recover the same logical contents |
| `recover_confirmed` | A restart after confirmation and before another publication recovers precisely the confirmed view |

The model covers append-only byte writes, including trees sharing earlier
records and deletion of the final row. The writer starts after any orphan
suffix observed at EOF. The file prefix must survive sync, and an atomic
manifest switch must select the matching generation and its byte offsets.
The theorem assumes the integrated publication preconditions and codec
round trip. It abstracts manifest serialization, actual device behavior,
in-place slot overwrites, and moving compaction at the byte level.

## Byte-level reuse and moving compaction

`ByteMaintenance.lean` extends the append-only history with changes to
existing bytes and replacement of the whole byte file. The ordinary
integrated run and the byte images use the same logical generations.

The reuse reservation must avoid every byte of every reachable frame in
every candidate's published prefix. This includes the length field,
version header, encoded body, and CRC. Writes keep the file size fixed.
An interrupted write may change any subset of reserved bytes arbitrarily.
The model checks a new reservation against the current candidates under
the store lock. A subsequent publication requires a successful write
witness for the complete tree, including backward child links.

Compaction builds a fresh byte file from offset zero. Each candidate gets
a physical manifest at its own end position. Later copies can share earlier
records. The catalog selects the file and all its physical offsets together.
The staging file can contain arbitrary bytes while the old catalog is
active. A switch to the new catalog requires the complete synced copy.
Both layouts can be read at an uncertain rename. Resuming writes requires
a stable layout. The model allows compaction even when re-encoding saves
no space.

| Theorem | Guarantee |
| --- | --- |
| `torn_backed` | Arbitrary changes confined to free bytes preserve every candidate |
| `recover_splice` | Any byte cut of an in-place frame write leaves a complete recoverable version |
| `stage_reused` | A completed replacement can be published with its verified physical root |
| `Copies.spec` | Each candidate reopens from its own byte offsets after all subsequent copies |
| `recover_compacting` | The active catalog and corresponding byte file recover the same logical contents at every crash cut |
| `recover_maintained` | Arbitrary finite sequences of enabled maintenance and update operations preserve recovery at or above the confirmed floor |

The allocator must supply a disjoint reservation. The storage device must
preserve bytes outside it, including during torn writes. The earlier codec,
sync, and atomic catalog assumptions still apply. Physical allocation,
catalog serialization, and device behavior are abstractions here.

## Integrated invariant

`Integrated.lean` combines logical edits, publication, reclamation, slot
reuse, compaction, and restart in one transition relation. Every candidate
must reopen as its complete view and have a logical root with exact fences,
strict ID order, and IDs within the allocation bounds. The confirmed floor
compares generation numbers and logical contents, allowing physical offsets
to change during compaction.

| Theorem | Guarantee |
| --- | --- |
| `edit_preserves` | The logical update and allocation rules imply the new tree and state invariants |
| `Run.preserves` | Any finite sequence of enabled operations preserves the invariant and confirmed floor |
| `Run.publish_reused` | A staged reuse and publication can be composed with a logical edit |
| `recover_after_run` | Recovery from a run beginning at the empty store opens a complete valid candidate at or above the confirmed floor |
| `compact_after_run` | A crash during a layout switch preserves candidate contents and permits further operations on the selected durable layout |
| `restart_compact_disk` | The actual surviving file supports a power restart whose visible generation has the original candidate's logical contents |

The model assumes a fixed sufficient read depth, serialized operations,
and the storage guarantees described below. Publication requires a readable
staged image encoding the logical update. A restart can interrupt staging
before publication or select among candidates after rename. Ordinary
publication may reference only live pages and the fresh append. Reused
pages follow the separate reservation, placement, and source checks in
`Reuse.published`. Interrupted overwrites cannot authorize a later edit
to adopt orphan records.

Compaction holds the store lock through the switch. During an unconfirmed
catalog rename, either layout can be read. The integrated run can resume
writes only at a stable cut, with unpublished tails ignored. The model
does not allow concurrent edits or model writes during layout uncertainty.
The example in `Integrated.lean` confirms a deletion, reclaims its page,
publishes an insert into that slot, switches layouts, and restarts.
The proof covers safety for enabled transitions. It leaves construction
of physical write plans and their correspondence to Rust as separate work.

## Collection operations

| Theorem | Guarantee |
| --- | --- |
| `apply_preserves_valid` | Successful updates preserve ID ordering, uniqueness, and allocation bounds |
| `restrict_and` | A conjunction selects the same ordered rows as two successive restrictions |
| `bounds_sound` | Every matching row with a valid ID lies inside the extracted inclusive interval |
| `range_pushdown` | Restricting to the extracted interval before checking the predicate preserves the result |
| `bplus_restrict` | A B+ tree range scan that satisfies the ordered range contract can take the place of the reference scan |

## Restricted apply boundary

`RestrictedApply.lean` is the formal counterpart of
[`src/restricted_apply.rs`](../src/restricted_apply.rs) and the closed
`DatabaseOperation` language in
[`src/database.rs`](../src/database.rs). It models the valid state set as a
proposition, runs one admitted raw operation, and validates the candidate
again before it can become a successor state.

| Theorem | Guarantee |
| --- | --- |
| `restrictedApply_closed` | Every successfully published successor belongs to the same valid state set |
| `restrictedApply_congruent` | If validity and raw operations respect an equivalence, checked operations preserve that equivalence, including rejection |
| `restrictedApply_applicable_iff` | Equivalent states admit or reject the same operation together |

The proof covers the generic checked boundary. Database-specific validity is
implemented by Rust's `DatabaseOperationSet::validate`; its rules and the raw
B+ tree implementation are not extracted into Lean by this file.

`BPlusTree.lean` models the successful range traversal in
[`src/bptree.rs`](../src/bptree.rs) over one fixed root. An internal page
visits children in fence order, starts at the last fence at or below the
inclusive lower bound (or at the first child), and stops above the inclusive
upper bound. A leaf drops rows below the lower bound and takes rows through
the upper bound.

| Theorem | Guarantee |
| --- | --- |
| `seek_eq_partition`, `leaf_drop_eq_partition` | Branch and leaf seeks agree with slicing at Rust's partition points on ordered inputs |
| `flatten_ordered` | Local leaf and fence invariants imply global strict ID order |
| `visit_eq_rangeRows` | Visiting one root yields exactly its in-range rows as a list, preserving values, multiplicity, and order |
| `visit_same_view` | If the root represents the logical view, the scan is complete for that view and strictly ordered by ID |
| `visit_reversed` | A reversed interval produces no rows |
| `scan_eq_rangeRows` | The public entry point has the same range semantics, including a missing root or reversed bounds |
| `restrict_visit` | The proven scan can supply the candidates for the existing predicate restriction |

The proof assumes sorted leaves, strictly increasing child fences, and every
child's keys lying at or above its own fence and below later fences. The model
holds the root fixed for the scan and assumes successful page reads and row
emission. Rust page updates, root publication, I/O failures, and corruption
handling are outside the proof.

`BPlusUpdate.lean` models successful updates to the same page type. It inserts
at the sorted leaf position, rejects duplicate IDs, and splits a leaf or branch
at the midpoint when it grows past 16 entries. Deletion removes a matching
row, discards pages that become empty, and collapses a singleton root branch
once. Surviving and newly split pages carry the exact first ID as their fence.
The model uses the depth of the resulting root, including after a root split or
collapse.

| Theorem | Guarantee |
| --- | --- |
| `editChildren_eq_partition` | An update rewrites the child selected by Rust's predecessor slot |
| `exact_valid` | Exact fences and ordered rows imply the earlier scan invariant |
| `updateRoot_spec` | A successful insert or delete preserves strict ID order and exact fences and changes only the requested row |
| `scan_after_update` | The earlier range scan is complete and strictly ID-ordered on the new root |

The update proof concerns the in-memory page model and the ordering and fence
invariants. It abstracts Rust's leaf binary search as a sorted-list operation.
It does not verify storage writes, publication, crash recovery, or page
occupancy bounds.

## Copy-on-write publication and recovery

`CowRecovery.lean` models the publication protocol in
[`src/cow_btree.rs`](../src/cow_btree.rs). New page records append at the
actual tail, past any unreferenced records left by an earlier attempt. Branch
links can reuse older pages and must point backward in the file. The manifest
publishes the root link, end position, allocation counter, version, and codec
together. A reader uses only that manifest's file prefix.

| Interruption point | Manifest that may survive |
| --- | --- |
| Append, page-file sync, or sync of the new page-file name | Old |
| Write and sync the temporary manifest | Old |
| Atomically replace the manifest, before the directory sync is confirmed | Old or new |
| Final directory sync has returned successfully | New |

A fresh store first publishes an empty manifest. On Unix, the first update
makes the new page-file name durable before replacing that manifest.
Synchronizing only the page file would leave open the case where a surviving
manifest names a tree in a missing page file.
[Linux `fsync(2)`](https://man7.org/linux/man-pages/man2/fsync.2.html)

| Theorem | Guarantee |
| --- | --- |
| `reopen_prefix` | Extending a durable file prefix cannot change the view read through its manifest |
| `crash_reopens_whole_version` | Every modeled interruption yields the complete old or new view, including its manifest and reachable tree |
| `confirmed_reopens_new` | After the final directory sync, only the new view can reopen |
| `bootstrap_reopens_empty` | Interruption during initial empty-manifest creation still exposes an empty store |
| `crash_after_update` | The same recovery result applies to the logical insert/delete model when the staged page image represents its result |

The theorem starts from one durable old manifest and a complete staged image
of the proposed new tree. It assumes a single writer, crash-atomic manifest
replacement, effective file and directory syncs, and preservation of already
durable bytes during append. The model uses decoded page records in place of
byte offsets and codecs. The proof covers one publication attempt with these
filesystem guarantees. Device corruption, recovery followed by another
commit on an unconfirmed manifest, and non-Unix power-loss behavior are
outside its scope.

## Repeated updates and restarts

`CowHistory.lean` starts with the durable empty manifest from the bootstrap
model and covers any finite sequence of page appends, manifest renames,
directory confirmations, process restarts, and power recoveries. It tracks the
last confirmed version separately from the currently visible version.
Generations are proof labels and are independent of record IDs and of the
on-disk format.

After an unconfirmed rename, a process restart reads the currently visible
manifest. A later power recovery may select any complete candidate published
since the last confirmed directory sync, including the confirmed version
itself. Merely reading a manifest after reboot leaves the set of candidates
unchanged. A successful directory confirmation makes the visible version the
new floor and the only candidate at that instant.

| Theorem | Guarantee |
| --- | --- |
| `Step.preserves` | Every possible manifest still opens its complete tree after each step, and the confirmed floor can only advance |
| `Trace.preserves` | The invariant and the confirmed floor hold across arbitrarily many steps |
| `restart_after_trace` | Recovery exposes one complete version at or above every earlier confirmed generation. Recovery at the confirmed generation yields exactly the confirmed view |
| `restart_from_empty` | The same result holds for histories beginning at the durable empty manifest |

Candidates share a durable append-only file, so older manifests retain every
page they can reference. The proof uses the single-attempt filesystem
assumptions above and a conservative recovery rule for multiple renames.
Between directory confirmations, any complete candidate can survive a power
loss. This is an assumption about filesystem recovery, and the proof does not
depend on a particular ordering of unconfirmed renames. Page reuse, compaction
that moves or overwrites pages, and filesystems that violate those guarantees
are outside the model.

## Reclaiming unreachable pages

`CowReclaim.lean` marks the pages reachable from the confirmed manifest and
every manifest still eligible for recovery. Each tree is marked within the
file prefix published by its own manifest. Shared pages count as live if
any candidate references them, regardless of which root is visible.

The planner selects occupied, unmarked slots. Reclaim keeps the file length
and every slot address fixed. A crash may leave the old contents, a hole,
or unusable contents in any selected slot. Reopening reads the selected
manifest and follows its links, so it never discovers a root by scanning
unreferenced slots.

| Theorem | Guarantee |
| --- | --- |
| `reachable_marked` | Every page reachable through a readable root is marked |
| `reclaimable_excludes_reachable` | No candidate's reachable page can be selected for reclaim |
| `reclaim_preserves_candidate` | Even an interrupted reclaim leaves every candidate's complete view unchanged |
| `restart_after_reclaim_trace` | With updates, reclaims, and restarts interleaved, recovery still reads a complete view at or above the confirmed floor |

The model treats marking and reclaiming as one operation under the store lock.
Candidate roots are discarded only after directory confirmation. Readers
holding roots outside that lock would need to pin those roots as additional
marking inputs. The proof requires a storage primitive that changes only the
selected slots. The Rust file currently stores variable-length records, so
implementing hole punching would require checking that each reclaimed
filesystem block overlaps only dead records. Physical hole punching, slot
reuse, and moving compaction are outside this model.

## Reusing reclaimed slots

`CowReuse.lean` extends the reclamation model with reservations and writes
to existing empty slots. Reservations are checked against the current file
and the union of the confirmed and uncertain candidate roots while holding
the store lock. Each address is reserved once in a batch. A crash or a
publication ends that reservation. A later batch checks the current
candidate set again.

An interrupted overwrite can leave arbitrary contents in the reserved
slots and an unreferenced append tail. Existing candidates keep their
complete views. The new manifest can become a recovery candidate only
after its entire page image is synced and can be opened. Its tree may
share live pages, use written reservations, or use freshly appended pages.
The previous candidates remain live until directory confirmation. Recovery
uses the manifest and its links, so bytes in unreferenced slots cannot
publish a tree.

Placement retains the existing backward-link rule. A branch must occupy
an address above all its children, so an early hole may fit a leaf while
the parent must be appended later. The model uses fixed logical slot
addresses and assumes each overwrite or torn write affects only its
reserved slots. Actual Rust page reuse, byte-level allocation and storage
alignment, and readers that hold roots outside the store lock are outside
the proof.

| Theorem | Guarantee |
| --- | --- |
| `Reservation.excludes_reachable` | No page reachable from any recovery candidate can be reserved |
| `writeSlots_written` | Each uniquely reserved write lands in the requested existing slot |
| `Reservation.preserves` | Even a torn overwrite leaves all previously published views readable |
| `restart_during_overwrite` | A crash before publication can only reopen one of the previous complete views |
| `Reuse.preserves` | Publishing the synced image protects the new candidate along with the old candidates |
| `restart_after_reuse_trace` | Interleaving reuse, updates, reclaim, and restarts yields complete views at or above the confirmed floor |

## Moving compaction

`CowCompact.lean` copies the union of pages reachable from the confirmed
and uncertain recovery candidates into a separate file. It copies a shared
page once. Every retained address moves to the number of retained slots
before it, preserving strict backward links. Each manifest's root address
and published end are remapped. The full logical tree, record ID allocator,
codec, format version, and history generations are preserved.

The catalog couples the file identity to all manifests of its layout. The
writer syncs the new file and its directory entry, syncs a temporary catalog,
then atomically replaces the visible catalog. The old file remains available
until a subsequent directory sync makes the switch durable.

| Crash cut | Layout that may reopen |
| --- | --- |
| Copying or syncing the new file or temporary catalog | Old |
| Catalog replacement before its directory sync is confirmed | Old or compacted |
| Successful directory sync, including interruption during old-file cleanup | Compacted |

| Theorem | Guarantee |
| --- | --- |
| `compact_shrinks` | Omitting any unmarked in-bounds slot strictly reduces the slot count |
| `readTree_relocated` | Rewriting addresses and copying records preserves a successful tree read |
| `compact_candidate`, `compact_history_valid` | Every relocated candidate opens with the same tree and the compacted history satisfies the existing invariant |
| `compact_crash_candidate`, `restart_during_compaction` | Every candidate remains readable with the same logical contents at any modeled crash cut, and recovery stays at or above the confirmed floor |

The model starts with readable candidates and freezes the candidate set
under the store lock throughout the switch. File identities are distinct
within an attempt. The proof assumes syncs persist the relevant contents
and names and that catalog replacement is crash-atomic. It abstracts byte
offsets, checksums, and physical disk allocation as logical slots. The Rust
implementation does not yet have this catalog or moving compaction.

### Durable sessions

[DurableSessions](DurableSessions.lean) proves FIFO occupancy and page agreement, restart transparency, last-write coalescing, key fences and generation-based serial equivalence. For any live reader, append preserves the captured prefix and replacement is allowed only elsewhere. `pinned_cache` combines this induction with cached lookup. The model assumes correct pin acquisition and enforcement, immutable published bytes and valid decoded input. It does not verify OS locks, the Rust allocator, or recursive page emission.

The MVCC section models a transaction as a program whose next step may depend on the full interval answer. A point is a singleton interval. Answers are partial maps, with ascending enumeration implicit. `valid_iff` identifies the exact dependency set, `disjoint_valid` permits unrelated intervening edits, and `phantom_conflict` rejects changed keys inside observed intervals. `replay` preserves the entire read trace and all local edits, including reads after local writes. `serializable` proves final-state equality for any finite history of successful transactions in publication order. It assumes validation and application share a serialization point, canonical keys, faithful equality and reads through the transaction. This is a logical model, not a proof of Rust locking or crash behavior.

`history_iff_scan` proves both directions of equivalence between endpoint validation and `Valid` for any finite sequence of change batches. `record_exact` handles repeated edits within a batch, `history_exact` combines versions, and `history_replay` connects to serial replay. This assumes complete, ordered before/after records. Physical links, checksums, interval merging, and the OS subscription mechanism are tested Rust code outside this proof.

`gc_safe` proves preservation of the entire required suffix for any active starting generation under an oldest-pin sweep. Arbitrary extra retention covers recent-generation and deletion-budget policies. `skip_safe` and `index_point` prove that filtering by block fences preserves the result at every dependency. `indexed_gc_iff_scan` combines both with the existing value-validation theorem. Assumptions include faithful pin discovery, an ordered committed history, valid block fences and query intervals covering all dependencies. Unpublished temporary files, physical lock operations and Rust serialization are outside the model.

In `MVCC.Collection`, `marked` proves coverage for descending predecessor chains, allowing gaps. `protected_live` handles each strategy, including positive counts from pinned roots. `safe` preserves the ordered required suffix and `equivalent` connects it to indexed validation and the full scan. Extra retention is arbitrary, covering every policy. This assumes the discovered pins and the committed predecessor chain are complete and the latter is strictly descending. Orphan files are outside the logical log.

`Collection.Adaptive` pairs the retained log with a reference history without collection. Each step may append a batch, defer work, or choose any strategy and extra retention. For any transaction live throughout the interval, `adaptive_safe` preserves its entire required suffix by induction. `adaptive_iff_scan` and `adaptive_replay` establish the same validation and accepted program trace as the reference. The theorem permits arbitrary predictions and timing. It does not establish cost optimality, scheduling progress, physical locking or Rust extraction.
