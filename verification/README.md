# Rust implementation proof bridge

This directory connects selected production Rust functions directly to Lean.
It complements the wider handwritten models in [`lean`](../lean/README.md).

The source of truth is [`proof-kernel/src/lib.rs`](../proof-kernel/src/lib.rs).
The main crate calls that kernel for generation checks, integer cost
calculations and COW page maintenance. The bridge runs
Charon on that Rust crate, translates its LLBC with Aeneas, and writes
`lean/Generated/Types.lean` and `lean/Generated/Funs.lean`. Handwritten proofs
in `lean/ProofKernel.lean` import those generated definitions. After extraction,
the regeneration script narrows the generated umbrella import from all Aeneas
developer modules to `Aeneas.Std` plus the discriminant and Rust loop
attribute modules. The generated function bodies are unchanged.

The toolchain is intentionally pinned:

- Rust `nightly-2026-11-25`
- Aeneas release `nightly-2026.11.28-b434e6e`, archive checksum verified
- Aeneas source commit `b434e6e83413c88a359dd15a2068885ccc4744c2`
- Lean `v4.36.0`

Regenerate after changing the Rust kernel:

```sh
./verification/regenerate.sh
```

Check that committed generated files match Rust exactly:

```sh
./verification/regenerate.sh --check
```

Check the proofs and their pinned Aeneas dependency:

```sh
cd verification/lean
./check.sh
```

The current theorems establish that the extracted candidate-generation test is
the intended order test, future and stale candidate commits are rejected, and
division by zero in the extracted cost primitive is explicit. They also prove
both directions between the extracted differential rule decision and the full
rule decision when unaffected rules remain valid. The Rust rule API supplies
that premise structurally: a rule receives only its declared collection
projection, and the closed change language reports every changed collection
name. Rust unit tests cover projection, fallback, and durable selective loads.
This is a deliberately small trusted boundary; it does not claim that Aeneas
currently extracts the full generic B+ tree, file I/O, or operating-system
crash behavior.

## COW B+ tree maintenance

[Maintenance.lean](lean/Maintenance.lean) imports both the generated Rust
functions and the original [byte recovery model](../lean/ByteMaintenance.lean).
Lake builds the same model sources with Lean 4.36 for this bridge. The
standalone model also builds with Lean 4.19.

The [CLI page store](../src/cow_btree/maintenance.rs) uses the following
extracted functions directly. The equality proofs distinguish a Rust
`None` from an extraction-level failure.

| Production function | Checked statement |
| --- | --- |
| `encode_checked`, `write_frame` | `PageWrite.encoding_exact` and `emit_exact` derive the bytes consumed by the reader. |
| `frame_end`, `read_frame` | `PageRead.end_exact` and `decode_exact` connect checked Rust framing to the byte model for arbitrary input. |
| `decode_body` | `bad_checksum` and `trailing_bytes` cover early rejection and full consumption. |
| `valid_child`, `valid_row` | `checked_links` and `checked_rows` connect the production predicates to backward references and ordered IDs. |
| `Frontier::pop`, `Frontier::visit` | `Collections.adapter` derives the stack, insertion and scheduling contracts under the collection models below. |
| `walk_pages` | `Outer.total_exact` derives termination and equality with decoder reachability for a normal tree under the page adapter contract. |
| `queue_children` | `queue_exact` proves the recursive push order for every bounded prefix of a Rust slice. |
| `live_frame` | `live_frame_exact` checks the nonempty frame lies within the published file length. |
| `reclaim_gap` | `reclaim_exact` and `scan_exact` select the first 4,096 nonempty gaps between consecutive frame boundaries, including the EOF sentinel. |
| Typed equality saturation | [TypedGraph.lean](lean/TypedGraph.lean) proves fact transfer, typed substitution and feasible extraction. |
| Relational equality saturation | [Relational.lean](lean/Relational.lean) proves ordered join substitution, key-only pushdown, grouped accumulation and extraction. |
| Equality saturation | [EGraph.lean](lean/EGraph.lean) proves class semantics, interchangeability and minimum feasible extraction. |
| Local rewrites | [Rewrite.lean](lean/Rewrite.lean) proves restriction fusion, reordering and map/fold fusion, including optimizer decisions. |
| Optimizer composition | [Optimization.lean](lean/Optimization.lean) connects the kernel pipeline to stable frontier selection and incumbent membership. |
| Shared adaptive controller | [Adaptive.lean](lean/Adaptive.lean) proves decision safety and ordered answer traces across changing capabilities. |
| Aggregate planning | [AggregatePlan.lean](lean/AggregatePlan.lean) relates eligible strategies and replanning to full reduction. |
| Aggregation tree | [AggregationTree.lean](lean/AggregationTree.lean) proves midpoint construction, cached counts, ordered rotations and full-fold equivalence across positional edit histories. |
| Incremental computation | [Incremental.lean](lean/Incremental.lean) proves equality with rebuilding a wrapping sum after arbitrary insert, delete, replacement and rejected edits. |
| Homomorphisms | [Homomorphism.lean](lean/Homomorphism.lean) proves map/fold interchange for matching source and target monoids. |
| Function laws | [FunctionLaws.lean](lean/FunctionLaws.lean) proves finite map certification, property propagation, elimination and reduction schedules. |
| Typed algebra | [TypedPlan.lean](lean/TypedPlan.lean) proves type-indexed ordered consumer fusion and costed binary join equivalence. |
| Logical plans | [LogicalPlan.lean](lean/LogicalPlan.lean) proves recursive filter pushdown, projection fusion and ordered equivalence under cost-based binary execution. |
| Join graphs | [JoinGraph.lean](lean/JoinGraph.lean) proves occurrence-level equivalence across legal binary trees and leaf permutations. |
| Join ordering | [JoinOrder.lean](lean/JoinOrder.lean) proves exact ordered occurrence tuples for all permutations of a shared-key inner join. |
| Join optimizer | [JoinOptimizer.lean](lean/JoinOptimizer.lean) proves minimum eligible work and invariance under arbitrary score changes. |
| Join strategies | [JoinStrategy.lean](lean/JoinStrategy.lean) connects the extracted chooser to ordered list equivalence for four execution models. |
| Relational inner join | [Joining.lean](lean/Joining.lean) proves left-major enumeration, exact multiplicity and composition with restriction, projection and folding. |
| Projection and composition | [Mapping.lean](lean/Mapping.lean) proves pull-based restriction, mapping and aggregation, including non-injective maps and fusion. |
| Left fold | [Folding.lean](lean/Folding.lean) verifies the common loop, four aggregates, grouped folds and retained histogram mass. |
| Equivalence classes | [Grouping.lean](lean/Grouping.lean) proves the stable partition and its count-only specialization. |
| Stable sort | [Sorting.lean](lean/Sorting.lean) proves the extracted merge sort preserves multiplicities and tie order, and supplies sorted input for grouping. |
| Frequencies and Top-K | [Ranking.lean](lean/Ranking.lean) proves exact run counts and bounded ranking for every emitted bucket. |
| Histogram generation | [Histogram.lean](lean/Histogram.lean) connects both extracted bucket loops and clipping to candidate estimation, planning and recovery. |
| Cost and cardinality | [CostProof.lean](lean/CostProof.lean) derives planner inputs from observations and connects the extracted arithmetic to recovery. |
| Strategy selection | [Planner.lean](lean/Planner.lean) connects extracted policy decisions to the integrated query and recovery model. |
| Cross-backend recovery | [Persistence.lean](lean/Persistence.lean) connects successful native reads from whole snapshots, WAL and COW to a common logical version. See [cross-backend recovery](#cross-backend-recovery). |
| Policy composition | [Composition.lean](lean/Composition.lean) derives eligible paths and clean publication, connects a fold of maintained writes to recovery, and proves equality across policies and disk images. See [the mathematical contract](#policy-composition). |
| Index recovery | [IndexRecovery.lean](lean/IndexRecovery.lean) proves equality to primary replay, torn-tail and checkpoint transitions, and restriction after restart. Assumes atomic primary checkpoint publication, correctly classified WAL frames and exact image validation. It does not verify filesystem durability, Rust deserialization or CRC code. |
| Index maintenance | [IndexMaintenance.lean](lean/IndexMaintenance.lean) proves safety for histories of single-ID changes, deferred refresh and rebuild. Connects successful Model.apply operations to local edits. Ordered posting expansion is modeled by membership over the current row list. Physical vector edits, map internals, and statistics arithmetic are outside this proof. |
| Hash lookup | [HashLookup.lean](lean/HashLookup.lean) proves ordered posting construction, equality-key soundness and equivalence of all three paths under arbitrary estimates. Models an exact text dictionary on one stable version. Rust HashMap internals and borrowing are outside the proof. |
| Statistics | [Statistics.lean](lean/Statistics.lean) models arbitrary summaries, fallback, clamping and the range-cost input. For the same live version and predicate, stale and fresh summaries yield identical lists, including when estimates are zero. Histogram accuracy and Rust integration are tested separately. |
| Automatic planning | [Optimizer.lean](lean/Optimizer.lean) proves the strict comparison rule and equality to restriction for any estimates, including ties and failed estimates. The estimators and Rust dispatch are tested separately. |
| Search strategies | [SearchStrategy.lean](lean/SearchStrategy.lean) proves ordered list equality for any two complete candidate masks on one version. `scan_eq_visit` connects the filtered output of the extracted COW visitor to a full scan under the existing layout and exact-tree assumptions and a u64 key bound. Rust trait implementations, including the in-memory iterator, are tested separately and must uphold the contract. |
| `range_visit` | [RangeVisit.lean](lean/RangeVisit.lean) connects the extracted recursive traversal and streaming callback order to inclusive restriction and predicate pushdown. |
| `point_get` | [PointGet.lean](lean/PointGet.lean) checks the complete extracted point lookup against the logical rows of a readable version. |
| `leaf_search` | [LeafSearch.lean](lean/LeafSearch.lean) verifies the returned match or insertion position and connects positional updates to `editRows`. |
| `child_index` | [Routing.lean](lean/Routing.lean) proves the bounded binary search returns the unique predecessor slot with fallback to zero. |
| `rewrite` | [Recursive.lean](lean/Recursive.lean) proves exact recursive evaluation and refinement of the physical edit model. |
| `insert_split`, `promote_child` | [Origins.lean](lean/Origins.lean) connects Rust split and promotion decisions to link provenance. |
| `allocate` | [Allocator.lean](lean/Allocator.lean) proves termination, first-fit consumption, checked append and recovery for every byte cut. |
| `reuse_gap` | `reuse_exact` and `first_fit_exact` select the first interval whose start meets the lower bound and whose end accommodates the frame. Arithmetic overflow is a miss. |
| `relocate_link` | `relocation_exact` rejects missing or non-backward destinations. `copy_exact` preserves leaves and applies the relocation map to every branch link without changing fence keys. |
| `compact_target` | `target_exact` selects the other file for either initial bit. |

The iteration in Lean sequences generated decisions over lists. Rust's
iterator adapters for gap scans, free-list mutation and map implementation are
outside extraction. The main conditional results are:

- `reclaim_reuse_recovery` assumes an ordered walk bounded by the durable
  bytes that covers all candidate frames. It derives disjointness of the
  selected write and recovery of a complete version at or above the confirmed
  floor for every byte cut. The theorem covers a first allocation from that
  scan. It does not verify subsequent mutations of the persisted free list.
- `compact_read` assumes ordered destination addresses, consistent map
  lookups and successful page copies. It proves that reading the rewritten
  root yields the same tree using the existing relocation theorem.
- `compact_recovery` interprets the actual file-selection bit for every
  modeled crash cut, including either rename outcome. It requires the
  byte model's complete-copy witness when the new layout is active.
  The decoded-tree theorem alone does not establish this byte witness.

The bridge does not verify Rust codecs, the lock and directory barriers,
the reduction of recovery candidates to the visible root, or OS behavior.
The durability claim is conditional on the modeled crash protocol.

## Reachable frames

[Walk.lean](lean/Walk.lean) discharges the coverage premise of
`reclaim_reuse_recovery` for a successful walk. The extracted recursive
scheduler pushes up to 16 children in reverse order. Its postcondition
includes every child and the original stack. With backward pointers the
sum of 17 raised to each pending offset strictly decreases at every step.
This measure is used only in the proof.

- `Walk.exact` proves both inclusions between the recorded addresses and
  paths through the byte decoder. `Walk.covers` protects the entire frame,
  including the length header, at every reader depth.
- `candidate_complete` and `candidates_free` apply to all candidates,
  including the confirmed generation, given individual walks included
  in the protected set. A shared frame can occur in several walks.
- The CLI synchronizes the directory under the store lock before walking.
  `synced_walk` uses the model's confirm transition to reduce the candidate
  set to the visible version. A failed sync aborts maintenance. Scanning
  just one root before that barrier would be insufficient.
- `walk_reuse_recovery` derives ordered, protected intervals from a successful
  single-root walk and the overlap check. After a cut in the first selected
  frame write, restart reads the synced version, at or above the prior
  confirmed floor. This is before publishing any replacement root.

## Extracted outer loop

[OuterLoop.lean](lean/OuterLoop.lean) proves properties of the actual
`while let` in [walk_pages](../proof-kernel/src/lib.rs). The CLI uses it in
both reclaim and compaction. Aeneas emits a partial fixpoint. The proof
unfolds it one iteration at a time and uses strong induction on the work
measure above. No runtime fuel or depth limit is added.

- `terminates` covers both return paths. Under `CheckedSteps`, each callback
  returns, and each successful visit schedules only bounded, backward links.
  The first Rust error is returned immediately.
- `TreeData` describes a fixed decoded tree closed under child links.
  Subtree offsets and row IDs are specified by structural equations.
  `Normal` requires valid roots, no repeated offsets in the expansion,
  increasing positive IDs below the next ID and a page count that fits in
  `usize`. The remaining page count bounds pending stack length. Backward links alone
  would still allow two branches to point to the same page.
- `total_exact` starts with an empty map, last ID zero and the root stack.
  The invariant keeps pending addresses distinct and disjoint from visited
  ones, and the remaining IDs valid. It derives a successful `Walk` and
  proves equality of the returned address set with `PathTo`, including
  for an empty tree. Physical offset order may differ from DFS order.
- `loop_reuse_recovery` supplies that result to the byte recovery proof.
  The final interval overlap check and the first allocation from the
  resulting scan remain explicit conditions.

## Page allocation

The Rust page writer calls the extracted `allocate` loop through a forward
cursor. The model represents its Vec as a reversed visited prefix and a
remaining suffix. `terminates` and `exact_result` show that the loop either
consumes the first suitable extent or reaches the tail. Exact fits remove
the extent. Partial fits advance its start. Skipped entries retain their
order. `failure` requires both exhaustion and an overflowing append, and
leaves the list unchanged.

`reclaimed` derives safe extents from an ordered, bounded live scan.
`reservation` proves that the selected bytes and remaining gaps exclude
the live set. `cut_safe` lifts this to all candidate roots, including the
confirmed root. `reclaim_allocate_write` uses the frame length including
its four-byte header and the offset returned by the allocator. After a
successful placement, all candidates still load and the extracted reader
returns the new page and exact next offset. `recover_cut` requires no
successful placement. A partial reuse changes only free bytes, while
a partial append adds an unpublished suffix.

The scan must cover the union of candidate frames and the allocation tail
must equal the modeled file length. The cursor callbacks model Vec access,
mutation and removal. The single-allocation proof assumes a valid starting list. The two
inductions below extend it to batches and successive publications.
The Rust adapter test exercises skipped extents, partial and exact fits,
append and overflow.

### Repeated allocation within one update

[Repeated.lean](lean/Repeated.lean) defines `Batch` over the extracted Rust
loop. Each successful call uses the previous tail and residual gaps. Bounds
and sizes may vary freely. There is no release, rescan or root publication
between calls. The empty batch and every finite prefix are included.

For each byte, `StateOK.budget` counts occurrences in remaining gaps plus
occurrences in all reservations. The total is at most one below the current
tail and zero above or at it. Counting detects duplicate intervals that a
set would collapse. `scan_unique` derives the initial bound even after
filtering and truncating the scan. `preserve` partitions a reused gap or
extends the tail. `invariant` applies that step by induction. Alternatively,
`from_extents` accepts ordered persisted extents independently known to
avoid the live frames. Structural validation alone cannot establish this.

`batch_safe` proves pairwise separation, exclusion from the remaining gaps
and protection of all candidate frames for the union of reservations.
`batch_backed` allows arbitrary byte changes inside that union in the old
file prefix and any unpublished suffix. Every candidate still loads its
original contents. This concerns protection before publication and does
not assert that a partially written new tree can be opened.

### Across root publications

[Updates.lean](lean/Updates.lean) starts from the empty store. The inductive
trace admits any finite interleaving of allocation batches with publication,
interrupted writes, reclaim, confirmation and restart on the same file.
`Updates.ready` maintains both the allocator budget and a byte-level
`Free` witness for all listed holes and the region beyond EOF, for every
confirmed or pending candidate.

- `sources` shows that every reservation and residual gap comes from the
  starting pool. `consumed` excludes all reservations from the next pool.
- `overwrite` uses the actual frame bytes to transport candidate coverage
  across changes confined to reservations in the previous prefix.
- `published` retains the old candidates and adds the new one. Its walk
  must establish `Origins`: every frame is one exact reservation or each
  of its bytes was protected before the batch. The proof derives safety
  of the **remaining** list without a new reclaim scan.
- `rescan` replaces the list using the ordered union of candidate walks.
  After confirmation only the visible root is required. The Rust CLI
  syncs the directory before reclaiming.
- `next_batch` excludes overlap with candidate frames and between new
  reservations. `recover_updates` gives the confirmed floor and complete
  contents for every permitted restart, including a partial final batch
  and arbitrary unpublished suffix.

The model uses the extracted allocator with modeled cursor operations.
Successful commits require a valid logical operation, a completed physical
tree, matching EOF, and the frame provenance witness. The edit model below
derives that witness from local write contracts. Restart in
this trace retains the conservative gap list and modeled prefix. Loading
different historical gap metadata after power loss, persisting orphan
suffixes into the next writer, and switching files during compaction are
outside this induction. The Rust regression test compares all old reachable
frame bytes across 48 updates with periodic reclaim and checks new gaps.

### Frame origins after insert and delete

[Origins.lean](lean/Origins.lean) provides `Mutation.commit_edit`, a way to
construct an `Updates.commit` without supplying its global `Origins` premise.
The resulting trace feeds directly into `next_batch` and `recover_updates`.

- `root_shared` starts at the visible candidate. `child_shared` descends
  through its decoded branches. `old_step` uses the reservation exclusion
  and the write footprint to recover the same frame in the final file.
- `Rewrite.known` replaces one child by zero, one or two links and retains
  the untouched siblings. The proof works for any selected slot. It uses
  the extracted midpoint decision through `Pieces.exact` and the extracted
  single-child test for root promotion. The model also covers initial
  insertion, a new two-child root and removal of the last leaf.
- Each write supplies an `Emitted` witness for its own frame, including
  exact reservation, stored bytes and first key. `emitted_from_batch`
  constructs it from placement and a disjoint newest-first log when later
  changes are confined to later reservations. `derive` propagates these
  local facts through the output walk, including shared descendants.
- The recursive trace used here follows from the extracted recursion below.
  Concrete Vec edits and per-write effects remain separate. The child selection proof below checks routing.
  Missing deletes and failed writes do not publish. Interrupted batches
  retain the separate recovery theorem.

The Unix Rust regression records actual allocations for 160 inserts, one
missing delete and 160 successful deletes with periodic reclaim. Each
reachable interval must match exactly one of the previous walk or the
current reservation log. The test requires a cascading split, a promoted
old child, reuse and sharing.

### Child selection

Point lookup, range start, insert and delete in [bptree.rs](../src/bptree.rs)
all call the same extracted binary search. For a nonempty strictly ordered
branch, let `p` be the number of leading fences at or below the search key.
The result is `p.saturating_sub(1)`. Keys below the minimum go to slot zero,
equality chooses that fence, and keys above the maximum go to the last slot.
Empty branches fail page validation before indexing.

- `Routing.search` maintains a half-open interval containing the target.
  Its width decreases, the midpoint is in bounds and all usize arithmetic
  is safe. The comparison callback only needs to implement the fence test
  at valid indices. `child_index_exact` proves termination with the expected
  result and `unique_slot` characterizes the answer independently.
- `Selected.logical` matches the index used by the logical `editChildren`.
  `Selected.existing` uses the forest's exact first keys and row separation
  to locate any existing row, assuming physical and logical fence lists agree.
- The recursive adapter now records the extracted search and the actual
  indexed child. Rebuilding uses the prefix and suffix around that same
  slot, including removals and two-link splits. `routed_descent` applies
  throughout a call path, including misses. `routed_existing` identifies
  the physical child at the logical row's slot at any depth.

Concrete Vec access, comparison and decoding are adapter contracts.
The point lookup and streaming range proofs below both use this result.

### Leaf search and positional edits

The B+ tree uses an extracted lower-bound search followed by an equality
test for get, insert and delete. For strictly increasing keys, the result
contract matches Rust's `slice::binary_search_by_key`. The proof covers
the implementation in this repository. Rust tests compare it with the
standard library and a linear rank calculation for all lengths from zero
through the maximum fanout, including queries at both u64 extremes.

- `partition` decomposes rows into smaller keys, an optional match and
  larger keys. `lower_bound` proves termination and safe usize arithmetic.
  `search_exact` returns the number of smaller keys in both cases. Equality
  is tested only in bounds, including for empty leaves and end gaps.
- `Run.get_iff` identifies the matching row. `inserted` and `deleted`
  prove that list insertion and removal at the returned index implement
  `editRows`. `EditAt.preserves` derives strict order and row membership.
  `duplicate` and `missing` show the corresponding logical edits fail.
- [Recursive.lean](lean/Recursive.lean) uses `EditAt` in the leaf callback,
  deriving the previous logical change premise. `routed_lookup` connects
  the final branch choice to the row in its corresponding decoded leaf.
  `missing_leaf` traces an unsuccessful delete to a gap at a reachable leaf
  under the local missing-return contract.

The comparison callbacks, correspondence of logical and physical rows,
and effects of Vec access and mutation remain contracts. Point reads use
`swap_remove` on a temporary decoded leaf only. Deletion uses ordered
removal. The leaf proof does not verify standard library internals.

### Point lookup

The Rust `BPlusTree::get` adapter passes its root to `point_get`. The
extracted function handles the empty tree, the minimum-key guard, the
entire descent loop, both search calls and error propagation. Its reader
owns each decoded page, so returning a value requires no clone.

- `selected_iff` uses `Routing.Selected.existing` to show that membership
  of a row with the queried ID in a branch is equivalent to membership in
  the selected child. This works in both directions, including gaps.
- `loop_correct` inducts on remaining tree depth and uses the extracted
  leaf search and `LeafSearch.Run.get_iff` at the terminal page.
  `get_correct` proves termination with a successful result under the
  readable layout contract. `get_iff` and `none_iff` characterize hits
  and misses for all keys, including the empty and below-minimum cases.
- `physical_layout` derives the recursive layout from physical decoding
  and local reader contracts. `first_key` proves the root fence matches the
  logical minimum. `candidate_get` applies the result to any confirmed or
  pending candidate in a maintained history, using its own published prefix.
- `read_error` separately proves that a failing read on the selected path
  returns the original error and reader state. It requires no readable
  layout for the failed page.

The value theorem assumes a fixed readable version, valid logical tree,
representable file length and faithful page callbacks. The local contracts
describe successful reads of validated frames, comparisons, indexing and
the value returned by removing a row from a temporary Vec. The proof does
not extract the OS, serializers, Vec internals or the outer CLI file-open
wrapper. Rust tests compare with a BTreeMap through splits and deletions
and check that a short read and a malformed fence remain distinct errors.

### Streaming range traversal

The production `BPlusTree::visit` passes its root and bounds to the Rust
kernel through a reader pinned to one version. Aeneas extracts the root
guard, the mutually recursive page and sibling visits, and the leaf loop.
The sibling step borrows its branch and advances one slot at a time, with
at most 16 entries per validated branch. The Rust callback remains streaming.
A ghost log records callback order in the proof.

- `leaf_correct` uses the verified leaf search. A hit and a gap both
  supply the inclusive lower bound. `rows_loop` stops at the first key
  greater than the upper bound or at the end of the leaf.
- `page_correct` uses `child_index_exact` and `seek_eq_partition` for
  the starting child. It inducts on tree depth and `children_correct`
  inducts on the remaining siblings. Together they produce precisely the
  concatenation specified by the original logical traversal.
- `visit_correct` equates newly emitted rows to `restrict` with
  `idBetween`. `range_spec` proves both directions of membership, strict
  order and distinct IDs. Empty roots and reversed intervals emit nothing.
  `predicate_scan` uses `range_pushdown` to show that applying a predicate
  after visiting its candidate interval preserves the complete ordered result.
- `candidate_visit` applies this to any maintained recovery candidate using
  its own published prefix. The local adapter contracts cover successful
  reads and callbacks, comparisons, lengths and indexed access. The proof
  assumes a valid tree and does not bound native stack consumption.
  `read_error`, `emit_error` and `child_error` check local propagation.
  A failed stream may already have emitted a prefix.

Rust tests compare 6,440 inclusive intervals before and after deletion with
a BTreeMap reference, and interrupt a callback after 29 successful emissions.

### Extracted recursive edits

The production insert and delete adapters in [bptree.rs](../src/bptree.rs)
call the same recursive [Rust kernel](../proof-kernel/src/lib.rs). Aeneas
translates `rewrite` as a partial fixpoint. The recursion itself is in the
kernel. A callback inspects one page, then either finishes a leaf or saves
the parent and selects one child. Another callback rebuilds one parent.

[Recursive.lean](lean/Recursive.lean) separates two results.

- `exact_eval` proves an equivalence between the extracted computation and
  the inductive `Eval` relation, including the returned state and Rust errors.
  `terminates` uses a decreasing rank. For the COW adapter this is the byte
  offset of the link. Valid child calls must preserve the adapter invariant
  and callbacks must return, possibly with an I/O error. An extraction
  failure is distinct from a Rust error.
- `rewrite_refines` derives the previous `Rewrite` relation for successful
  edits. This implication is one-way because that model permits arbitrary
  slots. `insert_change` and `delete_change` describe the outer result shapes.
  `commit_recursive` feeds the derived change to `commit_edit`, then the
  Origins proof and cross-update invariant. Initial insertion into an empty
  tree still uses `Change.create` without recursion.

The local contracts cover decoded rows, comparator and indexed access,
Vec edits, split output, write effects and root promotion. They have not
been proved for the concrete Rust adapters. The publication proof also
requires the physical tree, allocation and walk witnesses. It no longer
requires a recursive rewrite witness. The rank proof does not bound native
stack memory.

A deletion returning `Ok(None)` stops at every ancestor. Under read-only
descent and miss callbacks, `missing_unchanged` preserves the write log.
In contrast, `Ok(Some(None))` removes the last link and still rebuilds the
parent. An error returns the state at the failure, which may include partial
writes. Rust tests check these cases and the bottom-up root flag order.

## Stack and map operations

[Collections.lean](lean/Collections.lean) instantiates the outer loop with
the extracted `Frontier` implementation of `PageWalk`. The compiler-visible
state splits into a reader, stack and map. Only the reader can modify its
file position and last ID. It returns the frame bounds and optional children.
It has no access to the stack or map.

- `pop_empty` and `pop_cons` relate the last element of an Aeneas vector to
  the first pending link. `Step.visit` uses the extracted `queue_children`
  proof for every branch. The size invariant in `OuterLoop.lean` derives
  the capacity bound for each push from the unvisited page count.
- The map model uses Lean's `Std.TreeMap` with unsigned 64-bit keys.
  `lookup_insert` preserves lookups at other addresses. `insert_fresh`
  proves exact membership after insertion. `iteration_order` proves that
  iteration yields strictly increasing start addresses. This alone does
  not rule out overlapping frames.
- On an existing key, insertion returns the old value and replaces it in
  the temporary map. `Step.duplicate_stops` proves that the extracted loop
  immediately returns the duplicate error. The CLI discards that map.
- `Collections.total_exact` and `Collections.recovery` reuse the outer-loop
  proofs without requiring a caller-supplied stack or insertion contract.

The bridge trusts the correspondence between the Rust standard library and
the models for `Vec::pop` (last element and remaining prefix),
`BTreeMap::insert` (old lookup and updated map), construction and iteration.
It does not verify heap allocation, raw pointers or Rust's internal tree
balancing. The CLI tests exercise the actual wrappers for all fanouts,
map splits, repeated keys, extreme offsets and duplicate rejection.

## From bytes to traversal

[PageWrite.lean](lean/PageWrite.lean) connects the writer to the reader below.
The production Rust paths use the two extracted functions for envelope and
frame sequencing. The on-disk format is unchanged.

- `encoding_exact` allows any chunking of the accepted body bytes. The CRC
  covers only those bytes, excluding the magic and the trailer. `emit_exact`
  connects the size gate, reservation, little-endian length and payload to
  the physical frame model.
- `save_load` quantifies over successful recursive saves from any prior
  prefix. Children are written before their parent. Reopening at the returned
  link and published length recovers the first key and the entire logical
  tree, including branch keys and leaf rows, for any unpublished suffix.
- `placed_read` handles a selected offset and gives the exact next cursor.
  `reused_leaf` and `shared_branch` cover a replacement page with existing
  children stored before the new branch. Protecting other roots still requires
  the separate free-range condition for every recovery candidate.

The full-tree snapshot traversal and byte callbacks are Lean models. The proof assumes the
codec round trip, successful file operations with the modeled byte effects,
and matching CRC and integer conversions. It does not verify the concrete
serializers, crc32fast, OS durability or the full Rust
mutation path. Rust tests reopen a branch in each format and exercise short
writes and callback failures.

[PageRead.lean](lean/PageRead.lean) derives `Collections.Reads` for a reader
built from the extracted framing and checksum control flow. Reclaim and
compaction use the same frame end computed before allocation. The file
format has not changed.

- `end_exact` compares Rust checked addition to natural-number arithmetic.
  Both the four-byte header and the payload must fit within the published
  prefix. Zero-length and over-16-MiB payloads are rejected.
- `decode_exact` proves that, for every byte list with a representable
  length and every u64 offset, projecting the modeled Rust result to a page
  or rejection agrees with `Physical.readFrame`. Error messages and I/O
  failure modes are outside this equality. `checked_exact` connects the
  versioned envelope and four-byte checksum trailer to `Physical.uncheck`.
  The extracted checksum gate skips parsing after a mismatch and rejects a
  parser result with unconsumed bytes.
- `read_stored` starts with canonical frame bytes and a size bound. It
  recovers the original page and the exact end offset. `LayoutData.tree`
  constructs the earlier `Decoded` witnesses from these byte facts.
- `reads` derives the reader contract, including child links and the last
  accepted row ID. `traversal` instantiates the previous loop theorem with
  that reader. `recovery` carries its result through the first reuse of a
  reclaimed interval under the existing publication and restart assumptions.

The proof assumes a stable published byte prefix, exact seek/read operations
and sufficient memory. Lean models the little-endian conversion, envelope
slicing, checksum comparison, page validation and iteration over decoded
links and rows. The correspondence of these operations to the Rust adapters
is tested. The internals of Serde, JSON, MessagePack, Postcard, crc32fast and
the OS are outside extraction. A codec must round-trip canonical pages and
report success only after consuming the body. CRC32 is an error detector
and the proof makes no collision-freedom claim. Static tree assumptions
include ordered keys, fence keys, backward links, representable fields,
unique reachable offsets and globally ordered IDs. The overlap check and
durability assumptions remain in force.

## Policy composition

For WAL-backed ID records, the request space is
$Q = S \times T \times M \times R$.

| Axis | Domain |
| --- | --- |
| S | scan, ordered ID range, exact-text hash, automatic |
| T | no distribution estimate, arbitrary histogram, current exact counts |
| M | immediate, deferred, rebuild after each change |
| R | saved final index, rebuild on open, checkpoint index plus WAL suffix |

There are 108 requests. Several compile to the same plan. Statistics only affect automatic selection. The ordered path on ID records uses the sorted slice. The abstract range law also describes B+ tree traversal. This theorem does not add a WAL backend for arbitrary tree values.

For rows $L$, cache $C$, pending IDs $D$ and predicate $p$, the effective plan is admissible when the cache is reachable, hash execution implies $D=\varnothing$ and an equality conjunct exists, and exact statistics are suppressed while $D\ne\varnothing$. A valid initial state supplies ordered bounded IDs. The planner establishes these guards for every request. Even stale histogram estimates can only affect cost. A manual hash request that fails the guard scans instead. The model makes an unguarded hash miss observable, so correctness depends on proving eligibility.

The cache invariant equates membership with the source for every ID outside $D$. The write fold preserves primary state and cache reachability. Flushing repairs every pending ID before publication. A saved image represents the final rows, a WAL base image represents the checkpoint, and rebuilding requires no image. Interrupted publication may supply any image. Recovery validates it against the corresponding state or rebuilds.

Let $P(d)$ denote primary replay of the accepted contiguous frames in disk state $d$. The specification is
$A(q,d,p)=\operatorname{map}(L\mapsto\operatorname{restrict}(L,p),P(d))$,
where failure is represented by None, distinct from an empty successful result. For any two settings and disk states with equal primary outcome, the results agree, including order, values and multiplicity. This does not equate two different outcomes of an unacknowledged write.

- `compatible` and `published_image` establish eligibility and correctness before recovery-time repairs.
- `composition` compares maintained execution at the accepted commit boundary to a separately configured restart.
- `restart_spec` and `all_combinations` cover direct restart with arbitrary cache images, costs and primary failures.
- `torn_equivalent` proves invariance under an incomplete trailing frame.

The model assumes decoded frames, atomic publication of a valid primary checkpoint, stable text and exact relation validation. It abstracts costs, vector operations and file I/O. Rust integration tests exercise all maintenance and writer/reader recovery choices against full scans.

## Cross-backend recovery

For valid states $x,y$, `SameVersion x y` means equal allocation cursors and
$\forall r,\ r\in x.rows \iff r\in y.rows$. The row includes both ID and text.
The relation does not assume equal traversal order. Strictly ascending IDs
force the same head and, inductively, the same tail (`ordered_ext` and
`version_ext`). Consequently two IDs with identical text remain distinct.

`Reads p backend state out` relates a successful execution to its recovered
logical state. Its witnesses come from three separate paths.

| Witness | Recovery and observation |
| --- | --- |
| `snapshot_read` | A valid change produces a complete replacement. The private file can contain any prefix. Before publication the old file survives, an uncertain rename can leave either file, and directory sync selects the new file. The read applies the ID interval and the residual predicate. |
| `wal_read` | The accepted primary prefix selects the state. `Composition.restart_spec` supplies the actual result for arbitrary index images, estimates and configuration. |
| `cow_read` | `recover_maintained` selects the post-crash view at or above the confirmed floor. Its physical load tolerates an arbitrary trailing suffix. The logical witness determines the flattening depth and the selected manifest supplies the next ID. `candidate_layout` and `visit_correct` establish a successful extracted visit. |

`specification` proves validity and equality to the reference restriction.
For COW, determinism of the extracted visitor and cancellation of the
pre-existing callback log identify the actual emitted suffix. The proof
uses `predicate_scan` to apply the full predicate, including text and
reversed bounds. `all_backends` compares any two native reads.
`all_plans` lifts the result to independent compatible plans and reachable
secondary caches on those versions. This last statement concerns logical
plans. It does not add WAL-specific index files or CLI flags to other stores.

The snapshot model assumes complete-file codec round trips, atomic name
replacement and the stated sync semantics. The empty initial state models
a missing initial snapshot. WAL uses the decoded-frame assumptions above.
COW requires a maintained byte image, an allowed restart and the local
reader and callback contracts in `RangeVisit.Adapter`. Failed reads and
different surviving versions are outside this conditional equivalence.
The [CLI regression test](../tests/bptree.rs) recreates incomplete and
published writes from actual file bytes, including a split, deletion of
the highest ID and subsequent allocation. It does not simulate hardware
failure or prove filesystem behavior.

### Rust policy selection

[RecordStore](../src/record_store.rs) exposes the four policy axes on every backend.
`StoreOptions::validate` excludes WAL replay without a WAL. This leaves
4 × 3 × 3 × (2 + 3 + 2) = 252 requests. The hash eligibility check in
[optimizer.rs](../src/optimizer.rs) considers pending updates and equality
conjuncts. Saved images use the same relation validation after snapshot,
WAL or COW recovery. The [Rust matrix](../tests/record_store.rs) checks
the common API before and after reopen. These tests exercise the implementation
against the model's contracts.

The [production decision functions](../proof-kernel/src/planner.rs) used by
validation and planning are extracted via Charon and Aeneas.
[Planner.lean](lean/Planner.lean) proves the recovery compatibility gate,
ordered metadata check, statistics fallback, candidate count normalization,
hash eligibility and diagnostics. `auto_spec` covers all optional u64 costs,
including ties and missing paths. Forced hash falls back to a scan when
unavailable. Forced range assumes the ordered source provided by RecordStore.

`extracted_plan` equates the selected path with `Composition.plan`.
`Inputs` requires the scan count to equal the row count and the optional
range and hash costs to match the model. A clean equality lookup in RecordStore
must supply a hash cost even for an empty posting list. Model costs here
represent final Rust estimates, including saturation, lifted to natural numbers.
`dispatch_eq` interprets the selected path with the Lean executor.
For a successful native read and reachable index state, `after_restart`
shows that validation succeeds and execution agrees with the recovered result
if and only if the backend supports the requested recovery policy.

The proof assumes corresponding predicate, metadata and cache observations.
The following extension discharges the cost arithmetic assumptions for ordered sources.

### Cost and cardinality

[CostProof.lean](lean/CostProof.lean) uses the same functions as
[optimizer.rs](../src/optimizer.rs) and [statistics.rs](../src/statistics.rs).
For n rows, k range candidates and m posting entries, the model uses

- h = Nat.clog 2 n, including zero for n ≤ 1 (`seek_spec`).
- Streaming, buffered and slice costs h + k, h + 2k and 2h + k.
- Hash costs 1 + 2m for borrowed rows and 1 + (h + 2)m for owned IDs.

Work saturates at the u64 maximum. `upper_spec` handles reversed intervals
and the full 2⁶⁴-wide domain. `measured_inputs` derives the previous
`Inputs` contract, including hash availability. `measured_restart` combines
path equality with the recovery theorem.

`bucket_spec` counts the known endpoints and interpolates only the interior.
`scale_spec` proves ceiling division of a widened product and safe narrowing
when the denominator is positive and bounds at least one factor.
`accumulated` proves the sum fits the historical cardinality for valid
distinct-key buckets. `histogram_inputs` derives the candidate hint from
these samples, including empty summaries and rescaling to the live size.
Hit estimates do not affect path selection.

The Lean fold and orchestration compose extracted scalar routines.
The Rust iterator, frequency lookup,
exact partition ranks, metadata, predicate bounds and posting observations
remain adapter contracts. The general CostFormula interpreter, query execution
and filesystem I/O are outside this arithmetic proof.

### From ordered input to a query plan

[Histogram.lean](lean/Histogram.lean) instantiates the extracted
`HistogramStream` with a model of a fused ordered iterator and a bucket
sink. Ghost members record which rows contributed to each bucket.
`fill` and `drain` prove termination and the `Blocks` specification for
both production loops. Each bucket consumes the next ceil(n / 64) entries
or the shorter remaining suffix. Empty input emits nothing.
`partition` recovers the original sequence and the actual iterator length.
The declared length must agree with this length for the 64-bucket bound.

`analyze_to_plan` derives sample validity from strictly increasing u64 IDs,
checks extracted clipping, and supplies the historical total to
`histogram_inputs`. It proves path equality and the same conditional
recovery result as `measured_restart`. The historical iterator can differ
from the current rows. Live cardinality, predicate endpoints, posting
length, reachable cache and successful native read remain explicit inputs.

### Frequencies and Top-K

[Ranking.lean](lean/Ranking.lean) uses the same `Blocks` witness produced
by `analyze_to_plan`. For every emitted bucket, `bucket_top_k` composes
the extracted run counter and ranking operations with `Histogram.average`.

- `group_loop` returns strictly increasing keys with positive multiplicities.
  Expanding the table reproduces the sorted input. `occurrences` equates
  each count with its multiplicity in the original collection via permutation.
- `offer` models one cursor insertion and eviction. `trim` proves that
  keeping only K entries after each insertion preserves the final prefix.
  `top_k` proves the fold equals the prefix of a sorted permutation for any
  K, with ties broken by ascending key. The fold consumes inputs in Rust
  order through a reversed list and tail-first recursion.
- `summary` shows that subtracting retained mass and distinct count gives
  the sum and length of the discarded suffix. The histogram uses K = 16.
  Text frequency only affects reported hit estimates.

The earlier pointwise tally remains a reference specification. The new
implementation replaces the counting HashMap and selection partition with
sorted runs and bounded insertion. The next proof supplies the sorted permutation. Key comparison, iterator and Vec cursor adapters and the caller fold
are modeled in Lean, without extracting their
standard-library internals. [Tests](../tests/ranking.rs) compare against
a BTreeMap and full sorting. The histogram reference test also checks
the cutoff and discarded average.

### Stable sort

[Sorting.lean](lean/Sorting.lean) models the [Rust adapter](../src/sorting.rs)
as lists for the input Vec, remaining iterator slices and output buffer.
Charon and Aeneas extract the [recursive sort and merge loop](../proof-kernel/src/sorting.rs).

- `drain` uses the sum of the remaining lengths to prove termination.
  `extracted` proves the recursive split and merge agree with Lean's
  `List.mergeSort` for the exact input length, including zero and one.
- `permutation` and `multiplicity` preserve all entries for any fixed
  boolean comparator. `ordered` and `stable` require totality and transitivity.
  Filtering to any class of tied elements recovers their original sequence.
- `sort_counts` supplies both premises of the run counter. `top_prefix`
  equates bounded selection with a prefix of the extracted full sort under
  descending score and ascending key. `sort_bucket` composes these results
  with `Blocks` and the discarded-frequency average. The full ranking sort
  serves as a reference in the proof. Production keeps only K winners.

The adapter assumes Rust's length, split, iterator and buffer operations
implement their list semantics, and that comparison returns true for
Less or Equal. Allocation failure and stack exhaustion are outside the model.
[Tests](../tests/sorting.rs) compare short inputs against a stable reference
and exercise non-Clone values and the Top-K connection.

### Equivalence classes

[Grouping.lean](lean/Grouping.lean) interprets the extracted
`ranking.group_by` with the same stable sort and run counter used in Rust.
For a classifier f into linearly ordered keys, x and y are equivalent
exactly when f(x) = f(y). The original elements need no ordering.

- `pairs` verifies sorting, splitting aligned key and payload projections,
  and counting runs. `slice_spec` recovers the flat payload by concatenation.
- `classes` proves each slice equals a stable filter of the original input.
  Flattening yields a permutation, preserving the multiplicity of every
  element. `equivalence_classes` also proves nonempty classes, strictly
  increasing keys and membership in both directions for a given relation
  represented by the classifier.
- `frequencies` proves both payloads yield identical keys and counts.
  `histogram` connects the unit-payload Rust path to the earlier bucket,
  Top-K and discarded-average proof.

The adapters model key evaluation by a fixed function, Rust Ord by the
corresponding linear order, unzip by two list projections, and split_at
by take/drop. Rust iterator and allocation internals remain outside the
extraction. [Tests](../tests/group_by.rs) check stable class membership,
repeated values, non-Clone types, skipped slices and projection counts.

### Left fold and per-class aggregates

[Folding.lean](lean/Folding.lean) interprets the extracted
[production loop and reducers](../proof-kernel/src/folding.rs) over finite
lists. `run` proves termination and equality with List.foldl for a total,
pure step. `append` permits continuing a fold across contiguous chunks.
`perm` permits reordering when steps commute on every accumulator.

- `count`, `sum` and `overflow` model natural-number totals. The extracted
  result is absent exactly above u64::MAX. The public wrapper maps absence
  to FoldOverflow. Empty inputs give zero.
- `min_spec` and `max_spec` match the optional extrema of a linear order.
  `first_best` proves first-on-ties for a total transitive preference,
  including distinct records tied on a projection. Reversing preference
  gives the other extremum.
- `grouped`, `grouped_sum` and `grouped_extrema` connect the extracted
  group_by to stable filtering and folding. Counts match the stored
  multiplicities. A sum over all classes flattened together agrees with
  the original sum, including overflow. Individual sums can all fit even
  when the total overflows.
- `retained_sum` proves the checked sum in Histogram::emit always succeeds
  for a valid bucket and supplies the retained weight to the tail average.

Iterator adapters, closure behavior, group traversal and Rust comparison
are modeled by their list and function contracts. The Rust type Fn alone
does not guarantee purity. See [fold tests](../tests/folding.rs).

### Projection and composition

[Mapping.lean](lean/Mapping.lean) interprets the extracted [Rust adapters](../proof-kernel/src/mapping.rs)
using `Yields`, a finite sequence of successful pulls ending at the first
None. The list is a mathematical observation of the stream.

- `Yields.restrict` checks the actual Matching loop, including skipped
  elements. `Yields.map` produces one output per input in order.
  `collisions` counts all preimages of a value, preserving duplicates.
- `identity` and `compose` give the map laws. `pullback` moves a filter
  on outputs before a projection f by replacing its predicate q with q ∘ f.
- `pipeline_spec` and `fused` identify the extracted restrict, map and fold
  pipeline with filter followed by List.map and List.foldl, or a single
  conditional fold. `checked_sum` and `count` include overflow behavior.
- `query` uses Composition.query_correct for a valid state and reachable
  cache. `recovered` relates post-processing of a successful native read
  to the same pipeline over the recovered state. `decorate` checks the
  grouping projection. `retained` connects mapped posting frequencies
  to the existing checked histogram total.

The Rust wrapper forwards Iterator::next to the kernel source. The model
assumes faithful iteration, pure total predicates, projections and steps,
and represents each borrowed address-value pair by its logical entry.
The Fn and FnMut bounds do not enforce purity. The proof does not verify
arbitrary closure bodies or physical I/O. [Rust tests](../tests/mapping.rs)
also exercise early stopping and actual search strategies.

### Relational inner join

[Joining.lean](lean/Joining.lean) combines the extracted [Cartesian source](../proof-kernel/src/joining.rs)
with the predicate loop from Mapping. The relation may compare different
types and need not be equality. The mathematical result filters a Cartesian
product of occurrences in left-major order.

- `row` and `cartesian` verify each right suffix and restart, including
  either empty input. `exact_join` proves both directions of membership
  and the product of the input multiplicities for each accepted value pair.
- `both` permits independently restricted inputs. `aggregate_spec` and
  `nested_fold` equate the streamed projection and reduction with an
  ordered nested fold, without commutativity assumptions.
- `optimized` permits a different search configuration on each side.
  `recovered_inputs` assumes two successful native reads and compares with
  their respective logical versions. It gives no cross-store atomicity.

The [adapter](../src/joining.rs) models the buffered right iterator by
an immutable sequence and its unread suffix. Cloning must preserve values,
and restart must restore the same sequence. The proof uses finite inputs
and pure total predicates and functions. Vec storage, allocation and the
iterator wrappers remain adapter contracts. [Tests](../tests/joining.rs)
cover all 16 relations on binary values for both inputs of length zero
through four, as well as lazy buffering and order-sensitive aggregation.

### Join strategy equivalence

`selection` checks the extracted Rust chooser against the policy for every request and flag combination. `compatible` proves that success resolves to a permitted physical strategy. For valid equality projections and truthful ordering evidence, `equivalent` gives exact list equality with `Joining.pairs`. Consequently `count_pairs` preserves bag multiplicity and `pipeline` preserves even order-sensitive map/fold results.

The index model folds stable postings from the same right input. Hash lookup permits arbitrary collisions and checks keys. The merge cursor skips only smaller keys and keeps the equal run available to subsequent left rows. The Rust containers, flag computation, position dereferences and cached range endpoints are covered by differential tests in `tests/join_strategies.rs`. These implementation details are outside the extracted chooser proof.

### Costed joins

`minimum` proves the extracted Rust `joining.cheapest` returns an offered path with no greater work than any other offered path, including ties and saturated scores. `eligible` uses live hash, ordering and index flags to mask unavailable paths. `correct` connects this result to `JoinPlanning.equivalent`. On fixed inputs with valid ordering evidence, `stale_statistics` allows the entire score vector to change independently while preserving the ordered output.

The proof abstracts the estimates as unrestricted u64 values. Sampling, the Rust adapter that supplies availability flags and costs, physical containers and elapsed performance remain outside this theorem. The short-input differential tests check exact frequency products, eligibility and tie order, and an obsolete histogram switches the selected path while preserving 13 occurrences.

### Left-deep join ordering

Each input occurrence carries a shared key and its position in its own table. The first row binds the key. `binary_step` uses the costed binary result theorem to show that expanding an intermediate and completing its suffix agrees with recursive enumeration. `exchange` swaps independent iterations up to list permutation. `invariant` handles adjacent swaps of distinct table slots, then arbitrary permutations. `same_result` sorts by the position vector in declaration order and proves list equality including multiplicities.

This proof covers any valid order, regardless of statistics. Rust subset DP, plan reconstruction, capability checks, and the concrete tuple sorter are tested separately. The four-table differential test checks all 24 orders against a Cartesian filter and compares the optimizer with exhaustive cost minimization.

### Graph joins

The graph model labels each pair of distinct slots with the conjunction of its edge predicates, taking missing conditions as true. A row is an assignment of original occurrence positions, zero outside the subtree. At each branch the model combines the child product and checks conditions in both directions across the cut. `composite` characterizes equality of projected key vectors, and `unique_pair` proves that combining disjoint child assignments is injective. `complete` proves membership exactly when every position is in bounds and every internal condition holds. `same_ordered_output` compares canonical position lists for any legal trees over the same leaves.

The Rust dictionary encoding, cut construction, optimizer and physical execution are outside that model. Tests compare 120 ordered four-leaf trees against a Cartesian oracle with a cycle, parallel conditions and a disconnected table. They also check the minimum estimated cost and a case favoring a balanced tree.

### Logical expression equivalence

The model represents validated rows as column functions and projections as source indices paired with scalar functions. `left_filter` and `right_filter` track concatenation offsets. `push_correct`, `fuse_correct` and `optimize_correct` preserve lists, including repeated occurrences. The fold case accepts any fixed partition function and any pure left-fold step. Global aggregation uses a singleton partition. Separate lemmas cover combined filters and wrapping affine composition on 64-bit patterns.

`costed_correct` instantiates the binary backend with the existing costed join proof for arbitrary estimates. `graph_context` lifts equivalent legal trees of a given graph into an enclosing expression. Rust plan construction, conversion of nested column offsets into graph edges, scalar representation and the concrete executor are outside the extraction boundary. Differential tests compare reference and optimized execution, including overflow, emptiness and grouped folds.

### Typed relational algebra

`Plan A` indexes a query by the type of one output occurrence. A map can change that type, a join produces a pair, grouping produces a key and a stable list, and a left fold can return an unrelated accumulator type. `Key` carries decidable equality or a linear order with an optional hash and arbitrary scores. `physical_correct` uses the extracted cost selector and the live sortedness condition for ordered keys.

`fusion` quantifies over every consumer and initial value. Combining restrictions and mappings with their consumer preserves the left fold without requiring an associative operation. `optimized_eq` instantiates that theorem with list materialization. The denotation assumes pure total functions and immutable input sequences. Rust trait dispatch, allocation, cloning, callback effects and concrete container implementations are outside the theorem. Rust tests include an integer-frontend differential check, non-Clone records and compile-fail examples for invalid key types.

### Law-directed optimization

`checked` derives map laws from exhaustive finite image sizes and sorted table values. `compose` combines evidence. Given sound source properties, `start` uses the typed plan theorem, and each `Certified` constructor retains both sound facts and equality of ordered lists. Stable distinct keeps the first occurrence. `coverage_correct` requires full image coverage. `plan_reduce_correct` permits ordered block reduction for monoids and alternating lanes only with commutativity. The String and UInt64 instances discharge the concrete reduction laws.

These are semantic proofs. The correspondence between Rust sources and the assumed input facts, table construction, type dispatch, and library containers is tested separately. A false property flag carries no negative evidence.

### Monoid homomorphisms

`Homomorphism m n` requires identity and combination preservation. `accumulator` carries the mapped initial value through a left fold. `interchange` specializes to the identities. `any_schedule` accounts for the optimized reduction on either side, and `optimized_eq` composes with the typed consumer theorem for arbitrary cost estimates. `compose` requires matching middle operations. The examples cover wrapping multiplication by a constant, UTF-8 byte length and a counterexample for the wrong monoid.

Rust uses sealed witnesses, operation type IDs and a local cost comparison. The semantic theorem quantifies over both schedules, without modeling the Rust type checks, buffers or cost arithmetic. Tests exercise both written orders, composition, Unicode, overflow, empty inputs, saturated estimates and rejected rewrites.

### Incremental computation

`splice` uses homomorphic combination and cancellation in the target UInt64 sum. It needs no inverse or commutativity on the source. `edit_ok` obtains the removed occurrence from the current suffix. `history` inducts over edits including rejected changes. `incremental_eq` compares the cached total with a full mapped fold and `agrees_with_optimizer` covers either map/fold order.

The model represents a successful keyed operation as an edit at its traversal position. Key lookup, allocation, concrete Rust collection mutation and failure atomicity are adapter obligations. Rust tests compare repeated edits against full recomputation and count mapping calls. The proof covers in-memory states, with no disk or process-failure assumptions.

### Aggregation tree

`Models` connects every internal size and cached aggregate to the corresponding list of occurrences. `build_ok` handles initial midpoint construction. `rotations` allows either single or double rotation or no rotation, independently of the height heuristic. `route` and `edit_ok` connect positional updates to a separate list implementation. Invalid edits are modeled by an unchanged list. `rebuilt_eq` compares the root after any finite history with full optimized reduction. Minimum and maximum use optional values, and concatenation uses the ordered string monoid.

The model proves result preservation for any rotation decision. It does not certify the AVL height bound, allocation, sharing, or the concrete Rust rope. Rust tests check balance and size at every node, count recombinations, compare against flat sequences, and retain snapshots across edits.

### Aggregate planning

`edit_rows` and `history_rows` align positional edits in the incremental and tree models.
`all_three` instantiates the delta law for homomorphisms into wrapping sum.
`automatic` and `replanning` establish equality with ordered reduction for arbitrary
scores and successive windows, including fixed-size filtering. `minimum` checks
selection among eligible scores. Scores are inputs to the proof. Rust estimates
saturating work units for n entries, r reads, u updates and s shifting edits.
With e = u + s floor(n/2), Full costs e + r max(n,1), Delta n + e + 2u + r,
and Tree 2n + u (1 + seek_cost(n)) + r. These estimates omit payload sizes and
migration overhead. The proof covers the mathematical strategies. Rust cost
arithmetic, physical state migration and error handling are tested separately.

### Adaptive aggregation

For live views, replace the startup terms above by zero for the incumbent
and by n plus destination startup for challengers. Pass final saturated
scores into Lean as natural numbers. `review_safe` proves eligibility and
strict savings on every switch. `adaptive_eq` proves equality of all sampled
answers by induction, including intermediate reads without a review and
arbitrary sequences of decisions with two-window confirmation. Samples
contain committed edits and assume ordered snapshots at migration. Rust
counter collection, score arithmetic and physical migration are outside
the proof. See `tests/aggregate_plan.rs` for differential and boundary tests.

### Shared adaptive controller

`Adaptive.safe` checks the incumbent against the current request, even when a
previous vote is pending. `trace_eq` proves equality to the ordered list of
reference answers for arbitrary successful requests. The constructors use
aggregate replay, search through reachable postings (including dirty fallback),
a local index edit under any policy with optional flush, and eligible equality
joins with the current order witness. Each request supplies its logical snapshot.
The theorem abstracts observation and prediction as arbitrary eligible choices.
It does not verify Rust cost arithmetic, physical migration, allocation failures
or the continuity of external snapshots. See `tests/adaptive.rs`.

### Cost objectives

In [Adaptive.lean](lean/Adaptive.lean), `least` proves minimum score over a
nonempty candidate list. `rescore` folds only over eligible paths and retains
the incumbent on equal scores when offered. `objectives_equal` compares two
arbitrary sequences of scoring functions, starting from possibly different
controllers, on the same logical requests. Each step may reset a pending
vote. Scores may already include saturation or stale estimates. Correctness
uses the domain contracts above, independent of the accuracy of resource
predictions. The theorem does not verify Rust arithmetic, memory accounting
or actual response times. See `tests/objective.rs` for implementation checks.

### Pareto and constrained selection

[Adaptive.lean](lean/Adaptive.lean) defines strict five-axis dominance and
accepts arbitrary budget predicates. `frontier_exists` uses descent on the
sum of resource values to prove nonemptiness exactly when some eligible
candidate meets the budget. `constrained_safe` puts the installed path on
the frontier, including when the controller delays a change.
`constraints_equal` compares two successful traces on the same decisions
under arbitrary changing objectives and budgets. An infeasible step yields
no answer, not a fabricated reference result. The model abstracts tie order,
resource estimates and installation, and does not prove actual resource bounds.
See `tests/objective.rs` for Rust boundary and failure tests.

### Optimizer composition

[Optimization.lean](lean/Optimization.lean) proves `same_filter` for the old
any-dominator rejection and the new empty restricted stream. `frontier_iff`
links membership to the previous constrained decision model. `composed`
uses `Mapping.pipeline_spec` for the extracted restrict/map/fold kernel and
proves equality of the scored winner and incumbent membership with the
legacy list model, including empty input. `legacy_prefer` connects nonempty
inputs to the previous adaptive tie rule. Scores are arbitrary natural numbers
including already saturated scores. The Rust adapters, iterator short-circuiting
and resource arithmetic are not extracted here. `tests/optimization.rs`
compares the actual controller against the former filter and minimum logic.

### Local rewrite rules

[Rewrite.lean](lean/Rewrite.lean) proves `restrictions` for arbitrary finite
chains and `pipeline` for the extracted restriction, projection and fold
operators. `reorder` holds for either order of total Boolean tests, regardless
of hint accuracy. `optimizer` specializes fusion to the Pareto pipeline and
exchanges independent disk and latency tests. Equality covers the complete
accumulator, including the scored winner and incumbent flag. The proof
assumes deterministic total functions and abstracts the cost arithmetic.
It does not extract the Rust typed planner or prove a speedup. See
`tests/rewrite.rs` and `tests/optimization.rs` for differential checks.

### Equality saturation

[EGraph.lean](lean/EGraph.lean) interprets a row class as a set of predicate
occurrences. `edge_mask` proves the class invariant for seed edges, exchange
and concatenation. `rows_eq` covers arbitrary reuse of child representatives.
`interchangeable` compares expressions from the same root across different
enabled rule sets, including fused and separate folds. `optimal` proves
minimum score among the supplied feasible expressions for any scoring function.
Predicates, projection and reducer are total and pure. The proof does not
establish extraction of Rust graph construction, completeness of enumeration,
or accuracy of cost estimates. [Rust tests](../tests/egraph.rs) check all
eight rule subsets on three filters, barriers, custom costs and limits.

### Relational equality saturation

[Relational.lean](lean/Relational.lean) proves legal tree swaps and rotations
preserve the slot mask. The JoinGraph result then gives identical ordered
occurrence tuples under a common edge relation and decoder. `pointwise` and
`group_fold` relate a functional keyed accumulator to stable classes over
a common ascending key enumeration. Missing keys remain distinct from zero.
`projected` and `key_push` handle projection and group-key restriction.
`Same` closes these equations and LogicalPlan rules under parent substitution
and transitivity. `interchangeable` proves pairwise equality and `extracted`
uses the shared minimum theorem conditional on candidate derivations.
The model assumes the graph encoding and decoder, key enumeration and valid
columns. It does not extract Rust graph generation, prove exhaustive enumeration
or certify cost estimates. See [relational tests](../tests/relational.rs).

### Typed equality saturation

[TypedGraph.lean](lean/TypedGraph.lean) derives the map guards from input
facts and function laws. `group_facts` assumes lexicographic tuple order.
`groups_eq` and `commute` model ordered buckets and per-left-occurrence
probing. `Alternative` closes typed rule applications under substitution in
arbitrary deterministic contexts and transitivity. `interchangeable`
compares two derivations at the same output type. `extracted` reuses
minimum feasible selection, assuming every supplied candidate has a valid
derivation. The Rust builder, type ID checks, action interpreter and cost
arithmetic are not extracted. Tests in [typed_graph.rs](../tests/typed_graph.rs)
execute all representatives of small graphs and check negative capability cases.

In the same module, `Depends` is constancy on projection fibers.
`factor` validates structural callbacks. `deriveChain` constructs a
middle-only relation from the fiber condition, including empty inputs.
`pushL`, `pushR` and `reassoc` establish ordered list equality for
arbitrary pure relations. The corresponding constructors participate
in `sound` and
`interchangeable`. These rules cover direct inner joins and a three-input
chain, without inferring dependencies from arbitrary Rust code.

The `Attributes` namespace in TypedGraph models uniform rows as Nat-indexed
functions extended arbitrarily beyond their width. `Supported` limits reads
to a Finset. `compose` uses indexed union, `shifted` translates right-side
indices, and `left` / `right` justify the join guards. Map substitution,
filter exchange and both join edges extend `Alternative`. Induction via
`sound` covers finite compositions under contexts, preserving ordered lists.
Schema checks, preorder offsets, callback execution and cost estimates remain
Rust-side obligations tested in typed_graph.rs.

In TypedGraph, `Functional.Closure` records any finite sequence of sound
FD applications. `Functional.unique` transfers occurrence uniqueness from
a known key read within that closure to a projection that reflects equality
on the seed columns. `deriveKeys` licenses distinct elimination and sorted
singleton groups. `deriveLookup` combines this certificate with coverage
and finite left-only support. Both feed `Alternative` and `interchangeable`.
Theorems assume verified input facts, correct column projections and lawful
ordering. Rust's snapshot validators, fixed-point loop and action dispatch
are tested separately, not extracted into Lean.

TypedGraph.Constraint proves inclusion reflexivity, transitivity and
projection, backward interval propagation, intersection, singleton FDs
and key determination. Included has exactly the coverage proposition of
deriveLookup. deriveConstantKey combines inherited bounds, FD closure and
a key to license distinct and grouping rewrites. The skipRange, emptyRange
and invertedRange constructors extend Alternative and its soundness proof.
These are semantic inference rules under validated facts. Catalog validation,
worklist traversal, fixed-point termination and Rust execution are not
mechanically extracted.

TypedGraph.Propagation uses original-row witnesses to transport pairwise
facts (including FDs), inclusion and bounds separately from occurrence keys.
It proves restriction and computed projection rules, composite keys on
filtered products, join bound transfer, ordered grouped keys, and singleton
fold outputs. prune composes inclusion with left witnesses. recursiveGroup
and recursiveFold lift child alternatives through aggregation and distinct.
These proofs are semantic and assume lawful keys, total functions and correct
witnesses. They do not extract the Rust attribute-ID allocator, metadata
storage, traversal or candidate scripts.

### Abstract interpretation

[AbstractInterpretation.lean](lean/AbstractInterpretation.lean) defines a
domain by concretization, precision by implication and a transfer by a
concrete operator, abstract operator and soundness witness. thenDo, pair
and combine preserve soundness. The cardinality powerset has meet and join
laws, monotone transfers and list semantics for filter, map, join, groups,
distinct and fold. combinedGroup combines key and size reasoning.
optimized transports inferred facts across typed alternatives; skipGroups,
skipDistinct and skipEmpty justify cardinality guards. This model uses
logical size predicates. It does not extract the Rust masks, hidden column
identifiers, catalog checks or scripts. Rust tests enumerate all eight masks
and compare composed analysis with Flow on a join and grouped projection.

### Reduced product

[ReducedProduct.lean](lean/ReducedProduct.lean) interprets the six components
on a shared ordered witness list. mustLattice covers reverse inclusion for
keys, FDs, ordered inclusions and support certificates. intervals and
endpoints justify hull and intersection. meetExact and joinSound connect
component operations to concretization. `preserves` (in namespace
Reduced) proves equivalence for finite reduction traces.
Support, inclusion, constant closure, key and cardinality rules license
these steps. reducedGroup and skipProjectedDistinct justify rewrites,
and optimize transports the reduced facts through typed alternatives.
The proof assumes valid input facts and matching attribute IDs. It does
not extract Rust's fixed-point loops or establish completeness of the
rule set. Tests check lattice identities, reduction idempotence and
order-independent propagation across repeated equijoin positions.

### Recursive evaluation and fixed points

[FixedPoint.lean](lean/FixedPoint.lean) defines structurally terminating
ascending and narrowing phases. checked proves the post-fixpoint test for
all budgets, including fallback. invariant covers every finite unfolding
given sound coverage and transfer. widenSound and narrowSound use reduced
product traces. vertexWidenStable proves stabilization of single-vertex
widening after an escaping successor, independently of the iteration budget.
The concrete finite-set saturation decreases the count of unseen vertices;
exactSet proves membership iff reachable. resultSound connects this set
to the interval solver. optimizedReach and disjointReach build typed
alternatives for ordered distinct and range elimination. Rust uses a stack
and BTreeSet; the semantic model does not extract these containers, callback
termination or machine instructions. Tests enumerate all three-vertex
directed graphs under two widening schedules.

### Least fixed point

[LeastFixedPoint.lean](lean/LeastFixedPoint.lean) models μ on a finite
universe with positive typed rule combinators. The termination measure
is the number of unseen domain elements. loopCorrect proves closure,
support by the defining equation, and containment in every pre-fixed
point. outstanding accounts for all consequences of older frontiers.
derived and extractedRule use the compositional additivity guard for
ordered full/delta equivalence under any deterministic parent. reachable
identifies indexed expansion with the earlier finite saturation model.
Rust tests include a nonlinear path join, out-of-domain feedback and
all directed three-vertex graphs. The proof models finite sets and total
functions. It does not extract Rust callbacks, containers or action dispatch.

### Greatest fixed point

[GreatestFixedPoint.lean](lean/GreatestFixedPoint.lean) uses strict cardinality
decrease for descending iteration. correct proves fixedness and containment
of every post-fixed set. duality identifies ν with the relative complement
of μ of the dual, using the existing leastness proof. nuLimit and muSeed
validate nested positive rule composition. optimized and extracted preserve
the ordered result under deterministic parents. cycleMembers proves the
positive-length diagonal criterion via a nested pair μ. largestSafe
characterizes the maximal successor-closed safe subset relative to U.
The model assumes lawful ordering and pure terminating callbacks, and
does not extract Rust's containers, action interpreter or cost arithmetic.
Rust tests cross-check all three-vertex directed graphs against independent
transitive closure, including safe sinks, tails and loops.

### Modal μ-calculus

[Modal.lean](lean/Modal.lean) interprets a closed finite predecessor relation.
`existsSem` and `forallSem` justify the inverse image and its relative dual.
`efSem` and `agSem` characterize finite paths. `afSem` uses inductive eventuality
(now, or enabled with every successor eventually successful). `fairSem` uses
an infinite sequence of finite blocks, each ending with an edge from an accepting
state. `efOptimized` proves delta equivalence and `agOptimized` and `fairOptimized`
prove dual equivalence. AF retains its single full-iteration plan because □
is not additive. Finset equality preserves the ordered output. This models
the operators, assuming correct Rust predecessor indexing and set primitives.

### Computation tree logic

[CTL.lean](lean/CTL.lean) proves `correct` by structural induction on formulas.
`somePath` gives a finite guarded prefix for EU. `allPaths` equates inductive
AU with strong until on every maximal path. `afUntil` connects AF to AU.
`egSem` allows a finite maximal witness. Terminal repetition only encodes
maximal paths as streams for EG and AU, never adding edges for EX or AX.
Rust rejects invalid atoms, so the model's intersection at leaves is the
identity on accepted inputs. The proof concerns mathematical sets and
translations, assuming the Rust set operations and predecessor index.

### CTL over COW recovery

[CowCTL.lean](lean/CowCTL.lean) constructs a finite graph for each publication
window after an arbitrary `Maintained` history. `canAdvance` and `canCrash`
give the phase and crash edges. `covers` includes every process and power
restart allowed by `Restart`. Candidates may include multiple pending roots.
`safe` combines `recover_after_run` and `recover_maintained` to obtain a
valid logical tree, the acknowledged floor, and matching decoded contents
for every appended suffix. `reuseCut` also handles a partial frame in a
proven free extent. `verified` checks AG at every node. `initialCheck`
uses CTL.correct to transfer the result to CTL semantics.

The graph abstracts allocation and pre-publication writes as preserving
the durable roots. It assumes the existing placement, write, atomic rename
and sync contracts. The proof is parametric in one update after any valid
history. The executable example uses relative generation numbers and a
durability flag derived from phase. Its graph construction and the actual
filesystem are not formally extracted. Re-crash is allowed indefinitely.

### One recovery property for three protocols

[RecoveryCTL.lean](lean/RecoveryCTL.lean) defines a finite `Protocol` with
publication cuts, normal transitions, restart outcomes and a predicate on
whole versions. `coverage` characterizes crash-to-recovery edges exactly.
`Sound` requires a nonempty set of outcomes and safety of **every** outcome.
`verified` proves the same AG formula at all nodes via CTL.correct, and
`allStrategies` instantiates it independently for each backend.

- Snapshot uses Persistence.snapshot_read with an arbitrary private byte
  prefix, atomic rename and a directory confirmation barrier.
- WAL starts at a valid checkpoint and an arbitrary consecutive accepted
  history. One more change may be absent, torn or complete before confirmation.
  Wal.decoded covers all index policies, including a checkpoint retaining
  the entire old log or trimming it. Complete corrupt frames, sequence gaps
  and arbitrary non-prefix damage are outside the successful replay model.
- COW uses CowCTL.safe and cowCoverage for each permitted restart after a
  maintained history, including earlier pending generations.

These are per-publication proofs under the existing storage contracts.
They allow infinite re-crashes and do not guarantee a recovery deadline.
The finite Rust tests sample disk images and compare rows plus the next ID.
Neither real filesystem durability nor Rust graph construction is extracted.

### Repeated CTL recovery

[RepeatedRecoveryCTL.lean](lean/RepeatedRecoveryCTL.lean) links the finite
protocol graphs with explicit update edges. The new graph can be infinite.
AG ranges over every finite reachable prefix, EX over one actual successor.
Each point also satisfies the previous finite CTL formula via CTL.spec.

- `preserves` proves the local lower bound cannot decrease on an internal
  or handoff edge. Equal version numbers require equal whole payloads.
- `Trace` starts with a trusted base. Only entering a running confirmation
  phase updates its acknowledgement. `invariant` and `ackMono` show by
  induction that the bound covers the last acknowledgement and that
  acknowledgements never regress. A recovered pending version can be newer.
- `restartSafe` constructs a recovery successor and checks every candidate.
  `allStrategies` gives AG at every reachable point for each backend.
  `stream` applies this at every index of any legal infinite execution.
- Each `continueAfter` constructs the next window given a legal operation.
  Snapshot uses the selected whole state and a ghost publication counter.
  WAL uses the replayed state and sequence, allowing a normalized checkpoint
  or an equivalent accepted log. COW retains the exact history, pending
  roots, backing image and codec, with new placement and write witnesses.

The strategy stays fixed within each trace. The models inherit the single
window storage assumptions. Recovery is one abstract edge. The proof does
not assert eventual success under perpetual crashes or extract filesystem
behavior from Rust.

### Cross-backend migration

[MigrationCTL.lean](lean/MigrationCTL.lean) instantiates the repeated engine
with a publication window over two immutable backend images. Updates are
abstract successful changes within a backend. Migration requires a different
backend and preserves the complete logical state. The model uses snapshot
codec round trips, a bounded WAL replay or a fresh checkpoint with an isolated
empty log, and COW reads backed by WrittenTree.spec or CowCTL.safe.
Persistence.version_ext converts equality of membership and next ID to
whole-state equality. Backend-local counters never order logical revisions.

- `selectorCoverage` matches the crash edges to both possible atomic name
  outcomes. `diskRecovery` covers arbitrary private contents during copying
  and an absent source after cleanup. `bothSurvive` proves both candidates
  decode identically during a migration switch.
- `retry` and `continueFromCleanup` pin the exact selected store and revision.
  `anyRoute` constructs completed moves for every adjacent pair of different
  backends, given a representable tree and a round-tripping snapshot codec.
- `arbitraryMigrations` and `infinite` give the shared AG/EX condition after
  every finite prefix and at every index of an infinite legal run.

The proof assumes serialized writers, separate staging locations, validated
images, durable destination files before atomic selector replacement, and
directory sync before cleanup. A failed barrier may crash at the preceding
cut. Pinning a survivor is an abstract durable handoff. The model does not
implement Rust migration, prove filesystem primitives, model concurrent
writes to the source, or promise completion under endless crashes.

### Rust migration checks

[RecordStore migration](../src/record_store/migration.rs) uses an exclusive
managed root with private image directories. The checked selector records
an installation epoch, backend, image name, codec and initial cursor. The
epoch counts installations, not logical writes. The proof's logical revision
is ghost state. Full rows and next ID are compared on read-back before
switching. The selector is pinned by syncing its directory on reopen.

Run `cargo test --lib record_store::migration` on Unix. The tests interrupt
subprocesses in all six directions and feed the observed rows and cursor
to RecoveryGraph. They simulate a partial private image, reject mismatched
data, interrupt a COW frame write, and simulate either surviving selector
after an unconfirmed rename. A post-rename sync error blocks the session.
Further interruptions cover restart before and after pinning. The tests
exercise process termination and constructed disk images. They do not
simulate real hardware power loss or prove Rust-to-Lean refinement.

### Extracted migration driver and validation

[The managed store](../src/record_store/migration.rs) calls
[migration::run and migration::matches](../proof-kernel/src/migration.rs).
Charon and Aeneas generate the definitions imported by
[MigrationBridge.lean](lean/MigrationBridge.lean). Run
`sh verification/regenerate.sh --check` to compare both generated files.

| Successful command | Model phase | Possible selector |
| --- | --- | --- |
| None | pinned | source |
| Copy | copying | source |
| Verify | validated | source |
| Sync | synced | source |
| Publish | switching | source or target |
| Confirm | activated | target |
| Cleanup | cleanup | target |

- `verify` proves exact equality of the two ordered record streams and
  allocation cursors, including exhaustion on both sides. The scan adapter
  models the slice iterator, unsigned IDs and exact string equality.
- `driver` equals a list interpreter for arbitrary Aeneas effects.
  `recorded` and `erase` relate the uninstrumented result and state to the
  completed command prefix for total callbacks. `witness` realizes every
  prefix length. Failure before publication aborts, a failed confirmation
  is uncertain, and cleanup failure leaves the installation committed.
- `transfer` composes validation, error handling, `diskRefinement` and
  MigrationCTL.diskRecovery. A rejected comparison stops before publication.
  For a matching target each prefix preserves the repeated AG/EX condition
  from any legal starting trace, including after previous migrations.

The adapter must supply the actual source and decoded target streams,
gate Verify on the extracted comparison, and implement the six disk effects.
Copying may leave arbitrary private contents. Before selector publication
the private store is unreachable. The abstract validated image describes
the intended data, with durability required before publication. Interruption
inside rename is represented by the adjacent cuts. The proof assumes
atomic replacement, a working directory barrier, private image isolation,
and exclusive access. It does not extract std::fs, serialization, Drop,
unwinding, locking, or the session's error-to-API translation. The selector
epoch counts installations. Logical revisions remain proof-only.

### Filesystem refinement of migration

[filesystem.rs](../proof-kernel/src/filesystem.rs) implements the six effects
using twelve operations. [FileSystem.lean](lean/FileSystem.lean) checks the
extracted adapter against short-circuit sequencing for arbitrary handlers
(`adapter`) and the cleanup guard against its Boolean specification (`retire`).

The model separates live data from durable data and file contents from
directory entries. Primary files form one image. An unsynced write can leave
any fragment, including no file. Each pending name can independently survive
or revert. Verification observes live data and establishes no durability.
The root barrier pins the selector before any old image can be removed.
An interrupted deletion may leave unreachable files.

`observed` runs the extracted driver and adapter with a handler that stops
after k completed operations (0 through 12). This models crash prefixes,
not the return of a crashed process. `complete` derives the selected image
for arbitrary loss choices. `refines` compares the selector and decoded
version, ignoring unreachable bytes. `rustRecovery` connects each prefix
to the repeated CTL guarantee and a restart trace at or above the last
confirmed revision. A failed root sync gives an uncertain outcome.
Cleanup errors after that barrier cannot undo the installation.

The model starts with a durable source and uses the matching target from
the migration window. It assumes correct encoding, isolated fresh paths,
atomic same-directory replacement, successful sync semantics and no
damage to previously durable unrelated data. Failed private writes are
unreachable. A failed barrier is not retried within the move. The Rust
dispatch to std::fs, individual backend writes and OS behavior remain
outside extraction. Process interruption tests do not simulate power loss.

### Byte writes and private selector recovery

[The extracted loop](../proof-kernel/src/writing.rs) runs below the
[streaming snapshot buffer](../src/byte_writer.rs), including the temporary
migration selector. [ByteWrite.lean](lean/ByteWrite.lean) proves the following.

- `exactWrite` inducts over a finite script of device results. A positive
  count consumes exactly the reported prefix. Interrupted retries the same
  slice. Zero, oversized counts and errors stop the loop. Exhausting a
  script with bytes pending models failure. This gives exact concatenation
  on success and a prefix on failure, for any previous output.
- `blocks` composes that loop across arbitrary buffer boundaries. Even a
  complete prefix equal to the input cannot establish success if flush fails.
- `byteRecovery` connects the stream to WriteTemp and the extracted driver.
  Failure stops at cut 5. Success permits cuts 6 through 12. Before SyncTemp
  the private inode can recover as any fragment, including an absent file.
  After SyncTemp the decoder sees the complete payload. The selector and
  version observations refine the existing repeated CTL recovery theorem.

The event contract describes bytes accepted by a sequential writer, not
their persistence. A device must report successful counts accurately and
Interrupted must consume no bytes. Infinite interruptions have no liveness
guarantee. The block partition, flush result, error translation, selector
codec round trip and OS sync/rename semantics remain interface assumptions.
This first refinement targets the selector. Ordinary updates
are covered separately below. Tests stop a child after one selector byte
or inject an error on the next write in all six migration directions.

### Strategy writes and repeated recovery

[StrategyWrites.lean](lean/StrategyWrites.lean) uses the same extracted
loop as the selector proof. Snapshot buffers, WAL header and payload,
and COW frame header and payload call `byte_writer::exact`. The proof
models each call as a block, with flush true for unbuffered writes.
`total` constructs a run for any finite event stream. `bytes` derives the
prefix property from the actual drain result, including I/O failures.

Given a reachable writing point, `bridge` yields the repeated AG guarantee,
the backend's complete-read property, the version lower bound (including
contents on equal revisions), and a restart trace for the chosen survivor.

- `snapshot` gates publication on successful writing and the rename after
  the file barrier. Directory sync failure permits either name.
  `snapshotConfirmed` advances the floor after successful barriers.
- `wal` classifies a prefix at a verified append boundary. The first
  12 bytes form the header. The declared body length must match the encoded
  record. Reaching a full frame implies byte equality. A full but unconfirmed
  append can survive or disappear. `walSync` covers completed barriers.
- `cowAppend` uses the arbitrary-tail lemma. `cowReuse` bounds the actual
  prefix by the reserved extent and applies the physical torn-write proof
  to every recovery candidate. `cowPublish` connects complete append bytes
  to the window's written tree and the two root publication phases.

Successful barrier theorems describe the corresponding protocol paths.
They do not infer sync success from a successful write. Layout and encoding,
validated WAL header fields, isolated allocations, durable prior bytes,
atomic rename and the filesystem sync contract remain assumptions.
An unsynced WAL append may retain any prefix of accepted bytes. Reordered
sectors, holes or corruption of a complete frame are outside this guarantee.
Rust rejects malformed headers and invalid checksums instead of silently
discarding a possibly acknowledged record. Read failures are not modeled.

Run `cargo test --all-features --lib restart_after_partial_writes` for
injected errors after 0, 1, 3, 4, 5, 11, 12, 13 and 17 bytes per backend.
The test checks recovered data and a subsequent successful write.

### Recovery beyond prefix writes

[SectorRecovery.lean](lean/SectorRecovery.lean) extends the preceding prefix
model for the Unix protocol in [sector.rs](../src/sector.rs). File offsets
determine aligned 4096-byte sectors. The fault function can independently
choose old, new, zero or arbitrary bytes in each dirty sector. This includes
out-of-order persistence and arbitrary mixtures inside a sector. The old
file length is restored, so bytes beyond it need no persistence ordering.

- `boundary` and `savedRange` show why only nonaligned endpoints matter.
  If a sector touched by an append or free extent contains protected bytes,
  the saved range covers them, including a short final sector.
- `HistoryOn.retry` permits repeated crashes while restoring sectors.
  `repaired` proves equality outside the free extents by induction.
  For the WAL, `exactUndo` restores the entire verified prefix.
- `walProtocol` distinguishes preparation, dirty writes, data sync, uncertain
  journal removal and acknowledgement. A surviving journal rolls back even
  a plausible complete frame. After acknowledgement only the full log is
  possible. `walUndo` connects the prior log decoder to the CTL result.
- `cowUndo` applies the physical protected-byte theorem to every candidate
  root. `cowProtocol` also covers the existing renamed and confirmed tree
  windows. The new pages must be durable and journal removal pinned before
  root publication. A private compaction target is isolated.
- `snapshot` applies arbitrary sector choices only to the private inode.
  A successful barrier precedes exposure. The existing snapshot confirmation
  proof applies after directory sync.

The protocol assumes exclusive access, stable file identities, a valid
initial image, accurate free extents, durable synced data, a functioning
atomic namespace and recovery I/O eventually succeeding. The journal is
installed and synced before mutation, retained during repair and removed
only after data sync. The inode check detects target replacement but is
not a generation counter. External rollback or reuse of file identities,
unrecoverable device faults and corruption outside affected sectors are
excluded. A pending journal must not be copied onto a different inode.
The proof models these steps. The new Unix syscall sequence, journal
serialization and device behavior are not extracted. Tests inject damage
in files and interrupt child processes without simulating a physical disk.

### Replicated undo on Unix

[UndoReplicas.lean](lean/UndoReplicas.lean) refines the intact journal
assumption in the sector proof. [The Rust policy](../src/sector/replicas.rs)
uses k = 1 or 2. Each of 2k+1 slots contains bytes or is unreadable.
Missing slots count against the budget. The proof permits arbitrary
replacement bytes, including other valid encodings. The majority is over
the complete encoded journal before decoding, never over individual sectors.

- `majority` selects the original bytes when at most k slots differ or are
  absent. `refuse` proves no result if no value has a strict majority.
- `recover_eq` applies the codec contract only to the winning original
  bytes and reconstructs the old length and boundary sectors. `retry`
  permits different fault locations on each restart within the budget.
- `wal`, `cow`, `refinement` and `protocol` transfer the physical recovery
  result to the previous CTL traces and their last acknowledged versions.

A synced staging directory becomes active by rename and parent sync before
mutation. Only the active name votes. A width subdirectory records the
original slot count independently of later settings. After data sync,
rename to a private retired name and sync the parent before removing any
copies. A crash may leave unreferenced staging or retired directories.
An old single-file journal retains its original integrity assumption.

The proof assumes durable atomic namespace operations, intact active-name
and width metadata, correct encoding of the captured journal, and the
sector model's allocation and device assumptions. The new Rust voting
and directory operations are modeled manually, not extracted. Tests cover
all 1,088 three- and five-slot patterns over three values and absence,
damaged primary data with simultaneous replica faults, a conflicting valid
encoding, legacy recovery and refusal without a majority.

### Common replication, including physical metadata

[Replication.lean](lean/Replication.lean) now owns the vote used by
[UndoReplicas.lean](lean/UndoReplicas.lean). The corresponding Rust policy
is [Replication](../src/replication.rs). The earlier UndoStrategy name is
retained for compatibility. The undo setting and outer generation width
are independent.

- `majority` and `refuse` cover exact byte voting. `size_majority` proves
  that the encoded length itself has a majority before Rust reads slots.
  `whole` recovers an arbitrary typed payload from its winning envelope.
  `repair` permits different damage patterns in successive copies.
- `latest_eq` bounds the effect of leftover generations. The published
  directory name, including its width, is part of the trusted namespace.
  The parent is pinned under an exclusive lock before opening. Only after
  choosing the highest generation does the implementation vote. A failed
  vote cannot cause a fallback to an older revision.
- `recovery` instantiates the generic vote with a bundle containing the
  physical media and metadata for the same side of a MigrationCTL window.
  During an uncertain rename either side can be the highest. After durable
  publication only the new side is possible. The proof returns the decoded
  metadata and complete state, validity, the last acknowledgement bound,
  AG safety and the restart trace. The logical revision is a proof variable,
  distinct from the archive generation. Checkpoint and repair preserve
  logical content. Standalone metadata uses `whole` with its own boundary.

[ReplicatedStore](../src/record_store/migration/replicated.rs) archives a
quiescent working image into fixed file slots, including the managed selector,
WAL format/checkpoint/log or COW root/page files. Each replica is a separate
file in one filesystem. The guarantee assumes a faithful codec and capture,
a valid working image, exclusive access, correct sync and atomic rename,
intact generation names and at most k faulty slots out of 2k+1 in whichever
generation survives. The proof models the Rust protocol manually. It does
not extract the filesystem adapter or cover device loss, external deletion
of a generation directory or a faulty majority. Staging and private working
directories never participate in voting. Cleanup follows parent sync.

Run `cargo test --test replication` and `cargo test --lib replication::`
for damaged copies, mixed generations, refusal, migrations, repair and
process termination at publication boundaries.

### Replication units

[ReplicationUnits.lean](lean/ReplicationUnits.lean) composes the strict
majority result with [the four Rust layouts](../src/replication/units.rs).
The default format is unchanged. A suffix on the published generation
name selects a different layout. Each part has an origin and position.
The voted manifest orders the parts and records their lengths, checksums
and edit boundaries. Each generation has all the names required to read it.

- `splitCommon` and `spliceChange` prove that keeping the common prefix and
  a disjoint common suffix and replacing the middle reconstructs the target.
  Empty, shortened, extended and unchanged byte strings are included.
- `pageJoin` and `logReplay` cover 4096-byte chunks and arbitrary finite
  consecutive changes. A fresh base is a literal. Rust limits a chain to 32
  edits and rebases on the next write. A differential is a single edit
  against the base. `roundtrip` covers all four choices.
- `verifiedReuse` models the check of an immutable tagged frame after linking
  the same position and slot. A mismatch requires a fresh copy. Sharing
  does not supply additional votes. Faults on a shared inode count in every
  generation that references it.
- `collect_ok`, `combine` and `load_ok` reconstruct the exact payload under
  a strict majority per body and for the manifest. Faulty slot numbers can
  differ across parts. The proof abstracts validated tags and checksums into
  the group decoder. Whole copies and newly reset bases are modeled by
  literal parts. `switch` preserves the payload across layouts.
- `recovery` uses the highest visible generation, the managed bundle codec
  and the MigrationCTL trace to return a valid complete version at or above
  the acknowledgement floor, with the matching metadata and restart trace.

The earlier filesystem and encoding assumptions apply. The Rust layout
and hard-link operations are modeled manually. The proof assumes immutable
published names, correct per-slot reads and successful barriers. It does
not prove filesystem behavior, Rust parser equivalence, or tolerance of a
lost generation directory. The implementation still captures the whole
store in memory and may rewrite most of it for widely separated changes.

Run `cargo test --test replication` and `cargo test --lib replication::`.
Tests cover all 24 combinations of backend, width and unit, separate
faults per part, missing majorities, byte insertions and deletions,
rebase, slot identity, repair, migration and publication crashes.

### Adaptive replication

[AdaptiveReplication.lean](lean/AdaptiveReplication.lean) models the
[Rust optimizer](../src/replication/optimizer.rs) at the decision boundary.
A forecast supplies a feasible winner and incumbent eligibility. The controller
waits for two consecutive wins when the incumbent still fits. A rejected
write can stutter. Restart resumes from the published layout with fresh
observations.

`contents` shows that the chosen representation reconstructs the requested
bytes. `erase` maps every finite adaptive history to the existing
`RepeatedRecoveryCTL.Trace`, so `always` inherits its AG condition.
`adaptiveRecovery` and `restartSafety` connect surviving replicas to a
complete version at or above the last acknowledgement and permit further
updates and crashes. This uses the existing replica survival, validation
and atomic publication assumptions. Forecasts may be inaccurate. The proof
does not certify Rust cost arithmetic, disk space availability or optimality.

### Replication cost and choice

[ReplicaCost.lean](lean/ReplicaCost.lean) refines the forecast boundary using
[the production Rust kernel](../proof-kernel/src/replica.rs) extracted by Aeneas.
`partsSpec`, `chargeSpec`, `forecastSpec` and `priced` cover the four layouts,
including rebasing on a switch, log rollover, first-write space, cumulative
traffic/syncs, final recovery work and saturating 64-bit scoring.
`scanSpec` and `optimal` prove minimum estimated score among feasible
layouts, preferring the incumbent on ties. `rejected` characterizes an empty
feasible set. `stepSpec` links the extracted hold decision to the controller.
`confirmed` proves adoption after two matching wins. `fromSample` joins
feasibility, optimal nomination, immediate replacement of an infeasible
incumbent and the existing CTL restart guarantee.

### Observation through recovery

[ReplicaPipeline.lean](lean/ReplicaPipeline.lean) connects the extracted
Rust loops to the previous result. The controller receives a finite stream
of equality comparisons for the prefix, disjoint suffix and corresponding
pages. `leadingLength` and `changedCount` characterize the counts.
`meanSpec`, `predictSpec` and `budgetSpec` prove a positive smoothed interval,
a bounded horizon (1–32 writes) and the capped budget after reserve.
`estimateSpec` and `selectSpec` verify the outer loops using the extracted
finite fold, including log resets and incumbent eligibility.

`endToEnd` distinguishes two outcomes. If no candidate fits, the callback
is skipped. Otherwise the nominee minimizes the forecast with incumbent
tie priority. Hysteresis can defer adoption. The selected representation
round-trips and only a successful publication advances active/pending
control state. An error may still leave a new image on disk. For any
admitted adaptive history the existing surviving-replica and CTL theorems
recover a complete version at or above the last acknowledgement.

The adapter supplies clock and filesystem readings, decoded lengths,
slice comparisons, iterator order, edit-span/drift construction and the
four layout bindings. Lean models this glue and the callback outcome.
The theorem does not verify OS calls, slice adapters, diagnostic fields,
or predictive accuracy. Disk safety retains the validation, atomic
publication and replica survival assumptions described above.

### Replica slice and publication adapters

[ReplicaAdapter.lean](lean/ReplicaAdapter.lean) checks the Aeneas extraction
of the production byte-pair loop, length check, edit bounds, drift and
publication driver. Given finite paired bytes in slice order, `page` proves
page equality including length, and `edit` proves that retaining the old
prefix and suffix and replacing the middle reconstructs the new bytes.
`publication` verifies the attempted trace for every first failure or
successful run with three or five copies. A failure at parent sync leaves
the outcome uncertain. Retirement failure cannot undo publication.

[ReplicaIO.lean](lean/ReplicaIO.lean) relates the measured edit to the
forecast's span and later patch length. `ioEndToEnd` specializes `endToEnd`
to these observations and the extracted publication result. It derives
reachability of the corresponding protocol phase from a pinned history,
including the acknowledgement on commit. `visible` characterizes the
possible recovered side at each cut. The same surviving-replica and
atomic namespace assumptions apply.

The adapter still supplies the page pairs, zip and reverse iteration order,
decoded base/history, and OS observations. Each slot write and sync is one
callback here. The individual OS effects, path exclusivity and restart
directory listing are outside this extraction. A younger unacknowledged
image can be recovered after an uncertain result.

### Concrete slices

[ReplicaSlices.lean](lean/ReplicaSlices.lean) derives both comparison streams
and page pairs from Aeneas byte slices. The prefix consumes pairs until a
mismatch or exhaustion. The suffix walks only the two unconsumed tails.
Each page step takes up to 4096 bytes separately from each side and stops
when the new image is exhausted. An absent old page compares as empty.
`chunkExact` reconstructs the new image, `counted` bounds the conversion
to usize, and `sliceEndToEnd` specializes the publication and recovery
result without caller-supplied iterators. The base slice and decoded
history metadata are still supplied by the storage layer.

### Decoding, private writes and restart

[ReplicaStorage.lean](lean/ReplicaStorage.lean) covers three boundaries.

- `replay` characterizes accepted edit windows including strictly increasing
  origin numbers. `replayExact` folds an accepted chain of replacements.
  `deltaSpec` computes the base-relative span with no base for an empty
  image. `storedPlan` carries depth and the checked sum of retained lengths
  from a decoded chain through the slice optimizer to CTL recovery.
- `slotSpec` composes exclusive creation, three extracted exact writes and
  file sync. An error leaves at most a prefix. `privateCut` maps failure of
  any slot to rejection before rename and recovery of the source.
- `classify` checks directory admission flags. `headSpec` proves maximality
  in arbitrary enumeration order. `directoryRecovery` connects a unique
  visible maximum and older debris to the packed generation and CTL.

The OS directory stream, canonical filename parsing, set membership, manifest
and checksum validation, Vec splice semantics and actual device responses
remain adapter assumptions. The chain theorem concerns accepted frames,
not arbitrary serialized manifests. A missing durable generation is outside
the namespace model. Older damaged entries cannot replace an unreadable head.

### Strict majority under missing or damaged copies

[ReplicaVote.lean](lean/ReplicaVote.lean) verifies the production Rust nested
scan over a slice of optional byte vectors. `exactSelect` relates its index
and the checked lookup to `Replication.select`. Both loops terminate.
`noWinner` proves refusal when no payload exceeds half the configured
width. Missing slots remain in the denominator. `winner` proves that a
surviving majority returns the expected envelope. `recover` runs these
extracted votes for the manifest and each part, then reuses the existing
round-trip and CTL restart guarantees. Missing positions may differ per part.

The theorem still requires a surviving exact majority per group, correctly
ordered inputs for each generation, and the checked decoder contract. It
does not derive reliable storage or checksum collision freedom from voting.

### Restart from a publication history

[ReplicaNamespace.lean](lean/ReplicaNamespace.lean) derives the listed head,
its generation and strict bounds on older entries from a history beginning
with generation one. Publication adds a fresh successor. Removing any
older entries and permuting the directory preserve uniqueness and the
maximum. The phase determines whether rename survived. Empty directories
have no head. The logical revision need not equal the generation number.

`scan` models the Rust iterator around the extracted classifier with a list
for set membership. `validIff` characterizes duplicate and mixed-width
rejection. `restart` composes admission, the extracted newest-generation
fold and concrete majority votes with the recovered CTL guarantee.
It still assumes complete enumeration of canonical names in arbitrary
order, a uniform configured width, successful OS metadata reads, a
representable successor and the existing per-object survival and decode
contracts. This does not extract the OS iterator or BTreeSet implementation.

### Replay from length checks

[ReplicaReplay.lean](lean/ReplicaReplay.lean) derives the intermediate
chain instead of taking it as a witness. `exactCriteria` proves both
directions between the modeled chain and arithmetic checks on increasing
origins, retained ends and representable intermediate lengths.
`validatedPlan` supplies the resulting chain to the optimizer and recovery
proof.

[ReplicaReplayLoop.lean](lean/ReplicaReplayLoop.lean) connects the extracted
Rust loop to that chain. With successful reservations, `exactAcceptance`
characterizes success by the origin, retained-end and isize byte bounds.
Even with arbitrary reservation refusals, `replayPlan` derives the image
and CTL guarantee from a successful run under the storage theorem's
history and publication conditions. The caller discards failed images.
Finite paired inputs, Vec splice semantics, OS reads and checksum validation
remain adapter contracts. Rust checks 5,915 small replacements against
prefix/body/suffix concatenation.

`paired` derives matching lengths and complete pairing from the successful
indexed load model. `loadedPlan` removes the base, derives the edit bound
from the manifest count, and feeds the zipped tails to `replayPlan`.
This models the Rust push loop and iterator semantics. Only the subsequent
replay loop is extracted here. Per-entry validation and base checks remain
external to this theorem.

### Manifest gates

In ReplicaReplayLoop, `countSpec` and `originSpec` characterize both
outcomes of the extracted Rust checks. `baseExists` handles the empty
list before slicing. `manifestPlan` derives the shape and ordering
premises of `loadedPlan` from the count and origin gates. `fromEntries`
and `loadExists` relate indexed reads to the modeled loader, including
existence of the complete payload list without assuming its length.
JSON decoding, frame validation, checksum behavior and the correspondence
of the I/O loop to those indexed reads remain outside this proof.

`votedLoad` supplies the successful load in `manifestPlan` for indexed
frames with valid origins and a surviving majority of each expected
envelope. It uses the extracted majority scan and the existing checked
decoder contract. `noSelection` excludes decoding when no bytes win a
strict majority. Neither theorem assumes CRC uniqueness.

### Frame acceptance

[ReplicaFrame.lean](lean/ReplicaFrame.lean) replaces the opaque checked
decoder in the replay load model with a 16-byte little-endian origin and
index tag, payload length and checksum. For any checksum function,
`selectionIff` proves both directions of acceptance: the configured slot
count, a strict majority of the exact tagged bytes and matching metadata.
`frameLoad` supplies the successful indexed load used by `manifestPlan`.
Only the majority scan is extracted here. The byte adapter models Rust
serialization and prefix stripping. File reads, representable framed lengths,
manifest authenticity and the final image checks remain separate.
The Rust test varies every majority threshold for both widths with stale,
misindexed, altered and truncated copies.

### Extracted frame prefix and payload length

[ReplicaStrip.lean](lean/ReplicaStrip.lean) proves `stripSpec` for arbitrary
input and tag slices. The extracted pair loop must match the full tag,
so a shorter matching input cannot pass. Slicing stays in bounds and the
remaining length must equal the manifest length. The Rust tests compare
the borrowed result with the standard slice operation over short inputs,
every mismatch position, empty tags and extreme requested lengths.

`checkedStrip` composes the extracted gate with a checksum comparison.
`readSlotsSpec` connects the extracted majority and strip operations to
the decoder in `frameLoad`, including rejection without a winner. It
models the Rust wiring, assuming the supplied tag encodes the origin and
index. Checksum computation, frame construction and file I/O remain
separate from extraction.
For 64-bit indices, `tagInj` proves that equal modeled tags imply equal origins and indices.

### Shared frame tag

[ReplicaTag.lean](lean/ReplicaTag.lean) proves that the extracted
`frame_tag` returns the 16 little-endian bytes of the generation and part
index. The index is widened before shifting. `distinctTags` proves that
different origin/index pairs cannot share a tag. The reader borrows the
stack array and the writer extends its frame with the same bytes.
Tests compare the wire format with Rust's native little-endian conversion
for every single-bit position, zero and maximum values.

`taggedReadIff` removes the encoded-tag premise of the previous decoder
proof. `taggedPlan` connects per-index successful reads with replay, the
optimizer and the conditional CTL guarantee. The composition models
the calling code. `indexedLoad` constructs the payload list from per-index reads,
deriving its length. The proof retains slot and manifest inputs, the history sum and publication
conditions. It does not verify filesystem reads, JSON parsing, CRC
implementation, Vec allocation or the final image validation.

### Frame length and base replacement

[ReplicaEnvelope.lean](lean/ReplicaEnvelope.lean) characterizes both
branches of the extracted checked addition. `winnerLength` derives
representability from the actual selected byte slice. `sizedReadIff`
shows why the pre-I/O length guard cannot exclude a successful tagged
read for the same slots. This comparison is conditional on the slot
contents and does not move the guard past I/O in Rust.

`resetIff` proves that the extracted zero-margin gate accepts exactly
those entries whose splice discards every prior byte for every seed.
`envelopePlan` gives the conditional replay and CTL result for a fold
including the base, starting from any seed. The same gate runs on every
page in Rust. Page sizing and concatenation are outside this replay
theorem, as are OS reads, allocation and the final image checksum.

### Page reassembly

[ReplicaPages.lean](lean/ReplicaPages.lean) proves the extracted page count,
per-index length and final length gates, including empty images, aligned
last pages and invalid indices. Rust avoids multiplying an unchecked index
by 4096. `pageReassembly` derives every page offset, recovers the page by
slicing the concatenation and proves that the final length check succeeds.
`pageLoad` constructs the page list from indexed, majority-backed reads
and base validation. This proves ordering and byte preservation relative
to the accepted pages. The Vec concatenation is modeled by List.flatten.
File reads, manifest validity, allocation, the CRC implementation and the
final checksum comparison remain separate. A matching length alone says
nothing about the integrity of the bytes.

### Final validation and CTL

[ReplicaFinal.lean](lean/ReplicaFinal.lean) composes the extracted length
test with the caller's short-circuit checksum comparison. `finalCheckSpec`
characterizes acceptance for any deterministic checksum function.
`pagePlan` derives the exact history sum and depth from the reassembled
pages and supplies their bytes to the adaptive controller. The Page
length check always passes after layout validation. Acceptance still
requires the manifest checksum to match. `replayFinal` carries both final
checks into the Log and Differential result and uses the original block
list for the checked history sum. Both plans conclude the same conditional
CTL guarantee under the existing publication and survival model.

The checksum comparison is modeled. Neither CRC uniqueness nor safety
against arbitrary changes to a majority is claimed. The replay sum must
succeed, and platform conversion, filesystem reads, parsing and allocation
are still separate from this composition.

### Platform history bounds

[ReplicaHistory.lean](lean/ReplicaHistory.lean) characterizes both success
and failure of the extracted u64 fold followed by the modeled fallible
usize conversion. `historyExact` returns the mathematical byte sum exactly
when it fits the platform. `boundedReplay` uses this bound to derive the
successful fold previously required by `replayFinal`. For pages the
manifest length supplies the bound. `baseAvailable` rules out an empty
block list after successful replay count and load checks. `wholePlan`
uses the supplied whole envelope and zero history and depth with the same
conditional CTL conclusion. It assumes the envelope has already been read.

### Exact slot reads

[ReplicaRead.lean](lean/ReplicaRead.lean) uses the extracted length gate
and majority scan to prove that rejecting wrong-sized reads preserves
a strict majority of expected-size bytes. `filteredFrame` proves both
directions for the tagged reader given the checked frame length.
Missing and failed reads keep their positions. The shared Rust adapter
checks representability before reading and probes one extra byte so that
both short EOF and observed growth exclude a vote. The proof starts at
returned buffers. It does not verify OS reads, metadata stability, the
choice of envelope size or concurrent path replacement.

### Metadata and payload quorums

[ReplicaSize.lean](lean/ReplicaSize.lean) characterizes the extracted
metadata length vote, including rejection of a wrong slot count or lack
of a strict majority. Missing entries still count toward the configured
width. `twoStage` starts with potential read results paired with metadata
by slot. A strict majority of identical, correctly sized envelopes at
positions reporting that size forces both votes to succeed. Conversely,
`payloadRequired` proves that the byte vote cannot succeed with just a
size majority. The whole byte sequence must have a strict majority.

The proof assumes the modeled metadata and read results are supplied in
slot order. It does not guarantee successful file opens, allocation,
stability of paths or authenticity of the selected envelope. The Rust
test compares the extracted selector with the previous counting rule
for all lists of up to six entries from four representative values.

### Generation names and layout separation

[ReplicaName.lean](lean/ReplicaName.lean) models the canonical 20-digit
number and replica width. `layoutOverlap` and `wholeOverlap` characterize
the legacy ambiguity. A whole name prefixes the three suffixed names
at the same number and width. A whole body may legitimately start with
any of those suffixes. Rejecting such bodies would break compatibility.

`openLive` connects extracted prefix stripping to uniqueness of generation
numbers in the live namespace. `separationAtCut` retains separation at
every modeled publication cut. These results require both entries to
belong to the same live namespace. The CRC covers the concatenated name
and payload and cannot distinguish two interpretations of identical bytes.
Out-of-band directory renaming or transplanting slots can invalidate the
premise. Formatting, parsing, trailer splitting and CRC remain modeled
or external operations. Rust regression tests cover both interpretations
and rejection of duplicate generation numbers.

### Outer envelope and checksum trailer

[ReplicaSeal.lean](lean/ReplicaSeal.lean) characterizes the extracted
reader on arbitrary bytes. `openTotal` covers malformed and short inputs.
`openIff` requires the exact prefix, body and four little-endian trailer
bytes computed over prefix plus body. `votedEnvelope` connects metadata
and whole-byte majorities to this reader. For names in the same live
namespace the intended generation recovers the original body, and a
different live generation cannot accept it.

The adapter supplies a pure, total digest function. CRC uniqueness is
unnecessary. The Rust writer streams two updates while the reader hashes
one slice. Their equality is tested, not proved for crc32fast. Canonical
name formatting, slot reads, namespace membership and the writer's
concatenation remain boundaries of the result.

### Private slot writes and sealed reads

[ReplicaSealWrite.lean](lean/ReplicaSealWrite.lean) threads the extracted
trailer through the staged byte writer. Given agreement between streaming
and one-shot checksum calculation, a successful slot contains exactly
the sealed bytes. Reading those bytes under the same prefix returns the
original body. Failure may leave any prefix, including the complete
envelope after a sync failure. In that branch `sealedCut` uses the
existing private publication and CTL proof to keep the source. Decoding
alone does not establish publication. Surviving published copies are still
required by the two-stage voting theorem.

### Shared checksum inputs

[ReplicaDigest.lean](lean/ReplicaDigest.lean) supersedes the one-shot
reader for outer envelopes. Both Rust paths now call one two-input
checksum implementation. The extracted reader splits content at the
expected generation name length, clamped to the available bytes.
`partsSpec` proves the exact split, and `pairOpenIff` characterizes
acceptance even for checksums sensitive to the split position.
`pairCut` uses the extracted writer's trailer and eliminates the separate
streaming-equality premise of `sealedCut`. `pairVote` covers two-stage
voting and distinct live generations, even with different name lengths.

The shared checksum remains a pure total function in Lean. The proof
does not establish crc32fast's CRC polynomial, compatibility with other
implementations, or protection against collisions. Tests compare the old
and new wire formats across lengths and check a fixed independently
calculated zlib fixture. The external slot survival and namespace
conditions remain necessary.

[ReplicaPublished.lean](lean/ReplicaPublished.lean) follows the slot damage
model suggested in Claude's review. Each intact observation contains the output
of a successful extracted stage_slot with the writer's trailer and accurate
length. Faulty positions can report any size and bytes. stagedWire and surviving
derive the identical-byte count by induction. publishedSize uses an intact
vector to establish representability. publishedVote constructs both input slices
and proves both votes and opening for the live generation under 2k < width.
Publication, persistence of intact observations and the fault bound per read
remain environmental conditions. No private write implies publication. The
result covers the envelope body, with any inner decoding still separate.

[ReplicaCommit.lean](lean/ReplicaCommit.lean) derives Published from the
extracted publish control flow. completedSpec projects actual stage_slot
results for independent create, write and sync traces. Following Claude's
review, faults counts mismatches by position, including wrong metadata.
allSlots checks both widths. Even Uncertain follows all slot writes because
only SyncParent can produce it. commitVote requires live membership separately.
The adapter supplies each barrier's response once, with arbitrary non-slot
flags. Rust path-to-index correspondence, OS durability, a common trailer
and payload, and a strict minority of observed faults remain boundaries.

[ReplicaGroup.lean](lean/ReplicaGroup.lean) constructs Replication.Group
and Concrete from commitRows for the envelope vote. As Claude noted, a
winning index alone cannot establish Group.budget. surviving and exactCount
supply that bound after filtering. unpackTotal equates the pure wire decoder
with extracted open_sealed for every input, including None. commitGroup
requires an inner decoder correct on the original body. Its result applies
to the generation envelope, not the separately formatted unit files.

[ReplicaWhole.lean](lean/ReplicaWhole.lean) follows the Whole branch in
units::read, which returns the envelope body directly. wholeRestart derives
the selected directory and debris bound from the namespace cut and constructs
the Group used by Replication.recovery. restartSafety supplies AG after reboot.
The inner bundle codec law, canonical OS listing after the cut, uniform policy,
and historical publication trace for the selected generation remain inputs.
The damage budget compares restart observations with that trace. Following
Claude's visibility review, selectedOutcome derives non-rejection for a newly
selected generation at the modeled barrier cut and requires retention after
Uncertain. A surviving source has its own earlier trace. This proof does not
establish the concrete Rust bundle codec or separately stored unit file reads.

[ReplicaParts.lean](lean/ReplicaParts.lean) derives Votes and Bodies from
ordered frame observations. partGroup uses the extracted origin, frame size,
tag and vote checks. partGroups proves by induction that readParts and collect
return the same ordered bodies and aligns the filtered slots positionally.
Following Claude's review, each index is bound to its manifest position and
CRC covers the stripped body. The budget is per part, measured against the
expected tagged bytes before filtering. The model uses None for rejection
and proves successful reads only. Manifest parsing, layout checks and final
image validation remain outside this lemma.

[ReplicaImage.lean](lean/ReplicaImage.lean) constructs the selected Packed
image and both vote witnesses for ReplicaNamespace.restart. unitRestart
uses the same newest directory for the prefix, per-part origin bounds and
readHead. Older origins remain valid for reused parts. Following Claude's
review, the scope is canonical ReplicationUnits.plan. The header decoder
law and Parts describe that plan. The model does not yet derive those facts
from JSON, the concrete writer's history, or hard links. The final bundle
codec, listing after a cut and per-read damage bounds remain assumptions.

[ReplicaEmit.lean](lean/ReplicaEmit.lean) models the Rust emit branch
around the extracted complete_loop and frame_tag. A linked file must pass
a byte comparison. A failed comparison requires unlink before a fresh
create, complete write and sync. emittedParts supplies the Parts argument
of unitRestart, deriving frame size and vote counts from positional traces.
Following Claude's review, damage is measured per part at restart without
independence across hard links. The emit wrapper is a Lean model, not an
extracted filesystem implementation. Directory durability, truthful I/O,
manifest fields, frame construction and the damage limit remain inputs.
The caller permits prior-image reuse only within the same unit strategy.

[ReplicaTimeline.lean](lean/ReplicaTimeline.lean) models the same-unit
writer branch around extracted edges and bounds. Following Claude's review,
advance retains the zip of the previous headers and bodies. Both lists
come from the same entries, so combine excludes zip truncation. A start
or reset emits one literal. Only logs of at most 32 entries can append.
Differential updates use the original nonempty base. timelineOk proves
splice bounds and reconstruction by induction. timelineCount connects
the resulting limits to replay_count. The outer writer control flow and
the correspondence of prior decoded entries to this history are modeled.

[ReplicaHistoryCTL.lean](lean/ReplicaHistoryCTL.lean) removes the canonical
plan restriction for modeled log and differential timelines. As suggested
in review, readTimeline derives equal-length header and body lists, uses
replay_count, combines them without truncation and verifies final length
and CRC. historyRestart connects Emissions and commitGroup to selected
generation decoding and AG. CRC injectivity is unnecessary. The splice
fold models successful replay. Origin ordering, allocation limits and the
extracted replay loop are separate obligations. JSON correspondence, bundle
codec correctness and filesystem durability are still required.

[ReplicaPatchChain.lean](lean/ReplicaPatchChain.lean) and readExtracted
connect indexed Parts to replay_edits and the checked fold in historyRestart.
patches derives representable offsets and matching bodies and origins.
acceptPatches derives window checks from Legal. Following Claude's review,
completion uses ordered origins, bounded intermediate images and an always
successful reserve adapter. For arbitrary reserve policies every successful
run returns the same bytes. This does not assert allocator availability or
recover a partially edited private buffer. The Rust input iterator remains
represented by its projected list of patches.

[ReplicaOrigins.lean](lean/ReplicaOrigins.lean) models same-position
reuse by equality of the entire edit. prefixShape proves that only the
last entry may diverge from a retained prefix, even on singleton resets.
writerRead derives Fits and originChain instead of requiring either at
restart. Inputs must fit a Vec, new generation numbers must increase and
observed origins must match the modeled writer. OS and reserve guarantees
are unchanged. Claude flagged an empty page to differential transition.
PublicationFiles passes no prior image across layouts. The regression test
reopens that transition and exercises both repeated and changed edits.

[ReplicaFrames.lean](lean/ReplicaFrames.lean) constructs frame bytes
from the extracted tag and body, and derives valid_origin for Files from
Writer or PageWriter. Per-page origins need only be positive and bounded.
Following Claude's review, frameIdentity proves equality of complete frames
implies identical origin, position and payload. A reused origin does not
identify a unique publication. frameBound establishes usize representability,
not successful Vec allocation. Files models correct metadata generation,
configured slots, successful staging and the restart damage bound. The Rust
file loop, manifest serialization and OS behavior remain separate boundaries.

[ReplicaPageWriter.lean](lean/ReplicaPageWriter.lean) derives the extracted
page count and per-position length gates from canonical 4096-byte chunks
and Files. Following Claude's review, chunkCount includes the empty case
and pageGates constructs a representable count. pageRead checks literal
headers and proves ordered readParts concatenation recovers the input,
so finalCheck succeeds without a collision assumption. The Rust chunks
iterator and JSON metadata still need to match these modeled inputs.

[ReplicaEmitPages.lean](lean/ReplicaEmitPages.lean) replaces the writer's
chunks iterator with extracted emit_pages using the same split_page as
the cost model. emitLoop relates every total stateful callback to the
canonical pages sequence. failurePrefix identifies the successful prefix
and the first failed call. emitFailure feeds that error into the modeled
Stage barrier and proves source recovery. emittedRead relates the recording
callback to pageRead's observed bytes under Files. Following Claude's
review, Rust tests compare against chunks at page boundaries and inject
each failure position. The closure adapter, matching its file effects to
Files, OS guarantees and panic behavior remain outside the extraction.

[ReplicaPageCallback.lean](lean/ReplicaPageCallback.lean) models the
successful callback around a partial write function. Following Claude's
review, stageFiles generalizes over the accumulated record count. choiceCons
relates indexed lookup to origins using equal prior list lengths. stagedPages
derives PageWriter and Files for the new image and proves read-back in
callback order. SlotContract is a local assumption about successful calls,
including their observed damage budget. It does not verify the OS or closure
adapter and does not infer publication from private staging.

[ReplicaSlotLoop.lean](lean/ReplicaSlotLoop.lean) connects extracted
emit_unit and emit_slots to the file attempt model. slotSuccess and
slotFailure characterize the result under indexed responses, collapsing
I/O error details to Unit. emittedSlots derives Emitted with the actual
read-back mismatch count. As flagged by Claude, failed links fall through
to exclusive creation, while a mismatched existing link must first be
removed. Shared inode faults need not be independent. UnitFiles, bounded
load accuracy, directory durability and the restart damage limit remain
external. The Rust tests check exact error positions and short-circuiting.

[ReplicaSlotContract.lean](lean/ReplicaSlotContract.lean) derives the local
callback contract from the extracted slot loop. writeRecord builds the frame
and records success independently of restart observations. Following Claude's
review, restrictedWrite is a proof device. sameCalls removes its extra guard
on the actual input sequence. recoveredPages requires the configured number
of read positions and a strict minority of damaged copies per emitted page.
It does not require a damage bound for uncalled inputs. Actual filesystem
responses, callback wiring and truthful restart observations remain external.

[ReplicaPageCTL.lean](lean/ReplicaPageCTL.lean) specializes unitRestart.
As reviewed with Claude, the selected generation supplies the origin bound,
and the callback policy matches the directory width. pageRestart obtains
Parts through recoveredPages, pageEmissions and emittedParts, preserving
the aligned body votes and readHead result. It assumes a valid previous
layout or fresh start, successful staging of the selected image, bounded
restart damage, the namespace cut and the existing codec laws. The previous
generation's files need not survive retirement.

[ReplicaChainSlots.lean](lean/ReplicaChainSlots.lean) derives Emissions for
retained histories from the same extracted slot loop as page storage.
chainRestart returns the extracted replay witness and CTL guarantee for
the selected image. Successful allocation is needed for completion.
Following Claude's review, writeShape tracks lengths and origin positions.
The outer edit traversal is a Lean model. Its strict pairing of writer
origins and entries is distinct from Rust's zip of prior headers and blocks.
Codec correspondence, observed damage bounds and filesystem semantics
remain external.

[ReplicaRestage.lean](lean/ReplicaRestage.lean) relates the modeled prior
image read to the next writer step. decodedRestage derives equal lengths,
a present first block and exact zip reconstruction before using the prior
image. As Claude noted, the threshold and totality of edit matter. The
optimizer's compile-time assertion pins MAX_EDITS to 32, and editSplice
supplies successful bounds. firstHistory handles no prior image. Page
switches start fresh. The outer branching and JSON decoder remain modeled.

[ReplicaEditFailure.lean](lean/ReplicaEditFailure.lean) links failed
writeEdits directly to the Stage response. firstFailed isolates a complete
prefix, and writerFailure excludes mismatched lengths, index overflow and
oversized payloads before locating a failed slot in that part. Following
Claude's review, failedUpdate uses independent source observations and
proves readChain and source decoding alongside CTL recovery. It assumes
a surviving source manifest, bounded damage and the source codec law.
No cleanup or physical isolation of shared inodes is inferred.

[ReplicaEditLoop.lean](lean/ReplicaEditLoop.lean) verifies extracted
emit_edits for a finite source and stateful callback. emittedEdits and
failedEdits relate success and the failed prefix to writeEdits when the
input projects to the writer entries. inputExists gives representability
and the 2/33 bounds. Following Claude's review, Rust checks prior counts
and base availability before any emission. Tests check error identity and
that later items are never pulled. The slice iterator, adapter effects and
the correspondence between actual inputs and projected edits remain
separate. The generic theorem preserves errors, while recordEdit models
the failure status only.

[ReplicaEditInput.lean](lean/ReplicaEditInput.lean) removes the projected
items premise for modeled writer branches. As recommended by Claude,
typedRestage checks the prior count and base guard, the 32-entry threshold,
zip order, differential replacement and literal reset. encodedSpec uses
the extracted edge and bounds calculations. nextEmission handles success
and failure, while literalEmission handles a fresh start. Prior typed
headers and blocks must represent the decoded image. The iterator adapter
is modeled as a finite list, without proving the Rust standard library.

[ReplicaDecodedInput.lean](lean/ReplicaDecodedInput.lean) discharges the
header and block correspondence premises of nextEmission. Following Claude's
review, convertImage checks integer bounds, nonempty base and matching counts.
readPriorSpec uses typed input representability and checkedFold. decodedEmission
covers success and first failure. The model starts with a voted Summary and
retains the inner JSON decoder law and the finite Rust iterator adapter.

[ReplicaPosition.lean](lean/ReplicaPosition.lean) replaces a precomputed
origin list in the edit callback with lookup at the accumulated output
length. Following Claude's review, positionalEmission derives equal counts
for headers, blocks and prior records. sameEdit uses exact body and both
boundary comparisons. positionSequence preserves the full result, including
the state on failure. The model uses prior record origins and assumes
their correspondence to the Rust manifest. It does not verify JSON or OS I/O.

[ReplicaManifestVote.lean](lean/ReplicaManifestVote.lean) models the full
manifest fields. Following Claude's review, observeWritten restores indices,
origins, lengths and checksums using every slot position. sameVote projects
the same group and decoder to Summary. votedEmission uses the voted origins
for reuse. This assumes the manifest group decodes its winning bytes to the
writer's plan. It does not verify the Rust JSON codec or physical observations.

[ReplicaManifestCTL.lean](lean/ReplicaManifestCTL.lean) addresses the
group identity gap identified in Claude's review. manifestRestart uses
the group constructed by commitGroup for full metadata, record hydration
and checked read-back. The projected vote for extracted replay shares
those slots. The decoded output is linked to the version in restartSafety.
The inner manifest and bundle codec laws, writer history, restart damage,
successful reserve and filesystem assumptions remain explicit. This
theorem covers a selected generation, not repeated creation of new votes.

### Repeated manifest formation

[ReplicaRenew](lean/ReplicaRenew.lean) derives each vote from trailer, publish
and observed manifest rows. Starting from one writer and its records,
`repeatRead` aligns the previous decoded inputs with the extracted positional
emitter by determinism. Each successful step derives the next writer and
record sequence, so any finite prefix reads back its current bytes.
This concerns readable staged generations. An uncertain publish alone
does not imply namespace visibility. The codec law, successful operations
and fresh damage bounds for manifest and parts remain external. Claude
prioritized deriving part survival. Publication alone cannot imply it,
so the next target is to derive it from observed slot faults.

### Per-part fault masks

[ReplicaMask](lean/ReplicaMask.lean) uses the extracted slot loop to derive
the damaged-frame bound from agreement with actual modeled emit outputs
outside a minority of slots. Claude flagged the restriction of a single
device mask, so each part may have its own mask. A constant function
covers whole-device faults. Masked reads may be missing or arbitrary.
`maskLive` supplies the survival premise at any successful edit write,
and `maskedRestart` combines it with the staged manifest vote. This is
a sufficient fault model, not a reduction in required physical durability.
The next gap is linking these observations across generations sharing
an inode. No independence of linked copies follows from slot counts.

### Physical faults at one restart

[ReplicaInode](lean/ReplicaInode.lean) uses a shared inode table and bad
list for all layouts at one restart. Following Claude's review, IDs must
be distinct within a part, with no freshness between generations.
The projected mask count is bounded by the bad list length. Installed
requires equal edit/origin lengths and links modeled outputs to stored
bytes. Stable unmarked inode reads then imply coverage and exact read-back.
This sufficient global minority bound is stronger than per-part damage
limits. Use the same table across layouts to model aliases. No claim
is made about OS durability, transient per-path errors or stability
between different restarts. Next derive distinctness from slot reuse.

### Repeated same-position links

[ReplicaLinks](lean/ReplicaLinks.lean) models UnitFiles::link and matches.
The extracted slot loop forces accepted fallback to create and sync,
including unlink on a mismatched successful link. Under a distinct
base, each step preserves distinctness, supplying the inode fault bound
in linkedRestart. As Claude noted, freshness concerns live objects.
We assume a live base throughout staging and distinct successful creations
disjoint from that base. IDs denote object lifetimes, not permanent inode
numbers. The history supplies its own attempts. Correspondence with the
installed writer trace and actual filesystem placement remains to prove.

### Placement from the writer trace

[ReplicaPlacement](lean/ReplicaPlacement.lean) uses one extracted successful
slot run for both LinkHistory and Placed, as Claude suggested. Fresh
logical names are allocated in a block above the live base for each part.
This derives distinctness and disjointness in the model. FileAttempt
alone does not encode inode identity. The OS mapping to these lifetime
names is still a premise. Matching links use the bounded read law, while
fallback creation uses the actual complete_loop output and sync.
placementRestart derives Installed for exactly the positions in writeEdits.
Bindings still assumes base history, path resolution and storage effects.
The next target is deriving base history from preceding generation writes.

### Deriving prior slot history

In [ReplicaPlacement](lean/ReplicaPlacement.lean), generationHistory
starts with empty paths and derives each base history from successful
writes. Following Claude's review, the prior names come from the previous
step. Absent parts get dummy identity paths and noBaseLink excludes
links to them under the same-edit guard. generationRestart requires
no separately supplied LinkHistory. This models fixed replica width
and local freshness above live base names, not globally monotone inode
allocation. Filesystem effects are per generation. The same-edit guard
is still supplied by FromBase. Next derive it from the Rust positional
reuse predicate on the decoded record fields.

### Extracted positional reuse

[ReplicaReuseGuard](lean/ReplicaReuseGuard.lean) proves the Rust kernel
predicate on optional prior slices and both splice lengths, including
missing inputs and unequal lengths. Following Claude's review the stage
adapter pairs checked block and descriptor lookups at the same index.
probeSpec identifies those projections with retained edit lookup.
guardOriginSpec covers the fresh fallback, and guardRestart joins typed
decoding, the extracted edit loop, permitted links and inode recovery.
The adapter must still pass the current count and corresponding decoded
fields, and cannot link without an enabled base. Filesystem effects,
successful publication evidence, fixed width and damage limits remain.

### Edit prefix invariant

[ReplicaPrefix](lean/ReplicaPrefix.lean) specializes the extracted loop
to guardedStep. Following Claude's review the proof starts with any
existing record list. Every completed input has a corresponding record
at its offset. On error, stoppedAt identifies the first unrecorded input
and the unchanged count used by probe and emit_slots. The slot error
conclusion requires representable index and body size. The Rust closure
is modeled, not extracted. Partial files may remain in staging. Next
connect this failure to restart from the source generation.

### Guarded failures and source CTL

[ReplicaStopCTL](lean/ReplicaStopCTL.lean) derives the index and body
bounds from writer invariants, as recommended in Claude's review.
The extracted edit error identifies a failing slot at the final record
count. The positional origin equivalence converts it into the failed
writeEdits premise of failedUpdate. Publication rejects irrespective of
later barriers. Source read-back and the CTL guarantee use pinned
history, codec correctness and surviving source copies. We still need
to connect that survival premise to shared inode faults during failed
staging. No physical rollback of private writes is assumed.

### Private writes and source CTL

[ReplicaPrivate](lean/ReplicaPrivate.lean) distinguishes linked names
from newly created writable objects. Even arbitrary partial bytes at
a created target preserve every live source part. privateFailureCTL
transports pre-staging placement to restart observations under the shared
inode fault bound, deriving source survival for guardedFailureCTL.
Following Claude's review, assume separate private names, exclusive
creation with fresh identities, byte-preserving links and unlinks, and
no competing mutation. The manifest vote remains separate. PrivateRun
is an abstract trace. Next connect individual FileAttempt outcomes.

### Single-slot effects

[ReplicaAttempt](lean/ReplicaAttempt.lean) derives a private execution
for each extracted emit_unit result. Following Claude's review, failed
unlink retains the link and prevents creation even if unused attempt
fields say otherwise. Failure after creation can leave a prefix or the
entire frame. The byte sequence comes from complete_loop via exactWrite,
which establishes modeled termination even for error events. A matching
link uses the supplied bounded read. Exclusive creation, initial path
absence and the adapter's observed effects remain assumptions. Next
compose attempts in actual slot order, stopping at the first error.

### Slot ordering and early return

[ReplicaOrdered](lean/ReplicaOrdered.lean) unfolds the extracted loop
at each index. Following Claude's review, otherName preserves the
initial absence of later names under injective private paths. Each
success advances exactly once. The first failure includes the failing
attempt's effects and leaves later names unchanged. The result is an
existence proof for modeled operations with fresh objects outside the
live set. Path separation and allocator behavior remain external.
Next connect these runs across the parts of an edit emission.

### Staging multiple parts

[ReplicaPartsOrder](lean/ReplicaPartsOrder.lean) chains orderedSlots
using injective (part, slot) paths as Claude recommended. From empty
private names, stageFailure derives an execution through the successful
prefix and the failing frame. It uses the same attempt stream and
identifies the least failed slot. Later names remain absent. Live bytes
are unchanged for any initial contents. This constructs a modeled
execution, not uniqueness of observed OS effects. Next relate arbitrary
executions to the same source guarantee independently of preflight reads.

### Universal staging safety

[ReplicaAllEffects](lean/ReplicaAllEffects.lean) proves source byte
preservation for every StagingTrace without assuming PrivateRun.
traceRestartCTL uses the pinned source's full manifest and restart
observations independently of the destination's preflight reads.
Claude highlighted exclusive creation, disjoint source paths and the
untrusted loaded field. The first two remain filesystem assumptions.
Even arbitrary loaded values cannot change source bytes in this model.
Successful destination reuse still needs a bounded read law. The next
target is linking matching reads to actual inode contents.

### Bounded link reads

[ReplicaLinkRead](lean/ReplicaLinkRead.lean) models successful reads
as chunks until EOF or the expected length plus one. The extracted
final_len acceptance implies EOF and equality with all inode bytes.
Claude highlighted overflow and stable file identity. The isize guard
implies the extra byte fits u64 on both modeled platforms. Assume a
regular file opened at offset zero, stable between metadata, open,
read and observation, with faithful EOF. Failed reads yield no match.
loadedPlacement still assumes fresh write effects. Next derive these
from ordered attempts without allowing later writes to alias them.

### Fresh slot contents

[ReplicaFreshIO](lean/ReplicaFreshIO.lean) derives FileIO for a successful
ordered part. Fresh bytes follow from the extracted complete_loop output
and distinct allocation offsets. As Claude noted, pre-state reads can
be used for final placement only because Allocation.above separates
live old identities from the fresh block. orderedPlacement also derives
extracted slot success from the trace. The bounded read law, mapping
of final storage and disjointness across different parts remain external
to this lemma. Next connect the latter to a multi-part allocation scheme.

### Cross-part placement

[ReplicaBlocks](lean/ReplicaBlocks.lean) reserves five logical identities
per part above all prior identities for either supported width. This
numbers object lifetimes and does not prescribe physical inode numbers.
Following Claude's review, blockFrame covers earlier names as well as
bytes. blockPlacement propagates a part's bounded pre-state reads and
ordered effects through the entire successful suffix, yielding Placed
at final storage. The naming correspondence and initial read laws
remain assumptions. Next assemble all positions into Installed.

### Resolving staged names

[ReplicaTargets](lean/ReplicaTargets.lean) connects successful attempt
effects to the final namespace. As Claude noted, a failed unlink or
creation cannot be treated as a completed name. slotTarget requires
success. blockTarget and resolveBlock then derive every position from
the actual modeled names after later writes. Missing paths remain
explicit options. Publication must preserve this namespace mapping.
Next assemble these row observations into a whole installed layout.

### Complete edit layout

[ReplicaAssembly](lean/ReplicaAssembly.lean) constructs Installed from
successful PartSteps, initial bounded reads and final namespace observations.
Following Claude's review, identities come from the allocation plan.
resolveBlock independently establishes the observed names. Earlier
writes preserve the initial old bytes used by each later part.
assembledRestart connects the positional origins to the writer and
full manifest read-back. It assumes successful emission and its modeled
trace, the shared fault budget and the storage and observation laws.
Readability does not imply publication. Next derive successful emission
from the trace itself and connect decoded prior inputs.

### Deriving edit success

[ReplicaDerived](lean/ReplicaDerived.lean) establishes stepsSequence
for any initial accumulator of the right length. It uses the index and
body bounds carried by PartSteps, then derives extracted success without
a separate emit_edits premise. decodedRestart starts with readPriorSpec
and derives the typed input and exact restart bytes. Claude flagged
capacity. The logical record count is at most 33 from the writer
timeline. Rust allocation success remains external. Successful part
traces, stable reads, source survival and publication evidence remain
inputs. Next carry the derived destination facts into manifest CTL.

### From decoded edits to selected-generation CTL

[ReplicaTraceCTL](lean/ReplicaTraceCTL.lean) packages successful ordered
parts, initial reads and post-publication observations as WrittenTrace.
decodedTrace supplies UpdatedTrace from decoded source inputs and the
modeled update. traceManifestCTL derives destination Writer, writeEdits
and survival for the selected updated generation. As Claude advised,
one manifest witness flows from publish through vote, load and replay.
The generation must actually be selected. Trace evidence does not imply
visibility. Preserving the staged part mapping through publication is
still an external observation law. Next isolate that namespace transition.

### Directory publication and child mappings

[ReplicaDirectory](lean/ReplicaDirectory.lean) lifts the namespace cut
to a table of child maps. Following Claude's review, interrupted rename
durability is represented by kept. The Rust publication order permits
retirement only after successful parent sync. selectedChildren derives
the selected map and directoryTraceFacts converts public observations
to WrittenTrace. Atomic directory rename, durable sync, isolated names
and the association of staged children with their trace remain external.
Next integrate the child map with the selected manifest CTL witness.

### Selecting a directory and its recovery witness

[ReplicaDirectoryCTL](lean/ReplicaDirectoryCTL.lean) uses directory
evidence for the visible publication or the prior maximum. The proof
transports membership through enumeration order and derives the old
child lookup from the original listing as Claude recommended. It then
returns a single vote, full read and CTL witness. Writer history remains
explicit because physical WrittenTrace alone cannot establish valid
logical updates. Prior and new directory evidence still supply the
manifest rows separately from part names. Next bind manifest slot
observations to the selected directory as well.

### One folder for manifest and parts

[ReplicaFolder](lean/ReplicaFolder.lean) projects one directory cut to
the part namespace and computes the manifest rows by slot number in
that same folder. Following Claude's review, the inner decoder is fixed
before selection. The proof uses seal_trailer success from manifestRestart
and returns the exact size-gated vote inputs. The cut cannot by itself
bound media faults. Folder.manifest still models observed metadata and
payloads. Next derive its fault count from per-slot storage observations.

### Manifest media observations

[ReplicaFolderMedia](lean/ReplicaFolderMedia.lean) derives the row fault
bound used by folderCTL from distinct live inode identities, stored
output bytes, a minority fault list and successful metadata and chunked
reads outside it. Claude highlighted that a failed read cannot count as
healthy. Duplicates in the fault list only consume extra budget. This is
a sufficient physical fault model. It assumes reads of intact slots
and storage correspondence. Manifest and part fault tables can still
differ. Next unify their inode observations.

### Shared storage for manifest and parts

[ReplicaSharedMedia](lean/ReplicaSharedMedia.lean) derives folderCTL
evidence from one media table and fault list. As Claude noted,
manifest writes change global storage. The part view restores only
the manifest positions for the pre-write model, keeping the fault
list and every reachable observation unchanged. This requires disjoint
manifest and child identities, a selected folder lookup and writes
confined to the manifest identities. Next derive confined writes and
stored outputs from the manifest slot loop.

### Manifest writes and pre-damage contents

[ReplicaManifestStore](lean/ReplicaManifestStore.lean) uses the extracted
publication result to derive completion of every slot and equality
with the wire bytes before faults. Following Claude's review, logical
Nat identities occupy a fresh interval above the live children.
The explicit wire size bound is needed to represent bytes even for
later damaged slots. storedMedia generates the media and confinement
evidence. The disk model assumes exclusive creation, stable reads and
that accepted slot effects are installed. An uncertain result does
not establish visibility. Next derive the fresh interval from actual
part targets and connect storedMedia directly to sharedEvidence.

### Manifest allocation boundary

[ReplicaFloor](lean/ReplicaFloor.lean) bounds every name after a modeled
attempt, including failed attempts. Following Claude's review, partsBelow
generalizes over the starting part and name bound. Each complete part
consumes at most five logical identities. stagedEvidence derives the
manifest separation premise from an empty private namespace and connects
storedMedia to sharedEvidence. The allocation model uses logical lifetime
identities. Physical exclusivity, wire capacity, stable observations and
the installation of the modeled disk still require external justification.

### Matching the reader capacity

[ReplicaCapacity](lean/ReplicaCapacity.lean) verifies the extracted
fits_envelope guard, including both arithmetic overflow branches.
As Claude noted, the body is the staged manifest for unit replication
and the original bytes for whole replication. The Rust Stage adapter
checks exactly that body before sealing. checkedEvidence obtains
the previous wire-size assumption from non-rejected publication.
The proof models the adapter passing the local isize maximum. It
does not guarantee memory availability or portability to a narrower
reader. Rejection can leave unpublished private parts.

### Stateful manifest sink

[ReplicaDiskSink](lean/ReplicaDiskSink.lean) implements the extracted
sink interface with a file table. Following Claude's review, diskLoop
simulates the byte device after each short write or interruption.
diskStage covers creation, writing and sync failure. diskCollision
rejects an occupied target. diskFrame preserves every other object.
Failed slot attempts reject publication, independently of later damage.
The adapter models OS results via events. Next compose the slots to
derive the disk equality used in checkedEvidence.

### Stateful publication sequence

[ReplicaDiskSequence](lean/ReplicaDiskSequence.lean) runs extracted
publish with a stateful diskPublisher. Claude flagged short-circuiting
and separate event streams. The current Rust publisher requires all
configured slots on every non-rejected outcome. Each slot consumes
its own events. sequenceStore derives the putSlots equality and
diskEvidence supplies folderCTL evidence. Rejected attempts may leave
partial bytes. OS event fidelity and the correspondence between
pre/post file tables and observations remain external. Next prove
preservation of occupied objects on rejected executions.

### Occupied manifest storage

[ReplicaOccupied](lean/ReplicaOccupied.lean) follows Claude's suggestion
to cover all publication outcomes. occupiedPublish derives termination
and byte preservation for occupied objects directly through the
three- and five-slot branches. A failed Stage leaves the whole modeled
manifest table unchanged. Later failures can leave partial bytes in
previously free positions. No durability of those bytes is assumed.
This is about object contents, not public directory visibility. Next
derive occupancy for source parts and transport it into pinned CTL.

### Transporting source files through rejection

[ReplicaSourceFiles](lean/ReplicaSourceFiles.lean) derives occupancy
from successful source writes and initial placement. As Claude noted,
retention must cover exactly the live part range. retainedInstall
composes staging and publication through their shared file table.
rejectedRestartCTL decodes the actual source read-back to the version
in the pinned CTL history. The history and source manifest evidence
are still supplied separately. Next extend retention to the source
manifest and its shared fault set.

### Joint source retention after rejection

[ReplicaSourceUnion](lean/ReplicaSourceUnion.lean) derives manifest
occupancy from the prior stateful publisher and checks the wire bound
at the actual width. As Claude noted, the live set must include both
part and manifest objects. sourceUnionCTL protects that union through
staging and a later rejected publication. Both read paths use the
same post-attempt fault set and budget. No separate StagedPlan premise
is needed. Pinned history, source part placement, stable healthy reads
and codec laws remain. Next derive placement from prior part execution.

### Reading a prior generation after later writes

[ReplicaPrevious](lean/ReplicaPrevious.lean) proves that every named part slot of a successful stage points to occupied storage, including slots linked to older data. Thus preservation of occupied IDs below the manifest boundary suffices to reconstruct WrittenTrace from later observations. No equality of the two complete stores is required. Following Claude's aliasing and fault-budget review, priorTrace uses the original paths and originsAt and retains the final bad list verbatim. It still requires observed directory resolution, preservation below the boundary, initial reads and a minority fault bound. It does not establish which generation restart selects.

### Pinned source recovery from two publication traces

[priorSourceCTL](lean/ReplicaJoint.lean) replaces the supplied AtRestart layout and writeEdits success with source PartSteps, initial reads, a disk handoff and observed part paths. Manifest publication starts above the part region. Later staging protects the occupied prefix through the manifest, a conservative requirement stronger than protecting just the live IDs. Rejected publication retains these occupied files. Following Claude's review, both paths use one final inode fault budget and the source origins come from the same steps. This proves a pinned source read and CTL safety, conditional on directory observations, codec laws and the pinned history. It does not infer visibility from an uncertain outcome.

### Selecting the prior directory after a hidden successor

[Two cuts](lean/ReplicaTwoCuts.lean) composes a visible cleanup (optional retirement) and a pinned, invisible successor. For any permutation of visible entries, pinnedRows proves extracted newest selects the first publication and resolves its actual child names. This addresses Claude's concern that nonempty lookup alone would not identify those names. twoCutCTL ties that generation to both the original writes and the reader. Public slot I/O on the selected tree, completeness of enumeration, and the connection between pinned phase and physical visibility remain obligations.

### Bounded part reads at restart

[slotIOCTL](lean/ReplicaSlotIO.lean) derives the public row equality in twoCutCTL from ordered per-slot I/O traces. A present slot requires regular-file metadata matching both the expected length and observed bytes, a representable size and completed bounded reads. Chunk lengths imply EOF below the limit and acceptance by extracted final_len. Missing observations remain missing. This specializes the read premise, not a proof of all I/O failures. Expected lengths, slot ordering and stable observations remain inputs. Claude highlighted that path metadata and opening a path can race, so the common-object assumption matters.

### Open part handles

Rust now obtains authoritative type and length from the same handle used by read_slot. The path precheck only avoids known special files. Unix also rejects final-component symlinks at open, with nonblocking and no-controlling-terminal flags. The replacement test holds an old descriptor across rename and recreation. Following Claude's review, [WhileOpen](lean/ReplicaHandle.lean) permits arbitrary rebinding (including unlink) and writes to other IDs. openedPublicSlot and handleRows give the SlotIO premises of slotIOCTL under those transitions. This models the adapter manually. The OS still supplies descriptor identity and inode lifetime. Same-inode mutation, substitution before open, parent-directory races and portable no-follow semantics are outside this proof. Directory-relative opening would require pinning the generation directory before selecting its children.

### Pinning the part directory during decode

Following Claude's recommendation to stabilize path resolution before deriving frame sizes, Unix decode now opens the generation directory once and uses statat/openat relative to it for every part. A regression test replaces the directory with another containing different same-size bytes and checks symlink rejection. [pinnedSlots](lean/ReplicaPinnedDir.lean) derives the public SlotIO row used by slotIOCTL from relative HandleIO rows even when parent names change between slots. The pinned directory contents and opened file bytes must remain immutable. This manual adapter model depends on descriptor semantics. It does not cover replacement between manifest selection and pinning, or non-Unix path-based reads. Unix requires read access to the directory.

### Deriving per-part frame lengths

[stagedSizes and frameIOCTL](lean/ReplicaFrameIO.lean) use PartSteps induction to prove descriptor zip length and produce a successful extracted frame_len for each index. The witness is the actual staged frame length, payload plus 16. The CTL theorem now requests I/O only at lengths justified by the corresponding manifest descriptor. Claude flagged the distinction between usize and Vec capacity. This establishes usize representability only. Present SlotIO reads still require the stricter vecLimit and successful I/O. Codec agreement and frame contents remain separate obligations.

### One directory for manifest and part reads

Unix read, observation and prior-image decode now pass the open directory with the voted envelope. The size vote holds up to five manifest files until bounded reads consume them. The replacement test also renames and replaces an opened manifest. [sameDirCTL](lean/ReplicaSameDir.lean) supplies frameIOCTL with relative part rows and manifest observations tied to one directory ID, despite later parent changes and changes to unrelated directory objects. Claude stressed that identity does not guarantee immutable contents. The model requires stable pinned entries and file contents, initial slot placement, and successful reads on healthy copies. Non-Unix directory resolution, selection before pinning and path-based hard links during reuse remain outside the descriptor guarantee. This is a manual adapter model around the extracted kernels.

### Relative hard-link sources

Unix staging retains the prior envelope directory through reuse. linkat resolves the source under that descriptor. A replaced parent therefore cannot redirect it. The test checks original bytes and refuses an existing destination. Failed links still fall back to writing and successful links still need bounded byte comparison. [relativeInitial](lean/ReplicaRelativeLink.lean) derives the InitialReads premise of sameDirCTL by induction from indexed successful source and private link lookups, immutable inode transitions and bounded loads. Claude flagged shared-inode damage and process-relative destinations. The model assumes stable private staging paths (including the working directory for relative roots), actual link identity and no writes to shared inodes. Directory sync and non-Unix link resolution remain separate.

### Pinned staging operations

On Unix part and manifest creation, hard-link destination, comparison, unlink and staging fsync now share one descriptor. The replacement test exercises these operations after moving the staging directory. Following Claude's review, the adapter checks device and inode before rename and disarms TempDir cleanup after publication or detected substitution. [stageProjection and syncedStage](lean/ReplicaStageHandle.lean) project descriptor-relative operations to PrivateRun despite name changes and show the sync/identity gate preserves live bytes. This manual model assumes fresh allocation, descriptor semantics and successful sync durability. The identity check is separate from rename and cleanup. It cannot exclude concurrent replacement in those gaps. Non-Unix still uses paths.

### Linux publication without replacement

Linux uses renameat2 with RENAME_NOREPLACE under the same open parent that will be synced. Unsupported filesystems reject publication. A source ID mismatch rejects before rename. Following Claude's review, destination identity is checked again before the parent sync. A failure at this point is uncertain and requires reopen. [noReplace](lean/ReplicaNoReplace.lean) connects the extracted barrier order to the stage invariant and shows non-rejection requires an absent destination at rename, while publication also needs the matching post-rename observation and successful sync. The model assumes the Linux primitive enforces exclusion and descriptor identities are reliable. It does not make the two observations atomic with rename, protect against concurrent edits after verification or prove OS durability. Other platforms retain their existing rename semantics.

### Uncertain publication and the last acknowledgement

[unknownFolderCTL](lean/ReplicaUnknown.lean) starts with the pinned history and carries the identical last acknowledgement through copying, validation, stage sync and switching. Following Claude's review, unknownGates separates a missing/mismatched identity observation from a matching identity followed by failed parent sync. Both survival choices are checked without retirement. The selected folder must supply FolderEvidence for the corresponding branch. New part names come from the staged descriptor. This is a conditional physical recovery result: an arbitrary foreign directory substituted at the public name need not satisfy the directory cut or evidence. The abstract CTL theorem alone does not rule that out.

### Determining survival from a restart listing

[detectedCTL](lean/ReplicaUnknownScan.lean) determines the switching branch by membership of the fresh generation. Following Claude's review it uses distinct listings for the prior and restarted folders. Under an atomic change at the fresh name and unchanged other entries, the observed folder equals the corresponding cut. The listing permutation and uniform width follow from prior liveness, policy and duplicate-free complete public enumeration. No survival flag or enumeration order is supplied. The model still assumes unrelated entries are preserved, no foreign replacement, accurate classification of names and selected-folder read evidence.

### Canonical generation bytes

[parseIff](lean/ReplicaParse.lean) proves acceptance exactly for a nonzero generation rendered by name. The decimal fold is proved on reversed fixed-width digits. The parser bounds the natural number before conversion to u64 and checks canonical bytes including the suffix. Following Claude's review the Rust boundary cases include overflow, zero, malformed suffixes and all layouts at u64::MAX. This is a manual byte-level specification. It does not extract Rust string splitting, UTF-8 conversion, formatting or integer parsing.

### From directory entry bytes to CTL

[rawNamesCTL](lean/ReplicaRawNames.lean) connects the byte parser to detectedCTL. On Claude's advice the classifier rejects a failed UTF-8 conversion before checking private names. It recognizes exactly replicas.lock and the .replica- prefix as ignored entries. Public membership and absence of duplicate generations as full tuples follow from successful classification, complete canonical directory observations and unique raw filenames. Distinct layouts with one number are handled separately by namespace liveness and inspect. The model assumes the conversion result, file type and complete unique directory enumeration supplied by the OS. It does not prove that arbitrary input succeeds or that the Rust iterator implements mapM.

### Streaming restart selection

[streamFold](lean/ReplicaStream.lean) relates single-pass selection to batch classification, stateful validity and the fold underlying extracted newest. A malformed entry anywhere discards the current winner. streamCTL links the streamed target to the selected read and CTL result. Following Claude's review the induction generalizes policy, seen numbers and the current winner. The terminal error hides any insertion into seen on a rejected entry. This is a manual stream model. It does not extract map_while, flatten, BTreeSet or read_dir failures.

### Directory iteration errors

Following Claude's review, scan_generations separates fallible iterator consumption from directory classification. A regression test injects an error after a valid winner, checks that the original error is returned, and panics if the iterator is polled again. [firstFailure](lean/ReplicaScanEvents.lean) proves first-error precedence for any successful prefix and arbitrary suffix. cleanNewest relates clean scans to extracted newest, and eventsCTL transfers streamCTL to classified events. Errors are abstract tags. The iterator adapter remains manually modeled, and the successful CTL result still requires a complete, valid scan.

### Extracted fallible generation selection

The production reader now invokes proof-kernel try_newest directly on its fallible iterator. It passes one generation number with the width and layout, eliminating a second copy of the key. [ReplicaTryNewest](lean/ReplicaTryNewest.lean) proves the Aeneas loop implements scanEvents, including skipped entries and the first error, and relates successful scans to newest and uncertain recovery. The Rust tests inject failures at every position, including after an equal key. The first winner is retained for ties.

Claude pointed out that output equality alone cannot establish the absence of extra reads. [ReplicaPulls](lean/ReplicaPulls.lean) records calls to the extracted loop body over an arbitrary Source. An error after k successful events requires exactly k+1 calls, with no assumption on the state after that pull. The run count and result are unique. pullCTL transfers the recovered read and exact acknowledgement bound to a source supplying the classified entries. The model represents errors by tags and relies on the adapter delivering the stated observations. It does not extract std::fs, BTreeSet, UTF-8 conversion or the iterator implementation.

### Producing classified directory events

[producerTrace](lean/ReplicaProducer.lean) derives the Pulls trace for every finite raw list by modeling the reader's policy and finite set of seen numbers. It calls extracted classify, covering lock and private names, invalid names, width changes and duplicates. Following Claude's review, insertion precedes the policy check even on rejection. producerCTL now instantiates the extracted try_newest loop without assuming a classified-event trace. This is a hand-modeled adapter. Finset represents BTreeSet membership. The bytes, UTF-8 status, directory flags and successful enumeration still come from outside the proof.

### Directory order independence

[directoryPerm](lean/ReplicaPermutation.lean) proves identical results for any permutation of a finite raw listing, including malformed entries, mixed policies and duplicate numbers. Following Claude's review we transport successful parses as permutations and use unique generation numbers only after validation. The maximal entry then has a unique key and payload. The theorem concerns the modeled result, with invalid listings represented by one rejection tag. It does not assert identical pull counts or the same first OS error for different orders.

### Lazy directory metadata

Rust DirectoryPolicy now takes a one-shot file type callback. Following Claude's review the test panics if the callback runs for lock or private names or failed UTF-8 conversion. A required lookup error preserves its kind and leaves the policy state untouched. [probeDirectory](lean/ReplicaMetadata.lean) proves selection agrees with the raw-entry model when only required lookups succeed. probeRejected handles failure at an arbitrary position, collapsing errors to the rejection tag. The per-entry call count is modeled manually. OS file type accuracy and Rust callback semantics remain external.

### Extracting directory policy and duplicate handling

The Rust reader calls proof-kernel directory_step after lazy file type lookup and canonical parsing. Its width flag is false for three copies and true for five. The result distinguishes rejection, a skipped private name and admission. [stepEq](lean/ReplicaDirectoryStep.lean) proves equality with the previous producer including the next policy and seen numbers. admittedStep excludes admission without a parsed generation. kernelDirectoryCTL connects the extracted classifier and selection loop to uncertain restart. Claude flagged insertion before a width mismatch. Both the kernel and adapter tests check that the rejected number is recorded while the width stays unchanged.

[ReplicaSeen](lean/ReplicaSeen.lean) generalizes the finite seen set using one insertion law. With the same input sequence and corresponding initial sets, pullsIff transports the exact event trace in either direction. seenOrder separately compares outcomes across permutations. seenCTL starts each restart with an empty table. As Claude noted, the relation must also hold on rejected steps. The proof uses a functional projection, without requiring a particular table layout. The real BTreeSet implementation and the Rust adapter supplying lazy file types, UTF-8, canonical parsing and enum conversions remain outside extraction. The proof assumes successful set insertion operations and does not cover allocator failure.

### Concrete ordered-set witness

[treeLaw and treeCTL](lean/ReplicaSeenTree.lean) instantiate InsertsOnce with Lean Std.TreeSet Nat. The projection uses injectivity of the u64 value map. One containsThenInsert call returns previous membership, whose negation matches the first-insertion flag. The Rust adapter test compares the production BTreeSet to a first-occurrence list over 1,026 distinct values, repeated inserts and u64 boundaries. As Claude noted, the Lean ordered tree demonstrates the contract is realizable. No axiom is added for Rust BTreeSet. Its insert behavior is still a premise of the production correspondence.

### Extracted generation-number parsing

Rust now isolates bytes 4 through 23 of a generation name, passes the byte iterator and its length to proof-kernel generation_number, matches the trailing layout and checks canonical rendering. [sliceNumber](lean/ReplicaDecimal.lean) proves the extracted fold accepts exactly 20 ASCII digits whose value is nonzero and fits u64. Checked multiplication and addition refine natural arithmetic, and invalid or overflowing prefixes cannot become valid again. Following Claude's review, the kernel tests cover all 256 byte substitutions at each of 20 positions plus zero, overflow and length boundaries independently of formatting.

[readEq and decimalCTL](lean/ReplicaDecimalGate.lean) prove that composing the extracted number parser with the modeled layout and canonical byte check gives parseName, then substitute this producer into the restart theorem. This removes the old reliance on a mathematical decimal fold for the numeric conversion. Reading byte ranges, enumerating the bytes, matching the layout and formatting the name are still modeled adapter operations. Neither Rust string formatting nor the OS directory reader is extracted here.

### Restart byte offsets

[readBufferEq](lean/ReplicaNameOffsets.lean) derives the digit input and length directly from a buffer via Aeneas SliceIndexRangeUsizeSlice.get (4..24). Claude flagged that two split_at calls would diverge from production. The proof uses get itself, covers short inputs, and reduces to readEq, hence the same parseName used by decimalCTL. The wrapper is hand modelled. UTF-8 conversion, iterator adaptation, suffix matching and canonical formatting still need separate correspondence.

### Restart suffix access

[checkedNameEq](lean/ReplicaLayoutSlices.lean) refines parseName for every byte buffer. Following Claude review, the model uses Aeneas RangeTo.get and both RangeFrom.index operations. Success of the previous checks entails the bounds at 24 and 2, so even malformed input cannot cause a slice failure. Literal patterns are modelled as byte comparisons. This is a handwritten wrapper around the extracted decimal kernel and library models. Rust string conversion, formatting and OS names remain separate.

### Strict name decoding

[acceptedBytes and classifyBytesEq](lean/ReplicaNameUTF8.lean) connect accepted buffers to valid UTF-8 and strict decoding to kernelProduce. Every canonical byte is ASCII. The parser alone returns no generation on invalid encoding, while DirectoryPolicy.classify fails before checking even a staging prefix. Following Claude's platform caveat, these statements use Lean UTF-8 on byte names and assume the platform adapter implements that convention. They do not verify OsStr, Windows encoding, or the Rust formatter.

### Fixed-width generation rendering

[ReplicaFormat](lean/ReplicaFormat.lean) uses the production generation_digit extracted by Aeneas. The quotient and ASCII remainder specification iterates for arbitrary widths. Twenty steps followed by reversal reproduce the fixed decimal field, including leading zeros. The parser round trip excludes generation zero by design. Claude recommended differential tests at zero, decimal transitions and the u64 limit across all layouts. The Rust loop uses safe array iteration. Iteration, string assembly and suffix dispatch are modelled by hand. Directory ordering uses decoded numbers.

Following Claude review, renderedBuffer derives the 28-byte bound before constructing typedBlock, then proves exact byte identity and checkedName acceptance for each nonzero generation. This bounds the name component only, not the OS path.

### Generation string assembly

[ReplicaString](lean/ReplicaString.lean) derives canonical UTF-8 bytes from reverse iteration, character conversion and string concatenation in Lean. As Claude suggested, stringRoundTrip and stringUnique cover the complete name component including the suffix. This verifies the string model around the extracted digit step. Rust iterator and String internals and OS path comparison remain outside it.

### Mutable digit traversal

[fillSpec](lean/ReplicaDigitCursor.lean) models the mutable array iterator with written and remaining cells. Following Claude review it preserves the written prefix and derives the final quotient for every remaining length. At twenty cells the quotient is zero regardless of initial contents. cursorStrict connects reversal and strict decoding. This is a cursor model of traversal, not extraction of Rust standard library iterators.

### Generated directory scans

[renderedCTL](lean/ReplicaRenderedScan.lean) specializes decimalCTL to listings produced by the formatter model plus lock and staging entries. Successful classification follows from this shape. Following Claude review, renderedPerm handles reordered entries and renderedClassify separates reserved names. The namespace shape is a condition, not a guarantee about arbitrary foreign files. OS uniqueness, completeness, atomicity and evidence bounds remain explicit.

### Listing at uncertain publication

[listingCTL](lean/ReplicaListingCut.lean) derives classification, uniqueness and completeness after a cut from a distinct rendered baseline covering the live list, plus an OS permutation of that baseline with the fresh name iff present. The baseline may include surviving private entries. Claude highlighted freshness and disjointness, proved here from the live bound and reserved names. Atomic namespace visibility, stable enumeration and durable content evidence remain explicit. This specializes the earlier theorem and does not prove filesystem behavior.

### Live namespace construction

[liveListingCTL](lean/ReplicaLiveListing.lean) builds the baseline from Live, one lock and distinct staging tails. Induction proves positivity even after retirements and permutations. Canonical parsing gives distinct published names. Prefix separation and UTF-8 injectivity establish byte-level uniqueness. Claude highlighted that byte identity does not model OS case folding. The stated listing order premise still requires faithful enumeration of this namespace.

### Generation allocation

[nextGenerationCTL](lean/ReplicaNextGeneration.lean) derives freshness from the extracted newest fold over live public entries and the Aeneas checked addition model. As Claude suggested, firstNumber checks the empty baseline separately. nextSpec proves overflow exactly at u64 max. The wrapper models the current number by a scan. Production caches current, so cache consistency and the early return before IO remain separate obligations.

### Cached generation

[cacheInvariant](lean/ReplicaCache.lean) proves the full active generation equals the live maximum, even if retirement leaves the old directory. Uncertainty permits either namespace outcome and blocks reuse until reopen. Following Claude review, cacheBlocked identifies both the failed flag and u64 exhaustion. cacheCTL uses the cached successor. The history models completed outcomes by hand, assumes successful open on a live namespace and does not yet derive the transitions from barrier execution.

### Stateful publication adapter

[barrierHistory and barrierCacheCTL](lean/ReplicaCacheBarrier.lean) derive the cache transitions from extracted publish with a hand-modelled callback on an active handle. Claude questioned retirement errors. The Rust caller ignores the cleanup result after parent sync. retirementFailure proves that a false Retire callback still leaves Published and the new cache. Rename failures assume no publication. Crash visibility and physical removal remain environmental inputs. The proof covers callback returns, not arbitrary interruption inside a syscall.

### Callback errors

[callbackSpec](lean/ReplicaBarrierError.lean) projects the error-recording callback to cacheBarriers for the extracted publish function. Following Claude review, onlyFailure proves that collecting all failures yields exactly the optional recorded barrier. callbackReturn proves the fallback error is unnecessary and that SyncParent alone corresponds to uncertainty. Tags model provenance, not concrete io::Error values or effects within a syscall.

### Unix staging cleanup

[cleanupSafety and cleanupCTL](lean/ReplicaStageCleanup.lean) connect callback provenance to the normal Rust return guard. Only rejection with a successful device and inode match permits removal. Any prefix of child unlinks preserves live bytes and other directories. Uncertainty preserves the post-rename state through cleanup. As Claude noted, the model assumes stable unique file identities, exclusive control from lookup through unlink, and unlink without mutation of shared content. It excludes panic unwinding, non-Unix path comparison and host filesystem guarantees.

### Explicit staging lifetime

[onlyExplicit](lean/ReplicaExplicitCleanup.lean) models the kept staging path. Without finish the cleanup step is identity. Normal finish refines the earlier Unix guard and CTL proof. Claude flagged path rebinding and orphan growth. A failed pin, interrupted attempt or failed cleanup may intentionally leave ignored private data, without automatic sweeping. Exclusive control through removal remains required. Non-Unix path-only checks are unchanged. This models cleanup after keep, not arbitrary panic safety of the database or Rust Drop internals.

### Leftover directories

[orphanScan](lean/ReplicaLeftovers.lean) preserves even an error result under arbitrary permutations with extra staging entries. leftoverCTL derives the pull trace for the enlarged list. Claude recommended separating reserved names from arbitrary files. stageTemp covers the actual prefix plus any UTF-8 suffix. The result assumes successful enumeration of those entries, and does not bound space usage or guarantee allocation under disk exhaustion.

### Linux pinned cleanup

[linuxFinishSafety](lean/ReplicaPinnedCleanup.lean) permits arbitrary rebinding of the staging name between descriptor-relative child unlinks. Partial sweeps preserve live bytes and all other directories. pinnedCleanupCTL connects uncertain outcomes and leftovers. Claude highlighted the final name-based REMOVEDIR race. detachOnlyEmpty models its empty-directory condition separately, including a replacement with a different identity. Exclusive root control is still required for creation, pinning, publication and final removal. Tests exercise rebinding, hard links, symlinks and refused recursion. The syscall adapter is hand modelled, with no assumption of complete enumeration. Other platforms retain the previous cleanup path.

### Final detach after revalidation

[FinishTrace](lean/ReplicaFinalDetach.lean) refines linuxFinish with the final removal event. Following Claude review, the model fixes the parent handle, permits changes of the name binding only, and assumes the kernel atomically rejects nonempty targets. replacementEmpty and emptyReplacementPossible characterize the race. dirs denotes child maps by identity, including detached objects. Preserved bytes are live regular-file contents. The removed entry, directory metadata, ACLs and namespace durability are not preserved by this claim.

### Pinned retirement

[retireWinner](lean/ReplicaRetirement.lean) combines extracted publication with a model of partial descriptor-relative retirement. Claude highlighted identity aliasing, so Linux checks both device and inode against the published handle and verifies the old name. Skipped or incomplete removal preserves active children, shared bytes and newest selection. Both new tests also passed on WSL ext4. The model permits name rebinding during child deletion but assumes stable handles, an exclusively managed namespace for publication, and standard unlink semantics. The old handle may follow a moved directory. Non-Linux retirement remains path based.

### Retirement and restart selection

[retirementScan](lean/ReplicaRetireScan.lean) connects a published callback result and partial sweep to try_newest on rendered names in any order. The old directory can be absent or still listed with any subset of children. Claude raised fallback behavior. invalidStopsScan verifies that an unclassifiable entry fails the scan in every order. This requires faithful enumeration and consistent policy on the success path. Selection alone does not establish that a selected payload passes validation.

### Local recovery evidence

[retireEvidence](lean/ReplicaLocalEvidence.lean) transports FolderEvidence across a pinned sweep without requiring the old directory to survive intact. Claude recommended a separate transport lemma. traceLocal shows that publicSlots uses only the selected directory. The same manifest observations, decoder and media fault budget are retained. This does not cover additional corruption during retirement.

### Retirement to payload recovery

[retireRecoveryCTL](lean/ReplicaRetireRecovery.lean) uses evidence for the active folder before cleanup. It returns the actual selected generation, slot relation, vote, readFull bytes, decoded version and CTL guarantee. It applies to every modelled sweep prefix with the old directory visible or absent. As Claude noted, manifest rows and the fault budget are still inputs. The result covers log and differential FolderEvidence and assumes a stable listing.

### Manifest row construction

[observedEvidence](lean/ReplicaManifestRows.lean) constructs FolderEvidence for the inode-derived rows from stored slot outputs, distinct slot identities, fault budget and directory trace. Faulty rows remain unrestricted. Following Claude review, readRefines compares an arbitrary successful bounded ReadChunks trace to this specification given accurate metadata on the same observed file. This does not prove OS read success, slot lookup identity or absence of additional faults.

### Disk-derived manifest observations

[diskRows](lean/ReplicaDiskRows.lean) specializes diskEvidence to observedRows. publishSequence and acceptedStore supply slot outputs, acceptedCapacity supplies the bound, and mediaOfRows constructs the healthy read witnesses. No separate reads premise is needed for this model. Claude flagged that accepted writes alone do not imply durability. The stored disk correspondence, stable inode observations, reader limit, fault budget and part reads remain explicit.

### Disk and callback agreement

[diskCallbacks](lean/ReplicaDiskCallbacks.lean) proves agreement via the common barrier projection and callback totality. Following Claude review it distinguishes Published from Uncertain and does not infer success from totality. diskRestart ties published runs to the extracted restart scan under retirement and listing assumptions. Rejection and interrupted callbacks are outside this projection.

### One published disk execution

[publishedDiskCTL](lean/ReplicaPublishedDiskCTL.lean) uses one encoded trailer and one Published disk execution for both callback state and manifest read evidence. Following Claude review, it derives byte preservation across partial retirement from retireFrame. It assumes the pre-retirement disk and inode mapping, consistent part observations, codec laws, bounded faults, stable enumeration and the migration history. This theorem does not cover an interrupted publication.

### Uncertain disk callbacks

[uncertainGates](lean/ReplicaUncertainCallbacks.lean) derives stage sync, successful checked rename and the precise SyncParent error tag from the disk run. A failed post-rename identity check or failed parent sync suffices for the final barrier to fail. As Claude noted, neither successful rename nor current visibility implies persistence. The recovery branch must use a post-crash listing.

### One uncertain disk execution

[uncertainDiskCTL](lean/ReplicaUncertainDiskCTL.lean) derives callback failure, blocked allocation, restart selection, bounded scan, full decoding and CTL safety. Following Claude review, the old listing and allocation prove the new name was unused. If the name survives, the new disk correspondence, fault budget and observed parts apply. Otherwise old FolderEvidence is transported through the unchanged older namespace. Atomic old-or-new visibility, stable enumeration, codec correctness and the migration history remain assumptions. The new image need not survive rollback.

### Exact rollback target

[exactUncertainCTL](lean/ReplicaRestartChoice.lean) proves that the predecessor and successor differ and identifies the exact scan result. Following Claude review, cachedMaximum derives uniqueness from the scan invariant. Evidence at the cached predecessor suffices on rollback. This is an equivalent specialization of the previous evidence requirement. It assumes an existing active cache and excludes first creation.

### First creation

[firstScan and firstRetry](lean/ReplicaFirstCreate.lean) distinguish absence from generation one for any listing order with valid private leftovers. Invalid entries never permit creation. The admission check assumes successful lock and scan infrastructure. The Rust test exercises 32 combinations of four layouts, two widths and four process exits, checking bytes, identity and duplicate rejection. As Claude emphasized, process exit retains kernel state and does not simulate power loss. The Lean listing model permits either visibility outcome and does not itself establish payload durability.

### First publication barriers

[firstDiskWire](lean/ReplicaFirstBarrier.lean) ties the first generation layout to the encoded header and proves every accepted slot in the final disk image contains that wire. Claude identified that diskPublisher models slot bytes only. Initial namespace emptiness and reboot enumeration are represented by the firstListing contract, independent of the slot disk. The completed callback proof permits no generation after rejection, either outcome on uncertainty and generation one after parent sync. It excludes an interrupted call with no returned outcome.

### Initial crash prefixes

[prefixRestart](lean/ReplicaFirstPrefix.lean) starts with an empty public namespace. An interrupted slot can contain arbitrary bytes. Publication requires a full DiskSequence, and sequenceWire derives the exact bytes from each extracted slot operation. The listing projects the names of the same disk bindings. Following Claude review, successful synchronization, atomic rename, stable enumeration and no later media damage are explicit model boundaries. The terminal private case cannot resume an incomplete file. This concerns manifest envelopes for split layouts and does not yet establish part-file decoding.

### Fresh retry slots

[acceptedFresh and retryAfterFailedSync](lean/ReplicaFreshRetry.lean) derive freshness for every manifest slot from successful exclusive creation in the disk model. As Claude noted, any occupied bytes block reuse, including arbitrary damaged data. A retry starting with the failed file present preserves it. This models Rust CREATE plus EXCL or create_new, not physical sector allocation, persistence of unsynced bytes, or identity reuse after unlink.

### Initial vote after interruption

[prefixVote](lean/ReplicaFirstVote.lean) combines the prefix namespace with the extracted size vote, exact slot vote and envelope decoder. It assumes synchronized stored bytes for the visible branch and a strict minority of bad inodes. As Claude noted, the recovered body is the original payload for Whole but only the manifest for split layouts. Private torn writes are invisible. Unbounded post-sync damage is outside the proof.

### Local damage bound

[localPrefixVote](lean/ReplicaLocalVote.lean) replaces whole-disk correspondence and global bad-inode bounds with healthy-slot equality and a strict minority counted over the current slot range. No separate vector-size premise is used. As Claude noted, damage is not detected by a trusted classifier. Bad rows may vote arbitrarily. The healthy rows already form a strict majority for one exact wire within a single observation. This is not a cross-time Byzantine quorum argument. Distinct physical slot identities and stable healthy reads remain model boundaries.

### Delayed writes from abandoned attempts

[latePrefixVote](lean/ReplicaLateWrites.lean) allows arbitrary late bytes on occupied identities. sequenceFresh derives disjointness, and occupiedPersists lifts earlier writes through repeated successful or failed slot actions. Following Claude review, this history excludes unlink and identity reuse. It concerns logical file objects, not recycled inode numbers or stale path lookups. Later writes to active slots still require the local fault bound.

[reusedPrefixVote](lean/ReplicaObjectReuse.lean) projects completions through held handles to LateWrites after arbitrary prior attempts and unlink events. Capture can occur after any attempt, including failures. Following Claude review, current-object writes still land and only older lifetimes disappear from the current view. Epochs model Unix object isolation under exclusive creation, never truncate-in-place or persisted identifiers. The Unix regression delayed_manifest_write_after_name_reuse exercises both handles. This covers the live binding through retry, conditional on the recovered healthy slots matching that view. Unsynced directory rollback across crashes remains separate.

[bindingPrefixVote](lean/ReplicaBindingCrash.lean) permits each name to recover any binding since its last successful directory flush, including absence and intermediate edits. As Claude recommended, completions retain the pre-crash lifetime and only healthy reads use recovered bindings. The model requires a stage barrier, subsequent edits outside the slot range, and OS persistence of synced bindings and healthy file bytes. The parent rename still has its own visibility decision.

[stageHistoryVote](lean/ReplicaStageHistory.lean) records the stage barrier in extracted publish for both replica widths. Visible outcomes imply successful SyncStage and Rename. Folding later unrelated edits derives DirTrace. Following Claude review, pending visibility comes from a parent binding choice, with both alternatives possible for Uncertain. The initial parent choices still model atomic rename and parent sync by outcome. Matching the crash phase to the callback outcome and connecting real slot effects to the same callback execution remain obligations. Rejected cases make no claim about private staging contents.

[jointHistoryVote](lean/ReplicaParentHistory.lean) follows Claude's recommendation to record both directories together. Successful rename prepends the new binding, successful parent sync keeps only the latest. jointProjection derives the first-create alternatives and both previous recorder results from one extracted run. A single crash selects entries independently within this overapproximation. Directory semantics remain external. The phase and disk sequence still need to be tied to the callback run.

[diskHistoryVote](lean/ReplicaDiskHistory.lean) derives FirstPrefix, phaseMatches and the joint recorder execution from extracted diskPublisher for Published and Uncertain. Claude recommended replaying the same slot results into a closed recorder state via publishSequence. This removes independent phase and recorder assumptions. Healthy byte reads, bounded faults, listing fidelity, object isolation and sync semantics remain external. Rejection needs separate handling because an occupied slot may fail before its scripted attempt.

[rejectedDiskRetry](lean/ReplicaRejectedHistory.lean) obtains an actual barrier oracle from state-threaded slotAction, including exclusive-create failures. Following Claude review, actualBarriers also proves AttemptsFrom for the returned disk in each short-circuit branch. Unexecuted oracle entries have no disk effect. The parent remains absent and a faithful first listing allows retry. Assumes initial absence, no competing publisher and atomic failed rename. No healthy-slot or voting hypothesis is needed for rejection.

[retryTraceVote](lean/ReplicaRetryTrace.lean) uses one history of rejected diskPublisher calls and unlinks. Following Claude review, captureCut transports any occupied object at any recorded cut to Held by induction. Multiple delayed writes in any order then project to completions for the accepted retry. This proves safety conditional on an accepted retry, without assuming progress. Cuts are between operations within a live namespace. The crash and healthy-read assumptions of diskHistoryVote remain.

[interleaveCutWrites](lean/ReplicaRetryTrace.lean) extends a trace using only captures from its current prefix, avoiding future captures flagged by Claude. The underlying delayed step permits arbitrary replacement bytes on currently occupied objects. interleavedDomain and interleavedAction preserve occupancy and slot outcome under fixed attempt inputs. No lifetime continuity is claimed across a crash.

[delayedPublication](lean/ReplicaRetryOutcome.lean) uses the occupancy relation suggested by Claude. replaySlot preserves it and the success bit. replayDisk threads it through extracted publish, including early exits for both widths. This fixes the I/O script and other barriers, without equating arbitrary old contents. A rejected replay extends the same trace. Crash rollback requires a separate lifetime boundary.

[firstCreationResolve](lean/ReplicaBootChoice.lean) follows Claude's case split. Of the non-rejected outcomes, only Uncertain can recover an absent parent. Absence restores the empty public listing up to private names and permits creation. A surviving binding prevents recreation and yields EnvelopeRead under the local fault bound. rejectedBoot covers failed attempts separately. Parent durability and faithful enumeration remain filesystem assumptions.

[repeatedRollback](lean/ReplicaBootEpoch.lean) chains rejected and accepted disk runs using the exact previous createPermitted guard suggested by Claude. Each attempt uses a newly pinned, empty local directory as in PublicationStage::create. No handle survives restart. A visible terminal event carries the concrete envelope proposition and first cache history. failedStageEpoch witnesses rejection. This assumes exclusive creation, settled recovery without later resurrection of discarded renames, faithful listings and healthy reads within budget. It excludes scan errors and does not imply eventual success.

[rescanEnabled](lean/ReplicaPrivateRetry.lean) addresses Claude's listing continuity concern. Between recovery and the next guard, PrivateChanges permits repeated insertion, removal and reordering of classified private entries while preserving public entries. The new scan enables retry exactly for BootAbsent. rescannedRecovery transports the entire chain conclusion. External public mutations, late resurrection of a discarded rename and scan I/O failures are outside this relation.

[damagedEpoch](lean/ReplicaBootMedia.lean) instantiates BootEpoch with the first one or two slots faulty and arbitrary fault rows. Following Claude review, checkedStageBytes obtains the vector bound from the extracted capacity check and the actual sequence wire. No separate size, healthy equality or fault-count premise is needed for this constructed medium. This is a model instance, not a theorem about physical disk stability.

[bootAlternatives](lean/ReplicaBootAlternatives.lean) constructs concrete parent and slot bindings and listings without later directory edits. Following Claude review, absence is constructed only for Uncertain. Both accepted outcomes admit a visible envelope vote at maximum modeled damage. rollbackWitness builds arbitrarily many retry epochs before a terminal event. This still requires a checked disk run and valid encoding.

[scriptedRecovery](lean/ReplicaBootRun.lean) removes the accepted-run premise for successful scripted slots. Following Claude review, constructSequence derives freedom of the next address from freshStage and sequenceStore. bootBarriers fixes stage, rename and cleanup success and varies parent sync. The proof constructs a vote and arbitrary finite rollback traces in the uncertain case. Encoding, capacity and successful slot scripts are still inputs.

[fullEventRecovery](lean/ReplicaBootEvents.lean) derives completed for each slot from extracted complete_loop and stage_slot. As Claude suggested, empty segments consume nothing. Transfers tracks an arbitrary suffix and previously written bytes. This replaces successful slot hypotheses with a concrete script. Create and sync succeed in this witness, with encoding, name and capacity still inputs.

[partitionRecovery](lean/ReplicaBootPartitions.lean) accepts independent partitions per slot and segment as recommended by Claude. Each count is positive, each segment sum is exact and interruptions precede individual writes. byteCoverage gives a one-byte instance even for empty inputs. This covers finite successful transfers, not unbounded interruptions or terminal I/O errors.

[failedBodyEpoch](lean/ReplicaBootFailure.lean) constructs a rejected restart after a full header and one optional positive body write, followed by finite interruptions and Error or Written 0. Claude highlighted the strict cut bound. partialStop requires remaining bytes and preserves the unused event suffix. failedBodyRun computes the private disk including the empty-prefix case. This witness targets the first slot only.

[chunkStop](lean/ReplicaChunkFailure.lean) computes exact prefixes after arbitrary positive chunks and finite interruptions, preserving the unused script suffix. As Claude noted, zero progress before any data uses an empty chunk list and the sum must be strictly below the segment length. chunkHeader, chunkBody and chunkTrailer yield StopsAt for the extracted private slot. No disk persistence of rejected bytes is asserted.

[stoppedRestart](lean/ReplicaAnyFailure.lean) connects StopsAt at any valid index to the rejected disk, partial bytes and empty public scan. Following Claude review, sequenceOutside covers addresses below the base as well as subsequent slots. The private disk is the execution image before cleanup. The public restart does not require those bytes to persist.

[syncFailureRestart](lean/ReplicaSyncFailure.lean) derives the full private execution image through the failing slot for arbitrary valid partitions and finite interruptions. Following Claude review, rejection follows from the sync result and public binding, independently of byte completeness. No durability is claimed for unsynced bytes. The next attempt must use a fresh stage.

[freshStageVote](lean/ReplicaFreshStageRun.lean) follows Claude's suggestion to run the extracted publisher on a nonempty initial disk. bootOnFree generalizes bootRun. bootRowsLocal transfers the vote from an empty reference disk by equality on selected slots only. The outside frame covers all other addresses. Ranges are logical object addresses, not filesystem offsets.

[retainedRetry](lean/ReplicaRetainedRetry.lean) places the next logical range after the old width, with arbitrary corruption or loss of previously occupied slots. The vote reads the resulting shared disk. As Claude noted, both attempts can carry the same generation name. The Unix regression complete_private_generation_cannot_vote_on_retry moves a valid generation into private staging, retries with different bytes and removes the maximum tolerable number of new manifests. Both widths and four layouts pass. Faithful private/public listings and directory isolation remain assumptions. This test models leftovers, without injecting a sync failure.

[rejectedRescan](lean/ReplicaRejectedRescan.lean) drops private binding and payload evidence for a rejected restart. The parent projection and classified listing edits suffice. Unix sync_failure_before_cleanup_allows_fresh_retry injects a test-only adapter failure before sync_all for all 32 layout/width/slot combinations. Following Claude review each case checks the slot prefix, process exit before cleanup, retry bytes and error propagation in a separate normal return. This is process failure testing, not power-loss simulation.

[openWholeBoot](lean/ReplicaWholeBoot.lean) turns existential EnvelopeRead evidence into a deterministic openWhole result and first cache history, following Claude review. The Lean adapter reconstructs the typed header from the selected name, chains extracted routines and returns the Whole body unchanged. It models successful control flow, not Rust error identity, lock acquisition or OS reads. Other unit kinds require a separate decoder.

[createdDiskCTL](lean/ReplicaWholeBootCTL.lean) joins a checked first publication and visible listing to decodeWhole on constructed damaged rows. Published uses cleanup and a surviving Uncertain uses switching. As Claude recommended, validity, revision floor and AG follow from the corresponding History and restartSafety. The outer payload decoder must map the written body to the generation-one bundle. The version number is supplied by the model. This does not establish the History or claim recovery of an absent first generation.

[observedBootCTL](lean/ReplicaObservedBootCTL.lean) consumes manifestRows with local faults and the joint parent decision. Following Claude review, the absent Uncertain branch gives no decoded version and permits retry. Only the surviving branch concludes target safety. retainedRetryCTL covers the separate constructed retry with stale bytes. History, outer codec correspondence, faithful listings, healthy slots and the local fault bound remain explicit.

[secondDiskStep](lean/ReplicaSecondBoot.lean) ties the planned successor to the actual header, policy, slot script and cache transition as Claude recommended. The first Whole open determines the checked increment, while the next unit may vary. All non-rejected slots carry the planned wire. diskCacheStep also covers early rejection using the state-dependent barrier oracle. The parent survival and retirement choices still parameterize cacheCut.

[secondReopen](lean/ReplicaReopenCut.lean) uses the first Whole read and the matching disk execution to derive cache reopening, decimal scan and checked next generation across all outcomes. The old handle is blocked on Uncertain. As Claude noted, this result is conditional on a listing of the modeled cut. It does not establish physical retention or readability of the new generation.

[preserveOlderVote](lean/ReplicaPublicationFrame.lean) lifts the occupied-object frame through every extracted publisher branch. Following Claude review, slotFrame covers rejected partial writes without assuming an unchanged disk. Existing votes persist for the same fault observations. Separate retirement, external corruption and namespace durability are outside this execution frame.

[secondFallback](lean/ReplicaSecondFallback.lean) obtains the new name's possible bindings from the same disk execution via actualBarriers and jointRecorder. Following Claude review, the earlier sequence and vote refer to the same disk. Absence returns the old Whole body and permits reuse of generation two. A surviving name advances allocation. The model assumes a faithful listing, unchanged old fault observations and retirement only in the published branch.

[changingFallback](lean/ReplicaChangingFaults.lean) derives the old vote from an accepted first disk publication. Following Claude review, initial and later Observation values have independent bad sets and fault rows. Only healthy slots must match their respective disk views. observedSequence uses the occupied-object frame to recompute a vote without transporting an old fault list. Directory fidelity and the per-read majority remain premises.

[wholeSwitchCTL](lean/ReplicaWholeSwitch.lean) connects both extracted publications, allocation, parent choice, rescan and independently observed rows to decodeWhole. As Claude suggested, selectedWholeCTL passes the recovered visibility flag to restartSafety. The selected generation is checked against its bundle. Assumes the corresponding History, generation-one and generation-two codec mappings, faithful listing and a healthy majority on each read. It covers Whole to Whole and does not derive physical directory durability.

[wholePlanSpec](lean/ReplicaWholePlan.lean) generalizes planning beyond the first two generations. Following Claude review, WholeHead carries cache history, replica policy, occupied slots and votes for every admissible observation. headFromSequence derives it from a written sequence. The planner either stops at U64.max or constructs a checked next header with the inherited width. Observations and faithful enumeration are still inputs.

[wholeStep](lean/ReplicaWholeStep.lean) preserves WholeHead for arbitrary starting generations. Following Claude review, the planned destination is explicitly Whole. Separate branches carry their own slot range, header and body. Fresh reads of the old range use the publication frame. The new range uses its actual successful disk sequence. Visibility must still agree with the outcome.

[wholeStepCTL](lean/ReplicaWholeStepCTL.lean) generalizes the two-generation result. As Claude recommended, the conclusion keeps the exact generation equation and the selected WholeHead for reuse. The logical revision floor comes from History, independently of publication numbering. SafeOpen is conditional on an admissible observation and faithful listing. The outer codec and phase history remain inputs.

[traceInvariant](lean/ReplicaWholeTrace.lean) follows Claude's state-record approach. Each round contains the actual planning and publication equations, with its recovered parent checked against the recorder. The trace derives WholeHead, exact surviving advance count and the u64 bound. traceReadable needs a faithful listing and admissible observation. No liveness, physical cleanup or cross-round logical revision claim is made here.

[checkedRead](lean/ReplicaCheckedTrace.lean) addresses the potential empty observation type identified with Claude. checkedSeed establishes representability from a published first execution. Each checked round preserves it or derives it from the new capacity check. readSample constructs a concrete observation with maximum modeled damage. This removes the observation premise for this trace class and fault placement, without claiming every filesystem delivers those observations.

[historySafety](lean/ReplicaWholeTraceCTL.lean) follows Claude's revision-indexed trace design, distinguishing recovered versions from acknowledgements. The next source equals the previous recovery. The decoder is fixed and each step supplies its own History and codec equations. Every publication report proves the concrete damaged read, validity, acknowledgement bound and AG. Exhaustion stutters. This does not derive the input histories or prove progress.

[ReplicaPhasePath](lean/ReplicaPhasePath.lean) constructs the protocol edges from pinned to pinned (rejection), switching (uncertain) or cleanup (published). Only a published update changes the acknowledgement. Following Claude’s provenance review, publicationResume uses restart and a legal next pin to derive source continuity. Rejection abstracts pre-rename effects. Storage pin fidelity and decoding remain external.

[ReplicaLinkedHistory](lean/ReplicaLinkedHistory.lean) uses the recorded parent to prove sideEq, resolving the visibility gap Claude flagged. linkedProjection derives both the history and version continuity by induction, hiding intermediate reports. linkedTerminal applies historySafety at any final round without assuming a future pin. The checked round, source and target codec equations and actual store pin across rounds are still inputs. Equal revisions alone cannot establish a store pin.

[ReplicaCodecCarry](lean/ReplicaCodecCarry.lean) follows Claude’s suggestion to prove transport first. Carried.begin takes the initial decode once. Carried.step uses the selected body, number and pinned store to carry metadata without another source codec premise. Carried.exactGeneration ties the decoded generation to the initial number plus retained publications. Terminal CTL recovery still needs the proposed target codec equation and checked execution. Actual filesystem fidelity remains external.

[ReplicaSelectedCodec](lean/ReplicaSelectedCodec.lean) makes target decoding conditional on the recovered parent. Following Claude’s warning, retainedSource uses the observed side, since an uncertain outcome can retain either version. selectedSafety covers arbitrary permitted observations and listings. selectedCarry transports the selected codec through a store pin. Rust treats the inner payload as opaque.

[ReplicaSelectedTrace](lean/ReplicaSelectedTrace.lean) composes conditional decoding with checked executions, a pinned history and the starting revision floor. As suggested by Claude, metadata varies per step and the same pin transports both history and bytes. The terminal theorem needs no successor pin and applies to any permitted listing and read observation. The target codec remains necessary only when the new parent survives.

[ReplicaEncodedTrace](lean/ReplicaEncodedTrace.lean) implements the induction and codec boundary proposed in Claude’s review. A partial encoder may reject oversized values. EncodedTrace.fold derives the selected invariant from the initial encoded body and writes retained by the recorded parent. EncodedTrace.read applies CTL safety without a future pin. This is a conditional corollary. The application must establish the codec law and identity of the supplied buffers. No concrete Rust serializer or OS semantics are proved by this interface.

[ReplicaParentImages](lean/ReplicaParentImages.lean) derives both reads for a given checked uncertain execution and encoded target. Following Claude’s review, bothIffUncertain excludes rejected and published outcomes. The Rust test both_parent_images_after_rename stops a child after rename with three and five replicas, reopens the new generation, then simulates a lost directory entry by moving it outside the database and verifies recovery and retry. This does not simulate physical power loss or prove existence of a complete Lean disk execution. Failed rename is assumed to leave the old namespace.

[ReplicaParentBarrier](lean/ReplicaParentBarrier.lean) proves the extracted disk publisher returns Uncertain exactly for a successful slot sequence, stage, stage sync and rename followed by a failed SyncParent barrier. bothIffFailure connects this to the two parent images. Claude noted that Linux identity verification can also fail at this barrier. The thread-local hook exercises both errors through the production error conversion, verifies the stale handle refuses reads and writes, and reopens on three and five replicas. OS durability and failed-rename semantics remain external.

[ReplicaRenameError](lean/ReplicaRenameError.lean) supersedes the failed-rename assumption for publication. A preflight rejection permits cleanup. A syscall error latches the original error and forces the next barrier to fail without a parent sync. The extracted publisher then returns Uncertain. Following Claude’s review the adapter distinguishes Linux identity checks from the syscall and tests both possible effects, handle invalidation and retry. The proof models the adapter by hand and assumes an atomic old or new namespace, exclusive ownership and stable synced data. Private stages can remain after ambiguous failures.

[ReplicaLatchStep](lean/ReplicaLatchStep.lean) and [ReplicaLatchedDisk](lean/ReplicaLatchedDisk.lean) extract the stateful Rust publication guard as suggested by Claude. latchBlocked preserves the device state without invoking Perform. latchRefines proves equivalence of the uncertain result and exact disk for a lost rename reply with three or five slots. latchedRecovery constructs the checked round and both CTL reads without assuming an adapter equation. The shell still classifies OS errors, and the disk model supplies slot attempts and barrier responses. The application codec, atomic namespace and durability assumptions remain.

[ReplicaReplyProjection](lean/ReplicaReplyProjection.lean) proves exact outcome and disk equality after projecting away the internal latch. Following Claude’s review, parent sync failure uses Lost and yields Uncertain even though the latch itself is Failed. Retire failure can leave a Failed latch with Published. projectedRead constructs a checked round for any allowed recorded parent and needs target encoding only if the parent advanced. The proof starts with a fresh latch per attempt as in the Rust shell. OS reply classification and parent durability remain external.

[ReplicaTotalPublish](lean/ReplicaTotalPublish.lean) follows Claude’s recommendation to retain projectedRead and add totalRead. It derives trailer construction and an extracted publication execution, including rejection, from arbitrary attempts and barrier responses. It covers every modeled parent and retirement choice. Nonempty parent choices do not prove OS exhaustiveness. The earlier read theorem now also ties the retirement flag to its witness.

[ReplicaPlannedRead](lean/ReplicaPlannedRead.lean) derives the initial read sample and plan from the checked trace and initial validity and capacity. Following Claude’s review, exhaustion preserves SafeOpen on the unchanged disk, and every live result preserves validity and extends EncodedTrace given a successor pin. Each attempt starts with a fresh latch. Listing completeness, permitted parent images, pins and retained application encodings remain assumptions.

[ReplicaDirectoryWalk](lean/ReplicaDirectoryWalk.lean) tracks consumed and remaining entries. As Claude noted, complete walks are equivalent to permutations. The additional interruption theorem connects a normalized error at any prefix to extracted try_newest, including after a candidate was seen. Complete walks recover the same head and instantiate SafeOpen. Stable snapshots, truthful EOF and OS error delivery remain external. The walk equivalence itself does not reduce these assumptions.

[ReplicaRootSync](lean/ReplicaRootSync.lean) covers any remaining parent after finite retries, including both uncertain images, as Claude recommended. Failed sync can retain all candidates or a nonempty subsequence. Only an effective durable flush fixes one image. An OS success after an earlier I/O error is not proved to provide this guarantee. The model starts with the lock entry present, assumes a stable root and no intervening publication, and abstracts acquisition order. The Rust test injects failures before root sync and checks lock release, invalid listing refusal and subsequent reopen. It does not simulate physical power loss.

[ReplicaAcquireProbe](lean/ReplicaAcquireProbe.lean) connects normalized metadata probes to the stateful extracted scanner, creation refusal, planning and CTL reads. A Rust regression checks that an error after a candidate stops iteration. Following Claude’s review, AcquireAttempts tracks earlier sync errors in proof history. A retry after failure cannot narrow the candidate set in this conservative model. This flag is not stored by Rust. The bridge still assumes locked path identity, faithful metadata and a stable directory during enumeration. No guarantee for subsequent writes on a failing device is inferred.

[ReplicaPinnedScan](lean/ReplicaPinnedScan.lean) proves exact filtering of dot and dot-dot entries preserves generation selection and CTL recovery. Other names and errors reach the classifier. As Claude suggested, Linux uses Dir::read_from and relative no-follow stat calls on the synced root, checking device and inode for root and lock before sync and after scanning. Tests cover replacement, links, hidden names and invalid UTF-8. The syscall wrapper is manually modeled. OS enumeration completeness, stable contents and path identity after the final check remain external. Other Unix targets retain the path-based fallback.

[ReplicaHeldRoot](lean/ReplicaHeldRoot.lean) models device and inode identity, guard failure and generation lookup. Following Claude’s review, Linux reads use pin_at on the retained descriptor. Publication duplicates it and verifies staging identity before writing. Tests cover live root and lock replacement across four layouts. The frame theorem allows rebinding above an unchanged held directory. CTL recovery still requires the selected generation and slot rows to match the observation. The model does not prove syscall semantics, prevent changes inside the directory, or guarantee that path-based staging creation cannot race a rename. Other Unix platforms retain path lookup.

[ReplicaStageAt](lean/ReplicaStageAt.lean) models private reservation relative to the held root. Collision prefixes preserve all old bindings. Public generation lookup and CTL recovery are unchanged before staging writes. Linux uses mkdirat with mode 0700 and a random 128-bit name followed by pin_at. Claude noted the residual interval between creating and opening a directory. The proof assumes single-component names and OS directory semantics. Other Unix targets retain tempfile.

[ReplicaStageGate](lean/ReplicaStageGate.lean) derives distinctness from an empty stage and the live head’s successful size vote. Arbitrary writes to the stage preserve the old read and CTL guarantee under the modeled directory semantics. Following Claude’s review the constructor checks ownership and mode on both sides of enumeration, permits inherited setgid, and verifies the binding. Refusal can leave an unused private directory. The gate is a manual model. It assumes faithful metadata and absence of concurrent modifications, and cannot establish original ownership of a swapped but conforming empty directory.

[ReplicaStatKernel](lean/ReplicaStatKernel.lean) verifies extracted fixed-width predicates. [ReplicaStatBridge](lean/ReplicaStatBridge.lean) proves their composition agrees with StageCheck and preserves CTL reads. Following Claude’s review, device and final binding checks use the same initial stat identity. We kept low-nine-bit permissions to support inherited setgid because the directory descriptor already requires O_DIRECTORY. Tests exhaust all modes through 07777 and all one- and two-byte names. The OS observations, syscall sequencing, complete listing and absence of concurrent mutation remain external.

[ReplicaStageLookup](lean/ReplicaStageLookup.lean) replaces the abstract vacancy implication with an explicit directory walk and numbered slot lookup for three or five copies. As Claude recommended, scan completeness and stability are separate. An iterator fault cannot produce an empty result. lookupRecovery assumes no insertion into the stage between scan and use, truthful OS enumeration, and correspondence of selected slot observations. Arbitrary changes to other directory contents are not covered by the stage check.

[ReplicaIdentityChecks](lean/ReplicaIdentityChecks.lean) composes extracted 64-bit comparisons. rootIff derives the verified predicate from root and lock observations. retireIff requires both distinct held identities and a matching entry before checkedSweep invokes the retirement proof. Claude highlighted opposite comparison polarity and descriptor provenance. OS assumptions include accurate device and inode pairs that identify live objects uniquely, held handles through the operation and faithful name lookup. The surrounding syscall sequence remains modeled.

[ReplicaSweepLoop](lean/ReplicaSweepLoop.lean) derives PinnedSweep from finite cleanup events and extracted dot filtering. Both possible unlink error effects stop the loop. The log and differential CTL proof uses the resulting retirement frame. Following Claude’s review, iteration completion alone does not establish emptiness. Directory removal requires a successful final check, an empty directory at the call and an actual removal effect. The final name can change between check and call. The model assumes OS event fidelity and the recovered listing. Rust tests inject failures on the second unlink and verify hard-linked active files survive.

[ReplicaFinishLoop](lean/ReplicaFinishLoop.lean) models the Rust finish path using the extracted identity and name checks. finishExecution constructs FinishTrace even for a partial sweep. As Claude suggested, uncertainFinishCTL derives the no-cleanup result instead of requiring linuxFinish. The parent binding lives in StageFS.named. The model allows a different empty directory at the final call. Rust syscall sequencing, binding observations and actual removal effects remain outside extraction.

[ReplicaRejectLoop](lean/ReplicaRejectLoop.lean) combines the guarded publisher projection with finishPreserves and a complete recovery walk. It derives the public parent history and PrivateChanges for an absent, current or restored private binding. Claude noted that even successful removal can be lost before sync. Rejected retry means the creation guard permits a fresh attempt, not that allocation or publication will succeed. Publication bytes and StageFS are separate model projections, and the directory walk assumes no unrelated public mutation.

[ReplicaStageRetry](lean/ReplicaStageRetry.lean) models Linux create_at by hand. firstFree and exhaustedIff characterize the candidate stream (supply 32 attempts unless stopped by an error). exactReservation and boundedBinding derive the precise namespace effect. Following Claude review, orphanRetry connects post-mkdir pin/validation failure to privateGuard and privateScan, including arbitrary complete enumeration order. This proves visibility, not reclamation or eventual success. Assume stable occupancy including non-directory collisions, faithful nonce/error responses, no effect on pre-creation error, and supplied fresh identity. Formatting and validation are abstract.

[ReplicaBoundPin](lean/ReplicaBoundPin.lean) derives the successful check and pinned identity from a returned handle and faithful named stat after reservation. As Claude emphasized, name freshness alone cannot establish object separation. allocatedRecovery proves separation from the current generation via the empty scan and positive replica vote, transports the public lookup across allocation and invokes verifiedRecovery for the CTL guarantee. Current generation lookup and rows, stable stat observations, complete enumeration, no concurrent insertion and SafeOpen remain premises. The success model supplies the pinned sample and treats validation errors as refusal.

[ReplicaManifestNames](lean/ReplicaManifestNames.lean) proves digit injectivity for widths 3 and 5 and sparseLookup for arbitrary permutations, with disjoint extras as recommended by Claude. fromStored uses stable healthy inodes and arbitrary faulty observations. numberedRecovery derives the ordered rows for allocatedRecovery under a sparse layout with longer extra names. This verifies lookup under the layout contract, not that the OS supplies this layout. Entries represent observable responses, so a failed open can be modeled by absence. The Rust decimal formatter, file metadata and read fidelity remain external.

[ReplicaDecimalSlots](lean/ReplicaDecimalSlots.lean) proves Lean decimal UTF-8 names for 0 through 4 agree with slotRow and derives separation for part-{i}-{slot}, as suggested by Claude. decimalRecovery uses direct lookup on sparse manifest and part entries. layoutOfWalk optionally derives the permutation from a complete name projection and faithful responses. Rust opens by name, so this projection is not a runtime scan. Formatting correspondence to Rust std, response fidelity, and uniqueness among part names are separate obligations.

[ReplicaPartKeys](lean/ReplicaPartKeys.lean) proves a decimal left inverse for unbounded Nat, then cancels a single slot digit and delimiter. openPartEq covers any permutation of named part responses and short manifest names. Repeated logical keys use the same response by construction. As Claude noted, Rust format! correspondence to Lean UTF-8 bytes is trusted, and unrelated long names are outside this directory projection.

[ReplicaNamedRead](lean/ReplicaNamedRead.lean) maps named responses to exactSlots and partRead for valid frame sizes. Following Claude review, acceptedRow separates reported metadata from returned length, and loadedWidth retains failed votes. namedBody invokes partGroup on projected responses. SoundPart still supplies the majority, frame and descriptor conditions. This models bounded read responses after OS checks and allocation limits, collapses rejected reads into missing votes, and trusts the mapping from OS errors to responses. Rust file operations are modeled manually around extracted final_len and frame checks.

[ReplicaNamedBudget](lean/ReplicaNamedBudget.lean) follows Claude’s single-part-first recommendation. traceBound constructs Emitted from individual write runs with at most one charge per marked slot. mediaTrace enumerates exactly the configured width, and soundOfBudget derives SoundPart including its damage bound via fromEmits. Unmarked slots must remain accessible with correct metadata and bytes. Marked slots may be missing or arbitrarily changed. The per-part strict minority and descriptor construction are still explicit.

[ReplicaNamedChain](lean/ReplicaNamedChain.lean) lifts OnDisk to StoredList by induction as reviewed with Claude. namedGroups derives consecutive indices and Parts, and proves named traversal agrees with readParts. namedTimeline transports this equality through manifest voting, replay_count and checkedFold. This positive recovery theorem assumes a valid timeline, matching manifest, stable shared directory image and local fault budgets. It does not establish rejection of every invalid image or checksum uniqueness.

[ReplicaNamedWriter](lean/ReplicaNamedWriter.lean) derives StoredList from Writer and writeEdits using slotSuccess, acceptedOutput and extracted frame tags. Following Claude review, a distinct post-write PartMedia shares the write attempts and a single fault mask indexed by part and slot. Retained still requires stable bytes and metadata outside that mask at read time. This is a conditional refinement and does not prove filesystem persistence. The Storage observed field is ghost data.

[ReplicaNamedFull](lean/ReplicaNamedFull.lean) connects loadManifest and observeWritten to namedParts, replay_count and checkedFold. independentRead proves that all placeholder functions agree for any concrete manifest vote, including failed descriptor conversion. namedFullRecovery derives the current bytes for a successful writer with a matching full-plan vote, named layout and retained responses. Claude prioritized this success path before partial writes. The vote and post-write retention remain inputs, and this theorem alone does not cover interrupted publication.

[ReplicaNamedInode](lean/ReplicaNamedInode.lean) derives retainedList from writeEdits and healthyPlacement. Following Claude review, LocalPlacement counts marked positions per part, including repeated references. Only healthy locations must match writes. fromLayout and ofPlaced accept the earlier stronger global model. mappedIds proves that the fallback index is unused. Responses project regular files from stable inode bytes, with arbitrary per-key faulty metadata and data. These are modeled responses, not a proof of OS behavior.

[ReplicaNamedPrefix](lean/ReplicaNamedPrefix.lean) transports healthy placement through privateInvariant and builds the response projection and vote via imageOfInodes and renewVote. previousAfterPrefix covers interrupted staging under a fixed fault mask, live coverage of old slot IDs, the prior StagedPlan vote contract, and unchanged public bindings. As Claude stressed, this proves recoverability of the prior generation if selected, not selection or successful publication of a new generation.

[ReplicaNamedScan](lean/ReplicaNamedScan.lean) derives the winner and closed creation gate via a complete root walk and matching metadata probes. restartPrefix uses commitGroup to bind the selected name and policy, then derives its named read after private writes. Following Claude review, private root tails are separate from short manifest names inside the generation. The public root still has to enumerate the original Live set, and dispatch assumes that the winning name opens its modeled reader. This covers the pre-publication branch.

[ReplicaNamedCut](lean/ReplicaNamedCut.lean) uses atCut and cutWinner for both visibility outcomes including optional retirement. namedCutCTL installs the selected reader in a model dispatch table and works for arbitrary other readers. It binds generation, descriptor vote and decoded bundle to restartSafety. As Claude emphasized, this is a pointwise connection to abstract CTL. It assumes a faithful public listing for the cut and matching media, vote and codec evidence for the winner. It does not yet derive both projections from one OS trace or establish liveness.

[ReplicaFolderScan](lean/ReplicaFolderScan.lean) derives the cut permutation from duplicate-free enumeration of the actual folder domain and Live uniqueness. scanCutFolder uses the same folderCut for selection and lookup. As Claude noted, the walk must describe one stable cut with matching probes. This does not yet link part and manifest reads to the returned folder.

[ReplicaFolderIO](lean/ReplicaFolderIO.lean) ties the vote slots to the rows of the folder returned by openScanned and derives named responses from its children. Missing or redirected marked slots count as arbitrary faults. As Claude emphasized, resolvesHealthy is required for whichever folder wins. Manifest decoding, writer and placement evidence, and a stable root walk remain premises. The CTL link is pointwise via the decoded version and side, not a path simulation.

[ReplicaBlockNames](lean/ReplicaBlockNames.lean) proves installedByName by induction over PartSteps, using blockTarget and blockPlacement to follow links and new allocations through subsequent writes. As suggested by Claude, totality on the full offset interval rules out the fallback ID even for marked slots. deriveBindings constructs a LocalPlacement for nonempty chains without ghost observations. It assumes the final names and bytes are visible, bounded initial link reads and a local fault budget.

[ReplicaBlockCTL](lean/ReplicaBlockCTL.lean) uses orderedAccepted and slotSuccess to derive writeEdits, then applies deriveBindings and folderReadCTL. Following Claude review, the live set during allocation and the protected set during subsequent staging are distinct. The latter is computed from final names. PrivateRun still assumes exclusive creation outside this set. The winning folder binding, Writer, input edits, initial link reads, publication, codec and separate part and manifest fault budgets remain premises.

[ReplicaNamedPrior](lean/ReplicaNamedPrior.lean) uses a single concrete full-plan vote for descriptor conversion, count checks, named reads, checkedFold and convertImage. Following Claude review, priorIndependent proves placeholder independence even on rejection. priorFromNames derives current bytes and the retained edit sequence for an existing chain. It assumes the original writer, matching vote and directory evidence. Initial creation has no prior image.

[ReplicaNamedAdvance](lean/ReplicaNamedAdvance.lean) uses writerSource on the actual prior projections to derive typedStage, advance, origins and the successor Writer. As discussed with Claude, guardedFromSteps derives the extracted guarded loop success independently from destination PartSteps via positional equivalence. A newer generation number and bounded next payload are required. Successful staging alone does not establish publication, retention or the next restart.

[ReplicaNamedRounds](lean/ReplicaNamedRounds.lean) carries Ready through a finite NamedHistory. Each step reads the preceding vote and files, stages the next bytes and rebuilds the next placement from final names, PartSteps and local budgets. Following Claude review, the round stores its own vote, origin descriptors, file responses and current buffer. historyRead covers every final placeholder choice. This assumes an initial Ready, matching concrete votes, increasing bounded generation IDs, bounded payloads, healthy link observations and successful steps with a fixed log or differential mode. It does not model interruptions within this induction.

[ReplicaNamedCrash](lean/ReplicaNamedCrash.lean) inducts over cacheBarriers outcomes, including either survival of an uncertain rename. crashRead derives selection from a complete walk and matching probes for each finite prefix. Published raises the acknowledged generation, while a surviving uncertain update advances the selected generation only. Visible updates need CompletedRound evidence. As Claude noted, the abstract hidden branch retains the old round and needs a physical frame argument. This is generation safety under a fixed mode and width, not progress or logical revision monotonicity.

[ReplicaHiddenRound](lean/ReplicaHiddenRound.lean) combines PrivateRun with privateScan at any CrashRounds prefix. hiddenResponses protects every bound inode, including aliases. hiddenRestart reconstructs the same round from the staged disk and preserves its history and prior image. As Claude emphasized, this uses unchanged public bindings and manifest rows as well as a fixed fault mask and responses. Private root changes and staging writes are still separate projections. Neither OS enumeration nor physical inode reuse is verified.

[ReplicaRoundMask](lean/ReplicaRoundMask.lean) reuses the completed write trace and derives the manifest part count from writesFromSteps. backingOfStep fixes the folder and backing bytes before universally quantifying the fault mask and damage responses. visibleBacking transports CrashRounds after a visible publication. Claude pointed out that later private writes can change unrelated bytes. This lemma uses the original backing image, and does not assume arbitrary physical corruption can heal. The manifest vote stays fixed.

[ReplicaHiddenMask](lean/ReplicaHiddenMask.lean) proves that private writes commute with projection for every mask, following Claude review. FaultHistory combines changed observations, interruptions and invisible publication outcomes. nextFaultEpoch carries the acknowledged floor through a visible update. faultRead gives the scan, full bytes and prior image at each prefix. Only the selected generation is refreshed. Faults are read responses over stable protected bytes, not accumulated unrepaired destruction. Manifest votes remain fixed within each epoch, and private name changes are separately modeled.

[ReplicaRevote](lean/ReplicaRevote.lean) changes only single-digit manifest responses. changedFolder preserves the part path map. Following Claude review, crashRevote handles initial, invisible and visible cases separately, and refreshRevote transports the universal part budget. This structural result requires a concrete vote of matching width for the same plan. It does not itself validate replacement rows or assert quorum intersection across times.

[ReplicaSharedMask](lean/ReplicaSharedMask.lean) applies localCount and commitGroup to the original sealed publication. As recommended by Claude, sharedRecovery fixes one mask for both projections, exposes the exact gated rows and file image, and invokes the universal refresh property. The prior image is the current chain used by the next update. The contiguous manifest window, stored output correspondence and codec are supplied by ManifestSource. Local budgets apply separately. No global disjointness claim is made for arbitrary sources.

[ReplicaManifestFrame](lean/ReplicaManifestFrame.lean) derives a strict upper bound on every referenced part ID using blockTarget for linked and newly created slots. The manifest starts at floor + 5 × edit count. manifestRefresh transports recovery across arbitrary confined writes, including partial writes, without claiming they form a valid vote. This addresses the interrupted-write concern raised by Claude. The bound is for reachable part slots, not unrelated names.

[ReplicaPutSource](lean/ReplicaPutSource.lean) retains the actual PartSteps witness via physicalBacking. publishedSource uses barrierCacheEq and acceptedStore on one publication run, derives separation and builds ManifestSource over the resulting putSlots image. As discussed with Claude, visibility is an input from the cut, not inferred from a read. The existing CompletedRound still supplies its original concrete vote. The independent source for subsequent revoting assumes generation naming, codec correctness, envelope bounds and a visible outcome.

[VoteSeed](lean/ReplicaSharedMask.lean) separates the manifest read from NamedRound construction following Claude's circularity review. seedVote takes generation, plan, width policy and backing, with no prior vote. It derives the policy, gated slots and successful read from accepted sealed writes, decoding and the local fault bound. sharedVote specializes it. CompletedRound still carries a target vote upstream. Rejection and fallback are outside this lemma.

[Bootstrap](lean/ReplicaBootstrap.lean) constructs the visible successor, CompletedRound and CrashRounds from part steps and one publication. No supplied target vote or target files. Following Claude review the manifest starts exactly at floor + 5 × edit count. Its gated slots come from putSlots under the same bad inode list as the part snapshot before manifest writes. Decoder correctness, prior read, stage, allocation, policy, fault bounds and visibility remain inputs. This lemma excludes rejected publications.

Bootstrap now derives strict generation growth from cachedEq and nextSpec. As Claude advised, stage, part steps, initial reads and decoding all use the same recoveredPrior from historyRead for arbitrary ghost slots. No supplied prior read. The conclusion includes the acknowledgement floor and full byte read for every slot input. The prior witness uses classical choice in the proof only. Stage success and codec correspondence remain open.

[stagedEditsIff](lean/ReplicaBootstrap.lean) identifies the unique typedStage output. Following Claude review, stageExists first identifies the named prior by determinism and applies writerSource. Bootstrap now takes no stage success or edit list. Steps, initial reads, fault bounds and checked manifest refer to that derived list. serde_json is outside extraction.

[sealBytesSpec](lean/ReplicaBootstrap.lean) removes the successful seal_trailer premise. Both issues raised by Claude are checked: pairAdapter returns ok for every modeled digest and the same four derived bytes feed publication and the disk image. This is independent of wire length. The envelope bound for storage, manifest codec, OS behavior and fault budgets remain separate assumptions.

[headerSpec](lean/ReplicaBootstrap.lean) derives the header from the generation, including policy and unit. Bootstrap uses the rendered bytes directly. Claude flagged the nonzero requirement for parsing. Rendering alone is total and allocation gives positive successor numbers. The Rust JSON boundary remains serde_json::to_vec and from_slice in units.rs. No general codec theorem is assumed proven.

[Bootstrap capacity](lean/ReplicaBootstrap.lean) links the Stage check in src/replication.rs to acceptedCapacity. As reviewed with Claude, the gate uses the exact generated header, published body and vecLimit. Visibility excludes rejection, so the voted envelope fits the reader limit. No separate wire-size premise. This covers the checked publication path and retains a bound on the original input bytes.

[allCuts](lean/ReplicaAllCuts.lean) obtains the publication outcome and error tag from extracted callbacks, with no supplied run or visibility. Only visible cuts need the part, codec and budget evidence. Hidden cuts retain the prior named round. Both give an acknowledged floor and full read. As Claude noted, this starts with clean callback state and successful generation allocation. Hidden recovery here reuses the same prior files and faults, not a proof of OS isolation.

[allocateAndRecover](lean/ReplicaAllCuts.lean) removes the allocation success premise. Following Claude review it includes the failed-handle guard before checked_add. Blocked calls preserve the readable recovered round supplied by CrashRounds. This does not authorize reading through a failed handle. Successful allocation increments the generation exactly once and gives CutRecovery under the same visible evidence. The callback theorem abstracts over damage rows, with concrete vote slots available separately in bootstrap.

[Computed loads](lean/ReplicaComputedLoads.lean) proves boundedLoad iff a Boolean choice of loadSlot produces the observed result, including absent and wrong-length files. computedReads derives InitialReads for attempts populated from the old inode, frame length and I/O success flag. As Claude noted, this is a characterization of the stable-file model. It does not verify std::io or derive inode stability from the OS.

[computedCuts](lean/ReplicaComputedLoads.lean) connects computedReads to allCuts for an arbitrary fixed placement and starting state. As requested in Claude review, the derivation uses the same start.bytes and Blocks as PartSteps. No InitialReads input is needed on this path. Visible evidence still requires PartSteps, minority bounds, input size and codec correspondence. The conclusion abstracts away the specific faulty rows.

[emissionCuts](lean/ReplicaEmitGate.lean) gates Stage on sequenceEdits, equivalent to extracted emit_edits by emitEdits. Visibility forces acceptance. extractedPrefix and stagePrefix construct PartSteps and PrivateRun from empty private names. Local minority bounds still apply to generated layouts. Claude flagged empty blocks, zip lengths and 32 plus one. typedStage rejects empty or unequal inputs, and replay_count accepts 33 log entries. This is the guarded log/differential path, with codec and OS assumptions unchanged.

[globalCuts](lean/ReplicaGlobalCuts.lean) offers a sufficient global fault bound alongside emissionCuts. distinctRows proves distinct targets within each row. Claude questioned cross-row aliasing. inodeBound applies separately to each row against the same bad list, so no cross-row disjointness is required. The global bound is stronger than local budgets, not a reduction of environmental assumptions.

[Emitted plan](lean/ReplicaEmittedPlan.lean) relates the extracted edit loop and modeled sink rows to writtenPlan. Following Claude review, prefixEntries checks all five descriptor fields, emittedPlanEq proves equal counts before zip, and failedEntries stops before the failed row. This models the Rust closure, not serde_json or cleanup of partial slots.

[codecCuts](lean/ReplicaCodecCuts.lean) uses the successful emitted plan as encoder input. As Claude advised, failedEncoding rules out presenting a failed prefix to the encoder. No encoded body forces rejection before slot writes, including encoder failure. The fallback value in getD is unreachable by slot callbacks on that path. The reusable successful-encode round trip is an explicit hypothesis, not a proof of serde_json. This specialization also assumes an input slice within vecLimit and the global minority bound.

[Reopened CTL](lean/ReplicaReopenedCTL.lean) instantiates RepeatedRecoveryCTL at durable restart boundaries. Following Claude review the bound is the recovered version including bytes, good checks named reads and valid directory walks, and nextRead constructs an update/crash/read path. Handoff requires a nondecreasing acknowledgement and an unchanged or completed round. The singleton phase represents an already selected cut. No new acknowledgement occurs inside it. AG and EX give safety and possible recovery, not eventual recovery or physical filesystem isolation.

[Publication CTL](lean/ReplicaCodecCTL.lean) supplies the handoff missing in Claude review. For every callback return, publicationCTL derives nondecreasing acknowledgement from allocation and the unchanged/completed edge from codecCuts. It constructs a reachable successor and proves AG there. repeatedCuts composes arbitrarily many finite reach segments by induction. These are restart boundaries for a fixed log/differential mode. The model assumes a valid initial history, successful allocation, codec round trip, input size, stable storage and global minority. It does not prove progress under infinite crashes.

[ReplicaDriver](lean/ReplicaDriver.lean) supplies a reachable successor for every admissible request after reopen. Generation exhaustion records no callback and keeps the prior world. Following Claude review eventUnique pins the outcome, tag, acknowledged number, generation list and payload, without claiming unique internal files. Inputs include placement, I/O, codec and fault assumptions. This is model totality, not OS progress.

[ReplicaProgram](lean/ReplicaProgram.lean) constructs an observed log by induction over arbitrary finite lists of state-dependent requests. Reach is derived at each prefix, not an input. SuffixSafe also relates each logged restart to every later one. Following Claude review the log retains worlds. This proves existence for every admissible program, without claiming uniqueness of future choices, physical continuity between supplied input disks, or eventual success.

[DiskImage](lean/ReplicaBootstrap.lean) strengthens bootstrap with the exact putSlots output. As Claude noted, the original part snapshot predates the manifest. manifestFrame now transfers its backing to the post-write disk. usedBelow bounds active part IDs below the manifest, and outsideManifest with blockFrame proves unchanged bytes below the allocation floor. The image includes the manifest source, not a guarantee about unrelated OS files.

[Disk handoff](lean/ReplicaCarry.lean) starts visible staging on the preceding image. With fresh allocation beyond the prior manifest, handoff constructs both old and new backing on the exact same post-write bytes. As Claude noted, part and manifest regions both matter. carryRows covers the manifest width and observePreserved covers active parts. This is a pre-retirement result with retained folder bindings, not proof of physical continuity for every ReplicaProgram trace. Crashed staging is covered only for the modeled confined writes in preservesStaging.

[physicalStep](lean/ReplicaPhysicalStep.lean) uses the current image for computed loads and the emission gate. Visible steps derive handoff on the post-write disk and a CTL path. Hidden steps preserve the protected projection, ignoring unpublished garbage. Exhaustion stutters. As Claude noted, eventUnique does not determine the disk. The theorem constructs a backed successor under fresh allocation, retained bindings and request-specific environmental assumptions.

[Disk programs](lean/ReplicaDiskProgram.lean) construct a matching backed log for every finite list of dependent actions. As Claude noted, each request must refer to its actual preceding image. DiskAction therefore takes the current backed state. diskTrans composes protected bytes and CTL safety, and retainedImage recovers part and manifest observations on later disks with the original bindings and same mask. Existence does not imply unique histories. Protected IDs cannot be recycled in this model. Retired directory entries need not remain accessible on the OS.

[Exact footprint](lean/ReplicaCarry.lean) enumerates the inodes of resolved active part paths and all manifest slots. Following Claude review, footprintSpec characterizes references, independent of masking. Agreement on that list suffices to transport backing and manifest reads, without freezing unused lower IDs. It does not claim differing bytes always change a masked read.

[Guarded reuse](lean/ReplicaRecycle.lean) models changes outside the union of retained image footprints. Shared IDs remain blocked. As Claude advised, recoverPrefix fixes all pins during each batch and preserves each backed CTL world for every prefix. The caller supplies complete pins and initial agreement. This is a Lean reuse model, not a new Rust allocator or a proof of unlink durability.

[Release check](lean/ReplicaRelease.lean) requires the actual detached directory to match and the old generation to be absent in the recovered cut. For observed callbacks this implies Published and modeled removal. As Claude noted, cleanup_at verifies twice but the final name can change. Detach models replacement explicitly. A successful unlink alone does not establish durable absence. This is a model-level check with external identity, recovered listing and durability assumptions.

[Retirement and reuse](lean/ReplicaPinCut.lean) derives a backed publication step, then protects the active image and supplied extra pins through every prefix of modeled reuse. The old pin remains on uncertain, rejected, mismatched or unconfirmed retirement. reusableIff rules out recycling shared IDs even after release. As Claude stressed, extra pins need initial agreement and retained bindings. The supplied Detach trace is not extracted from the OS. No reclamation liveness is asserted.

[Inventory](lean/ReplicaInventory.lean) carries agreement for all retained pins across physical publication and each prefix of guarded reuse. passPins uses monotone allocation ceilings, addressing Claude’s bound concern. refreshSpec preserves the protected IDs and supplies backing on the changed disk. Starting pins must include all retained references. The model neither derives this completeness from the OS nor guarantees bounded space.

[Repeated reuse](lean/ReplicaBatch.lean) closes the fixed-batch gap raised by Claude. Each dependent action calls physicalStep, carries extra pins, then applies a prefix of guarded changes. A previous pin can be dropped only for Published with no error tag, matching detached identity and recovered absence. batches constructs a run of any finite schedule and carries CTL safety and existing pins to every logged state. This tracks reopened images, not invisible staging garbage. Supplied sweep traces, identity association, complete initial pins, fresh floors, OS and codec assumptions remain. Extra pins are conservative and can grow without bound.

[Delayed release](lean/ReplicaLedger.lean) separates an indexed backlog from external readers. retrySpec removes at most one selected occurrence on a matched detach, older generation, recovered absence and supplied directory identities. As Claude advised, ledgerFree checks current, pending and reader references separately. Failure stutters only for this retry operation. Identity mapping, complete pins and stable recovery observation are external. This noncomputable model does not implement a Rust retry or guarantee backlog drainage.

[Ledger cycles](lean/ReplicaLedgerRun.lean) combine physicalStep, indexed retirement retry and guarded change prefixes. Unchanged rounds with identical footprints need no duplicate pin. cycles constructs finite executions with CTL safety and per-prefix reader agreement. The backlog grows by at most one per request, not a constant space bound. As Claude noted, applying this model to Rust requires trustworthy generation-to-directory association, a matching sweep and stable observations. External readers are fixed and the delayed retry remains model-only.

[Cache latch](lean/ReplicaCacheLatch.lean) projects the extracted Latched publisher onto cacheBarriers for all rename replies and widths. An uncertain result alone sets the failed flag and blocks allocation. Claude questioned error wrapping. The current rename_barrier and parent_barrier wrap SaveOutcomeUnknown directly, and publish copies the uncertain latch to failed. This proof models that adapter, without verifying Rust error downcasts or equating physical and projected error tags.

[Latch to restart](lean/ReplicaLatchRead.lean) proves gatedRename and specializes physicalStep to the adapted callback inputs. latchRead returns the projected Latched outcome with the recovered bytes, protected disk and CTL path. Following Claude review, onHandle models the failed check separately from the reopened read. It does not assert equivalence of error tags, successful OS reads, or concurrent readers. ReplicatedBytes::read returns an owned Vec under a store lock.

[Exact latch](lean/ReplicaExactLatch.lean) derives the raw return before the wrapper copies the uncertain flag. Claude questioned retirement and lost rename. The Rust Retire arm updates current before fallible cleanup, so cleanup failure leaves Published with a failed latch and usable new cache. lostAfterSlots proves a reached lost rename returns Uncertain with the old inner cache. rawFromProjection recovers this information from the projected run.

[Raw CTL](lean/ReplicaRawCTL.lean) proves existence and covers every raw Latched return at a successfully allocated generation. It connects the cache, handle guards, protected disk, reopened bytes and SafeFrom. As noted in Claude review, the failed handle flag is distinct from both the monadic return and Latch::Failed. A failed retirement leaves the new cache usable. The adapter and OS reply classification remain modeled.

[Universal read safety](lean/ReplicaUniversal.lean) covers every finite Matches witness. Deterministic newest selection on equal listings fixes the head. eventUnique fixes the payload and acknowledged floor. As Claude recommended, everyTrace uses induction and derives AG at each logged world from its own invariant. This does not infer identical files, unique future inputs or a physical edge from observational equality.

[Every ledger run](lean/ReplicaAllLedger.lean) uses cycleObservation to invert arbitrary cycleStep witnesses. As suggested by Claude, allExecutions proves CTL and reader agreement for every modeled finite Execution, and prefixBound limits pending growth to one per step at each log position. This is linear, with no liveness claim. Reader membership stays fixed and disk claims are restricted to the modeled retained footprints.

[Tagged latch](lean/ReplicaTaggedLatch.lean) records each modeled Perform failure before the extracted latch handles it. Only a lost rename maps projected SyncParent to actual Rename. Claude raised possible overwrites. The publisher short-circuits earlier failures, and a Retire error implies Published. The modeled parent failure uses Lost as in parent_barrier. OS exception conversion remains external.

[Tagged traces](lean/ReplicaTaggedTrace.lean) connect each lowered operation to the error recorded by the modeled Perform adapter. Cleanup receives the corrected tag. As requested in Claude review, everyRecord uses induction on all matching finite executions and handles exhaustion without a callback. Every step starts reopened with Clear. The label identifies a modeled operation, not an OS errno or proof of the Rust error conversion.

[Handle adapter](lean/ReplicaHandleAdapter.lean) connects the extracted Rust reply classifier and both handle guards to rawCTL. handleCTL supplies the recovered bytes and the exact permission to reuse the handle. As suggested by Claude, keepFailure covers an already blocked handle and lostGuard requires successful staging, slots and staging sync before a lost rename. Rust must still supply the right error bit via a direct SaveOutcomeUnknown downcast. Wrapping this marker could hide uncertainty. Device, codec and filesystem contracts remain external.

[Handle traces](lean/ReplicaHandleTrace.lean) uses Claude's suggested generic liftIo to carry a local check across any finite Execution. guardsCTL ties the extracted classifier, recorded failure tag and reuse decision to each publication and preserves ReaderSafe locally and end to end. Exhaustion explicitly requires the maximum generation with no event. Each cycle starts reopened. Actual calls on a blocked object and OS error provenance remain outside the schedule.

[Blocked retries](lean/ReplicaBlockedRetry.lean) supersedes the direct-downcast requirement above. Rust now carries Ordinary or Lost separately from the public error. Following Claude's review, each conversion is explicit so that adding a fallible operation requires a classification decision. The Lean model proves payload independence and retryCTL shows that after every uncertain publication any finite read/publish retry list dispatches no device callbacks and preserves the blocked flag and disk until reopen. The guards and classifier are extracted. The error constructors and placement of calls before device access are modeled manually and tested on Linux. Filesystem guarantees remain external.

[Decoded failures](lean/ReplicaDecodedFailure.lean) replaces the manual error-bit conversion with the extracted generic Rust BarrierError and decode_failure. Following Claude's review, decodeSpec and ackIff prove exact payload preservation and success iff no failure. rememberSpec justifies retaining the previous tag on success. decodedCTL specializes retryCTL to each matching typed rename input. The OS adapter still chooses a variant and stores the returned error. The rename payload need not be the final error if a later barrier fails.

[Barrier adapter](lean/ReplicaBarrierAdapter.lean) instantiates remember with the extracted decoder for staging, each slot, stage sync, rename, parent sync and retirement. barrierEq identifies the entire callback with trackError over cacheReplies, including the cache switch even on retirement failure. barrierCTL transfers the tag, reuse decision and reader safety to finite schedules. As Claude noted, this is a refinement of the modeled callback. Choosing the error constructor in perform_io and executing filesystem calls remain outside extraction.

[Failure sites](lean/ReplicaFailureSite.lean) extracts the eight Rust FailureSite cases and failure_at. siteSpec proves payload preservation and loss classification exactly at rename, parent verification and parent sync. siteCTL instantiates the callback without a typed rename consistency premise. Following Claude's review, rename retains the original error kind, parent errors use Other, and retirement failure leaves publication committed. Assigning the site at the syscall boundary, determining whether rename was attempted and physical durability remain external.

[Publication call paths](lean/ReplicaCallPath.lean) follows Claude's recommendation to exclude impossible combinations. Only an acknowledged rename carries a parent path. A parent callback after rejection or lost acknowledgement is deliberately modeled as a panic. pathEq proves the extracted publisher never reaches it for either replica count. pathStep derives the observed failure tag, guard and reader safety per cycle. A lost acknowledgement does not determine visibility. The caller still supplies the path and crash image; syscall execution remains external.

[Crash path images](lean/ReplicaPathImage.lean) splits an unacknowledged syscall into no rename and lost reply after rename. Following Claude's review, pathImage produces an event whenever allocation succeeds and proves readNamedFull for the actual successor after cleanup and reuse. Exhaustion preserves the world. notRenamedOld proves unconditional old bytes when the syscall made no change. A lost reply cannot report Published but a surviving rename can expose new bytes. The path supplies the physical survival fact and describes potential calls if staging succeeds.

[Paired recovery images](lean/ReplicaPairedImages.lean) constructs both cycleStep witnesses from one allocatable ledger and request. Following Claude's review, pairedImages uses an arbitrary common error source and proves equality of outcome and latch including the failure tag. uncertainImages gives old bytes if rename did not survive and requested bytes if it did, with the same blocked handle in both cases. These are possibilities of the crash model, not a claim that every filesystem realizes both. The bytes themselves may coincide.

[Generation selection](lean/ReplicaImageGeneration.lean) derives the successor head and last acknowledgement from observed and cacheCut. Following Claude's review, uncertainHeads identifies the generation even for equal payloads by comparing newest scans in the successor namespace. Both surviving and missing rename images retain the acknowledged floor. The extracted try_newest result holds for every complete walk with matching probes. Directory completeness and truthful metadata are filesystem obligations.

[Concrete successor listings](lean/ReplicaImageListing.lean) builds successful metadata probes directly from the successor's modeled dirents and derives complete walks from permutations. pairedListings supplies a canonical scan for both successors. Following Claude's review, listPermutation covers all orders and uniqueNames proves retained names are distinct for distinct staging tails. This constructs model inputs, without assuming a scan witness. Actual filesystem enumeration completeness, stability and metadata fidelity still require external guarantees.

[Interrupted listings](lean/ReplicaListingError.lean) connects successful successor listings to the extracted try_newest event loop. Following Claude's review, explicit error codes replace sentinels in this model. At any classified-event prefix, including after the last entry, an error overrides the accumulated winner. pairedRestart models finite caller retries across possibly different snapshots and returns the final complete image with all earlier error codes in order. The retry driver is a specification. It does not guarantee automatic retries, eventual success or detection of silent early EOF.

[Silent EOF](lean/ReplicaSilentEOF.lean) characterizes the exact limit of the scan proof. For a fixed order of an otherwise successful listing, earlyWinner gives the same winner iff the classified prefix includes that winner. Following Claude's review, emptyScan covers a zero-length prefix and silentStale exhibits two ordered generations. tiedWinner handles ties using first-wins semantics. The Rust regression covers both orders. Missing entries without an error are not detected. Winner coverage suffices for this selection equality only, not for validating unseen entries or authorizing cleanup.

[Generation floor](lean/ReplicaGenerationFloor.lean) combines the extracted try_newest and valid_origin checks. checkedIff characterizes accepted candidates. On a prefix of an otherwise valid enumeration, a floor equal to the current head accepts exactly when that winner was seen. looseFloor proves the limitation of an older floor. Following Claude's review, Rust compares under lock before reading, with a distinct StaleGeneration error. Generation numbers start at one, so ordinary open uses one. The caller must durably bind the minimum to the same store. This does not validate unseen names, authenticate data, or verify OS calls. The glue between the extracted checks is modeled.

[Prior observations](lean/ReplicaExecutionFloor.lean) addresses Claude's distinction between a tight current floor and an earlier observation. For any two ordered records of an Execution, betweenObservations proves that the earlier head is a valid minimum at the later record. A complete modeled scan succeeds at the actual head and its bytes are readable. Every accepted prefix lies between the two heads. Only an exact match at the upper bound identifies the latest generation. The model assumes the same history and does not persist the external minimum.

[Open decision](lean/ReplicaOpenDecision.lean) extracts the Rust missing, stale and accepted branches including the selected metadata. acceptedIff connects that decision to checkedScan. checkedReopen lifts the prior-generation bound to the extracted decision and complete reads. As Claude advised, invalid minimum and acquisition failure stay outside the pure kernel. errorPriority models propagation of scan errors before the decision. OS calls, store identity and independent floor persistence are external.

[Open and read](lean/ReplicaOpenRead.lean) composes the extracted scan and decision with a generation-indexed reader. executionRead uses an earlier floor, the final complete listing and the final readNamedFull image. singleRead and noFallback rule out trying a second generation on a failed read. Missing, stale and explicit listing errors bypass the payload callback. As Claude noted, this trace covers modeled generation dispatch only. Rust call placement, OS acquisition and correspondence of the selected files remain external. A partial scan with a loose minimum does not guarantee the current head.

[Physical reopen](lean/ReplicaPhysicalReopen.lean) uses the final DiskImage's manifest source, a fresh sharedVote and the folder files derived from its backing. Following Claude's review, physicalOpen specifies the exact size-gated slots and uses the fresh vote for readNamedFull at the selected head. maximumManifestDamage supplies a nonempty admissible manifest mask for either width. The part observation comes from DiskImage.backed. This does not assume arbitrary fresh part faults are recoverable. The image is still a model of filesystem bytes and paths.

[Shared fault mask](lean/ReplicaSplicedMask.lean) uses DiskImage.below to combine the existing part observation with fresh manifest faults on one inode mask. As Claude suggested, budgetSame and partsSame check both sides of the boundary. sharedOpen proves the same manifest observations and folder reads for all starting indices. The additional part count equality needs a positive first manifest index because slotId uses zero for missing files. The read equality has no such condition. This covers the existing part witness, not arbitrary new part damage.

[Fresh part faults](lean/ReplicaRenewable.lean) strengthens bootstrap and handoff to carry Refreshable on the exact new image, addressing Claude's concern about unrelated existential backings. physicalStepFresh establishes it after a visible update and preserves it otherwise. reuseRenewable transports it across reclamation and reuse. For each finite policy list freshExecution constructs an execution whose final image supports reobservation if the initial image did or the head changed. freshOpen then allows a new common fault mask under each part and manifest minority bound. Arbitrary abstract Execution witnesses need not preserve the same physical backing. OS and codec guarantees are unchanged.

[Changing fault masks](lean/ReplicaReobserve.lean) constructs another Backed image with the same physical bytes and a fresh vote, preserving Renewable for the next observation. repeatedEpochs constructs any finite sequence with per-observation minority bounds. epochsStable preserves generation, acknowledgement, footprint and payload. Following Claude's review, twoEpochs exhibits different single-manifest faults when the manifest starts above zero. These observations share the same underlying bytes. Permanent cumulative damage beyond the budget is outside the theorem.

[Interleaved observations and updates](lean/ReplicaInterleaved.lean) derives the pin ceiling bound from footprint inclusion. Following Claude's review, observation budgets are evaluated at the current ledger and publications can change the generation. mixedExecution constructs every finite policy schedule from a renewable image. interleavedCTL establishes ReaderSafe at every recorded state of any such run. interleavedRead connects the initial floor to the final complete scan. This is a safety result, without fairness or eventual recovery claims.

[Cumulative read faults](lean/ReplicaCumulative.lean) derives the per-observation bounds from the final accumulated mask on one unchanged backing. everyCut covers every prefix. Following Claude's review, duplicateNeutral handles repeated IDs and repeatedLiveFault checks a manifest inode inside the footprint before and after. Fault responses are fixed while new failed IDs may accumulate. This models persistent read failures, not destructive changes to stored bytes. Do not carry this bound across publications that change the footprint.

[Persistent byte damage](lean/ReplicaDamagedBytes.lean) folds replacements and missing inode contents into the actual modeled byte map. diskParts and diskManifest derive the observed sizes and values from that map. everyDamageCut covers every edit prefix after a renewable execution, counting all touched IDs even if later restored. Following Claude's review, this requires a fixed inode layout, intact generation names and a complete root listing. Rust tests independently corrupt, truncate and remove part and manifest slots in temporary stores for three layouts and both widths, reopening after every fault. No safety claim is made for subsequent writes from a damaged image.

[Pinned damage](lean/ReplicaPinnedDamage.lean) transports Renewable to the final disk using carryLive. After any cut of a single edit list, sharedDamage reopens the current generation and reads each eligible pinned version directly on the same modified bytes. Following Claude's review, each affected version must independently satisfy its fault bounds and Renewable. liveSharedLoss pins a current image and removes its first manifest slot in both views. ReaderSafe describes the pre-damage execution. The subsequent read proof assumes stable pinned paths and does not provide an OS handle lifetime guarantee.

[Distinct inode bounds](lean/ReplicaDistinctBudget.lean) transfers distinctRows to the exact constructed disk through bootstrap and handoff. A global minority of distinct edited inode IDs now suffices to derive every local budget. This sufficient bound is stricter than the local rule, which remains available. Following Claude's review, uniqueness is proved inside each replica group, including the modeled placeholder, without requiring disjoint generations. oneSharedInode covers arbitrarily many edits to one ID across eligible pinned versions and both replica widths. robustExecution establishes the layout for a constructed run after a head change or from a robust initial image. Real inode identity and correspondence of hard links remain external.

[Mixed schedule damage](lean/ReplicaMixedDamage.lean) starts with a renewable, row-distinct pinned image and derives those properties at every constructed update or reobservation. Following Claude's review, mixedDamage quantifies over all finite policy lists and constructs a run for each, without assuming final robustness. At each recorded state, the initial pin and the current generation can be read from one hypothetically damaged disk within both distinct-ID bounds. The initial generation is only the floor for reopening the current image. Damage is evaluated at each cut, not carried into subsequent writes.

[Publication after damage](lean/ReplicaVisibleDisk.lean) constructs a recovered world from the edited bytes, including the actual part files and manifest vote slots. Following Claude's review, visibleAfterDamage uses the damaged byte map for link reads and bootstrap. If the update becomes visible, it constructs a renewable, row-distinct successor preserving the damaged input below the previous ceiling. This is not preservation of the pristine disk. The Rust regression reopens and updates three layouts after corrupting link candidates and losing manifest copies, then checks every first-part replica and the new payload.

[Update outcomes after damage](lean/ReplicaDamagedStep.lean) defines the recovered view of a renewable image plus bounded edits. damageTotal covers exhaustion, rejection, uncertain visibility and success. damageSafety proves monotone versions and exact recovered bytes. As Claude noted, an invisible update can leave private files. The state tracks the protected generation only. protectedStage derives the frame below the old ceiling for completed part steps. It does not assert absence of private writes or recovery of arbitrary untracked files. A visible update retains actual edited bytes in the new baseline and resets only the pending edit list.

[Damage traces](lean/ReplicaDamageTrace.lean) accumulate byte edits in order until a visible publication. Each corruption command carries the cumulative per-row and manifest budget. Following Claude’s concern about vacuity, damageSchedule constructs a run of matching length for every finite list of legal state-dependent policies. traceCTL covers every such run and every logged prefix, comparing recovered versions and acknowledgement floors. recoverySpec and the trace theorems use only standard Lean axioms. This does not cover out-of-budget corruption or physical changes to private files.

[Protected byte replay](lean/ReplicaDamageFrame.lean) proves that the ceiling never decreases and replaying only the recorded fault batches on the initial disk gives the exact final bytes below its ceiling. Repeated offsets use the last write. As Claude noted, damage can compound across generations. Each current generation has its own recovery budget in DRun. Reading an older pinned generation would additionally require a bound over its entire lifetime.

[Pinned recovery](lean/ReplicaLifetimePin.lean) derives pinRead on the final modeled disk from traceFrameD and damagedPin. Following Claude’s boundary check, overlayReplay filters individual edits strictly below the old ceiling. The baseline uses original bytes there, counting initial edits once, and final bytes elsewhere. The lifetime budget is explicit and independent of current generation budgets. This assumes the modeled backing remains accessible and does not prove OS handle retention.

[Partial batches](lean/ReplicaPinPrefixes.lean) splits an actual run at any log boundary. pinDuring permits even different replacement contents on the same fault addresses. pinEveryCut covers any prefix of the remaining edit stream applied to that boundary disk. Later publications are not simulated by that overlay. Claude endorsed the subset argument and suggested checking the majority threshold next.

[Manifest threshold](lean/ReplicaPinThreshold.lean) erases the first two of three or first three of five distinct manifest slots. For any initial disk, no payload can win after size gating and exact length filtering. The extracted majority result contradicts the winner required by pinRead. Following Claude’s scope warning this is a specific worst-case erasure pattern, without claims about other recovery mechanisms, arbitrary corruption, or every over-budget pattern.

[Exact tolerance](lean/ReplicaPinMinimum.lean) proves both directions requested in Claude’s review. For robust backing and a disk agreeing on its footprint, arbitrary replacements at up to half the width rounded down distinct slot addresses preserve pinRead. One more address suffices for the manifest erasure witness. leastFailure minimizes distinct addresses, not events or bytes. The bound concerns one selected generation and does not claim that every larger fault set fails.

[Held intermediate generations](lean/ReplicaHeldSuffix.lean) uses a specific log split even for repeated states. As Claude advised, lifetimeCost includes damage already present at the split, and the CTL floor is the selected version. Physical reads follow separately from lifetimePin and pinEveryCut. Independence is inherited from publication for changed origins. For the original backing it remains a hypothesis. Addresses below the ceiling can include unrelated files.

[Scoped damage](lean/ReplicaRowScope.lean) proves equality of the existing row marks before and after filtering the edit mask. Equality is derived, never required of the caller. scopedPin counts only distinct addresses in those rows. Claude noted the zero fallback for absent names. This scope conservatively includes that index whenever blockRow does, without inferring that a file exists or dropping slot independence.

[Recovery after repairs](lean/ReplicaEndpointRepair.lean) constructs a baseline agreeing on the footprint and proves exact replay onto the observed disk. minimalSupport shows every replay from any agreeing baseline must touch each differing footprint address. endpointPin uses row budgets and endpointDistinct uses a distinct-address bound with independent rows. As Claude noted, this says nothing about earlier cuts. The baseline is a proof witness, not a runtime copy or an implemented repair mechanism.

[Interrupted repairs](lean/ReplicaRepairCuts.lean) characterizes the remaining differences after any ordered replacements. repairCrash preserves the row budget and held read at each prefix, even with arbitrary writes to initially changed addresses. completeRepair restores agreement without an initial budget only if correct baseline items are supplied for all differences. As Claude emphasized, this does not reconstruct lost sources or implement an OS repair service.

[Repair source](lean/ReplicaRepairSource.lean) derives a winner from actual row contents for a uniform present baseline with a strict unchanged majority. Following Claude’s review, safeSource ties the extracted index to an address outside changedIds and proves actual vector equality with every original row item via rawInj. This is a single observation. The input slice correspondence and stability until copying still need bridging.

[Repair publication](lean/ReplicaRepairPublish.lean) derives request bytes from the unique damaged read and proves payload preservation and CTL safety including hidden outcomes, assuming a fitting buffer and legal publication parameters. Only visible publication establishes a fresh backing. As Claude suggested, we checked the flags. cachedNext false denotes an unfailed handle. Rust fresh=true suppresses prior history. The existing execution model uses stagedEdits with history, so the result covers the logical contract and does not certify the fresh Rust layout. The earlier in-place repair model is separate.

[Prior history gate](lean/ReplicaPriorGate.lean) verifies use_prior extracted from the non-Whole staging branch. Following Claude’s review, the fallible envelope lookup remains conditional. Fresh mode skips it for every generation. Ordinary mode requires a positive generation and matching unit. freshLiteral connects the modeled no-prior branch to extracted emission for Log and Differential. Rust tests cover both widths after damage, rebuilt copies, new origin and reopening. The caller supplies the flags and the stage dispatch remains modeled. The general CTL execution still uses stagedEdits.

[Fresh staging](lean/ReplicaFreshStage.lean) shows that an empty origin list forces the new head, even if a probe would match. literalGateIff characterizes stage acceptance by device success, extracted literal emission and encoding of exactly that plan. Claude noted that literal equality alone permits reuse and that emission does not imply durability. This result assumes no prior origins and stops before envelope and publication checks.

[Fresh generation reads](lean/ReplicaFreshReady.lean) builds Ready with Writer.start from literalGateIff and physical part placement. Following Claude’s review of possible hidden dependencies, the origin list is empty and unlinked attempts discharge InitialReads. No prior Ready or prior history decode is needed. This conditional result still takes the codec, actual decoded manifest and vote, placement, unlinked attempts, storage and damage bounds as inputs.

[Fresh restart safety](lean/ReplicaFreshCTL.lean) reconstructs the visible restart cache from barrier history and the recovered listing. Hidden outcomes use the original round through reboot. As Claude recommended, the outcome-based acknowledgement floor is separate from the reopened session baseline, which can advance on surviving uncertain publication. This proves AG safety under cacheCut, not eventual progress or visibility of arbitrary staging leftovers. A visible outcome still requires matching Ready and equal payload evidence.

[Fresh manifest vote](lean/ReplicaFreshVote.lean) builds the vote from acceptedStore and seedVote on the modeled output slots, deriving the decoded plan via the codec and stage gate. Claude flagged the distinction between readable data and durable publication. placedVote only establishes readability and does not promote an uncertain outcome to visible. seedVote takes the stored slots and does not require an empty previous directory.

[Physical repair recovery](lean/ReplicaFreshRecovery.lean) derives placement with emittedParts, row and manifest budgets by distinctness, and Ready via placedVote for every visible callback result. As Claude suggested, hiddenRestart independently proves unchanged head, read and CTL safety without placement or damage premises. This uses one fixed input world, the modeled directory cut, a matching read, allocated head, width agreement and unlinked attempts. The initial medium is a model input, not evidence of OS durability.

[Repair from damaged storage](lean/ReplicaDamagedRepair.lean) constructs a fresh job for the recovered bytes and uses the damaged disk as the initial medium. As Claude requested, repairBinding distinguishes the fresh argument true from the extracted use_prior result false. The modeled UnitFiles adapter has no link source without a base. The adapter itself is not extracted. damagedRepair constructs a safe observation for every legal request including generation exhaustion, which leaves damage unchanged. RepairObservation records public outcomes only. Safety for each callback comes from physicalRestart. Buffer fit, legal allocation inputs and modeled fault limits remain.

[Read bounds](lean/ReplicaDamagedRepair.lean) now discharge the explicit buffer-fit premise of damagedRepair. Writer.start supplies the initial bound and advanceOk identifies the current bytes after a writer step. historyReady and readUnique transfer the bound to recovered reads. This proves representability, not memory availability. Claude highlighted the need to keep the actual acknowledgement ledger distinct across restarts.

[Repair acknowledgements](lean/ReplicaRepairLedger.lean) carry a separate logical client ledger, addressing Claude’s warning about conflating it with the reopened session watermark. replySpec derives the receipt conditions from RepairObservation, including the parent sync error when an unconfirmed head advances. repairWithLedger joins a safe repair to its public reply. exactLedger and ledgerBounds cover finite receipt sequences with no progress assumption. This is a proof variable, not a new persistent file.

[Repair observations](lean/ReplicaRepairUnique.lean) fixes the request including fault choices and derives event, listing and selected generation uniqueness. recoverReply constructs a safe matching witness without inferring payload equality from a head number. As Claude suggested, ledgerFromReplies allows different callback failures whenever confirmed generation histories agree.

[Repeated repair](lean/ReplicaRepairSchedule.lean) generalizes damagedRepair to worldRepair. Each policy receives the preceding recovered World and receipt history. pathReceipts holds for every such observation path. scheduleFromDamage constructs a path with the original payload and AG at every logged state, and bounds the independent client ledger on that same path. As Claude noted, this is existence for each finite policy list, not universal payload safety for arbitrary metadata witnesses. Each request supplies its initial medium. Continuity of physical disks across calls, warm handles and eventual success are outside this result.

[Repair disk image](lean/ReplicaFreshVote.lean) adds placedImage and preserves placedVote as a projection. Following Claude’s review, the backing bytes equal the explicit putSlots output. The manifest starts five slots above the allocation floor. The proof establishes preservation below the floor, independent rows and Ready under subsequent data-row masks satisfying withinBudget. This alone does not establish that a staged image became visible.

[Visible repair backing](lean/ReplicaFreshRecovery.lean) lifts the placed image through the recovered cache listing. visibleBackingDisk establishes robust backing for that very round, with the session baseline at the new head and earlier bytes preserved below the allocation floor. As Claude noted, the Ready lift quantifies over admissible row masks. Visibility is required here, and a hidden outcome cannot claim this new backing.

[Repeated repair with carried storage](lean/ReplicaRepairCarry.lean) constructs successors using the preceding damaged disk for placement. As Claude suggested, hidden cuts are checked by outcome and retain the old protected state. Visible repairs use visibleBackingDisk and reset pending edits on the new backing. carrySchedule constructs finite runs and carryCTL proves ledger bounds, original pinned reads and AG for all runs satisfying this transition contract. This models protected storage only, with legal fresh allocations, no intervening external damage and no claim about untracked staging debris or OS handle lifetime.

[Damage between repairs](lean/ReplicaRepairFaults.lean) proves totality for finite state-dependent schedules, exact byte replay below the initial floor and client ledger bounds. Following Claude’s review, only bounded edits between completed modeled operations are included. Each repair contributes one receipt and each damage command one ordered batch. The current read needs the per-generation budget. An initial pinned read additionally uses the lifetime budget, including initial edits.

[Recovery at intermediate cuts](lean/ReplicaRepairResolved.lean) characterizes the endpoint budget by existence of a bounded replay from an agreeing baseline. Replay and the carried medium have identical endpoint budgets at each command boundary. Following Claude’s warning, no operation is canceled and final safety is never extrapolated to earlier cuts. interruptedDamage treats a prefix of the next bounded fault batch separately. Current recovery and AG hold throughout these cuts. Held reads require the endpoint bound at the chosen cut, without a lifetime bound.

[Update and repair receipts](lean/ReplicaUpdateReceipt.lean) derive the ordinary update head from observedHead and apply receipt arithmetic to disk-backed updates. As Claude advised, PublicStep distinguishes repair from an empty write. A visible update replaces the payload, while repair leaves it unchanged. The observed generation resolves uncertainty for the model trace. This is not a durable client log or retry deduplication.

[Unified recovery traces](lean/ReplicaUnifiedTrace.lean) derive the visible payload by folding observed generations and submitted writes, with a separate confirmed ledger and exact protected-byte replay. unifiedTotal constructs runs for legal finite policies. unifiedCTL covers every modeled run. Following Claude’s request for a concrete check, a Rust test injects an uncertain parent sync, removes live delta copies, repairs, removes different copies and writes an empty payload on both Log and Differential with three and five replicas. This tests a surviving rename, not power loss or the entire OS model.

[Reopening mixed traces](lean/ReplicaUnifiedOpen.lean) derives an exact positive u64 floor from the independent acknowledgement ledger without saturation. Complete directory permutations select the recovered generation and return the folded payload. rollbackRefused performs no payload read below that floor. As Claude highlighted, this assumes stable complete listings and an independently retained minimum for the same store. fullOpenIff shows why an older floor cannot detect rollback at or above it.

[Observed version floors](lean/ReplicaUnifiedPrefix.lean) splits the actual mixed run at any command boundary and reopens the final listing using that intermediate head. The ledger remains monotone. Equal observed generations imply equal payload bytes along this run via MonotoneRead and rawInj. Claude highlighted late writes and generation reuse. The guarantee is for serial modeled transitions and observed generations, not arbitrary disks with the same number or stale operations landing after reopen.

[Generation reuse](lean/ReplicaGenerationReuse.lean) proves the exact next-number rule including exhaustion, and excludes every previously listed generation after a mixed suffix. A hidden uncertain attempt leaves its number available immediately. A visible one precludes that number, even if there is no next number. As Claude suggested, this distinction is proved separately from the Rust test both_parent_images_after_rename, which simulates alternative histories and does not model delayed device writes.

[Private staging entries](lean/ReplicaPrivateOpen.lean) allows PrivateChanges on raw directory entries before navigation filtering. Following Claude’s review, filteredChanges proves commutation and privateWinner uses probes paired with the changed listing. privateOpen and privateStale preserve successful recovery and refusal before payload access. This assumes a complete walk and correct public metadata probes, without concurrent mutations of public names.

[Fallible probes](lean/ReplicaProbeFailure.lean) allow required metadata calls to fail at arbitrary positions. Given matching names and accurate successful public metadata, checked reopen returns the folded bytes exactly when no required probe fails. Failures produce an empty read trace. Following Claude’s review, publicNonDirectory separately rejects a public entry reported as a non-directory. This abstracts errors to a normalized code and does not establish identity across concurrent path replacement or OS-level error propagation.

[Probe error precedence](lean/ReplicaProbeCodes.lean) preserves the observed probe code in a stateful event model feeding extracted try_newest. Forgetting codes yields the decimal producer result and preserves the selected read trace. As Claude advised, twoFailures witnesses arbitrary codes after a successful listing and shows that the first wins. This depends on enumeration order. Classification failures still use zero and the model does not verify platform errno conversion.

[Lazy metadata scans](lean/ReplicaLazyProbe.lean) uses a modeled Source that invokes decimalProduce on one successful metadata result at a time. lazyEq proves equality to the coded event scan. stopAtProbe gives exactly the clean prefix length plus one extracted loop iterations regardless of the suffix. As Claude noted, this counts filtered inputs and does not include OS directory reads or prove the raw iterator adapter.

[Raw directory iteration](lean/ReplicaRawDirectory.lean) models successful byte names and failed directory pulls separately. rawNext calls extracted navigation_entry on successful entries and returns iterator errors directly. Following Claude’s review, rawPullsIff preserves the ordered event trace, including the first error code, and stopAtDirectoryError counts extracted loop iterations. A synthetic probe is used only for simulation. Inputs model the OS results and assume names supplied to the classifier as bytes, without proving UTF-8 validation.

[Strict directory names](lean/ReplicaStrictDirectory.lean) proves that generated names remain valid UTF-8 through enumeration and private changes. strictOpen derives the recovered bytes without a separate encoding premise. Malformed names cannot be navigation entries and terminate the scan after a successful prefix even with a staging prefix. Code zero represents invalid data in this model. Equivalence of OS string conversion to Lean UTF-8 validation remains external.

[Fallible directory opens](lean/ReplicaStrictDirectory.lean) uses raw byte equality as recommended by Claude. strictFallibleOpen allows metadata errors on matched listings. For arbitrary finite input, iteratorNoReads and malformedNoReads imply an empty payload read trace for every reader, even if an earlier error stops enumeration. This removes the clean-prefix and listing correspondence requirements for rejection, without promising which error wins or modeling OS calls.

[Conditional listing completeness](lean/ReplicaRawSafety.lean) integrates strict scans with UnifiedRun and savedFloor. Following Claude’s review, strictFailure excludes all payload reads independently of enumeration completeness. strictStale rejects older heads even with failed probes. strictRecovery requires a complete, accurately paired walk only in the absence of reported probe errors. Silent truncation remains excluded on that branch. The observation compares read traces and values, not OS error numbers.

[Raw failure conditions](lean/ReplicaRawSafety.lean) derives the branch of rawRecovery directly from byte names and OS outcomes. Following Claude’s review, pullFault tests iterator errors unconditionally, rejects invalid UTF-8 before private exclusions and checks stat failures only for public non-navigation names. rawPrefixStops works with an empty or arbitrary remaining suffix. This existential fault test does not claim the iterator consumed that suffix or identify the first error. Semantic directory policy errors are separate.

[Silent EOF on raw pulls](lean/ReplicaStrictPrefix.lean) proves strictCut for every extension. As Claude suggested, the cut counts filtered entries, excluding EOF. probeCut handles early terminal errors. Given a full extension selecting g and a trusted minimum at or above g, cutSafe permits only an empty payload trace or the same generation at equality. A lower floor still permits rollback.

[Unified recovery after a cut](lean/ReplicaStrictPrefix.lean) proves cutRecovery for a saved floor equal to the recovered head. Either no payload is read or the single read returns the exact UnifiedRun bytes. Following Claude’s review, a reported raw fault requires no completion. Otherwise the observed prefix must admit a clean extension matching the directory, even though the OS need never deliver that extension. This is safety only, with no guarantee of availability.

[Head coverage](lean/ReplicaHeadCoverage.lean) removes the tight-floor hypothesis for a precise conditional result. For a fault-free prefix admitting a clean completion and any saved floor from UnifiedRun, the single head read with exact recovered bytes occurs iff the head event is present. traceSource checks the read generation even when two payloads coincide. As Claude noted, a loose floor cannot detect omission of a newer generation.

[Raw directory coverage](lean/ReplicaHeadCoverage.lean) derives the head event from a canonical byte name and successful directory stat. As Claude suggested, eventSupply carries the policy and seen identifiers through induction. Successful full extension excludes duplicate or rejected admissions. directoryCoverage characterizes the exact UnifiedRun read under the same clean-prefix assumptions. The byte result relies on atHead, not stat alone.

[Partial directory walks](lean/ReplicaPartialWalk.lean) derives a complete probe sequence from DirectoryWalk.account and metadata correspondence on the observed prefix. Following Claude’s boundary review, extendPrivate preserves the same suffix through private insertions and removals. walkWinner applies the full policy and uniqueness check across the boundary, including the empty suffix. Canonical probes for unseen rows are logical witnesses only. They can include a newer winner.

[Partial walk recovery](lean/ReplicaPartialWalk.lean) replaces the clean raw extension in directoryCoverage with a partial DirectoryWalk and accurate successful public metadata on fault-free prefixes. walkRecovery proves that the exact UnifiedRun head read occurs iff the prefix has no raw fault and contains the canonical head with a successful directory stat. As Claude suggested, strictFailure separately excludes payload reads on faulty inputs without a walk. No suffix is passed to the actual reader. An omitted head with a loose floor can still permit a stale read.

[Generation gap](lean/ReplicaWalkGap.lean) replaces floor equality by a sufficient observation condition for partial walks. gapSafe allows an older saved minimum if the head is observed or no canonical directory falls in the half-open interval from minimum to head. Following Claude’s review, walkSelection derives the upper bound from walkWinner. Safety allows an empty read trace and does not promise availability.

[Exact stale selection](lean/ReplicaWalkGap.lean) proves staleIff for positive floors and partial walks on fault-free inputs. Staleness is relative to the recovered world head. The scan selects an eligible older generation exactly when there is no raw fault, the head is absent and an observed generation lies between floor inclusive and head exclusive. prefixDominates proves existence of a qualifying winner. Following Claude’s review, pickedRead separately relates the selected generation to the reader, including reader failure. The head is a specification value and may be unknown to a caller.

[Generation uncertainty](lean/ReplicaFloorSlack.lean) bounds the recovered head above the saved floor using an initial upper bound and a fold over modeled event tags. An uncertain parent sync adds at most one generation. A current acknowledgement resets even nonzero prior slack. Following Claude’s ordering concern, this uses the ordered, complete UnifiedRun receipts, including uncertain outcomes. It does not cover missing or reordered reports. Rust errors need not expose these internal tags. slackCTL retains the original AG guarantee.

[Boolean acknowledgement bound](lean/ReplicaFloorSlack.lean) counts every unacknowledged modeled operation conservatively and resets on acknowledgement in log order. rollbackDistance derives eligibility from the extracted acceptance decision. At zero, zeroExcludesStale excludes older picks even without listing assumptions, and flagRecovery gives exact bytes or no payload read for partial walks. Following Claude’s review, the flags and saved minimum must reflect the same ordered ledger. Their durable capture by a caller remains external.

[Extracted receipt interval](lean/ReplicaReceiptWindow.lean) replays the new Rust proof-kernel receipt_window transition. The lower endpoint agrees with recordAck and the upper endpoint saturates at u64::MAX. replayBounds proves enclosure by induction. Following Claude’s review, ordered current acknowledgements and at most one possible advance per missing acknowledgement follow from Receipts. Arbitrary stale inputs are unsafe. This is a verification kernel, with no automatic runtime persistence.

[Interval recovery](lean/ReplicaReceiptWindow.lean) connects the extracted transition to UnifiedRun and AG. Starting with the maximum possible upper endpoint eliminates a caller-supplied drift bound. Use only the final upper endpoint as the modeled open_at_least minimum. Given a faithful partial walk on clean inputs, the result is the exact head read when clean, observed and equal to that endpoint, and no payload read otherwise. Following Claude’s review, the endpoints are ordered and uncertain attempts never lower the upper bound. MAX is a valid generation, so equality there is safe even without a prior acknowledgement. An overly high minimum can refuse a valid store. Receipt capture and runtime opt-in remain outside the theorem.

[Trusted open](lean/ReplicaTrustedOpen.lean) checks the opt-in Rust API against the interval model. checkedReplayEq shows plausibility checks preserve ordered modeled receipts. exactReadEq models the additional upper guard under the store lock. Following Claude’s review the API rejects unexpectedly newer generations before reading payloads. Only receipt_window and the existing kernel operations are extracted. The wrapper, serialization with writers, durable history and correct initial checkpoint remain external.

[Lost acknowledgements](lean/ReplicaTrustedOpen.lean) permits repeated loss of confirmations while preserving the order and number of durable reservations. Following Claude’s review, each retry needs its own reservation. reservedCTL combines the existing UnifiedRun AG property with an exact read or refusal under this independent receipt-loss model. Equality of the upper endpoint to the actual head suffices even if the lower endpoint differs. No new CTL transition or liveness claim is implied. Torn slots, omissions and mismatched stores remain outside Recorded.

[Orphan reservations](lean/ReplicaReservations.lean) removes the equal-length requirement between publication attempts and durable slots. An unused reservation does not change the real generation but can widen the replay interval, so a trailing orphan may cause refusal. paddedCTL preserves the AG guarantee over the original run. Following Claude’s boundary review, mixedLoss combines consecutive orphans with an erased confirmation and noOrphanAck excludes a fabricated orphan acknowledgement.

[Reservation protocol](lean/ReplicaReservations.lean) derives Reserved at every reachable journal prefix. Only an idle writer can reserve and only the current attempted slot can be filled. A crash closes the pending phase and may erase confirmations without changing slot count. Following Claude’s review, crashLength proves that count property and journalCTL projects to paddedCTL for the corresponding UnifiedRun. This reuses the existing recovery machine and its AG theorem. The modeled reservation must be durable before publication and the two histories must describe the same attempts.

[Joint publication and reservation runs](lean/ReplicaJointRun.lean) derives log correspondence by induction. Each publication is a single UnifiedRun step with a reservation. Byte faults leave the journal unchanged. Following Claude’s review, stranded witnesses a crash immediately after reservation, projectJoint transfers the original AG guarantee, and embedUnified realizes every disk run with a matching journal. jointCTL needs no separately supplied alignment equality. Physical durability and serialization of reservations remain external.

[Receipt snapshot replacement](lean/ReplicaReservationFile.lean) composes the extracted byte writer with CrashFS private inode and directory barriers. Starting from a durable old file, every modeled cut yields old or complete new bytes. Success pins the new name. As Claude highlighted, only a synced private file can be renamed and recovery ignores leftover temporary names. This models Unix snapshot replacement and assumes atomic same-directory rename and truthful sync. Encoding, locking and receipt placement remain separate.

[Reservation and acknowledgement cuts](lean/ReplicaReservationFile.lean) maps old and new snapshots back into JointRun. Following Claude’s review, confirmedAttempt starts publication only from a successful reservation save. The Rust test injects failures after writing, file sync and rename using JsonSnapshot, then exercises open_with_receipts. The model assumes a round-trip codec for complete files. Corrupt previously synced files and hostile inputs are outside this result. The test injects errors, not power loss.

[Binary receipt codec](lean/ReplicaReceiptCodec.lean) instantiates ReceiptCodec with a proved round trip. The header is 82, 1. Tags 0 and 1 denote an empty reservation and a little-endian u64 respectively. A final 255 is mandatory. Following Claude’s review, Rust limits slot count and tests every strict prefix of the shared wireExample. The Lean model uses singleton write buffers and a slot budget equal to input size. Rust codec agreement is vector-tested, not extracted. This framing cannot detect arbitrary corruption.

[Canonical receipt acceptance](lean/ReplicaReceiptCodec.lean) proves decoding succeeds exactly for the encoding of the returned list within the supplied slot bound. truncated rejects every proper prefix for every bound. Following Claude’s review, the Rust tests also exercise insertions, deletions and replacements. Valid changes to payload bytes can still produce a different canonical receipt.

[Byte-indexed receipt runs](lean/ReplicaWireRun.lean) proves fileCTL for repeated reservation cuts, confirmed reservations followed by publication and interrupted confirmation, and disk faults. The actual modeled file decodes to a matching JointRun at every boundary. replayDisk embeds every UnifiedRun with successful receipt writes. Barriers exclude dirty fragments from the published name. Following Claude’s review we also trialed extraction of the standalone Rust codec in a disposable kernel. Aeneas rejected dynamic trait types in std::io::Error. This model does not establish Rust codec equivalence.

[Bounded receipt reopening](lean/ReplicaWireRun.lean) gives the exact budget condition for entering replay and rejects every proper prefix in the model. Following Claude’s review, the Rust path sentinel test fails if any truncated input or an insufficient budget reaches path resolution. The continuation models control flow. Filesystem effects are tested rather than extracted.

[Extracted receipt primitives](lean/ReplicaWireScalar.lean) proves the production tag guard, low-byte split and checked byte prepend from Aeneas output. Rust tests cover all tag values at length and budget boundaries and overflowing prepend. A trial extraction of the full Rust loops also hit unsupported shared borrows. As Claude emphasized, the wrapper and loop control are still outside extraction.

[Receipt scalar composition](lean/ReplicaWireLoop.lean) proves the recursive loops using extracted Rust scalar operations agree with the specification on every slice-sized input and slot budget. Following Claude’s review, acceptedWire uses the independent encoder and rejectWirePrefix gives an explicit size bound. wireReplayCTL connects decoding to replay on repeated receipt file cuts. The Rust outer loops, allocation, header slicing and I/O errors are modeled or tested, not extracted.

[Extracted decoder loop](lean/ReplicaWireCursor.lean) proves termination and equality of the production receipt_body loop to the bounded parser under the modeled cursor. Its next_tag consumes one byte and reports the exact suffix length. Its word consumes eight bytes using assemble. Following Claude’s review, an arbitrary push predicate may reject a slot. Rejection immediately stops the loop and no partial list is returned. The Rust adapter, including slice splitting, reversed word iteration, Vec allocation and error mapping, remains tested rather than extracted.

[Decoder dispatch and recovery](lean/ReplicaCursorRecovery.lean) composes the extracted body loop with a modeled two-byte header and store continuation. Allocation failure, every proper prefix and over-budget histories yield no dispatch. With successful allocation, cursorCanonical gives exact acceptance. cursorCTL retains the AG guarantee and relates dispatch to the checked generation window. Following Claude’s review, the header, adapter and real store effects remain explicit trust boundaries.

[Extracted receipt slices](lean/ReplicaWireInput.lean) proves the production header, raw tag and eight-byte word adapters. Following Claude’s review, wordLoop tracks the decoded suffix and bounds the accumulator before every prepend. Successful calls preserve the exact remaining slice. Short reads and bad headers fail. Rust tests compare against standard slice operations. The trait glue assigning the suffix and handling output allocation remains outside extraction.

[Slice-based receipt recovery](lean/ReplicaSliceRecovery.lean) uses the extracted header and both slice operations in the extracted loop. Following Claude’s review, every continuation decreases both input length and budget and preserves representability. Oversized lists cannot arise from a Rust slice. sliceLoopEq preserves the full state including partial output. sliceCTL carries allocation failure, insufficient budget and replay through the existing AG guarantee. Vec behavior and method wiring are modeled. No fairness or availability claim is made.

[Receipt Vec output](lean/ReplicaVecOutput.lean) refines the reverse accumulator using Aeneas Vec.push. Following Claude’s review, the sum of emitted slots and remaining budget stays within usize, so the model’s length guard never changes the extracted loop result. A failed reservation leaves the vector unchanged. The model takes try_reserve outcomes as inputs and does not prove allocator internals, physical capacity or the Rust method glue.

[Vector decoding through recovery](lean/ReplicaVecRecovery.lean) composes the modeled Vec with extracted slice and loop operations, checked receipt replay and exactRead. Following Claude’s review, vectorOpenCTL distinguishes allocation failure, invalid receipts, a completed scan with no payload read and the exact head read. vectorSuccess establishes the positive case with sufficient budget, successful allocation, a matching upper endpoint and a clean head observation. The Rust growth regression verifies ordering and discards partial output on a malformed final tag.

Following Claude’s design review, lastAck collapses both replay bounds to the final acknowledged word. vectorConfirmed uses the two non-strict fileCTL inequalities to derive exactness from the decoded suffix alone, even after earlier unanswered slots. A trailing reservation is outside this sufficient condition.

The former manual appendSlot now aliases extracted receipt_append. ReplicaVecRecovery.outputBound (in the ReceiptWire namespace) bounds every exit including rejection. bodyDelivery connects receipt_output to visible and vectorOpenCTL. As Claude noted, try_reserve, the conversion of its result to a flag and io::Error construction remain external. The failure theorem concerns the vector supplied after reservation.

[Reservation handling](lean/ReplicaVecOutput.lean) supersedes the manual flag conversion. Following Claude’s review, reservedSuccess and reservedFailure cover both branches of the extracted generic Result handler. reservedCursorEq derives CanPush from that result. [reservedOpenCTL](lean/ReplicaVecRecovery.lean) carries the refinement to recovery for arbitrary reservation observations. An allocation report implies an Err witness. The allocator, preservation of contents across try_reserve itself and io::Error conversion remain external.

Following Claude’s review, deniedPrefix strengthens reservedOpenCTL with an input decomposition, byte equality and a strict slot bound. The proof derives the bound at the point of failure even with an insufficient overall budget. This is an existential witness, not a claim of uniqueness.

Claude recommended carrying earlier grants through induction. deniedPrefix and reservedOpenCTL now certify the first denial. localDecode and reservedConfirmed require grantedPath only for the encoded slots. The acknowledged suffix, sufficient budget and clean head listing still apply to exact reads.

[ReplicaWireEncoder](lean/ReplicaWireEncoder.lean) extracts both Rust writer loops. emitWord proves low-byte-first emission, including zero. emitSlots carries the output prefix and reserves space in the length proof for the terminator. encodeExact establishes byte equality, receiptRoundtrip composes the reservation-aware decoder, and encodedHistory relates every FileRun input slice to extracted output and JointRun. Following Claude’s review, the usize bound is explicitly a model bound. Real allocator failure, capacity limits and aborts remain external.

encodedOpenCTL derives the output size bound from FileRun and identifies the slot sequence using canonical decoding. As Claude suggested, the proof rewrites the input slice using established byte equality. It covers the recovered file, not arbitrary torn prefixes.

Following Claude’s review, bodyPrefixFree removes exactly eight data bytes after each word tag. tornDecode rules out any delivered slots for every proper prefix of a representable encoded stream. tornOpen applies this to FileRun without an extra size premise, independently of reader, listing and starting generation. This proves refusal on truncation. Restoration requires a complete surviving source. Arbitrary byte replacement is outside this lemma.

[ReplicaWireTransfer](lean/ReplicaWireTransfer.lean) uses ByteWrite.blocks on the extracted encoder vector as one slice. Following Claude’s review, transfer derives the fragment from the actual drain events. Short output keeps the old file and fails to reopen in isolation. flushFailure needs no assumption about the number of transferred bytes. These are properties of the modeled publication protocol.

refineTransfer uses the actual drain result to select a canonical abstract event script, addressing Claude’s concern about unconstrained witnesses. It preserves the same SaveCut, acknowledgement and post-crash file, without equating private temporary bytes or event counts. singleReserve and singleAttempt produce FileRun for fileCTL. They assume representable encoded lengths and the stated save outcomes.

singleTotal and cycleTotal remove the two save-result premises for arbitrary ByteWrite event lists. Following Claude’s review, cycleCTL conditions the UnifiedRun step on this cycle’s actual reservation acknowledgement. An unacknowledged rename may still leave a reservation on disk. A failed finish preserves the attempted step and either the pending or final file. Representable sizes, the conditional data-step refinement and filesystem model remain requirements.

[ReplicaReceiptCommand](lean/ReplicaReceiptCommand.lean) derives the prior slots with recoverFile and constructs each authorized data step with damageTotal or repairCarryTotal. Following Claude’s review it handles every DiskCommand.fault via FileRun.fault under its existing damage budget. commandTotal establishes existence and commandSound covers every modeled outcome. guardedSave models refusal before encoding when the length exceeds usize. That branch is a specification policy, not a verified Rust allocation guard. Physical allocation and filesystem guarantees remain external.

commandsTotal covers finite scripts. commandsSplit preserves the actual suffix and log decomposition of a given execution. As reviewed with Claude, savedBound and commandBound derive representability inductively from empty receipts, allowing commandsPrefixCTL to invoke encodedOpenCTL without assuming a size bound at each restart. The trusted initial generation, guardedSave policy, damage budget and reader assumptions still apply.

[ReplicaReceiptLimit](lean/ReplicaReceiptLimit.lean) proves guarded subtraction computes the exact encoded size predicate without overflow. boundedBytes verifies the extracted kernel for all usize budgets. maxBudget recovers guardedSave exactly at usize::MAX. Following Claude’s review, the public wrapper caps budgets at isize::MAX, a subset covered by boundedRefines. A rejected save has the publication outcome of an empty event script. The cap expression, physical allocation and allocator aborts remain external. The existing unbounded encoder is unchanged.

[ReplicaBudgetCommand](lean/ReplicaBudgetCommand.lean) derives budgetRunTotal and budgetRunRefines for finite scripts. Following Claude’s review, rejected saves use an empty abstract event list. The refinement preserves command policies, crash cuts, final state, receipt bytes and public log. This connects the extracted bounded encoder to the modeled command protocol. The protocol driver and physical allocation remain external.

budgetPrefixCTL splits the original execution with its budgets intact, as suggested by Claude, and applies encodedOpenCTL to the actual intermediate file. refusedReservation proves stuttering for a size rejection on a modifying command. refusedCompletion retains the data step and the pending receipt, including cases where its result is unknown.

[ReplicaReceiptReplayLoop](lean/ReplicaReceiptReplayLoop.lean) proves the extracted Rust replay loop equivalent to checkedReplay for every slice and initial window. replayExact covers zero rejection separately. replayedOpenEq derives the slice length bound from decoding, and replayPrefixCTL derives a nonzero checkpoint for every modeled budgeted prefix. Following Claude’s design review, production calls the kernel directly. A differential test compares 46,655 histories and checkpoints against the former validation logic, including saturation. Store identity, completeness of supplied receipts, filesystem guarantees and the outer I/O adapter remain external.

[DurableGeneration](lean/DurableGeneration.lean) checks the extracted `committed_generation` used under the durable writer lock, including stale generation and overflow. The surrounding lock, file operations and batch algorithm are outside this extraction. See the [session model](../lean/DurableSessions.lean).

### Adaptive history GC

[HistoryGc.lean](lean/HistoryGc.lean) reasons about the pure [Rust functions](../proof-kernel/src/history_gc.rs) called by the worker, using generated Aeneas definitions. Strategy slots are Watermark (0), ReferenceCounting (1), and MarkAndSweep (2). The gate defers, requires tracing, or admits all three. Policy codes are Eager (0), KeepRecent(2) (1), and Incremental (2).

- `cost_nat` and `optimal_recommendation` minimize the saturated u64 prediction for one observation. Multiply microseconds per file by file count, add 20 for switching, and clamp to the u64 maximum. Ties favor the incumbent, then slot order.
- `installation`, `confirmed_minimum` and `trace_only` check the hold. A valid incumbent may remain for the first observation of a different best strategy. The selected cost never exceeds that incumbent's estimate. A confirmed choice attains the minimum. Tracing is mandatory if it alone is eligible.
- `policy_spec`, `budget_spec`, `delay_spec` and `backoff_spec` check file-budget and timer decisions. `budget_bounds` preserves 1–256 from the initial 16. `delay_bounds` preserves 250–30000 ms from the initial 250 ms.
- `tick_spec` checks composition of the extracted calls against the model. `tick_safe` and `tick_equivalent` extend an arbitrary prior adaptive history, using the pin and link assumptions of [DurableSessions](../lean/DurableSessions.lean).

The optimum is for the supplied one-step estimates. Clock acquisition, slot conversion, installer side effects, wall-clock waits, OS lock enforcement and physical deletion are outside the extraction. Retention may only preserve additional files.

### GC forecast feedback

[HistoryForecast](lean/HistoryForecast.lean) starts from the observed duration in nanoseconds (u128), prior optional strategy estimates, file counts, actual removals and the measured strategy. The clock and filesystem remain inputs. Nanoseconds for budgeting and microseconds for forecasting saturate independently. The divisor for per-file ceiling division is at least one. First observations initialize a cell. Subsequent estimates use floor(min(u64::MAX, 3 × old + unit) / 4). Unmeasured cells retain their exact prior value, including absence. Defaults are 10, 15 and 40.

`forecast_spec` connects the extracted time, growth, cell and default operations to the next sample. `forecast_optimal` specializes the cost minimum to those updated estimates when all three strategies are eligible. `next_decision_spec` includes the feedback budget, gate and switch hold. `forecast_equivalent` connects successful ticks to full-scan validation for any prior adaptive history. It assumes the Rust adapter supplies the correct measured slot and fresh counts. It makes no assertion about forecast accuracy or convergence.

### Shared controller transitions

[ControllerStep](lean/ControllerStep.lean) proves the extracted generic [prepare and finish functions](../proof-kernel/src/controller.rs) against a transition on active strategy, pending recommendation and switch count. The pending candidate is recorded only after successful installation of the retained incumbent. Confirmation or an invalid incumbent allows immediate adoption. Failure preserves all three fields, including a previously confirmed candidate. The switch count never decreases or wraps. The adapter supplies lawful equality, passes the proposed target to the installer and reports its success flag. A missing observation skips installation.

[HistoryController](lean/HistoryController.lean) feeds the forecast and selected policy through that generic step. `measured_failure` preserves the prior controller and emits no new decision. `measured_equivalent` identifies the successful strategy and policy with the earlier selection model and preserves full-scan validation. The proof covers controller state. A callback that mutates an external resource before returning an error must provide its own recovery. The GC worker stages controller changes on a clone and an I/O error may leave some eligible files already removed.

### Interrupted history sweeps

[HistorySweep](lean/HistorySweep.lean) checks the extracted Rust deletion gate, stop condition and accounting. Both committed deltas and abandoned staging files share one file budget. For any prefix of successful unlinks, including interruption or a later I/O failure, `totals` proves the count bound and saturated logical byte total. The time target cannot block the first removal when the budget is positive. `prefix_safe` and `prefix_equivalent` connect each protection strategy to the indexed validation theorem. Assumptions include correct identification of staging files, pin discovery, complete ordered links and faithful I/O outcomes. The proof models the successful prefix, not the filesystem iterator, crash persistence of unlinks or directory sync. On error the public API returns an I/O error without a partial report.

### History predecessor traversal

[HistoryLinks](lean/HistoryLinks.lean) checks the Rust predecessor guard shared by validation and marking. A same-arena link steps back one generation and decreases its offset. An arena change allows a one- or two-generation step. The Lean walk terminates using the remaining generation distance. Success reaches the exact stop generation with a strictly descending list whose length is bounded by the initial distance. `traced_equivalent` supplies this ordering to the interrupted sweep proof. The loop is modeled over a total read/visit function. Footer decoding, cross-arena address validity, physical I/O progress, completeness of the committed chain and live pin discovery remain separate obligations.

### Cross-process history pins

[HistoryPins](lean/HistoryPins.lean) verifies the extracted lock-probe fold. An exclusive acquisition identifies a stale registration, WouldBlock retains the generation, and other errors abort discovery. Stale files are removed after enumeration under the same exclusive anchor. The fold preserves exactly the busy observations and computes their minimum independently of enumeration order. `discovered_equivalent` derives membership for the sweep proof from a busy observation and permutation of the collected list. Complete directory enumeration, canonical name decoding, accurate OS locking, and sort permutation remain assumptions. The Linux process test kills a reader, then verifies that a previously protected delta becomes collectible.

### History generation names

`HistoryNames.lean` reuses the checked decimal fold for the unpadded ID
before the first dot in history pin and delta filenames. It proves acceptance
iff the 1–20 ASCII digits have no redundant leading zero and evaluate to the
returned u64, including generation zero. `named_membership` relates busy
pin observations to these IDs. Directory completeness, regular-file and
suffix checks, byte iterator fidelity and OS lock semantics remain assumptions.
The Rust regression test compares against parsing and formatting back to text.

### Reference-counted history collection

`HistoryCounts.lean` uses the extracted branch binary search with a virtual
zero slot. On a nondecreasing u64 slice with space for the extra index,
the result equals the number of pinned generations at or before the delta,
including ties, and cannot exceed the slice length. The Rust test compares
with `partition_point`. For every interrupted sweep prefix, `unlinked_zero`
requires the count lookup correspondence only at actually removed deltas.
`interrupted` derives conflict-check equivalence for busy pins without a
chain completeness hypothesis for this mode. Sorting/permutation, BTreeMap
lookup fidelity, file identity and the OS probe/unlink trace remain boundaries.

### Lazy references and sorted inputs

`HistoryLazy.endToEnd` supersedes the per-delta map assumption above.
Reference counting sorts only after a sweep is selected, borrows the pin
slice. The original implementation called `pin_live` after the budget check. The extracted
merge sort supplies both permutation and sortedness under the existing
Sequence model. The proof assumes faithful Vec/iterator and comparison
adapters, space for one extra index, and that successful delta unlinks use
the observed live bit. Staging files need no count. No delta-count map
is allocated. Merge sort remains the specification for this proof.
The previous reference-counting path sorted generation IDs in place.

`HistoryInPlace.equivalent` identifies any ascending permutation of the
scanned u64 roots with the extracted merge sort result. Equal generations
carry no separate identity; their multiplicity is preserved. `sameCount`
proves the exact count at each query generation and `sweep` transfers the
budget, accounting and conflict guarantees below. This assumes the standard
library sort_unstable contract, not a source-level proof of that algorithm.
A Rust differential test compares both orders and partition counts through
4096 pins with duplicates, zero and u64::MAX.

### Reference sweep decisions

`HistoryDecision.endToEnd` derives the live-bit correspondence previously
required by `HistoryLazy` from the extracted `pin_removable` call. It
combines budget and timer checks, skips, successful unlinks and terminal
unlink failure. Staging candidates bypass the pin search. For any such
trace starting within budget, successful removals stay within budget,
the byte counter saturates at u64::MAX, and a busy transaction sees the
same conflict result as a full scan. The trace models observed OS outcomes,
not the Rust filesystem loop or durability of directory changes. Directory
identity, lock coverage, input order adapters and faithful OS results remain
assumptions. This theorem is specific to reference counting.

### Adaptive history directory samples

`HistorySample.lean` verifies the extracted streaming step and gap calculation.
For any finite sequence of successful observations, the counters equal the
clipped file count, sum of logical lengths and counts of eligible and covered
entries. The two classes are disjoint. Stage files are always eligible.
The gap estimate subtracts covered entries from the generation span with
a floor of zero. Interpreting this as missing generations requires distinct
delta IDs. `directory_choice` and `directory_failure` connect the resulting
sample to the forecast, budget and controller model. Directory enumeration,
metadata reads, pin count and oldest generation are inputs. A metadata error
returns before planning. Logical lengths need not equal allocated space.

### Validated sampling windows

A live pin newer than the durable generation now returns InvalidData before
planning or stale-pin cleanup, including when an adaptive tick would defer.
Unlocked future names are still stale. The regression covers all three
manual strategies and an idle automatic pass before and after unlocking.
`HistoryWindow.lean` derives the generation watermark and pin count from
checked observations and relates them to controller selection. Given unique
delta IDs, the reported gap count is exactly the number of absent generations
in the half-open interval from the oldest live pin to the durable generation.
With no pins this interval is empty. Enumeration of this interval occurs only
in the specification. OS probe fidelity, complete enumeration, distinct names
and faithful Vec length conversion remain adapter obligations.

### Canonical generation uniqueness

`HistoryUnique.directory_gaps` derives distinct delta generations from distinct
accepted filename stems and Aeneas decoder calls. The proof peels the final
digit, proves equality of the preceding digits recursively, and distinguishes
the valid single zero from an empty name and padded aliases. Staging names
do not participate. The remaining directory assumption is that a regular
file with a given exact suffix and byte stem is enumerated at most once.
This does not establish completeness of OS enumeration.

For the separate pin namespace, `distinct_count` proves that the runtime
count represents distinct live generations, including when multiple
transactions share one lock file. `distinct_choice` carries that cardinality
into the controller model. The proof counts generations, not lock holders.

### Publishing adaptive history ticks

`AdaptiveHistoryGc::tick_candidate` computes a replacement from an immutable
receiver. The extracted `history_gc::publish` commits a complete candidate
or returns the original error with the old state. A busy observation is
successful and publishes scheduling feedback. The blocking loop propagates
errors. The retry theorems apply when a caller invokes tick again.

`HistoryPublish.lean` proves error erasure for arbitrary retry sequences
with fixed successful inputs, preservation of pending choices, a saturating
switch-count bound, and agreement with the measured controller model. The
reference-counting partial-failure theorem separately preserves the conflict
check after a prefix of successful unlinks. Errors do not undo file removals.
Future measurements can therefore differ. The generic publication proof
assumes the candidate is supplied by the adapter. It does not verify Rust
cloning, OS calls, or timekeeping. A regression removes a reachable segment
after compaction, forces three failed trace attempts, then restores it and
checks that exactly one switch is published.

### Lock contention and mixed tick schedules

`HistoryBusy.lean` proves the extracted contention delay never shortens
a valid interval. After three consecutive busy ticks it stabilizes at the
larger of two seconds and the original valid delay. A previous 30-second
idle delay thus stays at 30 seconds during contention. This may defer a
newly useful sweep, in exchange for fewer probes under contention.

`mixed` proves the 250–30000 ms interval invariant for arbitrary successful,
busy and failed ticks. The projected active strategy, pending choice and
switch count agree with replaying only completed observations. The model
takes measured durations, growth and workload as inputs. It does not
predict wall-clock timing, prove OS lock fairness, or erase updates to the
busy report and timer. Rust tests exercise real lock contention and retry
with a pending choice, and check all valid millisecond intervals.

### Feedback across repeated observations

`HistoryFeedback.lean` threads the file baseline, timer, deletion budget,
strategy state and cost cells across arbitrary tick sequences. The extracted
`feedback` computes growth using the incoming baseline and records the
saturating difference between observed files and removals for the next
tick. It resizes the budget only for a selected plan. `exact_feedback`
connects both branches to the existing delay and budget proofs.

`replay` shows that erasing busy and failed ticks preserves active and
pending strategies, switch count, baseline, budget and cost estimates for
the same successful observations. Both schedules retain the 250–30000 ms
timer and 1–256 file budget bounds. Their timers may differ. Directory
observations, elapsed times and removal outcomes are external inputs and
can change under different schedules. The model uses the per-slot EWMA
specification and proves pointwise agreement with Rust's extracted
`observe`. The array traversal and enum-to-slot mapping remain adapters.

### Concrete adaptive cost array

`HistoryArray.lean` relates the extracted three-element array to the
function-valued estimates in `HistoryFeedback`. The Rust helper tests the
u64 slot before conversion to usize and touches just the selected element.
A missing or out-of-range slot leaves the array unchanged. The proof covers
bounds, conversion, indexing, update and all unaffected cells. `simulate`
and `repeated` show correspondence for one or arbitrarily many successful
observations. `mixed` compares this execution with abstract replay including
busy and failed attempts, given the same successful observations. Delays
can differ. The mode-to-slot bijection is proved for the Lean mapping and
tested against the Rust adapter, whose enum match is not yet extracted.

### Typed GC mode selection

`HistoryMode.lean` checks the extracted kernel enum, its numeric slot and
the reverse conversion of the winner. The selector reads the fixed score
array directly. The forced gate selects MarkAndSweep. With unrestricted
choice it returns a mode of minimum estimated cost. The controller retains
its hysteresis and may therefore postpone that choice. Gate zero bypasses
selection. The integration theorem covers both successful and failed
installation and assumes the score array agrees with the estimated costs.
Recording a measurement cannot update another mode's slot.

The public HistoryGcStrategy enum stays in the library crate. The two
exhaustive conversions between it and the kernel enum are tested for all
variants, outside the extracted kernel. The Rust regression compares ties
and extreme scores with an independent minimum-by-key selection.

### Adaptive GC score construction

`HistoryScores.lean` removes the score-alignment premise from the typed
controller proof. The extracted `scores` reads all three optional estimates
from one array, applies the default for each missing value, then uses the
same file count and incumbent for all three saturating prices. Gate zero
bypasses scoring. The minimum-price result concerns unrestricted selection
before hysteresis. The repeated execution theorem carries the active mode,
pending choice, schedule and cost array across completed observations and
relates them to the feedback model. The public enum adapter, time and
filesystem observations remain outside this computation.

### Retention and applied deletion limits

`HistoryRetention.lean` links the numeric policy in the controller model
to the extracted typed retention decision and its cutoff, deletion budget
and ordering flag. Automatic sweeps pass the kernel policy directly to
`limits`. Manual policies and the public decision report use tested enum
adapters. An incremental budget counts successful unlinks including staging
files. KeepRecent protects published generations in the half-open interval
from the saturating cutoff to the current generation. Staging files and
abandoned generations at or beyond current are outside that interval.

The prefix proof is independent of the protection strategy. For reference
counting the selected limits are also connected to the pin-based conflict
equivalence theorem. The ordering flag requests oldest-first processing.
This proof does not verify the directory sort or the OS unlink operation.

### Oldest-first incremental sweep

`HistoryOrder.lean` indexes the sweep by its remaining candidate list.
Every successful unlink trace is a prefix of the eligible subsequence,
including when a deletion fails, a budget is reached or the pass stops
early. Delta generations are strictly increasing, with staging candidates
only after the eligible deltas. `bounded_front` limits that prefix to the
first budget eligible entries. `conflict` connects this trace to the
reference-counted conflict equivalence proof.

Rust checks strictly increasing adjacent IDs after incremental sorting
and rejects duplicates or disorder before deleting any delta or stage.
This adds a linear check. The proof assumes the checked sequence is the
one visited, the sort preserves entries, removal outcomes are observed
faithfully and the protection predicate stays fixed during the sweep.
Staging candidates are indistinguishable in the generation projection.

### Bounded incremental selection

`HistoryFront.lean` proves that filtering and selecting the smallest
eligible generations before sorting the selected prefix preserves the
budgeted candidate list, including trailing staging files. The proof
uses permutation of entries, separation at the pivot, the selected length
and sortedness. `matches_full` transfers the interrupted sweep result to
the full-sort specification. This is a proof of the selection algorithm's
contract. The Rust Vec primitives and their permutation behavior are not
extracted. Timing can change the number of successful unlinks.

Already ordered input needs no sort. For unsorted inputs of at least 4096
deltas with a budget at most a quarter of the input length, Rust checks
all IDs before filtering. Dense generations use one bit per generation
in the inclusive min-to-max span, rounded up to whole bytes. A contiguous
131072-entry input needs 16384 bytes of bitmap payload. A span requiring
more than N bytes or a failed reservation falls back to sorting and
checking the complete input. The dense path partitions eligible entries
in place and sorts at most the budget. Smaller or larger-budget sweeps
retain the full sort. Thresholds are performance heuristics.

`HistoryBitmap.lean` proves the extracted byte offset and bit update,
collision freedom above the lower bound, and the byte bound given the
computed extrema. From a zero table, `scan_spec` detects exactly whether
all generations are distinct, including entries outside the deletion
budget. The scan models Vec indexing and mutation by a functional table.
The extrema fold is modeled over lists. `dense_scan` proves that the dense
guard excludes empty input, bounds all accesses and yields the exact
distinctness verdict. Allocation, Vec operations and fallback dispatch remain
Rust integration assumptions.

`HistoryDispatch.dispatch` ties both successful paths to a canonical
merge sort of the input. On the full path the final strict adjacency
check implies uniqueness. On the partial path the bitmap scan checks
even excluded generations. The proof handles a fitting input, truncation
to zero without a pivot, and positive limits with both pivot checks.
Every modeled interrupted sweep produces an ordered prefix of the same
budgeted candidates. This uses permutation and length contracts of Vec
operations and models successful branch checks. It does not prove that
an I/O operation succeeds or that two executions stop at the same time.

`HistoryDispatch.complete` strengthens prefix inclusion to exact equality
of the deleted generation sequence (stages represented by None) when the
loop exhausts its input or reaches the deletion budget. Its Clean relation
excludes early timeouts and errors. `HistoryDispatch.conflict` uses the
broader Walk relation, retaining earlier successful unlinks on failure.
It combines canonical prefix order, count and saturating byte accounting
with MVCC conflict equivalence under the existing reference-count pin
scan and history assumptions. Neither theorem models directory durability.

### Repeated incremental sweeps

`HistoryRounds.invariant` composes arbitrary finite sequences of successful
candidate selections and possibly interrupted deletion walks. Each sweep
may change the strategy, budget and other pins. For a generation observed
busy throughout, the needed segment list is unchanged and each report is
a prefix of its own canonical budgeted order. `HistoryRounds.conflict`
transfers this equality to indexed validation against the original log.

Boundary protection uses the observed minimum, including the maximum u64
generation. Reference protection uses the mathematical count predicate
(see HistoryDecision for the sorted-slice implementation). Only marking
requires a successful predecessor walk and coverage of published segments
from its stop generation. The model assumes stable pin observations,
faithful set membership and unlink reports. These rounds contain no
interleaved commits, pin release by the protected reader or crash replay.

`HistoryRounds.Timeline` additionally interleaves sweeps with logical
publication. At each finite prefix, `replay` compares retained history
against a log without GC. `interleaved` proves conflict equivalence for
any snapshot at or above the current protection floor, given its
starting values. Both logs receive identical committed batches in replay
order. This is a logical append model, independent of the reverse physical
walk. Publication atomicity and snapshot acquisition are outside this lemma.

`advance_scan` derives a nondecreasing floor from two observed pin scans.
Readers may leave in any order. A newly observed generation must be at
least the previous published generation, and publication cannot regress.
Every busy generation in the second scan retains its needed history.
Timeline also accepts unsorted eager or retention walks. An idle sweep
requires an empty pin observation at the current floor and all published
segment bases strictly below it. The model assumes a stable publication
during each sweep and excludes acquisition below the floor. The Rust
rolling_history_floor test alternates all three strategies, verifies point
and phantom conflicts, drains idle history and starts a fresh reader.

`HistoryRounds.between_scans` derives the new-pin condition from modeled
publication, checked capture and last-holder release events. Rust validates
the handle generation and registers its history subscription under one
shared anchor acquisition. Previously a stale handle could temporarily
expose an obsolete pin before capture rejected it. The regression test
checks rejection without creating that file, followed by a successful
refresh and registration. The proof assumes coherent lock observations,
monotone publication and last-holder release. OS lock behavior and the
session adapter are outside the extracted kernel.

### Shared readers and releases during pin enumeration

`HistoryHolders` counts live subscriptions per generation. A release
removes a generation from the live set only on the last close. During an
exclusive-anchor scan the model permits releases between probes. An
observed busy generation was live at scan entry, and every reader still
present at exit was observed busy if enumeration covered the initial
live files. Stale pin cleanup therefore preserves all surviving holders.
`transition` uses these inclusions across two scans without assuming
simultaneous observations. `conflict` transfers the timeline result to a
surviving reader. Assumptions include one registration per holder, complete
enumeration, accurate lock probes and no new registration under the
exclusive anchor. Rust tests race 16 rollbacks against three GC strategies
while one reader checks for a phantom. Thread scheduling is uncontrolled.

`HistoryHolders.census` derives probe coverage from the extracted decimal
recognizer and the directory entry relation. Distinct canonical pin names
yield a duplicate-free list containing every surviving generation and
only generations live at scan entry. This assumes enumeration includes
the canonical file of every initially registered generation. It cannot
detect missing or externally renamed files.

### Indexed MVCC range checks

`HistoryIntervals` models the Rust interval vector in reverse order, with
the last interval at the head. Folding sorted valid ranges merges shared
endpoints, preserves every overlap with a valid block and produces strictly
separated intervals. The first lower endpoint at or below the block high
key in reverse order is the predecessor used by Rust. `search_spec`
combines it with point reads and covers record lookup by setting both
bounds equal. `conflict` connects block filtering to surviving readers
and full-log validation. This Nat model assumes the sort permutation and
order, point set semantics, partition-point contract, valid block fences
and query coverage. It does not extract the standard library or byte decoder.

### Journal block construction

`HistoryBlocks.pack` models Journal::finish on strictly ascending key
buckets, taking one bucket and up to 31 more. The first and last keys
bound every change. `layout` proves disjoint ordered fences within each
generation and exact row preservation, including repeated writes.
`conflict` derives the valid-block condition for retained history and
relates interval-filtered validation to replay of the unblocked buckets
in chronological order. The Rust test probes every inserted key at sizes
31, 32, 33, 64 and 65, plus a gap between consecutive blocks. Assumptions
include ordered BTreeMap iteration, correct per-key grouping and faithful
encoding and decoding. The model operates on logical rows and does not
establish byte offsets or checksum correctness.

`HistoryBuckets` models Journal::record as a left fold appending to
per-key buffers. For ordered distinct map keys covering all input edits,
`stable` proves that every key's subsequence is preserved exactly,
including repeated writes and tombstones. `conflict` now compares the
indexed journal after GC to replay of the original ungrouped batches.
The BTreeMap contract and codec fidelity remain assumptions.

### Reverse generation validation

`HistoryNet` models one key in the two Rust maps. The forward fold keeps
the first old value and last new value within each generation. The reverse
fold keeps the newest result and replaces the old value while walking
backward. `chronological` proves equality with chronological combination
for arbitrary group boundaries, including empty compaction batches.
`conflict` connects this check to ungrouped replay after GC. It assumes
the query selects exactly the touched keys and decoded per-key records
match their chronological before/after values. The Rust differential test
compares history and raw snapshot validation across nine combinations of
initial and final values including absence and repeated edits.

`HistoryRequests.exact_keys` derives exact query membership from a trace
of get and range calls plus edits. Inverted ranges contribute no keys,
inclusive singleton ranges count, and blind writes enter the point set.
`conflict` builds a sorted plan and applies the reverse history proof.
This models membership in Rust sets by deduplication and uses a logical
sort by lower endpoint. Disk record fidelity remains an assumption.

### Per-key history fidelity

`HistoryFidelity.walked_conflict` derives the record-stream condition
from per-generation storage and the link walk. Projection onto one key
commutes with capturing its old value, grouping, GC and block selection.
Strictly decreasing links and strictly increasing publication bases turn
equal generation membership into exact newest-first order without repeats.
This includes empty batches and does not require contiguous generations.

The file model projects each generation onto a selected key. It assumes
that the published chain contains the expected bases, each projected
payload at its base encodes the original before/after records, and the
generation codec round-trips. It does not verify actual sidecar framing,
storage integrity or the serializer. The logical disk model supplies
these contracts explicitly.

`HistoryChain.conflict` replaces the separate base-membership and ordering
hypotheses with a publication model starting at the pinned node. Each
publication records its predecessor generation and a valid readable
link in the final view. The walk then reaches the exact pinned node,
including arena and manifest address, in strictly decreasing order.
Older links may be unreadable. Preservation of the modeled links by
physical writes and crash recovery remains a separate obligation.

### Fixed history footer reads

Rust reads the 52-byte PCDELTA1 footer with one seek and one read_exact
into a stack array. This replaces two seeks and overlapping reads of 20
and 40 bytes. The file format is unchanged. A regression test checks
nonzero offsets, trailing bytes, every truncation and all 416 single-bit
mutations of a sample footer.

`HistoryFooter.same` proves identical acceptance and header results on
stable byte lists, including malformed or short inputs. Errors collapse
to None, so OS error precedence and syscall counts are outside the claim.
`roundtrip` recovers the 32-byte header between arbitrary prefixes and
suffixes. `published` and `exact_walk` connect placement in each arena
to HistoryChain. Assumptions include intact placement, correct field
decoding and a deterministic four-byte checksum. No collision resistance
or arbitrary corruption detection is assumed. The parser models Rust
operations directly in Lean and is not extracted from std::io.

`HistoryHeader` composes the five fixed-width fields at offsets 0, 8,
12, 20 and 28. Its round trip includes the index length and index CRC.
`publish` discharges the header-width and predecessor-decoding conditions
of Placed for an encoded header. Primitive 32-bit and 64-bit word codecs
are assumed to have the declared widths and round-trip laws.

`HistoryWords` instantiates the header fields with base-256 little-endian
encoding. It proves both directions for all 4- and 8-byte words and shows
that numeric size and CRC comparisons accept exactly the byte comparisons
in HistoryFooter. `walk` uses those checks to reach the pinned node.
The Rust fixture uses independently packed fields and a zlib checksum.
The model assumes a common checksum function, intact placement and the
standard Rust integer conversion semantics. It does not extract std::io.

`HistoryFrames` models the length-prefixed record loop and Rust
split_record. Parsing terminates even for zero-length payloads. Every
sequence of representable payloads round-trips. Conversely every accepted
input is exactly the concatenation of its decoded frames with no leftover
bytes. This covers framing, not interpretation of the record payloads.
Rust tests include short headers, short bodies, zero-length records,
multi-byte lengths and a maximum-u64 length with no body.

### Selected record decoding

`HistoryRows` models triples of key, old value and new value, with absence
distinct from an empty string. It composes length framing with a fallible
single-record decoder, then reads blocks in index order and generations
newest first. `reject_row` and `reject_block` propagate any selected
decode failure through the whole load. `conflict` derives validation from
a per-record round-trip law, representable lengths, and the stored order
and values of touched keys. Unrelated rows in the same block need not
have their previous values reconstructed from the filtered history.
The serializer implementations and physical block placement remain
assumptions. A Rust integration test exercises JSON, MessagePack and
Postcard with Unicode, embedded NUL, absence, empty strings and ABA.

`HistorySidecar` lays out consecutive encoded blocks followed by an
encoded directory. It verifies cumulative offsets, index suffix recovery,
bounds and checksum comparisons on intact files. Filtering directory
entries returns the same subsequence of payloads in order. Reading all
blocks composes with HistoryRows to restore the concatenated records.
This model uses natural offsets and assumes representable file sizes,
a directory codec law, trusted index length and checksum, and a separate
selection predicate. Generation IDs and key fences are not serialized
by this offset model.

### History directory validation

Rust checks every directory before any payload is skipped. Offsets must
start at zero, advance without gaps or overlap, fit u64 and end at the
index. Every block needs space for a record length, and inclusive key
fences must be valid and strictly separated. Selected records are checked
against their block fences. Noncanonical indexes now fail with InvalidData.
Skipped payloads remain unread, so these checks cannot detect all changes
to a sidecar, particularly a misreported fence with a matching checksum.

`HistoryDirectory.positions` characterizes offsets by prefix sums and
`ordered` characterizes the predecessor check by pairwise separation.
`generated` connects the checks to sorted packing and framed nonempty
blocks with representable total length. The two Lean lists model fields
of the same entries. Rust iteration and deserialization are assumed.

`HistoryDirectory.decoded` derives the minimum block length and decoded
row bounds for generated blocks. Every map key must originate from an
edit. The proof allows repeated changes to a key and an empty batch.
It uses the single-record codec law and representable frame lengths.

### Adjacent payload reads

Rust reuses the decoded index's byte buffer for selected history blocks.
The reader owns the file and skips a seek only when the previous complete
checksum-verified read ended exactly at the requested offset. An error
invalidates the position. A counting reader exercises two contiguous runs,
a checksum failure, retry and truncation.

`HistoryCursor.equivalent` compares the cached position to independent
offset reads, including checksum and short-input rejection. `indexed`
connects it to selected sidecar payloads. `first_only` shows that a
successful nonempty full payload scan of a validated directory needs
exactly one explicit seek, excluding index loading. This models stable
file bytes and standard cursor advancement, not operating system syscall
counts, timing or injected seek failures.

### CRC32 table compatibility

The durable B+ tree uses a compile-time table of 256 u32 entries (1 KiB).
`HistoryChecksum` proves the lookup step equals eight bitwise rounds
for arbitrary accumulators and input bytes. The fold yields identical
checksums with the original initialization and final complement. This
is a BitVec model of the two algorithms, assuming the Rust table is
initialized as specified. Rust tests compare prefixes and a known vector.
A local optimized microbenchmark (five-run medians, about 4 MiB per run)
measured 16.8 to 4.3 ms for 40-byte chunks and 17.5 to 7.9 ms for 4 KiB
chunks. These timings isolate checksum work and do not measure DB latency.

`HistoryTable` models the 256 constant table writes and the low-byte XOR
used for indexing. It proves every accessed slot contains the eight-round
value and connects the resulting checksum to HistoryWords. `read_old`
shows the new lookup reads an intact chain written by the earlier bitwise
algorithm. The model treats array writes as functional updates.

### Streaming repeated history writes

The Rust validator keeps one pending key per selected block, retains the
first old value and last new value, and updates the global map directly.
It rejects decreasing keys and mismatched first/last fences. An error
discards the validation attempt, including partial in-memory results.

`HistoryStream.total` gives a successful fold for ordered rows.
`joined` proves equality to the per-generation map for disjoint blocks.
`generations` lifts this to the reverse walk and `conflict` connects it
to full chronological replay. The model assumes successful decoding and
ordered block separation. It models map operations by their effect at
each key and does not verify the standard library implementation.

`HistoryCheckedStream.conflict` derives the existence of the streaming
fold from directory validation, selection in index order, checked first
and last keys, and nondecreasing rows. It covers empty selections and
repeated keys. Successful decoding and the per-key storage relation of
HistoryRows remain inputs.

### Final generation comparison

When the reverse walk reaches the pinned base, keys absent from the newer
map can be compared directly. The validator keeps a conflict flag and
continues decoding selected blocks so later corruption still takes
precedence. Previously encountered keys retain the newest value for ABA.

`HistoryDirect.unique` derives strictly increasing emitted keys from
successful run folding and block separation. `once` limits each key to
one emission per generation. `conflict` connects direct comparisons to
chronological validation, modeling the shared flag by the conjunction
of per-key success conditions. The physical walk must reach the pinned
base last, and the existing storage and codec assumptions still apply.

`HistoryFlag.shared` models the single conflict flag and updates to an
extensional map. It proves that a conflict remains set and that checking
the combined flag and map agrees with checking every key independently.
`projected` preserves record order under the query filter. The resulting
`conflict` theorem uses the same storage and successful walk assumptions
as HistoryDirect.

### History visitor and final-generation dispatch

`HistoryVisit.terminal` proves that a successful nonempty predecessor
walk reaches the pinned base exactly once at the end. A zero-step walk
starts there. `prior` derives the newer-key map by folding selected rows
in reverse generation order. `count` proves decoding and streaming retain
the number of groups, including empty bridges. `conflict` combines those
facts with the shared flag proof. Inputs still pair one selected file
group with each visited generation and assume successful decoding.
The Rust test mixes ABA across compaction with a separate oldest-only
key, exercising both outcomes of the direct check.

`HistoryFiles` models lookup by generation, trailer length and checksum,
index generation checks, empty compaction bridges, directory validation,
and selected cursor reads. Successful collection produces one ordered
group per visited generation including empty groups. Missing files fail
the load. `identified` rules out mismatched generation IDs on success.
`conflict` derives the visitor length condition. Trusted inputs include
the header metadata and bridge flag, decoded directory fields, and the
relation between selected files and published records.

`HistoryPhysical` derives the sidecar generation, index length, CRC and
arena crossing from each parsed footer. Successful visits refine the
footer walk. With placed footers they terminate at the pin with exactly
one group per retained base in reverse order. Cross-arena groups must
be empty. The conflict theorem still requires the stored-row relation,
successful decoding and checked output blocks. Directory decoding and
the correspondence of disk bytes to committed edits remain assumptions.
The Rust regression substitutes a valid compaction delta for a prior
generation and checks that validation rejects it.

`HistoryPhysical.checkedConflict` specializes this result to frames
encoded from checked generations in newest-first order. With bounded
record sizes it derives successful decoding in chronological order and
existence of stream outputs from validated fences and ordered rows.
The checked layout and its relation to edits are still inputs.

`HistoryPublication` derives the stored-row relation from chronological
checked generations. Each block must reproduce its segment's edits, and
old values need to agree with replay only on keys touched by the trace.
A neighboring key can have a skipped earlier change and still appear in
a selected block. The Rust regression covers both ABA and an actual
conflict in this case. The theorem takes selection, frame size bounds
and physical visit success as inputs.

`selectedReplay` proves that dropping any occurrences of untouched keys
preserves both before images and final values on touched keys.
`fromEdits` starts from capture of the full retained journal in block
order. The conflict theorem uses this selection witness in place of
assuming old-value consistency. Deriving the witness from the physical
writer and block filter remains separate.

`HistoryPublication.selection` now derives that witness. Segment
bounds and the actual point/range plan imply that skipped blocks
contain no touched keys. Publication advances the full state even
when the reader skips a block. The conflict theorem derives entry
order, edit alignment and selection from one layout equation between
checked blocks and filtered publications. That equation still links
the physical writer to the model. Empty generations are covered by
the separate physical visit and frame grouping assumptions.

The writer premise in `HistoryPublication.conflict` now concerns
**unfiltered** directories only. `filtered` commutes per-directory
selection with flattening, and `indexed` preserves generation positions
including directories with no hits. Bounds for selected frames follow
from the writer's record limits. The flattened writer equation alone
does not certify generation boundaries or the Rust serializer.

`HistoryGenerations` matches one checked directory to each published
batch since the pin. Empty batches still consume a directory. Induction
composes single-batch writes using replay equivalence of key grouping,
and GC preservation supplies the retained window. With placed footers,
the visit ends at the pin, visits the same bases newest first and has
the same number of groups. The writer premise is now per batch.
This does not establish that arbitrary batch sequences are executable.
In Rust a reader pin can block a second compaction. A regression checks
that rejection leaves the generation unchanged and subsequent ABA and
conflict checks still work.

`HistoryGenerations.groupedFrames` models the per-key append in
`Journal::record`. Even when edits interleave keys, the resulting bytes
for each key equal the frames captured after grouping into blocks,
including every intermediate old and new value. This uses the abstract
row codec. Combining key buffers into physical blocks and validating
the serialized directory are separate obligations.

`HistoryBuffers` models the sorted 32-key chunks in `Journal::finish`.
Appending the per-key buffers yields exactly the encoded captured rows
of each logical block, including the final partial chunk. The sidecar
round trip uses the model CRC and an invertible directory codec. It
does not verify the Rust serializer. A Rust test compares the payload
prefix against 130 independently framed Postcard records for 65 keys
written in reverse and then forward order.

`HistoryBuffers.validated` connects the emitted bytes to the directory
validator. If every key came from an edit and total payload length fits
in u64, block counts match, offsets are contiguous and fence validation
succeeds. Each populated block has at least one eight-byte frame header.
Empty histories require no minimum total size.

`HistoryWire` represents the generation and the five Rust block fields.
Erasing logical edits and redundant per-block bases preserves offsets,
fences, bridge emptiness and any bounds-only selection. With a
round-tripping codec the reader scans precisely those entries. The
codec law is assumed, as are representable fields. With checksum enabled,
a Rust regression checks a 33-key generation and an empty compaction
against independently parsed frame lengths and CRCs. It decodes and
re-encodes the trailer byte for byte for each enabled format.

`HistoryWire.generated` pairs emitted offsets and logical bounds with
equal lengths, validates the full directory and reads filtered entries
at their original offsets. For any bounds predicate the recovered
payloads equal the selected emitted buffers in order, even across gaps.
The inputs require populated keys, a representable payload length and
empty keys for cross-arena compaction.

`HistoryDelivery.delivered` connects the wire reader to the checked
generation consumed by conflict validation. It needs agreement only at
the requested generation. The model requires a matching data file,
header length and checksum, and the per-batch directory correspondence.
Arbitrary other sidecars do not affect this local read.

`HistoryDelivery.conflict` derives successful traversal instead of
assuming it. A chronological chain supplies each parsed header, valid
link, stored bytes and local directory correspondence. Induction threads
the updated state while accumulating a newest-first read back to the pin.
Together with the GC timeline and pin coverage this yields equivalence
to snapshot validation without a separate footer-placement hypothesis.
The chain is a storage invariant, not a proof of Rust filesystem I/O.

`HistoryAppend` constructs sidecars and 52-byte footers from the same
index bytes. Induction over successful appends proves that later writes
preserve earlier arena prefixes and all lower generation files. The
reader therefore recovers the header and stored bytes at every step.
`conflict` derives the read chain from these transitions. It assumes
valid links, positions, size limits and per-batch directory agreement.
This append-only model excludes in-place rewrites and failed writes.
The Rust regression checks the first pinned footer and delta across
eight updates and a compaction, without requiring unrelated page bytes
to stay fixed.

`HistoryAppend.locality` weakens whole-arena equality after publication
to matching 52-byte slices on the reachable path above the pin and
matching files at visited bases. `afterCollection` combines append
and conflict validation with deletion of any subset below the global
watermark derived from the pin scan. The same deletion is safe for
each surviving reader with a valid chain and complete probe coverage.

`HistoryRetry` fixes the last published root and committed arena
prefixes. Before another root is published, any finite number of
attempts may replace an uncommitted suffix and leave arbitrary or
missing sidecar bytes at the current generation. Sweeps below the pin
may interleave. Successful header parses survive suffix replacement.
All traversed bases are strictly older than the root, so the original
read chain and conflict equivalence survive. This excludes damage to
committed bytes, uncertain root publication and invalid pin coverage.
A Rust regression obstructs sidecar installation. A pinned reader
blocks tail truncation until it finishes. Reopening then observes the
prior value and retry succeeds after the reader releases the arena.

`HistoryRetry.interleavedConflict` allows attempts and sweeps before
each successful publication as well as after the last one. A successful
retry resumes at the committed extent and replaces the current-base
sidecar. The proof derives preservation of older required files and
the complete final read chain by induction. It assumes that retry
was allowed to reclaim its tail and makes no progress guarantee while
a reader holds the arena lock.

`HistoryAnchor` models decoded anchor slots after initialization. A
single publication targets generation modulo two. If that slot is
unchanged, rejected or fully installed, the other slot protects the
prior generation. After compaction's first installation the second
write cannot take recovery back to the original arena. Induction gives
nondecreasing recovery generations. The conflict theorem requires a
valid history run for the recovered node. The model assumes a readable
manifest, matching schema and no undetected mixed anchor. The Rust
regression replays 14 slot-prefix images across both writes with an
active pin. These are file fixtures, not simulated hardware crashes.

`HistoryAnchorBytes` models the version-2 little-endian anchor,
including the 52-byte CRC input, four checksum bytes and eight ignored
padding bytes. Every prefix write of at least 56 bytes decodes as the
new anchor. An identical prefix preserves the old result. For other
cuts, recovery of the previous or next generation assumes a changed
partial image either decodes as the new anchor or is rejected. CRC32
does not establish that premise universally. The Rust unit test checks
all 65 cuts for eight pairs of images, including generation carries
and the last representable generation.

`HistoryAnchorBytes.bootstrap` covers the missing initial fallback.
Given atomic replacement of the blank anchor by a synced first image,
the two decoded slots yield either the empty store or generation one
with the invariant required by subsequent alternating updates. The
filesystem premise is explicit. The Rust test holds the old image open,
ignores an abandoned partial stage and checks that a corrupted live
first anchor still fails closed. Existing damaged anchors are not reset.

`HistoryOpen` connects the fixed two-slot scan to generation selection.
After length and schema checks, any sequence of modeled publications
selects a nondecreasing generation. The loader is invoked only for that
anchor. Its error is propagated even when the older manifest is readable.
Rust shares the selection routine across the tree and both referenced
database variants. Tests truncate the newest manifest and inject a
one-shot decode timeout. This model assumes the existing decoded-slot
transition contract and does not prove the filesystem read itself.

`HistoryCache` models the whole-value wrapper's staged updates. A ghost
stamp tracks the generation associated with the logical cache. Induction
shows failed attempts leave both components unchanged. The extracted
`committed_generation` guard therefore cannot accept stale logical state
after repeated conflicts. The extracted Rust helper `publish_staged`
installs the whole handle on refresh or publication and only the
physical tree on compaction. It propagates the original error or
returns the successful output, including compaction statistics.
`replay_eq` and `replay_guard` connect arbitrary sequences of these
installs to the guard. Candidate construction, the subfield projection
and I/O outcomes remain modeled. A failed install leaves the local
cache unchanged even if the disk outcome is unknown.
Rust regressions exercise publication and compaction conflicts and a
decode failure during refresh after the manifest has been read.

`HistorySnapshot` verifies the extracted `same_snapshot` guard for
standalone page reads. In the alternating-slot transition model a
generation can remain unchanged only if the node stays the same.
Consequently a successful guard identifies the same node and extent.
A later generation is rejected even when the arena and end repeat.
This assumes no generation reuse outside the publication model,
cooperating locks, and a stable store identity. Lock acquisition and
the OS lifetime of the guard are tested in Rust, not extracted. The
regressions exercise two compactions and probe the lock during decode.

`HistoryCache.sameGuard` connects extracted `observe_generation` to
`committed_generation`. Both require equality with the observed root.
Empty writes need no successor and can succeed at the largest generation.
`replayObservation` also covers staged cache transitions. Rust checks
empty writes under a shared anchor lock and avoids acquiring a page pin
for an empty generation-checked batch. Session capture now checks arena
and extent as well as generation before exposing a pin.

`SessionRead.equivalent` proves that a positional prefix of at most
512 bytes, with fallback for short reads, produces the same payload
and byte charge as the full record reader. `cacheHit` uses deterministic
decoding and a stable committed prefix. These are models of successful
I/O, not extraction of the file adapter. Rust reuses the validated file
and offers its root to the bounded pool after snapshot validation and
pin acquisition. The one-leaf regression measures two decodes through
the first lookup when admitted and three when bypassed.

### Session cache admission

SessionCache.exactAction checks the Aeneas translation of the production FIFO
decision against unbounded arithmetic, including oversize bypass and the
subtraction guard. For eligible misses, minimal proves termination within the
resident count and eviction of the shortest sufficient prefix. boundedSteps
preserves both limits over arbitrary charge streams, including bypasses.
trimSpec, insertSpec and missBound relate this sequence to an extensional
address-to-charge map with a duplicate-free FIFO covering exactly its domain.
The bounds concern charged bytes, not heap overhead. The model assumes a
miss (or empty initial pool), accurate length and byte counters and ordinary
map/queue semantics. Disabled and excluded pages leave the pool untouched.
The Rust loop and standard containers are tested against a suffix oracle
across 20 budget pairs including usize::MAX, not extracted wholesale.

SessionCounters extracts the three production counter operations.
eventsSpec covers any number of increments with saturation at u64::MAX.
releaseSpec and exactBytes prove that removing the minimal prefix and
charging the incoming page preserve the sum exactly without machine
underflow or overflow, including bypass. They assume an initially accurate
counter and charges in FIFO order. Event classification and the number of
calls made by the Rust reader remain outside this arithmetic proof.

SessionProbes.traceSpec uses the extracted cache_probe and the FIFO/map
domain invariant to count hits and misses independently over a lookup.
The first failing probe counts, later probes do not. exactTotal recovers
the attempted length from both increments when neither saturates.
Residency is sampled before the read. The trace supplies aligned maps,
addresses and failure flags; the HashMap implementation and routing loop
are not extracted here. A Rust fault-injection test covers a decode error,
retry, absent key, early return and range-scan exclusion.

SessionLookup connects SessionProbes to the extracted PointGet loop.
countedGet constructs a trace along the selected path, proves the logical
answer and bounds the number of probes by tree depth. Empty trees and
below-fence lookups need no probes. Counts.totals gives both saturated
counts; countedError includes the failing callback and propagates the error.
The Meter contract assumes aligned pre-read snapshots and one cache_probe
update per callback. PointGet's layout and exactness requirements remain.
This does not extract the concrete session HashMap or the generic Rust
routing adapter. A multi-level test checks a second search for present
and absent keys against the first path length with unrestricted caching.

SessionAdapter constructs Meter for a stateful FIFO accounting wrapper
around any PointRead. Its initial Pool carries the domain and budget
invariants; missBound preserves them, so tick and validity are derived.
trackedGet needs the underlying reader layout only. liftFault preserves the
reader error path, failedRead leaves the failing step's pool unchanged
(earlier successful admissions can persist), and residentRead preserves
FIFO order. Errors here are returned Rust Err values, not Aeneas panics.
The wrapper delegates logical page contents to the underlying reader even
on hits. It does not prove that actual cached values match disk contents,
or that an address uniquely identifies a page across generations.

SessionPayload adds decoded values to the FIFO model. From emptySound or
any sound initial cache, replaySpec proves equality to uncached reads for
arbitrary request streams, including encoded charges, short first reads,
decode failures, policy bypass and eviction. rejected proves that a zero
page budget or oversized miss leaves the entire cache unchanged. This is
a fixed-snapshot model with immutable bytes per address and a deterministic
decoder. Link fence validation, transient I/O errors and the operating
system's retention of the pinned file are outside this theorem. The Rust
test compares pinned cached and uncached readers across publication,
compaction and repeated eviction while the live tree has different rows.

SessionFence models the first-key check shared by Rust decode_page and
route. acceptedIff characterizes successful reads by decoded page and
incoming fence; wrongFence rejects a mismatched cache hit even without
assuming cache soundness. checkedTraceSpec covers repeated requests with
different fences at one address. Each rejected step keeps the prior FIFO
and payload map, while probe counters are accounted for separately.
The key projection models the generic Rust first() check, which is tested
on leaves and branches including empty pages, not extracted via Aeneas.
Ordering, fanout and child addresses remain structural decoder obligations.

SessionStructure.inspectSpec combines the fence check with FANOUT = 16,
strict order and the extracted valid_child now shared by the durable
decoder. Adjacent comparisons imply pairwise order for a linear order.
inspectState preserves payload soundness and leaves the pool unchanged
on rejection. The model projects keys and child addresses from a page
and checks shape on every access; Rust relies on prior validation on hits.
The projections, Rust iterator semantics and lawful Ord remain assumptions.
Local checks alone do not imply disjoint subtrees or global tree validity.

SessionReuse proves why a hit can skip structural validation while still
checking the incoming fence. Certified ties every resident page to the
address at which its child offsets were validated. insertCertified and
inspectCertified preserve that invariant across replacement, eviction,
bypass and rejection. reuseTrace and seededTrace give equal responses
and final cache state for arbitrary finite accesses compared with checking
shape every time. fastAccepted also requires payload soundness against the
pinned snapshot. These are model proofs; a Rust regression test changes the
incoming fence of a seeded leaf and branch and checks rejection, occupancy,
FIFO order and successful retry with both cached and uncached reads.

SessionRoute.onceEq and onceTrace justify eliminating the duplicate fence
comparison between read_sized and routing a miss. Both decoder paths validate
the same immutable link before routing. Hits still check the incoming link.
routeTrace connects that change to full revalidation under Certified and
snapshot soundness. These model equalities concern returned pages and cache
state, assuming lawful, stable key equality. The generic Rust route is not
extracted here. A counting key checks one equality per page probe in a
multi-level tree with small and large payloads, cold and warm.

### Avoid sorting live pins during history GC

HistoryPinOrder.checkedPlan connects the extracted lock scan via
HistoryWindow.Checked to the earlier sorted implementation. Its optional
minimum equals the head of any sorted permutation, including empty and
repeated roots. Mark validation is permutation invariant, so an identical
walk at the same stop yields the same protected set or failure. Watermark
and mark-and-sweep now reuse oldest_active. Reference counting now recomputes the threshold without sorting. The scan and mark traversal still run.
The comparison fixes the directory observations and the walk; elapsed-time
budgets can still change how many eligible files are removed in one run.

Manual watermark collection keeps only the optional minimum for live
pins, using constant additional live-pin storage. Directory entries for
deltas, stages and stale pins still require memory. Adaptive planning still
collects every root for sampling and possible strategy changes.
HistoryPinOrder.streamingDecision proves equality to checking all live
generations for each deletion, including stages and empty scans. keepPinned
excludes deletion at or above any observed busy generation for any cutoff.
These results start from a completed, checked lock scan.

HistoryMarkWindow.sameWalk shows that restricting the mark availability
index to [oldest, current) preserves the entire predecessor sequence or
rejection, including missing segments and invalid links. windowConflict
connects this to conflict equivalence under the existing chain completeness
and sweep assumptions. The proof models set membership and collapses read
errors to rejection. Rust still checks all pins and enumerates the directory;
only the auxiliary availability index shrinks. An empty interval skips its
construction without skipping validation.

HistoryMarked.fromWalk uses strict predecessor descent to justify reversing
the visited generations into an ascending vector. This makes mark collection
linear in the number visited (availability checks remain separate).
The extracted marked function uses the verified upper bound and compares
the predecessor for exact membership, including gaps. sameRemoval connects
it to the extracted deletion rule. Assumptions are faithful append/reverse
and room for the virtual extra binary-search slot in a u64 slice.
A differential test compares 256 sparse sets with BTreeSet membership.

HistoryGaps compresses the previously explicit mark vector to skipped
generations. A checked link descends by one or two; gapSpec checks the
extracted emission rule and coverage proves that a completed walk visits
exactly [stop,current) minus those holes. compressed verifies the extracted
trace_contains against that walk using HistoryMarked.exactMembership.
The Rust visitor still checks each visited segment before publishing marks.
Contiguous traces allocate no gap storage. The availability index remains
separate. The membership proof assumes encoded gap keys, sufficient slice
index space and a completed validated walk. Regression tests cover all 256
eight-link patterns at two endpoints including u64::MAX.

HistoryGapBuffer.complete discharges the gap append assumption with
Aeneas record_gap and Vec.push_spec. For the predecessor sequence of a
successful walk, the extracted updates from an empty vector give exact
membership for every generation. HistoryGaps.keySpec and involution cover
the in-memory u64::MAX minus generation encoding. It makes descending
gaps searchable in ascending key order as written, eliminating reversal.
No persistent format changes.
Space is required only for actual gaps and a virtual search slot. The
callback order and successful allocation remain
assumptions; this is not an allocator failure model.

HistoryGapReserve models a fallible gap-vector reservation. The production
callback calls try_reserve(1) only for a skipped generation and returns
OutOfMemory on failure, before the delta/staging sweep. Stale pin cleanup
can already have run. The extracted try_record_gap leaves the vector intact
on refusal. safe proves that an incomplete vector is never returned as a
successful trace; protectedOrAbort connects success to exact membership.
The model assumes a successful reservation provides space and the usual
slice bound for binary search. It does not cover other allocations or OS
process termination. A Rust test injects a capacity error after a valid
prefix and checks that the prefix survives and retry succeeds.

HistoryAvailability.packedWalk connects the fallible availability index
to the original full-directory walk, including rejection on missing files.
The index stores raw IDs, unlike the encoded bridge gaps. It grows via
try_reserve, sorts in place and deduplicates before binary search.
The model treats sort_unstable as producing an ordered permutation,
dedup as retaining one copy per ID, and allocation refusal as returning
no index. It uses the extracted marked search. A Rust test forces failure
after a nonempty prefix. Other GC allocations can still fail independently.

HistoryScanBuffer.allBuckets verifies the extracted generic push_if_ready
over any interleaving of classified live pins, stale pins, deltas and stages.
A completed scan returns every bucket in directory encounter order; a
refused growth exposes no partial scan to cleanup. The single-vector
completeOrAbort also covers filtered availability candidates. Rust checks
capacity or calls try_reserve before pushing and propagates failure before
unlinking stale pins. This assumes correct event classification and successful
reservations providing room. Filesystem calls, path construction and other
allocations remain outside the model.

HistoryUnlink extracts the eligible candidate's size, unlink and accounting
sequence. A failed metadata call propagates without a remove premise.
Removal failure also returns the original error. refinePrefix and accounted
connect the successful prefix to protection, deletion limits and saturated
byte totals using deletion-time observations rather than planner samples.
The trace assumes the surrounding loop stops on error. The adapter models
returned OS results, not atomicity between metadata and unlink, actual
physical space freed, or uncoordinated external changes to the directory.

HistorySweepLoop.verified removes the earlier assumption that the outer
sweep stops on error. It unfolds the Aeneas translation of the production
loop, including exhaustion, timer and file limits, skipped candidates,
successful deletion and terminal errors. A decreasing cursor measure
establishes termination. Every resulting prefix satisfies HistorySweep's
budget, byte accounting and protection conditions, including on errors
where only the error is returned to the caller. The cursor adapter must
implement the eligibility predicate, decrease on each candidate and return
ordinary I/O outcomes. The directory sync after the loop remains separate.

HistorySweepLoop.Directory.conflicts instantiates the loop with a finite
sequence of directory observations, including metadata and removal errors.
The remaining generations lose exactly their head on each fetch. Successful
deletions form a sublist of the input, preserving order and multiplicity.
The theorem connects all three protection strategies to conflict equivalence
for a busy root, assuming the chosen live predicate and a sorted complete
history chain. It models the iterator and ordinary OS outcomes, without
asserting an error always leaves the filesystem unchanged. Rust checks
1,344 combinations of eligibility, file budget and metadata failure.

HistoryBarrier.activeSpec connects the extracted sweep loop, finish_sweep
and publish for an active adaptive pass. A sweep error bypasses directory
sync. A completed sweep calls sync once even at zero removals. The first
error preserves controller state, while success publishes feedback derived
from the completed counts. All outcomes retain the protected-prefix and
budget guarantees. The counter models calls to the directory adapter,
not OS durability or rollback of earlier filesystem changes. Feedback
is parameterized; idle and lock-contention branches are separate.

`HistoryBarrierFeedback.measured` specializes the active pass to
`HistoryFeedback.advance`. Successful synchronization feeds the actual
removal count into the saturating file baseline and budget feedback.
The selected plan uses the pre-sweep sample and the cost cells use elapsed
microseconds. A scan or sync error preserves the entire incoming runtime,
including forecasts. The candidate next state in the theorem is hypothetical
on error. The sweep context, directory observations and timing remain inputs.

`HistoryPlannedSweep.plannedSweep` derives the active plan from eligibility
or a pinned gap with files. The same forecast determines the controller's
policy code and the extracted retention limits used by the actual sweep.
Even on errors the removed prefix respects that budget and excludes live
and retained generations. Only successful sync publishes the prospective
controller and baseline (observed files minus prefix length, saturating).
The protected predicate and ordered directory stream are still supplied
by the caller. The busy and idle branches do not enter this theorem.

`HistoryAdaptiveConflicts.conflicts` uses the prospective controller mode
to instantiate protection before the sweep, even if an error later leaves
the previous mode installed. One removal prefix works simultaneously for
every busy pin discovered by the scan and every query. Indexed validation
on the surviving history agrees with validation against the original
current state. This assumes a permutation of scanned pins, a descending
chain covering the required log segments, and the abstract protection
function. Directory operations and synchronization are modeled outcomes.

`HistoryPublishedSweep.publishedSweep` derives descending link order and
coverage for every busy probe from one published path to the scanned
watermark and a retained-history timeline over the same batches. Each
segment inherits its batch base, so even a partially completed sweep
agrees with replay of the original edits from the transaction generation.
The path is a logical witness, not an extra disk walk for non-tracing
strategies. Readable published links, timeline consistency, probe results
and the pin permutation remain premises.

`HistoryPublishedSweep.byteSweep` obtains the same sweep and conflict
guarantees directly from the packed footer bytes at each published end
offset. `Written` records the original reference-checksum encoding.
Header round trips and the table-based checksum reader derive the walk,
without assuming decoded predecessor values or a successful read.
This is a model of intact bytes in the final arenas. It still assumes
valid link metadata, correct placement and a consistent batch timeline.
It does not establish OS durability or detection of arbitrary corruption.

`HistoryArenaAppend.afterWrites` derives intact footer placement by
induction over committed appends and abandoned suffixes. Any prefix of
a speculative append preserves the previous root's complete walk.
A commit uses the end of the encoded footer (proved 52 bytes) and the
existing valid-link guard. The model uses logical arena tails and only
extends them. It does not cover overwrites, recycling, filesystem
durability, or validation of the separate index payload.

`HistoryRetrySweep.retrySweep` derives the published history path from
`HistoryRetry.Run` starting at the scanned watermark. Failed attempts
can replace earlier speculative tails, collect below the protected floor,
and reset to committed lengths before successful appends. The final
disk may still have a torn suffix. The chronological delivery chain
yields each predecessor via the physical header parser. This removes
the separate footer placement premise for these runs. The logical
timeline must describe the same batches. This theorem concerns indexed
validation, not physical sidecar decoding after the final sweep.

`HistorySidecarSweep.physical` applies the successful deletion prefix
to the modeled delta files, including on sweep or directory sync failure.
Every recent batch base, even one without indexed blocks, belongs to the
walk from the final retry disk to the held watermark. This preserves the
delivery chain. For every held generation at a batch boundary or the
current root, the post-sweep physical visit and decoded validation agree
with replay of the remaining edits. The suffix proof derives the snapshot
state by applying earlier edits to the watermark state and inherits
directory bounds. A skipped generation is not a snapshot boundary. The
registration trace starts with no holders and records the previous
generation as each published batch base. Captures, shared releases and
publication imply that surviving holders reference real boundaries and
never future generations. The scanned minimum need not still be held
when the sweep starts. The pin directory trace records canonical name creation, sharing, release
and stale-file removal. A successful pass derives probe coverage from
the extracted number parser and lock outcomes, including releases during
enumeration. It assumes a stable, complete OS listing of regular pin files,
agreement with the modeled renderer at capture, correct lock semantics, alignment with
the batch history, consistent retry inputs, codec and block bounds, and
exact mapping of deleted generation IDs to sidecars. This does not model OS directory aliasing or power loss.

`HistoryDecimal.roundtrip` models unpadded pin stems with the extracted
Rust generation digit step. Twenty steps suffice for every u64, including
zero. The resulting ASCII bytes are canonical and the extracted history
parser returns the original generation. The capture trace uses this renderer.
Equivalence to Rust standard decimal formatting is tested at every power
of ten and its neighbors and near u64::MAX, not proved for std::fmt.

`HistoryFile::name` uses a 26-byte stack buffer for pin and delta names
at creation and lookup. It avoids a temporary formatted String. Path
joining can still allocate. `HistoryDecimal.fill_spec` models the initialized
suffix and cursor of the right-to-left loop. `fileName` proves both suffixes
fit for all generations, and `parsedFile` connects the initialized stem to
the extracted parser and pin trace. The digit step is extracted. The
slice writes, suffix split, and UTF-8 conversion are modeled or tested.

`HistoryFile::parse` separates the first dot and checks the exact kind
before parsing the generation. `HistoryDecimal.exactName` characterizes
successful parses in the byte model by equality with the rendered name.
`unambiguous` excludes two kinds or generation IDs for one name. The pin
trace uses this check. The first-dot split is modeled by recursion over
bytes, with the suffix including the dot. The Rust string library and OS
name conversion are outside the extraction.

`HistorySidecarSweep.Paths.consistent` connects removal by filename to
the generation-indexed disk in the physical validation theorem. Given
an initial correspondence and a list of successful unlink names paired
with their classified events, deleting those names removes exactly the
reported delta generations. Staging names cannot collide with decimal
names. The delta/staging sweep leaves every canonical pin path unchanged.
This excludes separate stale-pin cleanup and assumes byte-exact path
identity, without aliases or replacement between listing and unlink.

`HistorySweepLoop.Selection` strengthens the extracted loop proof.
A successful removal can only follow a skipped entry if that entry
was ineligible. A deadline, budget stop or failed unlink ends the
successful prefix. `Paths.liftNames` therefore identifies the exact
removed names as the first k eligible candidates, where k is the
successful count, including before a failed sync. Distinct inputs stay
distinct. This also identifies staging names when the original ordered
listing and classification are available. Generation IDs alone cannot
distinguish staging files.

`PinDirectory.cleanup` verifies the separate stale-pin deletion pass.
Successful probes queue only unlocked stems, in discovery order. Counts
can decrease during enumeration. Every prefix of cleanup leaves a valid
registration trace and a parseable pin for each remaining holder, even
when a later unlink fails. The anchor excludes new subscriptions. This
does not claim that all unlocked pins disappear in one pass or that
a failed cleanup proceeds to delta sweeping.

`PinDirectory.checked` derives the extracted future-generation guard
from registrations and probe-time counts. An unlocked stale file can
have a future generation. A busy probe cannot in this registration model.
`physical` now constructs its forecast window from the scanned minimum
(or current generation), current root, and the representable pin vector
length. Its pin count equals the busy probe count, even if readers
release during enumeration. For distinct accepted delta stems the gap
count equals the missing generations in the scanned half-open interval.
The file sample and elapsed time remain inputs.

`Paths.Measured` supplies classified names and observed metadata lengths
in iteration order. `Paths.totals` connects these rows to the extracted
sample accumulator. Distinct full names imply distinct delta generations,
even with multiple staging files. `Paths.sameForecast` proves permutation
invariance of the entire planner input for the same runtime and window.
The sweep order can still affect which files are removed before a stop.
Metadata reads are inputs and may differ from later unlink-time reads.

`Paths.referencePrefix` connects measured candidate IDs and the extracted
sweep to the incremental partition proof. Under the preparation contract,
k successful removals have the same IDs as the first k eligible candidates
of a full sort, with staging entries after deltas. `Paths.oldestFirst`
proves strict generation order in this branch. Non-incremental policies
retain measurement order. This compares equal prefix lengths, not elapsed
times. The partition and ordering contracts for Rust library calls remain
assumptions. Protection and conflict safety do not require these contracts.

For unsorted dense inputs passing the bitmap uniqueness check and a
one-file budget, Rust now scans for the minimum eligible generation,
swaps its handle to the front and truncates, or clears the list if none
qualify. This avoids retaining and partitioning the eligible vector.
`HistoryDispatch.denseOne` shows the generation-level fold satisfies the
same preparation contract as the full and partial sorts. Vector indices,
handle movement and truncation are tested, not extracted by this proof.
Already sorted and sparse paths still enforce the limit in the sweep.

`HistoryWinner.prepared` refines the single-slot proof to indexed pairs
with arbitrary handles. The winning index is in bounds, and two modeled
writes followed by truncation retain the associated handle. The empty
case returns no entry. This is a list model of enumeration and vector
operations, not an extraction of Rust standard library internals.

A local WSL microbenchmark compared the preparation functions before
and after 50d35d2 (rustc -O, shuffled dense keys 0..65536, 32-byte rows,
budget 1, 40 timed runs alternating order, median, input cloning excluded).
With all rows eligible the median fell from 379 to 215 microseconds.
With half eligible it fell from 503 to 429 microseconds. With no eligible
rows it rose from 117 to 120 microseconds. These single-machine numbers
include the uniqueness check but no filesystem I/O or end-to-end GC.

The single-slot scan now compares against the best eligible generation
before probing protection. `HistoryWinner.guardedScan` proves the same
winner and index, with each input counted as a probe or a skip. A smaller
but protected generation still requires a probe. A separate WSL benchmark
compared this change with the previous single-slot scan, using the same
65,536-row setup above and a partition-point predicate over 4,096 pins.
Median preparation time went from 916 to 167 microseconds for all eligible,
1,632 to 178 for half eligible, and 869 to 904 for none eligible. This
synthetic predicate measures the cost of repeated binary searches, not
the complete protection adapter or filesystem latency.

`HistoryFirst.checkedHead` proves the sorted reference index starts at
the observed minimum. Rust checks that agreement before sweeping.
A nonzero reference count needs only one comparison with the first pin.
`correct` proves the modeled decision directly without an extra index
slot, and `equivalent` compares it with extracted `pin_removable` under
the original slice bound. Full counts still use the binary lookup.
The first-element adapter is modeled and tested, not extracted.
In the same WSL single-slot microbenchmark, substituting a first-element
test for partition_point with no eligible rows reduced the median from
766 to 144 microseconds. With all eligible the two medians were both
about 152 microseconds. These numbers exclude sorting pins and disk I/O.

`HistoryFirst.positiveCount` generalizes the sorted check to arbitrary
root order. The reference-counting branch now folds the minimum once
over the observed roots, cross-checks the lock scan, then shares the
boundary test with Watermark. Watermark reuses the scan minimum directly.
`agrees` derives agreement from probe results. `direct` proves equivalence
to the reference-count predicate without sorting or a virtual slot.
The physical sweep theorem now takes the scanned list directly. The
exact count helper still expects sorted inputs when used independently.

Manual reference counting streams the minimum active generation during lock
probing. `HistoryFirst.manual` proves the zero-or-one entry summary agrees
with the extracted scan and yields the full pin list's eligibility decision,
including the empty case. Only pin storage is constant here. Adaptive
selection and mark-and-sweep still retain all roots. The scan model assumes
the supplied lock outcomes and does not verify OS locks or Vec internals.

`HistoryFirst.manualPrefix` connects that compressed context to an arbitrary
prefix of successful unlinks after a completed probe scan. For every busy
generation, even one omitted from the summary, the necessary history survives
and filtered conflict validation agrees with the full scan. This requires
no sorted or complete chain witness for reference counting.

`HistoryGapReserve.admittedRoots` models the short-circuit validation of
active roots against extracted compressed mark lookups. Given a successful
walk and buffer build under the reserve and size bounds, acceptance is
equivalent to every root being current or on that walk. The Rust adapter
drops the pin vector after protection, before candidate partitioning.
Iterator plumbing and allocation lifetimes remain outside extraction.

The production root check now runs the extracted `history_gc::trace_accepts`
loop. `HistoryGapReserve.suffix` proves its indexing, increment and early
return agree with validation of the remaining slice. `extractedRoots`
discharges lookup totality from the successful compressed walk and proves
the exact Boolean result, including rejection. Supplying the complete pin
slice from real directory locks remains an adapter obligation.

`HistoryRootScan` connects reverse-order lock observations to the actual
discovery order of the fallible pin vector. A successful build retains
exactly the busy probes. A refused push aborts rather than validating a
partial list. `survivingRoots` combines the extracted mark validator with
directory coverage and reader releases under the exclusive anchor. Every
remaining reader has a root at the current generation or on the walk.
A reader that closed after its probe may still be retained. The proof
assumes canonical registration, complete enumeration and faithful lock
outcomes. It does not establish those properties of the operating system.

`HistoryRootScan.rejected` characterizes rejection by an observed busy
generation outside both the current root and the completed walk. A release
after that observation cannot change this decision. `retry` proves that
validation passes on a fresh successful scan and walk if every holder at
retry start belongs to the new trace or is current. This does not guarantee
I/O progress. The locked compaction-gap test checks that rejection preserves
an orphan delta, retry removes it, and the older reader still detects conflict.

Mark-and-sweep checks available segments in descending walk order by
shrinking an exclusive end index into a sorted candidate slice. Each
candidate is discarded at most once. After sorting, checking m links
against n candidates takes O(m + n) comparisons overall.
`HistoryAvailability.cursor` proves the extracted Rust loop terminates
without index underflow or out-of-bounds access for a valid starting
index. Its remaining list is the reversal of the retained prefix.
`threaded` and `started` connect successive returned indices to the list
model. `walkProbes` uses checked link descent to show that its answers
match the extracted binary searches, including misses. The outer callback
and sorting remain adapter obligations.

`SessionProbes.lean` models a per-lookup cache depth. `depthSpec` preserves
the attempted prefix, including a failed read, and counts deeper probes
as misses. `depthBudget` applies the FIFO bounds to eligible admissions.
These are trace properties. The depth adapter is not extracted.

`ByteWrite.groupWrite` lifts the extracted exact-write loop to a buffer
of concatenated WAL frames. Under the reported-progress model a short
write leaves complete frames followed by at most one fragment. Encoding,
the group adapter and filesystem durability are outside this theorem.
The Rust tests compare bytes with single inserts and reopen every tail cut.

`SessionReuse.independentViews` proves that comparing projected values
from two accepted page reads detects the same differences as using empty
caches, even at equal addresses. Each cache must be certified and sound
for its own snapshot. The result is local to page reads. It does not
establish the OS lock protocol or full transaction serializability.

`SessionRead.offsetWindow` proves that a record decoded from a suffix of
a bounded 16 KiB prefix, falling back when incomplete, agrees with direct
decoding. It assumes bytes from the same pinned extent. File I/O, window
selection and the mapping from Rust slices remain outside extraction.

`HistorySweep.paced` proves the extracted quarter-backlog calculation
equals the capped ceiling even at u64 limits. `pacedPrefix` bounds every
interrupted unlink prefix and protects all live generations. These are
counts of deltas and stages, excluding stale pins. Directory enumeration,
durability latency and eventual progress under new arrivals are outside
the arithmetic proof.

`HistorySweep.scheduledSafe` models busy attempts as no-ops and acquired
passes as successful unlink prefixes. With a caller-enforced skip cap,
the streak stays bounded and a generation live through all passes survives.
The result counts completed calls and assumes faithful lock outcomes.
It gives no wall-clock guarantee and does not prove OS fairness.

`ByteWrite.orderedReplies` relates a sequence of successfully completed
groups, including recursive preflight splitting, to the original request
order. Rejected requests consume no ID and accepted frames retain their
byte order. `allSynced` propagates the local durability premise for each
completed write. The channel, thread scheduling, error delivery, encoding
and OS barriers are outside extraction. Rust tests cover writer failure,
oversized requests, shutdown and matching IDs after reopening.
