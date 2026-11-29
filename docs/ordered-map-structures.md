# Ordered-map data structures

This document records the meaning, representation, invariants, intended
performance, and research basis of the ordered maps in `persist-collections`.
It also states where an implementation stops short of the complete algorithm
described by a paper.

## Shared model

Every type represents a finite partial function from a totally ordered key set
`K` to an unrestricted value set `V`:

\[
f: K \rightharpoonup V.
\]

Inserting an existing key replaces its value, deletion removes a key from the
domain, and iteration follows ascending key order. The common contract is
[`FiniteOrderedMap`](../src/ordered_map.rs).

Updates return a new map and preserve the input version. Nodes and values are
shared with `Arc`. “Persistent” therefore means persistence of old data-
structure versions; it does not imply durable storage after power loss.

## Implementations

| Public type | Core representation | Intended use |
| --- | --- | --- |
| `PersistentRedBlackTree` | left-leaning red-black tree | deterministic one-entry-per-node baseline |
| `PersistentPaCTree` | binary tree with sorted array leaves | path sharing with fewer allocations |
| `PersistentZipZipTree` | key-ranked binary search tree | compact expected balancing independent of insertion order |
| `PersistentBPlusTree` | multiway branches and sorted leaf pages | range restriction and page-oriented storage |
| `PersistentBufferedTree` | ordered update buffer over a B+ tree | measure update batching before implementing a full B-epsilon tree |
| `PersistentPackedMemoryMap` | sorted gapped array | contiguous scans and batch updates |

### Persistent B+ tree

[`persistent_bplus_tree.rs`](../src/persistent_bplus_tree.rs) currently uses a
fanout of 16. Values occur only in leaves. Insertion path-copies pages and
splits overflow; deletion can leave sparse pages, and `compacted` rebuilds one
retained version densely. This is an in-memory logical tree, not the fully
persistent external-memory algorithm from STOC 2023.

### Persistent red-black tree

[`persistent_red_black_tree.rs`](../src/persistent_red_black_tree.rs) is a
left-leaning red-black tree. Search, insertion, and deletion have worst-case
`O(log n)` bounds. The implementation converts the usual destructive rotations
and color changes into immutable path copying.

### PaC-tree core

[`persistent_pac_tree.rs`](../src/persistent_pac_tree.rs) uses binary internal
nodes and sorted leaves targeted at 16–32 entries. A subtree is rebuilt when
one side exceeds four times the weight of the other. It implements the blocked-
leaf core of PaC-trees, but not the paper's encoded blocks, generic
augmentation, join-based parallel set operations, or parallel scheduler.

### Persistent zip-zip tree

[`persistent_zip_zip_tree.rs`](../src/persistent_zip_zip_tree.rs) derives a
two-part rank from a stable key hash. The same key set has the same shape
regardless of insertion order. Operations have expected `O(log n)` cost under
well-distributed hashes. The hasher provides reproducible shape, not
cryptographic security. This implementation uses immutable path sharing rather
than the paper's fat-node partial-persistence transformation.

### Buffered B+ tree

[`persistent_buffered_tree.rs`](../src/persistent_buffered_tree.rs) keeps
updates in a persistent red-black tree and applies them in a batch to a B+ tree
at 64 changes by default. It is a two-level experiment. It does not place
message buffers in every internal node and does not claim the I/O bounds of a
full B-epsilon tree or the ESA 2025 partially persistent construction.

### Persistent Packed Memory Array

[`persistent_packed_map.rs`](../src/persistent_packed_map.rs) stores entries in
a sorted gapped array and redistributes the smallest sufficiently sparse
aligned segment. A rank directory enables binary lookup. Point updates copy the
slot array; `AssociateBatch` and `RemoveBatch` through `apply` perform one final
redistribution. This is a persistent PMA comparison, not the compressed,
mutable, batch-parallel CPMA algorithm.

## Storage boundary

These in-memory types do not by themselves provide crash durability, atomic
multi-map transactions, interprocess locking, page reclamation, checkpoints,
or a WAL. `DurableBPlusTree` supplies append-only pages, writer locking, and
two-slot root publication. Its compaction operation bulk-builds the reachable
tree in an alternate arena and reclaims the old arena only after both anchor
slots publish the replacement. The default `DurableDatabaseSystem` stores
system, database, and named-collection roots separately in one publication
arena. Its `DatabaseChange::ApplyToCollection` carries the collection's native
single `MapChange`, so a small update copies only the affected collection path
and the two containing root paths without scanning the collection.
`ApplyBatch` composes these single changes logically and publishes all affected
paths with one root update; a failed element publishes none of them.
`WholeValueDurableDatabaseSystem` consumes the same logical change and retains
the previous full-value encoding as a comparison strategy.

`DurableHeterogeneousDatabaseSystem` stores a schema witness, typed root, and
length for each member of a `CollectionFamily`. Its durable family dispatcher
applies a change to the corresponding key/value page type, so only that typed
tree path and its containing roots are copied. Before root publication it
checks the collection predicate, observational equality with logical
`apply_change`, and the final whole-database predicate. Compaction reconstructs
every reachable typed root through the same checked dispatcher.

`MigrateCollection` is the explicit version-changing operation. It preserves
the schema identity, advances its version, and builds a new immutable typed
B+ tree for the selected collection. The candidate keeps the old database
ROOT visible until commit; therefore no published root contains a partially
migrated collection. Compaction can later reclaim the old typed pages.

A data structure still represents only the logical value of one version, while
the durable types decide how its root becomes durable.

Database-wide predicates may use `CompleteIncrementalConstraint`. Its full
meaning is the conjunction of a finite rule set. Each rule is evaluated over
only its declared collection projection. For changed names `Delta`, the
differential evaluator selects rules whose dependencies intersect `Delta`.
All remaining rules receive an unchanged projection from the previously valid
database, hence differential acceptance is equivalent to full acceptance.
The durable evaluator materializes only the selected dependency union; an
`All` dependency deliberately selects the full database.

## Comparison and validation

- Shared laws: [`tests/ordered_maps.rs`](../tests/ordered_maps.rs)
- Local comparison: [`examples/compare_ordered_maps.rs`](../examples/compare_ordered_maps.rs)
- Command: `cargo run --release --example compare_ordered_maps`

The example is a deterministic local comparison, not a stable benchmark.
Choose a default only after measuring representative key and value sizes,
operation ratios, retained-version counts, and storage page sizes.

## References

1. R. Bayer and E. McCreight, “Organization and Maintenance of Large Ordered Indexes,” 1972. [DOI](https://doi.org/10.1007/BF00288683)
2. L. J. Guibas and R. Sedgewick, “A Dichromatic Framework for Balanced Trees,” 1978. [PDF](https://sedgewick.io/wp-content/themes/sedgewick/papers/1978Dichromatic.pdf)
3. R. Sedgewick, “Left-Leaning Red-Black Trees,” 2008. [PDF](https://sedgewick.io/wp-content/themes/sedgewick/papers/2008LLRB.pdf)
4. L. Dhulipala, G. E. Blelloch, Y. Gu, and Y. Sun, “PaC-trees: Supporting Parallel and Compressed Purely-Functional Collections,” PLDI 2022. [DOI](https://doi.org/10.1145/3519939.3523733) · [PDF](https://www.cs.ucr.edu/~ygu/papers/PLDI22/PacTree.pdf)
5. O. Gila, M. T. Goodrich, and R. E. Tarjan, “Zip-zip Trees: Making Zip Trees More Balanced, Biased, Compact, or Persistent,” Algorithmica, 2026. [DOI](https://doi.org/10.1007/s00453-025-01364-2)
6. G. S. Brodal, C. M. Rysgaard, and R. Svenning, “External Memory Fully Persistent Search Trees,” STOC 2023. [DOI](https://doi.org/10.1145/3564246.3585140) · [PDF](https://cs.au.dk/~gerth/papers/stoc23.pdf)
7. M. A. Bender et al., “An Introduction to Bε-trees and Write-Optimization,” 2015. [PDF](https://people.csail.mit.edu/bradley/papers/BenderFaJa15.pdf)
8. G. S. Brodal, C. M. Rysgaard, and R. Svenning, “Buffered Partially-Persistent External-Memory Search Trees,” ESA 2025. [paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol351-esa2025/html/LIPIcs.ESA.2025.82/LIPIcs.ESA.2025.82.html)
9. B. Wheatman, R. Burns, A. Buluç, and H. Xu, “CPMA: An Efficient Batch-Parallel Compressed Set Without Pointers,” PPoPP 2024. [DOI](https://doi.org/10.1145/3627535.3638492) · [PDF](https://itshelenxu.github.io/files/papers/cpma-ppopp-24.pdf)

## Maintenance rules

When changing a representation, update this document if an invariant or bound
changes, distinguish paper-derived behavior from local simplifications, run the
shared map laws against every implementation, avoid presenting local timings as
portable guarantees, and keep data-structure persistence separate from durable
storage.
