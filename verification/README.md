# Rust implementation proof bridge

This directory connects selected production Rust functions directly to Lean.
It complements the wider handwritten models in [`lean`](../lean/README.md).

The source of truth is [`proof-kernel/src/lib.rs`](../proof-kernel/src/lib.rs).
The main crate calls that kernel for database generation admission and commit,
and for integer ceiling division in physical cost formulae. The bridge runs
Charon on that Rust crate, translates its LLBC with Aeneas, and writes
`lean/Generated/Types.lean` and `lean/Generated/Funs.lean`. Handwritten proofs
in `lean/ProofKernel.lean` import those generated definitions. After extraction,
the regeneration script narrows the generated umbrella import from all Aeneas
developer modules to `Aeneas.Std` plus its discriminant attribute module, the
runtime model used by these definitions; the generated function bodies are
otherwise unchanged.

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

The [CLI page store](../src/cow_btree/maintenance.rs) calls these four
extracted functions directly. The equality proofs distinguish a Rust
`None` from an extraction-level failure.

| Production function | Checked statement |
| --- | --- |
| `reclaim_gap` | `reclaim_exact` and `scan_exact` select the first 4,096 nonempty gaps between consecutive frame boundaries, including the EOF sentinel. |
| `reuse_gap` | `reuse_exact` and `first_fit_exact` select the first interval whose start meets the lower bound and whose end accommodates the frame. Arithmetic overflow is a miss. |
| `relocate_link` | `relocation_exact` rejects missing or non-backward destinations. `copy_exact` preserves leaves and applies the relocation map to every branch link without changing fence keys. |
| `compact_target` | `target_exact` selects the other file for either initial bit. |

The iteration in Lean sequences generated decisions over lists. Rust's
iterator adapters, vector mutation, traversal and map implementation are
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
