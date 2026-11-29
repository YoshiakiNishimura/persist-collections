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
