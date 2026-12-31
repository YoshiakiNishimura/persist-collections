# Continuous integration

Pushes to main and pull requests run only the checks affected by the changed files.
A newer run replaces a pending or running check for the same workflow, event and branch or PR.

| Workflow | Inputs |
| --- | --- |
| Persistence tests | Rust code, examples, tests, Cargo configuration, proof kernel, scripts and README.md (doctests) |
| Lean models | Formal models and checks in lean/ |
| Rust to Lean | Extraction, proof kernel, Cargo configuration in .cargo/, verification and shared Lean models |
| Dependency and toolchain checks | Manifests, lockfiles and deny.toml. Also runs every Monday |
| Tools | tools/, and the inputs of the proof map: src/, proof-kernel/src/, lean/, verification/lean/, docs/ and the READMEs |

Each workflow also runs when its own YAML changes. Changes confined to docs/ or
tools/ run only the Tools workflow. All workflows can be run manually from Actions.
Before a release or after platform-specific filesystem changes, open Persistence tests,
select Run workflow and enable macos_only. The default matrix covers Linux and Windows.
Linux also tests durable sessions and bulk loading with all features including mmap.

## Tools

The Tools workflow covers the two crates under tools/, which the library's own checks do not build.

* **Proof map.** `cargo run --manifest-path tools/proof-map/Cargo.toml -- --check` fails when
  [proof-map.md](proof-map.md) no longer matches the sources. After adding a kernel function, a
  proof file or a model in lean/, run the same command without `--check` and commit the page.
  A new file in lean/ must first be added to the table in tools/proof-map/src/models.rs.
* **Measurement tools.** tools/bench is formatted, linted for every target with the pinned
  toolchain, built with the minimum supported Rust version and tested. Its tests rebuild every
  archived chart from the archived CSV and compare the result with the archived SVG, so a change
  to a chart or to the shared formatting code cannot silently alter published figures. CI runs no
  measurement: the drivers need a quiet machine, and some need cgroups or strace.
* **RocksDB and LMDB programs.** A third job installs the distribution's `librocksdb-dev` and
  `liblmdb-dev`, lints and builds tools/bench with the `native-engines` feature, and runs each
  comparison program against the real libraries with a small input. Each program checks every
  value it reads and the state it finds after reopening, so this job shows that the bindings and
  the programs work; it says nothing about speed.

## Warning gates

[`scripts/check.sh`](../scripts/check.sh) is the single definition of the warning gates.
CI runs it on Linux, and the same command works locally:

```sh
cargo install --locked cargo-hack   # once
./scripts/check.sh
```

It rejects formatting differences, warnings in every feature combination of the library,
Clippy warnings for all features and targets, and rustdoc warnings. It does not run tests.

The script pins its toolchain (Rust 1.100.0) and installs it through rustup when missing.
Change the pin deliberately after checking new lints with `LINT_TOOLCHAIN=stable ./scripts/check.sh`.
Runtime tests follow stable. The pin does not change the nightly used for extraction.

`rust-version` in Cargo.toml is the minimum supported Rust version (1.91, the first
release with `Path::with_added_extension`). The script builds all targets with exactly
that release, and Clippy uses the same field to reject newer standard library APIs.
Raise it in Cargo.toml when a change needs a newer release.

## Public API report

The `api` job of Persistence tests runs cargo-semver-checks against the previous commit,
or the base of a pull request. It is report only: a breaking change marks the job but not
the run, because version 0.1 has no release to protect. Make it required, with a release
tag as the baseline, once a version is published.

## Dependency and toolchain checks

[`deny.toml`](../deny.toml) is the dependency policy. cargo-deny checks the three lockfiles
(main crate, proof kernel, tools/bench) for advisories, yanked releases, unexpected licenses
and unknown sources:

```sh
cargo install --locked cargo-deny   # once
cargo deny --manifest-path Cargo.toml --config deny.toml --locked check
```

This job runs when a manifest or lockfile changes and every Monday. Two more jobs run only
on the schedule or manually, so they cannot block ordinary development:

- the warning gates and all-feature tests on the latest stable, to preview what raising
  the pinned toolchain would report
- the all-feature tests after `cargo update -Z direct-minimal-versions`, to keep the
  minimums declared in Cargo.toml sufficient

Dependabot proposes action and Cargo updates weekly.

## Stored formats and damaged input

Two integration tests run with the ordinary `cargo test`.

- `tests/format_compatibility.rs` reads stores that earlier commits wrote and
  checks that the same operations still produce the same bytes.
  [`tests/fixtures/README.md`](../tests/fixtures/README.md) explains what to do
  when a format changes on purpose.
- `tests/corrupt_input.rs` mutates valid snapshots, command-line stores and
  durable B+ trees with a fixed seed. A decoder may reject the input, but it must
  not panic, and a format with a checksum must not return rows that were never
  stored. The default takes a few seconds. For a longer search, raise the
  number of random mutations per input:

```sh
CORRUPT_INPUT_CASES=1500 cargo test --release --test corrupt_input
```

Page records of a durable B+ tree carry no checksum of their own. With `Json`,
`MessagePack` or `Postcard` a changed value inside a page can decode without an
error. `Checked<F>` detects it.
