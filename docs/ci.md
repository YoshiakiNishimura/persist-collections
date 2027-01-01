# Continuous integration

Pushes to main and pull requests run only the checks affected by the changed files.
A newer run replaces a pending or running check for the same workflow, event and branch or PR.

| Workflow | Inputs |
| --- | --- |
| Persistence tests | Rust code, examples, tests, Cargo configuration, proof kernel, scripts and README.md (doctests) |
| Lean models | Formal models and checks in lean/ |
| Rust to Lean | Extraction, proof kernel, Cargo configuration in .cargo/, verification and shared Lean models |
| Dependency and toolchain checks | Manifests, lockfiles and deny.toml. Also runs every Monday |
| Spelling and links | Every change. Also checks the layout of every text file |
| Tools | tools/, and the inputs of the proof map: src/, proof-kernel/src/, lean/, verification/lean/, docs/ and the READMEs |

Each workflow also runs when its own YAML changes. Changes confined to docs/ or
tools/ run only the Tools workflow and Spelling and links. All workflows can be run manually from Actions.
Before a release or after platform-specific filesystem changes, open Persistence tests,
select Run workflow and enable macos_only. The default matrix covers Linux and Windows.
Linux also tests durable sessions and bulk loading with all features including mmap.

## Tools

The Tools workflow covers the two crates under tools/, which the library's own checks do not build.

- **Proof map.** `cargo run --manifest-path tools/proof-map/Cargo.toml -- --check` fails when
  [proof-map.md](proof-map.md) no longer matches the sources. After adding a kernel function, a
  proof file or a model in lean/, run the same command without `--check` and commit the page.
  A new file in lean/ must first be added to the table in tools/proof-map/src/models.rs.
- **Measurement tools.** tools/bench is formatted, linted for every target with the pinned
  toolchain, built with the minimum supported Rust version and tested. Its tests rebuild every
  archived chart from the archived CSV and compare the result with the archived SVG, so a change
  to a chart or to the shared formatting code cannot silently alter published figures. CI runs no
  measurement: the drivers need a quiet machine, and some need cgroups or strace.
- **RocksDB and LMDB programs.** A third job installs the distribution's `librocksdb-dev` and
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

For the library, the script also rejects an item that is more visible than it is reachable
(`unreachable_pub`) and a path that is longer than it needs to be (`unused_qualifications`).
The crates under tools/ declare both lints in their Cargo.toml.

The library and the crates under tools/ also require Clippy's pedantic group, through
`[lints.clippy]` in each Cargo.toml. Each manifest keeps up to three lists:

- lints that are not adopted: `assert_is_empty`, `doc_markdown`, `items_after_statements`,
  `many_single_char_names`, `must_use_candidate`, `similar_names` and `too_many_lines`
- lints adopted later, starting with the public API: `missing_errors_doc` and
  `missing_panics_doc`
- lints that still have findings, each with its count

The crates under tools/ keep only the first list: every public function there that returns an
error or can panic says when. In the library, a lint leaves the third list when its last
finding is fixed, and is required from then on. A pedantic lint that is in none of the lists
is already required. Nothing else is allowed for a whole crate: an exception belongs on the
line it is about, with its reason.

tools/bench requires the four lints on numeric casts. An integer changes type through
`persist_bench::cast`, which stops the program with the value that did not fit instead of
wrapping it. `cast_precision_loss` is expected, with its reason, only where a measured value is
displayed or summarized: the chart, summary and statistics modules and the examples that print
averages. Experiment parameters, counts, memory sizes and index positions keep their precision.

Clippy also rejects an `unsafe` block without a `// SAFETY:` comment directly above it
(`clippy::undocumented_unsafe_blocks`). The script passes the lint for the library, its tests
and examples; the crates under tools/ declare it in their Cargo.toml. Write one comment per
block: a comment above an earlier block does not cover the next one.

The script pins its toolchain (Rust 1.100.0) and installs it through rustup when missing.
Change the pin deliberately after checking new lints with `LINT_TOOLCHAIN=stable ./scripts/check.sh`.
Runtime tests follow stable. The pin does not change the nightly used for extraction.

`rust-version` in Cargo.toml is the minimum supported Rust version (1.91, the first
release with `Path::with_added_extension`). The script builds all targets with exactly
that release, and Clippy uses the same field to reject newer standard library APIs.
Raise it in Cargo.toml when a change needs a newer release.

## Safety lints

Code that reads bytes from disk must answer damaged input with an error, not a panic. Clippy
lints that find the places where a panic can start are required module by module, in the order
below, once a module is free of them. The requirement is an attribute at the top of the module,
so it is visible next to the code:

```rust
#![cfg_attr(not(test), deny(clippy::indexing_slicing, ...))]
```

| Lint | Rejects |
| --- | --- |
| `indexing_slicing` | `a[i]` and `a[i..j]`, which panic out of range |
| `arithmetic_side_effects` | `+`, `-`, `*`, `/` that can overflow or divide by zero |
| `unwrap_used`, `expect_used` | `unwrap()` and `expect()` |
| `cast_possible_truncation` | `as` to a narrower integer |
| `unreachable` | `unreachable!()` |
| `panic`, `string_slice` | `panic!()` and byte ranges of a `str` |

A length, offset or count that comes from disk is handled with `checked_*` arithmetic and an
error. Where an invariant of the program makes the operation safe, the line carries
`#[expect(clippy::..., reason = "...")]` with that invariant; `expect` warns when the exception
is no longer needed. No lint is allowed for a whole crate. Tests are not restricted.

| Step | Modules | State |
| --- | --- | --- |
| 1 | the whole library: `panic`, `string_slice` | required |
| 2 | checksum.rs, receipt_codec.rs, record_store/migration/replicated.rs | required |
| 3 | wal.rs, daemon.rs, sector/replicas.rs, replication/units.rs | required |
| 4 | durable_bplus_tree/redo.rs, history.rs | open |
| 5 | durable_bplus_tree.rs, session.rs, session/binary_index.rs | open |
| 6 | the other replication, in-memory and logical modules | open |

To count what is left in a module:

```sh
cargo clippy --all-features --lib -- -W clippy::indexing_slicing -W clippy::arithmetic_side_effects \
    -W clippy::unwrap_used -W clippy::expect_used -W clippy::cast_possible_truncation -W clippy::unreachable
```

`as_conversions` and `missing_debug_implementations` are not required.

## Layout

[`scripts/format.sh`](../scripts/format.sh) checks that every text file has the one layout its
tool produces, so that a change shows what was changed and nothing else. The `layout` job of
Spelling and links runs it for every change. `./scripts/format.sh --fix` rewrites what the tools
can rewrite.

| Files | Tool | Settings |
| --- | --- | --- |
| Rust | rustfmt of the pinned toolchain | [`rustfmt.toml`](../rustfmt.toml) |
| TOML | taplo 0.10.0 | [`taplo.toml`](../taplo.toml) |
| Markdown | markdownlint-cli2 0.25.0 | [`.markdownlint-cli2.jsonc`](../.markdownlint-cli2.jsonc) |
| Shell scripts | shfmt 3.15.0 and shellcheck 0.12.0 | [`.editorconfig`](../.editorconfig) |
| Workflows | actionlint 1.7.12 and zizmor 1.34.0 | |
| Every text file | editorconfig-checker 3.11.3 | [`.editorconfig`](../.editorconfig), [`.editorconfig-checker.json`](../.editorconfig-checker.json) |

The last row checks the character set, LF line endings, the final newline and trailing
whitespace, also in the Lean sources. `.gitattributes` stores text files with LF on every
platform.

Some files are never rewritten and are excluded in each tool's settings: archived measurements
and figures, test fixtures, patches, lockfiles, generated Lean, the generated proof map and the
record of past measurements in tools/bench/performance.ja.md. Prose is not wrapped at a fixed
width.

The Node programs are pinned by [`tools/text/package-lock.json`](../tools/text/package-lock.json):

```sh
npm ci --prefix tools/text --ignore-scripts   # once
./scripts/format.sh
```

A commit that only changes layout is listed in
[`.git-blame-ignore-revs`](../.git-blame-ignore-revs), which GitHub's blame view reads. Locally:
`git config blame.ignoreRevsFile .git-blame-ignore-revs`.

The script also prints a report that does not fail it: the number of Lean lines longer than
100 columns. Once a week, textlint reads the
Japanese documents with a general preset for technical writing
([`.textlintrc.json`](../.textlintrc.json)). This is a trial and a report: the first run found
388 points, a third of them long sentences, and the rules have not been chosen for these
documents yet.

## Lean warnings

[`lean/check.sh`](../lean/check.sh) and [`verification/lean/check.sh`](../verification/lean/check.sh)
build with `lake build --wfail`, so a warning from Lean or one of its linters fails the Lean
models and Rust to Lean workflows: an unused variable or simp argument, a deprecated name, an
experimental tactic. The same scripts run locally.

The two folders use different Lean versions, and verification/lean builds some of the models
in lean/ again. A change to those models must be free of warnings under both versions: the
newer one reports deprecations that the older one does not know.

## Spelling and links

The Spelling and links workflow runs two checks over the whole repository for every change.
Both finish in seconds, and both run locally with the same command:

```sh
typos                                                 # _typos.toml
git ls-files -z '*.md' | xargs -0 lychee --offline    # lychee.toml
```

- [typos](https://github.com/crate-ci/typos) reads sources, comments and documents. It knows
  common misspellings only, so it reports little. When it reports a word that is correct here,
  such as a short variable name, add the word to [`_typos.toml`](../_typos.toml) with the reason.
  Archived measurements, figures and generated files are excluded.
- [lychee](https://github.com/lycheeverse/lychee) with `--offline` checks every link from one
  Markdown file to another file or heading in the repository. A renamed heading fails the run
  until the links to it are updated.

Links to other sites are checked every Monday instead, by the same command without `--offline`,
because a site that is down must not block a change. [`lychee.toml`](../lychee.toml) lists the
links that are skipped and why.

## Public API report

The `api` job of Persistence tests runs cargo-semver-checks against the previous commit,
or the base of a pull request. It is report only: a breaking change marks the job but not
the run, because version 0.1 has no release to protect. Make it required, with a release
tag as the baseline, once a version is published.

## Public API documentation

[`scripts/missing-docs.sh`](../scripts/missing-docs.sh), run by `scripts/check.sh`, counts the
public items without documentation in the library and in proof-kernel, with all features, and
fails when a crate has more than
[`scripts/missing-docs.allowed`](../scripts/missing-docs.allowed) permits. A new public item
therefore needs documentation, or an existing one has to gain it in the same change.

The allowed numbers only go down. After a change that documents existing items,
`./scripts/missing-docs.sh --lower` writes the new numbers, and `--list` prints the count of
each file. When a crate reaches zero, `missing_docs` moves to its Cargo.toml as a plain `deny`.
Both crates must reach zero before a version is published.

| crate | allowed at the start |
| --- | ---: |
| persist-collections | 1040 |
| persist-collections-proof-kernel | 394 |

`missing_errors_doc` and `missing_panics_doc` are separate and listed in Cargo.toml as adopted
later.

## Dependency and toolchain checks

[`deny.toml`](../deny.toml) is the dependency policy. cargo-deny checks the three lockfiles
(main crate, proof kernel, tools/bench) for advisories, yanked releases, unexpected licenses
and unknown sources:

```sh
cargo install --locked cargo-deny   # once
cargo deny --manifest-path Cargo.toml --config deny.toml --locked check
```

The same job runs [cargo-machete](https://github.com/bnjbvr/cargo-machete), which fails when a
manifest lists a dependency that no source file uses.

This job runs when a manifest or lockfile changes and every Monday. Four more jobs run only
on the schedule or manually, so they cannot block ordinary development:

- the warning gates and all-feature tests on the latest stable, to preview what raising
  the pinned toolchain would report
- the all-feature tests after `cargo update -Z direct-minimal-versions`, to keep the
  minimums declared in Cargo.toml sufficient
- links to other sites, described under [Spelling and links](#spelling-and-links)
- the unit tests under [Miri](#miri)
- the Japanese documents with textlint, described under [Layout](#layout)

Dependabot proposes action and Cargo updates weekly.

## Miri

[`scripts/miri.sh`](../scripts/miri.sh) runs the library's unit tests under
[Miri](https://github.com/rust-lang/miri), which interprets the compiled code and reports
undefined behaviour, data races and leaks. The weekly workflow runs it and writes the result to
the run summary. It is a report: the job may fail without failing the workflow.

```sh
rustup toolchain install nightly --component miri   # once
./scripts/miri.sh                                   # every unit test
./scripts/miri.sh checksum                          # tests whose name contains "checksum"
```

The script runs one process per test and skips none. A test ends as `ok`, as `unsupported`
when it calls an operating system function that Miri does not emulate, as `timeout` after 180
seconds, or as `failed`. Only `failed` makes the script fail.

The weekly job on a GitHub-hosted runner takes 40 to 46 minutes. Its three runs so far:

| Commit | Tests | ok | unsupported | timeout | failed |
| --- | ---: | ---: | ---: | ---: | ---: |
| `4a98d79` | 347 | 191 | 134 | 18 | 4 |
| `f5e312f` | 348 | 189 | 136 | 23 | 0 |
| `fda6779` | 349 | 186 | 136 | 27 | 0 |

| State | Cause in the run of `fda6779` |
| --- | --- |
| unsupported | `fsync` on a directory (76), starting a process (20), `lstat64` (19), `fstatat64` (11), other directory calls (10) |
| timeout | The interpreter is several hundred times slower than the compiled test. Which tests cross 180 seconds varies with the runner: four did in the third run that had not in the second |
| failed | None since `22da82c` and `9d78832`. The four of the first run were two tests that expected one read to fill its buffer, which Miri refuses on purpose, one that received `ENOSYS`, and one that reported an invalid replica set on the runner only |

The first local run, before the weekly job existed, was on a 12-thread machine with five tests
at a time and took about 35 minutes. It is kept for comparison with a developer's machine:

| State | Tests | Cause |
| --- | ---: | --- |
| ok | 182 | |
| unsupported | 135 | `fsync` on a directory (76), starting a process (20), `lstat64` (19), `fstatat64` (11), other directory calls (9) |
| timeout | 27 | |
| failed | 3 | The first three of the four above |

Miri reported no undefined behaviour. It cannot run the library's own `unsafe` blocks, which
map files into memory: Miri has no file-backed `mmap`. What it checks here is the safe code and
the dependencies under the unit tests. The integration tests in tests/ are not run.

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
