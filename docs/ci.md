# Continuous integration

Pushes to main and pull requests run only the checks affected by the changed files.
A newer run replaces a pending or running check for the same workflow, event and branch or PR.

| Workflow | Inputs |
| --- | --- |
| Persistence tests | Rust code, examples, tests, Cargo configuration, proof kernel, scripts and README.md (doctests) |
| Lean models | Formal models and checks in lean/ |
| Rust to Lean | Extraction, proof kernel, Cargo configuration in .cargo/, verification and shared Lean models |

Each workflow also runs when its own YAML changes. Changes confined to docs/ or
tools/bench/ skip these checks. All three workflows can be run manually from Actions.
Before a release or after platform-specific filesystem changes, open Persistence tests,
select Run workflow and enable macos_only. The default matrix covers Linux and Windows.
Linux also tests durable sessions and bulk loading with all features including mmap.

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
