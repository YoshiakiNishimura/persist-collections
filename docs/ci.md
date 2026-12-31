# Continuous integration

Pushes to main and pull requests run only the checks affected by the changed files.
A newer run replaces a pending or running check for the same workflow, event and branch or PR.

| Workflow | Inputs |
| --- | --- |
| Persistence tests | Rust code, examples, tests, Cargo configuration, proof kernel and README.md (doctests) |
| Lean models | Formal models and checks in lean/ |
| Rust to Lean | Extraction, proof kernel, Cargo configuration in .cargo/, verification and shared Lean models |

Each workflow also runs when its own YAML changes. Changes confined to docs/ or
tools/bench/ skip these checks. All three workflows can be run manually from Actions.
Before a release or after platform-specific filesystem changes, open Persistence tests,
select Run workflow and enable macos_only. The default matrix covers Linux and Windows.
Linux also checks the library without defaults and with postcard plus checksum, then tests durable sessions and bulk loading with all features including mmap.
On Linux the two reduced feature builds and all-feature, all-target Clippy reject warnings.
These gates use `LINT_TOOLCHAIN` from ci.yml (Rust 1.100.0). Change it deliberately after
checking new lints. Runtime tests follow stable. The pin does not set a minimum
Rust version or change the nightly used for extraction.
