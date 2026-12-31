# Changelog

## Plain-English Overview

This changelog tracks every notable release of `arda` (*Autonomous Research and Development Agent*) so researchers and downstream tools can see what changed, what was verified on primary evidence, and which tagged version to pin. Release `v0.1.0` delivered `arda`'s Stage-0 foundation: a clear scientific-method contract that separates real discoveries from prior art or tuning, an install-and-go Antigravity plugin with zero custom framework software, a full-text primary-source literature audit, live zero-install checks of our riskiest tooling and mathematical assumptions, and hardened automated versioned releases. Release `v0.2.0` added `arda`'s first earned, formally verified core library and thin native command-line tool for shared seed ledgers, prior-art tracking, outcome admission checks, and read-only blind-referee staging, shipped as signed multi-platform releases. Release `v0.2.1` resolves three workflow friction points uncovered during live research campaigns: atomic retirement of spent blind-holdout seeds, accurate clean-room staging for code snippets and prior referee verdicts alongside credential-leak blocking, and a streamlined two-table store with self-documenting CLI help.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.2.1] - 2026-12-31

This patch release smooths out three practical friction points from live `arda` research campaigns while expanding formal proof coverage to five verified `ArdaCore` deliverables (`#25`, closing `#22`, `#23`, and `#24`).

### Added

- **Atomic Blind-Holdout Seed Retirement & Fifth `LeanIntent` Deliverable (`#22`, `#25`):**
  - Added pure `Arda.Seed.retireHoldoutSeeds` and CLI commands `arda seeds retire` and `arda seeds import --retire-holdout` so spent blind-holdout seeds retire monotonically in one fail-closed transaction, and updated `Arda.Seed.validateSeeds` to admit retired-only holdout ledgers.
  - Added the fifth isolated `LeanIntent` specification deliverable (`retireHoldoutSeedsRecord`) in `specification/ArdaSpecification/` with full adequacy, blind-model comparison, refinement, and strict execution-reachability proofs (`records=5`, `executed=5`, `library_not_run=0`).
- **Self-Documenting Subcommand Help & Summary Counts (`#24`, `#25`):**
  - Added `Arda/Help.lean` providing `arda <subcommand> --help` with exact usage, JSON input schemas, and allowed enum values, and added single-line `ADMITTED` count summaries on `seeds` and `sources` commands.

### Changed

- **Two-Table SQLite Store, Optional `--audit`, and Outcome-2 Default (`#24`, `#25`):**
  - Removed the unused `runs` table from `Arda/Store.lean` to leave a clean 2-table (`seeds`, `sources`) SQLite WAL schema while staying compatible with existing databases.
  - Made `--audit` optional on `arda sources check` so persisted prior-art sources can be validated directly without supplying a separate audit file.
  - Documented the `1`-referee default paired with script-generated raw-data summary tables for Outcome 2 (**Proved Obstruction or Negative Lesson**) in [skills/arda/SKILL.md](skills/arda/SKILL.md) and clarified human-readable role labels in [skills/arda/templates/campaign-remit.md](skills/arda/templates/campaign-remit.md).

### Fixed

- **Clean-Room Hygiene False Positives, Secret-Leak Guards & Deduplicated Diagnostics (`#23`, `#25`):**
  - Made `Arda.Hygiene.hasExclamationFraming` code-span- and closed-fence-aware so exclamation marks inside inline code or fenced blocks no longer trigger anti-anchoring rejections, and adjusted wording in [skills/arda/templates/referee-packet.md](skills/arda/templates/referee-packet.md) to avoid self-matching prohibited markers.
  - Added `ArtifactKind.priorRefereeVerdict` so unedited prior-round referee verdicts carry forward verbatim without false anti-anchoring rejections while still enforcing secret-leak (`HygieneViolation.secretLeak`) and machine-local path checks across all staged files.
  - Deduplicated repeated compute-run diagnostics reported by `Arda.Hygiene.validateCleanRoom`.

## [0.2.0] - 2026-12-28

### Added

- **Pure Lean 4 `ArdaCore` Library & Isolated `ArdaSpecification` Proofs (`Arda/{Types,Seed,Source,Campaign,Hygiene}.lean`, `specification/`):**
  - Implemented pure `Init`/`Std` closed domain ADTs and four total validators (`Arda.Seed.validateSeeds`, `Arda.Source.validatePriorArt`, `Arda.Campaign.validateCampaignOutcome`, `Arda.Hygiene.validateCleanRoom`) with zero `import Lean`, zero I/O, zero ambient state, and zero Lean comments, verified under Regula `standard-logical` and `no-comments v0.7.1`.
  - Added isolated intent-first `ArdaSpecification` (`specification/`) discharging `O2`/`O2Run`/`O3`/`O4`/`O5`, `Verdicts`/`WitnessVerdicts`, `Cone`, `CodeAudit`, independent `BlindSecondModel` comparisons, Step 5 refinement proofs, and strict end-to-end `Execution` reachability (`ArdaSpecification/Execution.lean`, `executed=4`, `library_not_run=0`, `awaiting=0`).
- **Thin Native Lean 4 CLI Shell, 0%-Logic C FFI & 3-Table SQLite WAL Store (`Arda/{Sha256,Json,Store,CLI,Main}.lean`, `c/{arda_ffi.c,lakefile.lean}`):**
  - Built unclaimed `ArdaCLI` and native `arda` executable (`< 5 MiB`, zero `import Lean`, pure `Init`/`Std` RFC 8259 JSON parser and FIPS 180-4 SHA-256) linked via `< 250`-LOC `0%`-logic C FFI bindings (`c/arda_ffi.c`) for parameterized `-lsqlite3`, `flock`, and `setpgid`.
  - Added domain-agnostic 3-table SQLite WAL store (`runs`, `seeds`, `sources`) with `PRAGMA busy_timeout=5000`, `journal_mode=WAL`, `synchronous=FULL`, `foreign_keys=ON`, `flock` + `BEGIN IMMEDIATE` write transactions, and declarative `PRIMARY KEY`/`CHECK` constraints.
  - Wired generic CLI subcommands: `--version`, `--help`, `seeds import|allocate|check`, `sources upsert|check`, `check --seeds|--prior-art|--outcome|--clean-room`, `referee stage|unseal` (atomic `0444`/`0555` staging + `MANIFEST.sha256`), and `exec --`.
- **Fail-Closed Launcher & Multi-Platform Signed Binary Releases (`scripts/arda.sh`, `.github/workflows/{check,release}.yml`):**
  - Added POSIX `/bin/sh` binary launcher `scripts/arda.sh` with strict SemVer matching, SHA-256 verification, optional `gh attestation verify`, and symlink/cache hardening.
  - Upgraded `.github/workflows/release.yml` to build and publish `arda-vX.Y.Z-linux-x86_64.tar.gz`, `arda-vX.Y.Z-darwin-arm64.tar.gz`, `arda-plugin-vX.Y.Z.tar.gz`, `SHA256SUMS.txt`, and SLSA build provenance attestations, enforcing `< 5 MiB` binary size, signed tag verification, and `plugin.json`/`Arda/CLI.lean` version parity.

## [0.1.0] - 2026-12-26

### Added

- **Public Owner Contract & Formal ORM 2 Domain Model ([INTENT.md](INTENT.md), [docs/concepts/domain-model.md](docs/concepts/domain-model.md), [docs/research/autonomous-rd-landscape-and-architecture.md](docs/research/autonomous-rd-landscape-and-architecture.md)):**
  - Established the implementation-independent public Owner Contract in [INTENT.md](INTENT.md) defining `arda`'s external non-self-improvement boundary, Permanent Two-Rule Human Floor, monotonic primary-source prior-art discipline, 0-bit one-shot blind holdouts, clean-room independent blind refereeing, three-way honest campaign outcomes, irreversible `Terminal Halt`, earned correct-by-construction control-plane software, and Radical Simplicity.
  - Formalized static snapshot invariants, legal and illegal population counterexamples, and orthogonal lifecycle state machines (`SM1a`–`SM1d`, `SM2`) in Halpin ORM 2 ([docs/concepts/domain-model.md](docs/concepts/domain-model.md)), alongside the 2026 primary-source research synthesis and proving-ground playbooks ([docs/research/autonomous-rd-landscape-and-architecture.md](docs/research/autonomous-rd-landscape-and-architecture.md)).
- **Install-and-Go Stage-0 Antigravity Plugin & Operational Specification ([plugin.json](plugin.json), [SPEC.md](SPEC.md), [rules/AGENTS.md](rules/AGENTS.md), [skills/arda/SKILL.md](skills/arda/SKILL.md)):**
  - Packaged `arda` `v0.1.0` as a zero-software Antigravity plugin (`plugin.json`, `assets/logo.svg`, compact trigger-gated [rules/AGENTS.md](rules/AGENTS.md), on-demand `/arda` campaign workflow in [skills/arda/SKILL.md](skills/arda/SKILL.md), and four reusable campaign templates under `skills/arda/templates/`: [campaign-remit.md](skills/arda/templates/campaign-remit.md), [prior-art-ledger.md](skills/arda/templates/prior-art-ledger.md), [referee-packet.md](skills/arda/templates/referee-packet.md), and [handoff-package.md](skills/arda/templates/handoff-package.md)).
  - Added [SPEC.md](SPEC.md) mapping every contract invariant and state machine to Stage-0 operational surfaces, clean-room blind referee isolation, deterministic repository verification (`scripts/check-docs.sh`, `.github/workflows/check.yml`), and an honest Stage-0 Trusted Computing Base, alongside public governance in [CONTRIBUTING.md](CONTRIBUTING.md), [SECURITY.md](SECURITY.md), [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md), and [LICENSE](LICENSE).
- **Primary-Source Continual-RL Literature Ledger ([docs/research/literature-ledger.md](docs/research/literature-ledger.md)):**
  - Audited all 15 high- and medium-priority continual-RL and classic RL items across Playbooks A, B, and C, logging `15` **`Read-Verified`** full open-access PDFs with primary URLs and SHA-256 digests, `1` **`Abstract-Only`** anti-bot-gated submission (`PA-02a`), and `1` **`Unread`** scope-completeness placeholder (`PC-06b`).
  - Reconciled playbooks against full-source equations by honestly downgrading standalone `O5-InvFresh` to a documented Prior-Art Adaptation of non-stationary bandit methods (`PC-05` D-LinUCB, `PC-04` D-UCB), noting the shared discounted-precision lineage with Kalman-TD linear-RLS reinforcement learning (`PC-03` KTD), and pinning Selective Dyna (`PB-03`), Prioritized Sweeping (`PB-04`), and VDBE (`PC-02`) as mandatory Rival Steelmen.
- **Stage-0 Zero-Install Verification Report & Playbook D Spike A ([docs/research/stage0-verification-report.md](docs/research/stage0-verification-report.md)):**
  - Verified OpenAlex live endpoints (`HTTP/2 200` in `0.27–0.78 s` on direct REST vs. `HTTP/2 401` OAuth-gated MCP), adopting direct OpenAlex REST as the Stage-0 default while documenting a live author-disambiguation error (`W3035020106`) confirming why metadata indexes never substitute for full-PDF reading.
  - Evaluated Lean `v4.37.1` proof automation on `80` theorems across `3` representative `AcornVerif/` files in an isolated read-only detached copy of [`rbeauchamp/acorn`](https://github.com/rbeauchamp/acorn) (zero target edits, zero Band-3 world contact): blind whole-theorem replacement closed `2%–6%`, whereas interactive `grind?` and targeted `Lean.LibrarySuggestions.Default` stripped back to `grind only [...]` cut theorem proof boilerplate by `33.1%` with `0` Regula errors and `+1.3%` compile-time delta.
  - Settled Playbook D Spike A as **NO-GO** on unmodified `defaultBetaMin = -16.0` (dynamically reachable `Binary32` weight absorption locking `wBias` bit-for-bit across `5,000/5,000` regime-shift steps) and **GO WITH PIVOT** for Playbook D2 onto `betaMin >= -10.0` (recommended `betaMin = -8.0`, `0` Phase-2 and initial post-shift tracking-regime absorbed steps, exact 2-state `sigmaR ∈ {0, 1}` closure), reconciling Playbook D with `rbeauchamp/acorn` PRs `#672`, `#674`, and `#675`.
- **SemVer Source-Plugin Release Automation ([.github/workflows/release.yml](.github/workflows/release.yml), [README.md](README.md)):**
  - Added tag-triggered source-only GitHub Release automation (`.github/workflows/release.yml`) reusing `.github/workflows/check.yml` via `workflow_call`, enforcing strict SemVer `v<MAJOR.MINOR.PATCH>` tags, `plugin.json` version parity, exact `origin/main` ancestry, and unique remote tag binding before publishing via `gh release create --generate-notes --verify-tag` with scoped minimal permissions, SHA-pinned `actions/checkout` (`persist-credentials: false`), zero Python, and zero third-party release actions.
  - Added the Latest Release badge and direct links to the landed Stage-0 research reports and release history in [README.md](README.md).

[Unreleased]: https://github.com/rbeauchamp/arda/compare/v0.2.1...HEAD

[0.2.1]: https://github.com/rbeauchamp/arda/compare/v0.2.0...v0.2.1

[0.2.0]: https://github.com/rbeauchamp/arda/releases/tag/v0.2.0

[0.1.0]: https://github.com/rbeauchamp/arda/releases/tag/v0.1.0
