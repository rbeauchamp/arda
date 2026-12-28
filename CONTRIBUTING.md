# Contributing to arda

## Plain-English Overview

Thank you for helping improve `arda`. `arda` (*Autonomous Research and Development Agent*) is a public autonomous research toolkit, scientific-method discipline, and open lab notebook governed by [INTENT.md](INTENT.md) and its formal [Conceptual Domain Model](docs/concepts/domain-model.md). Because [plugin.json](plugin.json) lives at the repository root—and `agy plugin validate --strict .` forbids a repository-root `AGENTS.md` alongside root `plugin.json`—this file is the authoritative engineering and coding-agent guide for contributing to `rbeauchamp/arda`.

Write all public documents accessible-first: open with a warm, jargon-free plain-English overview explaining what the document covers and why it matters before layering into technical specifications, math, diagrams, or links. Keep attribution strictly honest—never fabricate owner confirmations or present agent-derived decisions as owner-confirmed.

## Permanent Two-Rule Human Floor

Human Owner approval is required **only** before crossing either of two permanent boundaries:

1. **Irreversible doors:** Exposing secrets, private data, private custody records, or confidential blind-holdout raw payloads; ungranted external publishing, outreach, or spending beyond declared bounds; ungranted machine-service changes; destructive repository, data, or work loss; or touching or contaminating blind holdouts or sealed target evaluation spheres.
2. **Weakening guarantees:** Weakening or disabling verification, formal proofs, statistical error control, blind-review independence, isolation boundaries, CI checks, or any kept owner requirement (including trading rigor for cost or speed).

Outside those two rules, ask the owner only on genuine intent ambiguity.

## Core Invariants & Separation of Intent and Implementation

Every pull request must preserve the clean boundary between stable public intent, operational plugin surfaces, and evolving research mechanics:

1. **`INTENT.md` and `docs/concepts/domain-model.md` stay pure public API:** Never introduce specific models, agent harnesses, programming languages, databases, OS sandboxes, hash formats, fixed tuning parameters, or target-specific study codes into either file. Any edit to `INTENT.md` must stay strictly synchronized with `docs/concepts/domain-model.md`.
2. **Operational plugin specification & templates live in `SPEC.md`, `rules/`, and `skills/`:** Keep `SPEC.md`, `rules/AGENTS.md`, `skills/arda/SKILL.md`, and `skills/arda/templates/*.md` strictly aligned with `INTENT.md` and `docs/concepts/domain-model.md` without bloating or duplicating contract prose.
3. **Research syntheses and lab notebook live under `docs/research/`:** Primary-source literature reviews, tool evaluations, architecture blueprints, statistical protocols, proving-ground playbooks, and honest negative lessons belong under `docs/research/` (or future topic-scoped directories under `docs/`), always marking unread sources explicitly rather than guessing from abstracts or titles.
4. **External non-self-improvement boundary:** `arda` researches strictly external target projects (starting with `rbeauchamp/acorn`) through read-only inspection and stops cleanly at a reproducible **Handoff Package** before target-project adoption or integration.
5. **Strict Antigravity plugin validity:** `agy plugin validate --strict .` must exit `0` with zero errors and zero warnings. Never add a repository-root `AGENTS.md`; keep the portable always-on campaign rule in [rules/AGENTS.md](rules/AGENTS.md) (without YAML frontmatter) and repository contributor/agent instructions here in `CONTRIBUTING.md`.
6. **Pure Lean 4 `ArdaCore` + minimal `ArdaCLI` standard & zero non-Lean software:** Never commit `.py`, Go, Rust, JS, or TS files without explicit owner approval. All compiled control-plane decision logic lives strictly in **Lean 4** (`ArdaCore`: pure, immutable `Init`/`Std` functional core with zero `import Lean`, zero I/O, and zero ambient state), separated from the unclaimed thin IO CLI shell (`ArdaCLI` / `arda`, `< 5 MiB`, zero `import Lean`, Lean IO shell `< 300` LOC) and `< 250`-LOC `0%`-logic C FFI (`c/arda_ffi.c`, itemized in [SPEC.md §6](SPEC.md#6-trusted-computing-base-tcb--harness-support)), verified with machine-checked intent-first proofs via [`rbeauchamp/regula`](https://github.com/rbeauchamp/regula), [`rbeauchamp/lean-intent`](https://github.com/rbeauchamp/lean-intent) (isolated inside [specification/](specification/README.md)), and [`rbeauchamp/lean-no-comments`](https://github.com/rbeauchamp/lean-no-comments) (zero Lean comments)—**tests are forbidden as correctness evidence** (`policy: forbid`).

## Local Verification Commands

Run every check below from the repository root before opening a pull request:

```sh
agy plugin validate --strict .
sh -n scripts/arda.sh scripts/check-docs.sh
shellcheck scripts/arda.sh scripts/check-docs.sh
sh scripts/check-docs.sh
lake build --wfail
env -u REGULA_FULL lake lint
lake build --wfail ArdaCLI
lake build --wfail arda
./.lake/build/bin/arda --version
(cd specification && lake build --wfail && env -u REGULA_FULL lake lint && lake build --wfail spec-check && lake exe spec-check)
```

Also enforce zero Lean comments with the pinned `no-comments` binary declared in [no-comments.pin](no-comments.pin). See [SPEC.md §5](SPEC.md#5-repository-verification-checks) for the exact checks enforced by these commands and [`.github/workflows/check.yml`](.github/workflows/check.yml).

## Documentation SSOT Ownership Map

Each documentation file owns one distinct responsibility and links rather than copies material owned elsewhere:

| File | Authoritative Scope (SSOT) |
| :--- | :--- |
| [README.md](README.md) | Accessible-first overview, one-step Antigravity plugin install/update, `/arda` usage, and outbound links |
| [INTENT.md](INTENT.md) | Implementation-independent Owner Contract, preconditions, postconditions, core invariants, and Radical Simplicity |
| [docs/concepts/domain-model.md](docs/concepts/domain-model.md) | Formal Halpin ORM 2 conceptual domain model, legal/illegal population counterexamples, and orthogonal lifecycle state machines |
| [SPEC.md](SPEC.md) | Operational specification, contract-to-plugin/core traceability, artifact contracts, clean-room referee isolation, repo checks, and Trusted Computing Base |
| [specification/README.md](specification/README.md) | Isolated `ArdaSpecification` intent-first records, adequacy/comparison/refinement architecture, and honest attribution |
| [rules/AGENTS.md](rules/AGENTS.md) | Compact always-on portable plugin trigger gate, Permanent Two-Rule Human Floor, and non-negotiable campaign guardrails (no YAML frontmatter) |
| [skills/arda/SKILL.md](skills/arda/SKILL.md) | Active step-by-step research campaign workflow and reusable Markdown templates under `skills/arda/templates/` |
| [docs/research/autonomous-rd-landscape-and-architecture.md](docs/research/autonomous-rd-landscape-and-architecture.md) | Evolving primary-source research syntheses, tool evaluations, proving-ground playbooks, and open lab notebook |
| [CONTRIBUTING.md](CONTRIBUTING.md) | Repository contributor and coding-agent guide, verification commands, custody/PR conventions, and this ownership map |

## Pull Request, Public Custody Hygiene & Commit Conventions

- **Signed commits:** Every commit on `main` must carry a verified GPG or SSH signature (`git commit -S`).
- **Conventional Commits:** Use concise Conventional Commit messages and PR titles (`feat:`, `fix:`, `docs:`, `refactor:`, `ci:`, `chore:`), which become squash-merge commit messages on `main`.
- **No AI co-author trailers:** Omit `Co-Authored-By:` trailers naming models or assistants; disclose AI assistance factually in the PR description where relevant.
- **Pull request template:** Keep all four headings in [`.github/pull_request_template.md`](.github/pull_request_template.md) (`# Mission accounting`, `# Decisions`, `# Accepted risk`, `# Root cause (defect fixes only)`), writing one line per paragraph and list item (no hard line wraps).
- **Public custody hygiene:** Keep all tracked files, issues, and PR descriptions strictly free of machine-local filesystem paths, host-specific telemetry, credentials, confidential blind-holdout raw payloads, private repository names, private handles or provenance records, and raw HTML tags outside fenced code blocks.
- **License, security & conduct:** Keep [LICENSE](LICENSE) as the sole license notice, report security vulnerabilities or boundary escapes privately per [SECURITY.md](SECURITY.md), and participate respectfully under [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md).
