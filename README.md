# arda

[![CI](https://github.com/rbeauchamp/arda/actions/workflows/check.yml/badge.svg)](https://github.com/rbeauchamp/arda/actions/workflows/check.yml) [![Latest Release](https://img.shields.io/github/v/release/rbeauchamp/arda)](https://github.com/rbeauchamp/arda/releases/latest) [![License: MIT](https://img.shields.io/badge/license-MIT-green)](LICENSE) [![Antigravity Plugin](https://img.shields.io/badge/Antigravity-plugin-0f172a)](plugin.json)

Most automated research loops stall not for lack of code, but because of subtle self-deception: skipping primary papers, letting an agent grade its own work, peeking at final evaluations, hiding failed hypotheses, or mistaking clever tuning for a real breakthrough. `arda` (*Autonomous Research and Development Agent*) is an install-and-go Antigravity plugin, scientific-method discipline, and open lab notebook that holds autonomous research campaigns on external target projects to primary-source grounding, blind verification, and honest outcomes—pairing a lightweight plugin workflow with a small, formally verified Lean 4 core earned from real campaign friction.

## Overview

Built directly on the stable public contract in [`INTENT.md`](INTENT.md) and its formal [`Conceptual Domain Model`](docs/concepts/domain-model.md), the plugin operationalizes four core safeguards (see [`SPEC.md`](SPEC.md) for the full operational specification and Trusted Computing Base):

- **External scientific collaborator, never self-improving:** Investigates strictly external target projects (starting with open continual-learning challenges in [`rbeauchamp/acorn`](https://github.com/rbeauchamp/acorn)) through read-only inspection under default-deny sealed-sphere exclusions, stopping cleanly at a reproducible **Handoff Package** before target adoption or integration.
- **Monotonic primary-source prior art & honest novelty:** Pins every plausible predating source to an immutable revision (`Unread -> Abstract-Only -> Read-Verified` with full-source Primary Provenance), keeps overlapping discovery claims `Unresolved` while any plausible predating source remains unread, and rejects parameter retuning or inert extensions as structural novelty.
- **0-bit one-shot blind holdouts & clean-room paired blind review:** Retires spent blind holdouts permanently across campaigns with zero exploratory feedback, requires an independent `Machine-Checked` universal proof for purely deductive discoveries, excludes author framing and confidence estimates from complete-ledger **Referee Packets**, and triggers irreversible `Terminal Halt` on gaming or contamination.
- **Three-way honest outcomes & earned complexity:** Certifies **Verified Discovery Candidates** (`>= 2` distinct blind referees), **Proved Obstructions or Negative Lessons** (`>= 1` referee, with every falsified or unresolved hypothesis published verbatim), and **Verified Prior-Art Baselines** (`>= 1` referee)—pairing plain Markdown campaign templates with a minimal, pure, formally checked Lean 4 validation library ([`ArdaCore`](specification/README.md)) earned from real campaign friction, with zero Python, Go, Rust, or JS/TS framework code and a thin CLI wrapper deferred until needed.

## Quick Install

```sh
agy plugin install https://github.com/rbeauchamp/arda
```

No configuration or extra setup needed.

### Updating

Antigravity does not auto-update plugins installed from a GitHub URL. To upgrade to a newer release, reinstall manually:

```sh
agy plugin uninstall arda && agy plugin install https://github.com/rbeauchamp/arda
```

## Usage

- **Automatic on research campaigns:** Once installed, `rules/AGENTS.md` stays silent on routine software edits and activates automatically for external autonomous research campaigns, prior-art audits, and blind-referee staging while enforcing the **Permanent Two-Rule Human Floor**.
- **On demand:** Invoke `/arda` to launch or govern a research campaign end to end using the four reusable Markdown templates under `skills/arda/templates/` ([Campaign Remit](skills/arda/templates/campaign-remit.md), [Prior-Art Ledger](skills/arda/templates/prior-art-ledger.md), [Referee Packet](skills/arda/templates/referee-packet.md), and [Handoff Package](skills/arda/templates/handoff-package.md)):

```text
/arda Start a research campaign on an external target project with a Campaign Remit and Prior-Art Ledger
```

## Learn More & License

- Stable public Owner Contract, core invariants, and Radical Simplicity: [INTENT.md](INTENT.md)
- Operational specification, artifact contracts, clean-room referee protocol, and Trusted Computing Base: [SPEC.md](SPEC.md)
- Formal Lean 4 `ArdaCore` intent-first specification, blind comparison, and refinement proofs: [specification/README.md](specification/README.md)
- Formal Halpin ORM 2 conceptual domain model and orthogonal lifecycle state machines: [docs/concepts/domain-model.md](docs/concepts/domain-model.md)
- 2026 primary-source research synthesis and proving-ground playbooks: [docs/research/autonomous-rd-landscape-and-architecture.md](docs/research/autonomous-rd-landscape-and-architecture.md)
- Primary-source continual-RL literature ledger (`Read-Verified` provenance and Rival Steelmen): [docs/research/literature-ledger.md](docs/research/literature-ledger.md)
- Initial zero-install verification report (OpenAlex REST, Lean `v4.37.1` `grind?` trial, and Playbook D Spike A): [docs/research/stage0-verification-report.md](docs/research/stage0-verification-report.md)
- Release history: [CHANGELOG.md](CHANGELOG.md)
- Contributing & repository coding-agent rules: [CONTRIBUTING.md](CONTRIBUTING.md)
- Security & conduct: [SECURITY.md](SECURITY.md) · [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md)
- Licensed under the [MIT License](LICENSE).
