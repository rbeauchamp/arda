# arda

[![CI](https://github.com/rbeauchamp/arda/actions/workflows/check.yml/badge.svg)](https://github.com/rbeauchamp/arda/actions/workflows/check.yml) [![License: MIT](https://img.shields.io/badge/license-MIT-green)](LICENSE)

`arda` (*Autonomous Research and Development Agent*) is an open autonomous research toolkit, scientific-method discipline, and public lab notebook built to help an owner make **true discoveries** — genuinely new mechanisms, algorithms, proofs, or structural insights — rather than repackaging prior art, quietly retuning parameters, or doing routine software maintenance.

Most automated research loops stall not for lack of code, but because of subtle self-deception: skipping primary papers, letting an agent grade its own work, peeking at blind evaluations, hiding failed hypotheses, or mistaking clever tuning for a real breakthrough. `arda` enforces a clean public contract between the owner, external target projects, independent verifiers, and blind reviewers so that discoveries, proved obstructions, and verified prior-art baselines all stand on primary evidence.

## Overview

- **External scientific collaborator, never self-improving:** `arda` investigates strictly external target projects (starting with open continual-learning challenges in [`rbeauchamp/acorn`](https://github.com/rbeauchamp/acorn)) through non-mutating inspection and stops cleanly at a reproducible **Handoff Package** before target-project adoption or merging.
- **Stable intent separated from evolving execution:** [`INTENT.md`](INTENT.md) and [`docs/concepts/domain-model.md`](docs/concepts/domain-model.md) define the implementation-independent public contract — role separation, monotonic prior-art reading, three disjoint evaluation spheres, three-way honest outcomes, and the **Permanent Two-Rule Human Floor** — while concrete workflows, tooling analyses, and domain playbooks evolve under [`docs/`](docs/research/autonomous-rd-landscape-and-architecture.md).
- **Earned complexity over premature frameworks:** `arda` starts in **Stage 0** with zero custom framework code, combining primary-source literature grounding, obstruction-first mathematical ideation, fast isolated falsification, and independent blind review. Any custom control-plane or boundary-guard software is added only when measured operational friction proves it earns its keep, built correct-by-construction in Lean 4 with a pure formally checked core and a minimal shell.

## Repository Map

| Path | Purpose |
| :--- | :--- |
| [`INTENT.md`](INTENT.md) | Stable public Owner Contract, preconditions, postconditions, core invariants, and Radical Simplicity |
| [`docs/concepts/domain-model.md`](docs/concepts/domain-model.md) | Formal Halpin ORM 2 conceptual domain model, legal/illegal population counterexamples, and orthogonal lifecycle state machines |
| [`docs/research/autonomous-rd-landscape-and-architecture.md`](docs/research/autonomous-rd-landscape-and-architecture.md) | 2026 primary-source deep-research synthesis, open-source tool evaluation, earned-complexity 3-stage blueprint, and discovery playbooks for `rbeauchamp/acorn` |
| [`AGENTS.md`](AGENTS.md) | Repository rules and safety boundaries for AI coding and research agents |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | How to propose contract refinements, publish research syntheses or negative lessons, and verify changes |

## Getting Started

`arda` currently operates in **Stage 0** (pure specification, scientific-method discipline, and public lab notebook; zero custom runtime binaries required yet):

1. Read [`INTENT.md`](INTENT.md) to understand the public contract, honest outcome taxonomy, and Human Owner boundaries.
2. Inspect [`docs/concepts/domain-model.md`](docs/concepts/domain-model.md) for the exact domain rules, counterexamples, and lifecycle transitions any `arda` implementation must preserve.
3. Read [`docs/research/autonomous-rd-landscape-and-architecture.md`](docs/research/autonomous-rd-landscape-and-architecture.md) for the current primary-source state of the field, tool selection rationale, statistical protocol, and first proving-ground playbooks.
4. Run the local repository hygiene and link check before opening any pull request:

```sh
sh scripts/check-docs.sh
```

## Learn More & License

- Owner contract and standing invariants: [`INTENT.md`](INTENT.md)
- Formal conceptual domain model and state machines: [`docs/concepts/domain-model.md`](docs/concepts/domain-model.md)
- Deep-research synthesis and proving-ground playbooks: [`docs/research/autonomous-rd-landscape-and-architecture.md`](docs/research/autonomous-rd-landscape-and-architecture.md)
- Contributing, security, and conduct: [`CONTRIBUTING.md`](CONTRIBUTING.md) · [`SECURITY.md`](SECURITY.md) · [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md)
- Licensed under the [MIT License](LICENSE).
