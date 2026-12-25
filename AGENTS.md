# Working on arda

`arda` (*Autonomous Research and Development Agent*) is a public autonomous research toolkit, scientific-method discipline, and open lab notebook ([INTENT.md](INTENT.md), formalized in [docs/concepts/domain-model.md](docs/concepts/domain-model.md)). Every change to this repository must preserve the separation between **stable public intent** and **evolving execution mechanics**.

Write all public documents accessible-first: open with a warm, jargon-free plain-English overview explaining what the document covers and why it matters before layering into technical specifications, math, diagrams, or links. Keep attribution strictly honest — never fabricate owner confirmations or present agent-derived decisions as owner-confirmed.

## Permanent Two-Rule Human Floor

Human Owner approval is required **only** before crossing either of two permanent boundaries:

1. **Irreversible doors:** Exposing secrets, private data, private custody records, or confidential blind-holdout raw payloads; ungranted external publishing, outreach, or spending beyond declared bounds; ungranted machine-service changes; destructive repository/data/work loss; or touching/contaminating blind holdouts or sealed target evaluation spheres.
2. **Weakening guarantees:** Weakening or disabling verification, formal proofs, statistical error control, blind-review independence, isolation boundaries, CI checks, or any kept owner requirement (including trading rigor for cost or speed).

Outside those two rules, ask the owner only on genuine intent ambiguity.

## Separation of Intent and Implementation

- **`INTENT.md` and `docs/concepts/domain-model.md` stay pure public API:** Never introduce specific models, agent harnesses, programming languages, databases, OS sandboxes, hash formats, fixed tuning parameters, or target-specific study codes into either file. Any edit to `INTENT.md` must stay strictly synchronized with `docs/concepts/domain-model.md`.
- **Execution mechanics live under `docs/`:** Tool evaluations, empirical architecture blueprints, statistical protocols, proving-ground playbooks, and lab-notebook write-ups belong under `docs/research/` (or future topic-scoped directories under `docs/`).
- **External non-self-improvement boundary:** `arda` researches external target projects (starting with `rbeauchamp/acorn`) through read-only inspection and stops cleanly at a reproducible **Handoff Package** before target-project adoption or integration.

## Earned Software Standard (Future Stage 1+)

`arda` operates in **Stage 0** (zero custom-authored general-purpose software) until measured operational friction justifies small, focused control-plane utilities. Whenever custom control-plane, ledger, or boundary-guard software is authored inside this repository:

- Author all general-purpose software strictly in **Lean 4** (pure, immutable functional core with zero I/O or ambient state, separated from a minimal logic-free shell; zero Python/Go/Rust/JS/TS scripts committed without explicit owner approval).
- Verify pure core invariants with machine-checked proofs and strict static verification ([`rbeauchamp/regula`](https://github.com/rbeauchamp/regula), [`rbeauchamp/lean-intent`](https://github.com/rbeauchamp/lean-intent), and [`rbeauchamp/lean-no-comments`](https://github.com/rbeauchamp/lean-no-comments)) — **tests are forbidden as correctness evidence** (`policy: forbid`).

## Public Custody Hygiene & Delivery

- Keep all tracked files strictly free of machine-local filesystem paths, host-specific telemetry, credentials, confidential blind-holdout raw payloads, private repository names, and private handles or provenance records.
- Keep `README.md`, `INTENT.md`, and `docs/` free of raw HTML tags outside fenced code blocks, and verify all relative links and hygiene checks locally before pushing:

```sh
sh scripts/check-docs.sh
```

- Sign every commit (`git commit -S`), follow Conventional Commits (`type(scope): summary`), omit AI `Co-Authored-By:` trailers, use single-line paragraphs and list items in GitHub issues and PR descriptions following `.github/pull_request_template.md`, keep `LICENSE` as the sole license notice, and report vulnerabilities privately via [SECURITY.md](SECURITY.md).
