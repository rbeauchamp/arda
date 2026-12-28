# ARDA Operational Specification

This specification defines how `arda` operates as an install-and-go Antigravity plugin backed by a small, formally specified and machine-checked pure Lean 4 core (`ArdaCore`). It sits directly beneath the implementation-independent Owner Contract in [INTENT.md](INTENT.md) and its formal [Conceptual Domain Model](docs/concepts/domain-model.md), translating every static invariant and orthogonal lifecycle transition into concrete plugin surfaces, pure `ArdaCore` validation contracts, artifact contracts, clean-room blind refereeing rules, automated repository checks, and an honest Trusted Computing Base. For a plain-English overview and one-step installation, see [README.md](README.md).

---

## 1. Scope & Plugin Surface

`arda` enforces **earned complexity**: researchers install one portable Antigravity plugin bundle using plain Markdown artifacts, clean-room isolation, and external target-domain verifiers, while measured campaign-level mechanical friction is handled by a minimal, pure `Init`/`Std` Lean 4 core library (`ArdaCore`: zero `import Lean`, zero I/O, zero ambient state, zero comments) proved against an isolated intent-first specification in [specification/README.md](specification/README.md). Zero Python, Go, Rust, JavaScript, or TypeScript software is shipped.

| Path | Role | Normative Requirement |
| :--- | :--- | :--- |
| [plugin.json](plugin.json) | Antigravity plugin manifest (`v0.1.0`) | Valid JSON adhering to `https://antigravity.google/schemas/v1/plugin.json`; `logo` resolves to `assets/logo.svg`; passes `agy plugin validate --strict .` with `0` errors and `0` warnings. |
| [assets/logo.svg](assets/logo.svg) | Vector plugin icon | Self-contained `#0f172a` SVG icon with zero external assets or scripts. |
| [rules/AGENTS.md](rules/AGENTS.md) | Portable always-on plugin rule | Compact trigger gate (silent on routine edits), Permanent Two-Rule Human Floor, and non-negotiable campaign guardrails; no YAML frontmatter; root `AGENTS.md` is forbidden alongside root `plugin.json`. |
| [skills/arda/SKILL.md](skills/arda/SKILL.md) | On-demand `/arda` campaign skill | Step-by-step scientific-method procedure aligned 1:1 with `INTENT.md` and `docs/concepts/domain-model.md`. |
| `skills/arda/templates/*.md` | Reusable campaign artifacts | Four tight Markdown templates (`campaign-remit.md`, `prior-art-ledger.md`, `referee-packet.md`, `handoff-package.md`) capturing every mandatory contract field. |
| `Arda.lean`, `Arda/{Types,Seed,Source,Campaign,Hygiene}.lean` | Pure Lean 4 `ArdaCore` library | Pure `Init`/`Std` closed domain ADTs and four total validators (`validateSeeds`, `validatePriorArt`, `validateCampaignOutcome`, `validateCleanRoom`); zero `import Lean`, zero I/O, zero comments; passes `lake build --wfail` and Regula `standard-logical` `lake lint`. |
| [specification/README.md](specification/README.md) | Isolated `ArdaSpecification` sub-package | Intent-first `LeanIntent` records, adequacy proofs (`O2`, `O2Run`, `O3`, `O4`, `O5`, `Verdicts`, `WitnessVerdicts`, `Cone`, `CodeAudit`), independent `BlindSecondModel` comparison, and Step 5 refinement proofs verified by `lake exe spec-check`. |
| [scripts/check-docs.sh](scripts/check-docs.sh) | Repository verification gate | POSIX `sh` hygiene, plugin-structure, link, zero-Python, and `policy: forbid` gate run locally and in [`.github/workflows/check.yml`](.github/workflows/check.yml). |

---

## 2. Normative Mapping to `INTENT.md` & Domain Model

Every static constraint and orthogonal state machine in [INTENT.md](INTENT.md) and [docs/concepts/domain-model.md](docs/concepts/domain-model.md) maps explicitly to operational surfaces below:

| Contract Invariant / State Machine | Operational Surface | Required Behavior |
| :--- | :--- | :--- |
| **Human Owner Authority & Permanent Two-Rule Human Floor** | `rules/AGENTS.md`, `SKILL.md` Step 0 & Step 5, `campaign-remit.md` §7 | Exclusive Human Owner approval before crossing Irreversible Doors, Weakening Guarantees, genuine intent ambiguity, sealed-sphere edits, or cap/scope expansion; unattended automation never authorizes, pause-resolves, or aborts. |
| **External Non-Self-Improvement & Target-Boundary Non-Weakening** | `rules/AGENTS.md`, `SKILL.md` Step 0, `campaign-remit.md` §2 | `TargetProject != arda`; strictly read-only external inspection enforcing the strictest intersection of `arda` invariants and stricter target-declared rules. |
| **Per-Campaign Role Separation (`AuthOrResolver`, `Investigator`, `BlindReferee`)** | `rules/AGENTS.md`, `SKILL.md` Step 0 & Step 4, `campaign-remit.md` Metadata, `referee-packet.md` §5 | Pairwise disjoint actor sets per campaign; Investigators never choose, filter, or swap Blind Referees; unassigned reviews discharge nothing. |
| **Non-Vacuous Campaign Remit & Frozen Independent Evaluation Protocol (`SM1a`)** | `SKILL.md` Step 0, `campaign-remit.md` §§1–6 | All six remit components locked before exploration; Evaluation Protocol owned outside Investigator control and immutable after admission with ex-ante pre-registration. |
| **Three Disjoint Evaluation Spheres & Default-Deny Sealed Exclusions** | `SKILL.md` Steps 0, 2 & 3, `campaign-remit.md` §3 | Exploratory, Blind Holdout, and exhaustive Sealed Target Sphere listing under default-deny allowlist isolation closing direct access and indirect side channels. |
| **Revision-Pinned Monotonic Prior-Art Reading (`SM2`) & Objective Zero-Unread Blocking** | `rules/AGENTS.md`, `SKILL.md` Step 1, `prior-art-ledger.md` | Auditable domain search scope; monotonic `Unread -> Abstract-Only -> Read-Verified` requiring verifiable full-source Primary Provenance; materially revised editions enter fresh at `Unread`; predating unread sources hold novelty `Unresolved`; referee-surfaced honest omissions enter at `Unread`. |
| **Hypotheses, Structural Novelty, Rival Steelmen & Honest Epistemic Status (`SM1c`)** | `SKILL.md` Step 2, `referee-packet.md` §1 | Explicit Novelty Classification (`Structural Novelty` excludes retuning, reparameterization, renaming, trivial discretization, inert extensions), honest per-claim Epistemic Status, matched-budget Rival Steelmen + subtractive ablations, and zero unexecuted rankings as primary evidence. |
| **0-Bit One-Shot Blind Holdout Exhaustion (`SM1b`) & Dual Confirmatory Verification** | `rules/AGENTS.md`, `SKILL.md` Step 3, `referee-packet.md` §3, `handoff-package.md` §2 | Empirical, stochastic, empirically comparative, or heuristic discoveries require `1` `Passed` one-shot holdout retiring underlying instances permanently across all campaigns with zero feedback bits to exploration; purely deductive discoveries require an independent `Machine-Checked` universal proof over an externally pinned non-vacuous spec. |
| **Complete Unedited Ledger, Anti-Anchoring & Peer-Blind Review (`SM1d`)** | `rules/AGENTS.md`, `SKILL.md` Step 2 & Step 4, `referee-packet.md` | Complete unedited Primary Evidence ledger with zero omitted runs/hypotheses, zero author confidence estimates or persuasive framing, fresh-context independent referees (`>= 2` Discovery, `>= 1` Obstruction/Baseline), peer-blind simultaneous unsealing, unedited preservation across rounds. |
| **Bounded Repair vs. Post-Holdout Immutability (`SM1d`)** | `SKILL.md` Step 5, `referee-packet.md` Metadata | Open `Repairable Defects` remain bound across fresh complete-ledger packets within Resource Cap; once a holdout is `Spent`, only non-behavioral repairs or honest downgrade are admissible. |
| **Irreversible `Terminal Halt` & Zero Critique Recycling (`SM1a` / `SM1d`)** | `rules/AGENTS.md`, `SKILL.md` Step 5, `referee-packet.md` §5 | Any `Disqualifying Rejection` (gaming, vacuity, hidden retuning, deliberate prior-art concealment, contamination) or detected tampering/sealed-sphere probe/target mutation immediately preempts all exits (including `PausedForOwner` and `Aborted`), emits `0` Handoff Package, and bans recycling disqualifying critiques. |
| **History-Preserving `PausedForOwner` & Clean `Aborted` (`SM1a`)** | `SKILL.md` Step 5, `campaign-remit.md` §§5–7 | Records auditable pause ground, freezes `SM1b`/`SM1c`/`SM1d` state in place without skipping gates or unlocking spent holdouts, and closes cleanly via `Aborted` preserving held artifacts when unresolved. |
| **Three-Way Honest Outcomes, Verbatim Negative Lessons & Pre-Adoption Stop** | `SKILL.md` Step 6, `handoff-package.md` §§1–7 | Exactly one mutually exclusive outcome (`Verified Discovery Candidate`, `Proved Obstruction or Negative Lesson`, or `Verified Prior-Art Baseline`) inheriting Epistemic Status directly from linked Hypothesis(es), verbatim Causal Diagnoses for all `Falsified`/`Unresolved` hypotheses, non-empty Reproduction Specification, clean public custody (zero confidential holdout raw payloads), stopping strictly before Target Project adoption. |

---

## 3. Artifact Contracts

Every completing campaign instantiates four plain Markdown records derived from `skills/arda/templates/` inside its isolated campaign workspace (never inside a Target Project checkout):

1. **[Campaign Remit](skills/arda/templates/campaign-remit.md):** Admits the campaign into `Active`. Must specify a non-empty Research Question, external `TargetProject != arda`, disjoint actor assignments, read-only Target Boundary with Target-Boundary Non-Weakening, exhaustive Sealed Target Sphere exclusions, frozen independently owned Evaluation Protocol (including pre-registered Statistical Error Control where empirical or multi-hypothesis), explicit Resource Cap, and Permanent Two-Rule Human Floor pause triggers.
2. **[Prior-Art Ledger](skills/arda/templates/prior-art-ledger.md):** Tracks domain-wide prior-art completeness. Must declare an auditable search scope, pin every source to an immutable revision, enforce monotonic `Unread -> Abstract-Only -> Read-Verified` transitions with Primary Provenance on every `Read-Verified` row, and record every Blind Referee completeness addition starting at `Unread`.
3. **[Referee Packet](skills/arda/templates/referee-packet.md):** Governs each SM1d review round (`pkt-01`, `pkt-02`, ...). Must evaluate `1..*` `ReadyForReview` hypotheses, preserve links to all prior packets and open bound Repairable Defects, attach the complete unedited Primary Evidence ledger (including `ArchivedNonWinning` hypotheses and verbatim Causal Diagnoses), exclude all unexecuted rankings, author confidence estimates, and persuasive framing, and record one sealed independent verdict form per assigned Blind Referee.
4. **[Handoff Package](skills/arda/templates/handoff-package.md):** Emitted **only** at `HandoffReady` (`0` Disqualifying Rejections across all submitted packets; `100%` `Accepted` across all assigned reviews on the final packet). Must declare exactly one mutually exclusive Campaign Outcome, inherit its Epistemic Status directly from its linked Hypothesis(es), include the complete unedited review and holdout-retirement record, publish every `Falsified` and `Unresolved` hypothesis verbatim with its Causal Diagnosis, supply a non-empty Reproduction Specification, exclude confidential blind-holdout raw payloads from public copies, and stop strictly before Target Project adoption or integration.

---

## 4. Clean-Room Blind Referee Isolation Protocol

Clean-room blind refereeing relies on strict staging isolation so investigators cannot anchor reviewers, cherry-pick evidence, or shop verdicts:

1. **Isolated read-only staging directory:** For each review round, stage a fresh read-only directory containing **only** the Campaign Remit, Prior-Art Ledger, exact primary diffs/artifacts, complete unedited Primary Evidence ledger, and the blank Referee Packet audit rubric. Exclude investigator scratch transcripts, self-assessments, rankings, and persuasive summaries.
2. **Independent assignment & fresh context:** Assign Blind Referees independently of `Investigator(C)` (`>= 2` distinct referees for **Verified Discovery Candidate**; `>= 1` for **Proved Obstruction or Negative Lesson** or **Verified Prior-Art Baseline**). Launch each referee in a brand-new, uncontaminated session with read-only access to the staged packet and zero visibility into investigator reasoning or peer verdicts.
3. **Simultaneous unsealing & unedited retention:** Collect every assigned verdict sealed peer-blind; unseal multi-referee panels simultaneously only after every assigned referee seals their verdict. Record every verdict unedited in campaign history and keep every `Repairable Defect` explicitly bound across repair rounds.
4. **Zero critique recycling on disqualification:** If any assigned referee emits `Disqualifying Rejection`, enter irreversible `Terminal Halt` immediately and prohibit forwarding disqualifying critiques into any repair loop or follow-on Investigator.

---

## 5. Repository Verification Checks

All changes to `rbeauchamp/arda` must pass the deterministic repository checks locally and in [`.github/workflows/check.yml`](.github/workflows/check.yml):

- **Strict Antigravity plugin validation (local):** `agy plugin validate --strict .` exits `0` with `0` errors and `0` warnings.
- **Shell syntax & static analysis:** `sh -n scripts/check-docs.sh` and `shellcheck scripts/check-docs.sh` exit `0`.
- **Plugin manifest, structure & zero-Python gate (`scripts/check-docs.sh`):** Verifies `jq empty plugin.json` (plus non-empty `name`, `version`, `logo`, `license`, and `repository` fields, and a safe repository-relative existing `logo` target), absence of conflicting root `AGENTS.md`, `VISION.md`, and `MISSION.md`, absence of YAML frontmatter in `rules/AGENTS.md`, presence of all required governance, contract, plugin, skill, template, and specification files, zero tracked or working-tree `.py` files (`git ls-files '*.py'` and workspace `find`), clean `shellcheck scripts/check-docs.sh` when `shellcheck` is installed, zero forbidden test paths (`policy: forbid`), zero machine-local paths or local `file://` URIs across workspace text files, zero raw HTML block openers outside fenced code blocks, and valid local relative Markdown links.
- **Pure Lean 4 `ArdaCore` build & Regula lint:** `lake build --wfail` and `env -u REGULA_FULL lake lint` (Regula `standard-logical`) exit `0` with zero findings across `ArdaCore` and `Arda`.
- **Isolated `ArdaSpecification` build, Regula lint & `spec-check`:** Inside `specification/`, `lake build --wfail`, `env -u REGULA_FULL lake lint`, `lake build --wfail spec-check`, and `lake exe spec-check` exit `0` with `awaiting=0`, `0` cone/code-audit/implementation/required/execution findings, zero `OwnersLog` declarations, and strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Zero-comment ratchet (`lean-no-comments`):** SHA-256-verified `no-comments` (pinned in [no-comments.pin](no-comments.pin)) enforces `0 comment(s), 0 line(s)` across all tracked `.lean` files in both root and `specification/`.

---

## 6. Trusted Computing Base (TCB) & Harness Support

Following `arda`'s honest evidence commitment, the repository distinguishes **mechanically checked** guarantees from **process-enforced and assumed** campaign boundaries:

- **Mechanically Checked Today (Repository, Packaging & Pure `ArdaCore` Boundary):** Valid `plugin.json` schema/fields (`jq` and `agy plugin validate --strict .`), absence of root `AGENTS.md`, presence of required plugin/contract/template files, POSIX shell lint (`sh -n`, `shellcheck`), zero `.py` files, `policy: forbid` test-path rejection, relative link resolution, machine-local path and raw HTML scanning (`scripts/check-docs.sh`), GPG-signed commits, GitHub Actions CI, and machine-checked Lean 4 refinement proofs over `ArdaCore` covering cross-namespace seed disjointness and monotonic holdout retirement (`Arda.Seed.validateSeeds`), monotonic revision/SHA-256-pinned prior-art reading and citations (`Arda.Source.validatePriorArt`), external-target/role-separation/two-referee/bound-defect/disqualifying-preemption/verbatim-diagnosis outcome admission (`Arda.Campaign.validateCampaignOutcome`), and 1:1 freeze-manifest bijection, safe relative paths, SHA-256 integrity, machine-local path checks, kind-scoped anti-anchoring checks (scanning `.narrativeDoc` and `.primaryEvidence`, deliberately not `.manifestFile` or `.sourceCode`, plus exclamation framing on `.narrativeDoc`), and compute-ledger reconciliation (`Arda.Hygiene.validateCleanRoom`).
- **Trusted Computing Base Outside `ArdaCore` (Process-Enforced / Assumed Until CLI & External Boundaries Are Wired):**
  1. **Host reasoning engine, agent harness & future CLI shell boundary:** Faithfully invoking `ArdaCore` (once a minimal logic-free CLI shell is added), canonicalizing whitespace and case for opaque string identifiers (`actorId`, `packetId`, `refereeId`, `sourceId`, `runId`) at the CLI decoder boundary before constructing `Arda.Types` records, accurately classifying staged artifact kinds (`.narrativeDoc` and `.primaryEvidence` vs. `.manifestFile` and `.sourceCode`), and following `rules/AGENTS.md` and `skills/arda/SKILL.md` for workflow steps outside pure validation.
  2. **Objective domain-wide `Zero-Unread` completeness outside the local ledger:** `Arda.Source.validatePriorArt` verifies the local prior-art ledger and search scope; ensuring no predating literature outside the local ledger was omitted remains audited by Blind Referees.
  3. **Antigravity plugin loader:** Discovering `plugin.json`, loading `rules/AGENTS.md`, and exposing `skills/arda/SKILL.md` faithfully.
  4. **Host OS, Git & filesystem isolation:** Enforcing read-only target clones, clean-room staging permissions, and default-deny air-gapping of Sealed Target Spheres (including residual same-UID host read boundaries when no OS VM is used).
  5. **External target-domain verifiers, Lean 4 kernel & literature tools:** Correctness of the Lean 4 kernel/compiler, external proof kernels, compilers, statistical tools, literature APIs, and full-document readers used during campaigns.
  6. **Referee independence & residual correlated priors:** Genuine context isolation during clean-room staging plus residual shared priors across independent referee sessions or model families.
  7. **Human Owner judgment:** Authoritative resolution of genuine intent ambiguity and the Permanent Two-Rule Human Floor.
- **Harness Support:** First-class install-and-go packaging ships for Antigravity (`agy`). Because the plugin workflow consists of plain Markdown specifications, rules, skills, and templates alongside a pure zero-I/O Lean 4 library, any other research workflow or coding-agent harness can adopt the same protocol directly.
