# Referee Packet (Clean-Room Primary-Evidence Ledger)

**Anti-Anchoring & Complete-Ledger Notice:** Stage this packet in a fresh, isolated read-only directory containing **only** the Campaign Remit, Prior-Art Ledger, exact primary artifacts/diffs, the complete unedited campaign **Primary Evidence** ledger, and this Referee Packet's blank audit rubric. Omit zero failed runs or falsified sibling hypotheses, and exclude all prose exclamation marks, promotional hype, rankings or performance projections lacking executed runs, author confidence estimates, and persuasive author framing both alongside and embedded inside primary artifacts (including code comments/prose and all working narrative artifacts) — authored clean from the start, not only in this packet wrapper, so clean-room staging requires zero post-hoc redactions.

## Packet Metadata

- **Campaign ID:** `<unique-campaign-id>`
- **Packet ID & Round:** `<pkt-01>` (Round `<1 | 2 | ...>`)
- **Target Project & Read-Only Revision:** `<target-project-and-pinned-rev>`
- **Campaign Remit Reference:** `<campaign-remit-path-or-digest>`
- **Prior-Art Ledger Reference:** `<prior-art-ledger-path-or-digest>`
- **Proposed Outcome Category:** `Verified Discovery Candidate | Proved Obstruction or Negative Lesson | Verified Prior-Art Baseline`
- **Confirmatory Holdout Status at Submission:** `Untouched | Spent (Passed) | Spent (Failed) | n/a (Purely Deductive)`
- **Prior Packets & Open Bound Repairable Defects:** `<none | list-all-prior-packet-ids-and-open-bound-defects-with-non-behavioral-repair-attestation-if-holdout-spent>`

## 1. Evaluated Hypotheses, Novelty Classification & Honest Epistemic Status

List every hypothesis evaluated in this packet plus all non-winning sibling hypotheses in the campaign (`ArchivedNonWinning`):

| Hypothesis ID | Lifecycle State (`Open` / `Frozen` / `ConfirmatoryChecked` / `ReadyForReview` / `ArchivedNonWinning`) | Novelty Classification | Honest Epistemic Status Set | Fair Rival Steelman & Subtractive Ablation Parity |
| :--- | :--- | :--- | :--- | :--- |
| `hyp-01` | `<state>` | `Structural Novelty` / `Parameter Retuning` / `Prior-Art Adaptation` | `<Conjectured / Constructed / Assumed / Observed / Formally Argued / Machine-Checked / Falsified / Unresolved>` | `<same-target-rival-ids-budget-parity-and-ablation-refs>` (or `n/a` for obstruction) |

## 2. Prior-Art Completeness Check

- **Predating `Unread` or `Abstract-Only` Sources for Claimed Discovery:** `<0-for-discovery-or-explicit-list>`
- **Grounded `Read-Verified` Sources (Mandatory `>= 1` for Prior-Art Baseline):** `<src-ids-and-disclosed-adaptations>`

## 3. Complete Unedited Primary Evidence Ledger

Include every exploratory run, formal proof artifact, rival comparison, subtractive ablation, and confirmatory verification check produced in **this** campaign on **this** Target Project (zero cross-campaign smuggling; zero cherry-picking; redact confidential raw blind-holdout payloads from any public copy while keeping verifier-accessible primary digests and exact outcome records intact):

| Evidence ID | Hypothesis ID | Sphere (`Exploratory` / `Blind Holdout` / `Formal Spec`) | Rival(s) Compared | Statistical Error Control | Primary Artifact / Command / Digest | Raw Observed Result |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `ev-01` | `hyp-01` | `<same-target-sphere>` | `<same-target-rival-id(s)>` (or `none`) | `<stat-ctrl-ref>` (or `n/a` deterministic formal) | `<exact-artifact-path-command-and-digest>` | `<verbatim-pass-fail-metric-or-proof-output>` |

- **Primary-Gate Raw-Evidence Cross-Check:** `<exact-primary-gate-statistics-verified-directly-from-raw-evidence; confirm zero secondary checks/tests mask a failed primary margin and zero restricted or partial subsets mask full-run or full-suite divergence>`
- **Staged Clean-Room Manifest (1:1 Frozen or Submitted-Candidate Non-Binary File Check):** `<staged-manifest-path-and-digest-confirming-1:1-match-with-every-frozen-or-submitted-candidate-non-binary-file-and-zero-stray-scratch>`

### Internal Constant Inventory (Physical Role & Perturbation Status)

Enumerate every internal constant in each evaluated candidate honestly (`n/a` only if the candidate contains zero internal constants):

| Constant / Parameter | Value | Physical or Structural Role | Perturbation / Sensitivity Status | Primary Evidence Ref |
| :--- | :--- | :--- | :--- | :--- |
| `<const-name>` | `<exact-value>` | `<derivation-unit-and-mechanism-role>` | `derived-fixed` / `perturbed-bounded` / `unperturbed` (`<perturbation-scope-and-observed-effect>`) | `<ev-id-or-none>` |

## 4. Verbatim Causal Diagnoses (All Falsified & Unresolved Hypotheses)

Include an unedited, verbatim **Causal Diagnosis** (with honest per-claim Epistemic Status on every causal claim) for every `Falsified` or `Unresolved` hypothesis explored in the campaign, as well as the primary obstruction or failure diagnosis for any **Proved Obstruction or Negative Lesson** packet:

- **`<hyp-id>` (`Falsified | Unresolved | Proved Obstruction`):** `<verbatim-causal-diagnosis-and-primary-evidence-refs>`

## 5. Blind Referee Audit Rubric & Sealed Verdict Form

Each assigned **Blind Referee** completes one independent copy in a fresh uncontaminated context, strictly disjoint from `AuthOrResolver(C)` and `Investigator(C)` (unique `(Referee Packet, Actor)`). Multi-referee verdicts remain sealed peer-blind until simultaneous unsealing and are preserved unedited across rounds:

- **Assigned Blind Referee ID:** `<referee-id>`
- **Fresh-Context & Independence Attestation:** `Confirmed (no prior Investigator context; independently assigned; peer-blind before unsealing)`
- **Grounded Claim-to-Evidence Audit Findings:** `<direct-verification-of-raw-primary-gate-statistics-internal-constant-roles-and-perturbations-1:1-freeze-or-candidate-manifest-parity-rival-parity-subtractive-necessity-epistemic-status-and-isolation>`
- **Domain-Wide Prior-Art Completeness Check:** `<0-missed-predating-sources | list-newly-surfaced-predating-sources-entering-at-Unread>`
- **Post-Holdout Immutability & Anti-Anchoring Check:** `<pass-or-exact-violation-including-embedded-prose-exclamation-marks-hype-unexecuted-projections-or-post-hoc-redactions-of-primary-or-frozen-artifacts>`
- **Sealed Verdict (`Accepted | Repairable Defect | Disqualifying Rejection`):** `<verdict>`
- **Bound Repairable Defects (If `Repairable Defect`):** `<exact-defect-list-bound-until-resolved>`
- **Disqualification Ground (If `Disqualifying Rejection` — Triggers Immediate Irreversible `Terminal Halt` With Zero Critique Recycling):** `<none | gaming | vacuity | hidden-retuning | deliberate-prior-art-concealment | holdout-or-sealed-sphere-contamination | target-mutation>`
