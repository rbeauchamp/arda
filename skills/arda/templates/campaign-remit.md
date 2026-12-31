# Campaign Remit

Fill every section completely before admitting a campaign into `Active`. Unrequested or vacuous remits are refused at entry, the **Evaluation Protocol** is immutable after admission, and only a **Human Owner** may expand human-declared bounds, modify **Sealed Target Sphere** exclusions, or resolve genuine intent ambiguity.

## Campaign Metadata & Role Separation

Use stable, human-readable role labels or public handles below; never record opaque internal session/conversation IDs, ULIDs, machine-local paths, or private custody tokens in the Campaign Remit.

- **Campaign ID:** `<unique-human-readable-campaign-id>`
- **Target Project (External, Strictly Not `arda`):** `<target-project-name-and-pinned-revision>`
- **Human Owner (Directs Target Project):** `<human-owner-handle>`
- **Authorizing Actor (`AuthOrResolver`):** `<human-owner-handle | delegated-coordinator-role-and-public-grant-ref>`
- **Investigator(s) (`Investigator(C)` — Disjoint from Auth/Resolver & Referees):** `<investigator-role-label(s)>`
- **Blind Referee Assignment Authority (Disjoint from Investigator):** `<independent-assignment-authority-role>`
- **Initial Campaign State:** `Active`

## 1. Research Question

State one explicit, non-vacuous scientific, mathematical, or algorithmic question that every hypothesis and outcome in this campaign must directly address:

- **Research Question:** `<exact-non-vacuous-question>`
- **In-Scope Outcome Space:** `Verified Discovery Candidate | Proved Obstruction or Negative Lesson | Verified Prior-Art Baseline`

## 2. Read-Only Target Boundary & Non-Weakening

- **Read-Only Inspection Surface:** `<pinned-read-only-clone-or-interface>`
- **Non-Mutation Enforcement:** `<how-direct-and-indirect-target-mutations-are-prevented>`
- **Stricter Target-Declared Rules (Target-Boundary Non-Weakening):** `<list-every-stricter-target-invariant-preserved-at-strictest-intersection>`
- **Pre-Adoption Stop Boundary:** Stops strictly at delivering one reproducible **Handoff Package** before Target Project adoption, target-owned formal gates, or integration.

## 3. Evaluation Spheres & Sealed-Sphere Exclusions

Every **Evaluation Sphere** of the Target Project belongs to exactly one disjoint partition below under default-deny, explicit-allowlist isolation closing both direct access and indirect side channels (shared state, telemetry, or external communication channels):

| Sphere Class | Identifier(s) | Underlying Instance Disjointness / Access Rule | Initial State |
| :--- | :--- | :--- | :--- |
| **Exploratory Sphere** | `<exploratory-sphere-id(s)>` | Read-only allowlisted for exploratory runs only | `Allowlisted` |
| **Blind Holdout Sphere** | `<holdout-sphere-id(s)>` (or `n/a` for pure deductive) | Disjoint from exploratory & all prior spent Target holdouts; one-shot 0-bit retirement | `Untouched` |
| **Sealed Target Sphere (Exhaustive)** | `<list-every-sealed-sphere-of-target-project>` | **Default-deny excluded** across all campaign stages (zero read, probe, query, or side channel) | `Excluded` |

## 4. Frozen Independent Evaluation Protocol (Pre-Registered Ex-Ante)

- **Protocol Owner (Outside Investigator Control):** `<protocol-owner-id>`
- **Protocol Revision / Content Digest (Immutable After Admission):** `<pinned-protocol-ref-or-digest>`
- **Claim Modality:** `Empirical / Stochastic / Empirically Comparative / Heuristic (Requires One-Shot Passed Holdout) | Purely Deductive Formal (Requires Independent Machine-Checked Universal Proof) | Mixed`
- **Pre-Registered Hypotheses:** `<ex-ante-hypotheses-and-admissible-candidate-scope>`
- **Pre-Registered Estimands & Comparators (Rival Steelmen + Subtractive Ablations):** `<strongest-published-baselines-and-matched-budget-parity-rules>`
- **Pre-Spend Blind-Holdout Coverage & Comparator Check (`n/a` Only for Purely Deductive):** `<non-leaking-pre-spend-check-confirming-blind-holdout-sphere-exercises-all-claimed-mechanisms-and-subsystems-or-explicitly-scopes-coverage-and-matches-pre-registered-comparators>`
- **Pre-Registered Statistical Error Control (Mandatory If Empirical or Multi-Hypothesis; `n/a` Only for Deterministic Formal Proof):** `<familywise-or-sequential-error-control-and-target-scoped-confirmatory-multiplicity>`
- **Pre-Registered Stopping Rules:** `<exact-stopping-criteria>`

## 5. Resource Cap & Execution Grant

- **Compute / Wall-Time Cap:** `<explicit-total-compute-and-time-bounds>`
- **Exploratory vs. Confirmatory Compute Reserve:** `Exploratory: <exploratory-cap> | Protected Confirmatory Reserve: <reserved-budget-sized-for-full-confirmatory-suites-never-spent-during-exploration>`
- **External Spend / Review Cap:** `<explicit-spend-and-review-bounds>`
- **Scheduled / Unattended Execution Grant (Opt-In Only):** `None | <explicit-human-owner-grant-bounds>`

## 6. Optional Ex-Ante Stop Triggers

- **Custom Stop Triggers (Optional Beyond Mandatory Resource Cap & Human Floor):** `<none | explicit-trigger-conditions>`

## 7. Permanent Two-Rule Human Floor Notice

Pause fail-closed into `Paused for Owner` with an auditable pause ground before crossing either permanent boundary (exclusive **Human Owner** authority):

1. **Irreversible doors:** Exposing secrets, private custody data, or confidential blind-holdout raw payloads; ungranted external publishing, outreach, or spending beyond declared bounds; ungranted machine-service changes; destructive loss; or touching/contaminating blind holdouts or sealed target spheres.
2. **Weakening guarantees:** Weakening or disabling verification, formal proofs, statistical error control, blind-review independence, isolation boundaries, CI checks, or any kept owner requirement.
