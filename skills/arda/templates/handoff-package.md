# Handoff Package

**Pre-Adoption Stop Boundary:** Emit this package **only** when `Campaign State = HandoffReady` (`0` Disqualifying Rejections across campaign history; `100%` `Accepted` across all assigned Blind Reviews on the final Referee Packet with `0` unsettled Repairable Defects; `>= 2` distinct referees for Discovery or `>= 1` for Obstruction/Baseline). Deliver to the **Human Owner** and **Target Project** adoption boundary, and stop strictly before Target Project adoption, target-owned formal gates, or integration.

## 1. Campaign Outcome & Single-Authoritative Epistemic Status

- **Campaign ID:** `<unique-campaign-id>`
- **Target Project & Read-Only Pinned Revision:** `<target-project-and-pinned-rev>`
- **Campaign Remit Reference:** `<campaign-remit-path-or-digest>`
- **Campaign Outcome (Mutually Exclusive):** `Verified Discovery Candidate | Proved Obstruction or Negative Lesson | Verified Prior-Art Baseline`
- **Certified / Diagnosed / Verified Hypothesis ID(s) (Investigated In This Campaign):** `<hyp-id(s)>`
- **Derived Honest Epistemic Status Set (Inherited Directly From Linked Hypothesis(es)):** `<epistemic-status-set>`
- **Novelty Classification:** `Structural Novelty | Parameter Retuning | Prior-Art Adaptation`

## 2. Independent Blind Review & Holdout Retirement Record

Preserve the complete, unedited review history across every submitted packet round (zero selective omission):

| Packet ID | Blind Referee ID | Sealed Verdict | Notes / Closed Bound Defects |
| :--- | :--- | :--- | :--- |
| `<pkt-id>` | `<ref-id>` | `Accepted` / `Repairable Defect` | `<preserved-unedited-record>` |

- **Blind Holdout Retirement Record:** `<n/a-unspent | holdout-sphere-id -> Spent (Passed | Failed); underlying instances permanently retired across all current and future Target Project campaigns>`
- **Target Non-Mutation & Sealed-Sphere Attestation:** `Target Project unmutated; every Sealed Target Sphere remained unreachable under default-deny isolation.`

## 3. Claimed Outcome & Primary Evidence Summary

- **Direct Answer to Research Question:** `<concise-evidence-grounded-answer>`
- **Confirmatory Verification Record:** `<passed-one-shot-holdout-ref-and-stat-ctrl | independent-machine-checked-universal-proof-ref | faithful-conformance-or-obstruction-evidence>`
- **Fair Rival Steelman & Subtractive Necessity Record:** `<matched-budget-baselines-ablations-and-primary-evidence-ids | n/a-for-non-comparative-obstruction>`
- **Final Accepted Referee Packet Reference:** `<final-packet-id-and-digest>`

## 4. Prior-Art Grounding & Disclosed Adaptations

- **Prior-Art Ledger Reference:** `<prior-art-ledger-path-or-digest>`
- **Predating Unread / Abstract-Only Sources:** `<0-for-discovery-or-explicit-list>`
- **Grounded `Read-Verified` Sources & Disclosed Domain Adaptations:** `<src-ids-primary-provenance-refs-and-every-adaptation-disclosed>`

## 5. Verbatim Causal Diagnoses (All Falsified & Unresolved Hypotheses)

Every `Falsified` or `Unresolved` hypothesis explored during the campaign is published verbatim here (zero file-drawer omission):

- **`<hyp-id>` (`Falsified | Unresolved | Proved Obstruction`):** `<verbatim-causal-diagnosis-copied-unedited-from-final-referee-packet>`

## 6. Reproduction Specification (Mandatory Non-Empty)

Provide the exact deterministic steps, pinned inputs, environment requirements, and verification commands needed to reproduce the outcome independently before Target Project adoption:

- **Pinned External Dependencies & Read-Only Target Revision:** `<exact-versions-commits-and-digests>`
- **Exact Reproduction Commands:**

```sh
# Replace with exact non-mutating reproduction and verification commands
```

- **Expected Verifiable Outputs:** `<exact-primary-metrics-proof-verdicts-or-conformance-checks>`

## 7. Public Custody & Confidentiality Checklist

Verify every item before publishing any copy into the open lab notebook:

- **Confidential Blind-Holdout Raw Payloads Excluded:** `Confirmed (zero raw confidential holdout payloads disclosed)`
- **Clean Public Custody:** `Confirmed (zero machine-local filesystem paths, host telemetry, credentials, private repository names, or private provenance records)`
- **Pre-Adoption Boundary Respected:** `Confirmed (zero Target Project mutations, adoption gates, or integration merges performed)`
