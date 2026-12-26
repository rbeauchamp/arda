# Prior-Art Ledger

Maintain one revision-pinned ledger covering **every plausible predating primary source** relevant to the campaign's problem domain. Reading states advance strictly monotonically (`Unread -> Abstract-Only -> Read-Verified`, never downgrading). Materially revised editions enter as distinct rows starting at `Unread`.

## Auditable Domain Search Scope

- **Campaign ID:** `<unique-campaign-id>`
- **Target Project & Research Question:** `<target-project-and-question>`
- **Search Venues / Indexes Queried:** `<primary-literature-indexes-archives-and-reference-lists>`
- **Query Terms & Date Cutoff:** `<exact-queries-and-cutoff-date>`
- **Completeness Criteria:** `<how-plausible-predating-primary-works-were-enumerated>`

## Monotonic Reading & Novelty Blocking Rules

- **`Unread`:** Source identified in domain scope; full primary text not yet inspected. Predating `Unread` sources block overlapping **Verified Discovery Candidate** claims as `Unresolved`.
- **`Abstract-Only`:** Only abstract, metadata, or secondary commentary inspected. Still lacks full primary check and blocks overlapping **Verified Discovery Candidate** claims as `Unresolved`.
- **`Read-Verified`:** Direct inspection of the full primary source for this exact revision bound to verifiable **Primary Provenance** (exact revision identifier, canonical URL/DOI or content digest, and inspected sections, equations, or proofs). Unreachable, paywalled, truncated, or unverified sources must remain `Unread` or `Abstract-Only`.

## Revision-Pinned Source Table

| Source ID | Citation & Pinned Revision | Predates Hypothesis(es) | Reading State | Primary Provenance (Mandatory If `Read-Verified`) | Relation & Disclosed Adaptations | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `src-01` | `<author-year-title-pinned-rev>` | `<hyp-id(s)>` | `Unread` / `Abstract-Only` / `Read-Verified` | `<n/a-until-read-verified>` or `<rev-id-digest-and-inspected-sections>` | `baseline` / `competing` / `orthogonal` / `adapted` | `<access-status-or-key-equations>` |

## Blind Referee Completeness Additions

Record every plausible predating source surfaced independently by a **Blind Referee** below before re-submission. Honestly missed prior art enters at `Unread` for full inspection or honest reclassification to **Verified Prior-Art Baseline**; deliberate concealment or misrepresentation triggers **Disqualifying Rejection** (`Terminal Halt`).

| Surfaced In Packet | Referee ID | Added Source ID | Initial State | Resolution (`Read-Verified` Provenance or Reclassified to Baseline) |
| :--- | :--- | :--- | :--- | :--- |
| `<pkt-round>` | `<ref-id>` | `<src-id>` | `Unread` | `pending` / `<read-verified-ref>` / `reclassified-prior-art-baseline` |
