# ArdaCore Formal Specification (`ArdaSpecification`)

This isolated Lake sub-package houses the intent-first formal specification, adequacy proofs, independent blind formalization comparison, Step 5 refinement proofs, and end-to-end execution reachability checks for the pure Lean 4 `ArdaCore` library (`Arda/Types.lean`, `Arda/Seed.lean`, `Arda/Source.lean`, `Arda/Campaign.lean`, `Arda/Hygiene.lean`, and `Arda.lean`). Keeping `lean-intent` inside `specification/` ensures `ArdaCore` itself stays strictly pure `Init`/`Std` with zero `import Lean`, zero I/O, and zero ambient state.

## Attribution & Provenance

All five deliverables (`validateSeedsDeliverable`, `retireHoldoutSeedsDeliverable`, `validatePriorArtDeliverable`, `validateCampaignOutcomeDeliverable`, `validateCleanRoomDeliverable`) follow the Git + ADR workflow without an in-Lean `OwnersLog`:

- **Owner-stated source intent:** Derived from [INTENT.md](../INTENT.md), [docs/concepts/domain-model.md](../docs/concepts/domain-model.md), and the owner's Campaign-1 mechanical friction notes in `rbeauchamp/arda#5`.
- **Agent-derived formalization status:** Every `Explanation` records `restatement := .unconfirmed` and `settled := .unsettled` (zero synthetic owner attribution; `spec-check` rejects any undeclared or unexpected `OwnersLog`).
- **Phase 1 pre-implementation seal:** `Arda/Types.lean` and the four original Phase 1 `IntentRecord` contracts plus adequacy proofs were committed and sealed before inspecting the independent blind formalization (`BlindSecondModel.lean`) or authoring any `ArdaCore` implementation modules; `retireHoldoutSeedsRecord` was added with full `LeanIntent` adequacy, verbatim `BlindSecondModel` comparison, bidirectional refinement, and execution reachability proofs.

## ArdaCore Size & Purity Breakdown

All `ArdaCore` modules use only pure Lean 4 `Init`/`Std` (zero `import Lean`, zero I/O, zero ambient state, zero comments):

- **Pure implementation logic (`639` LOC):** `Arda.lean` (`7`), `Arda/Seed.lean` (`125`, including pure `retireHoldoutSeeds` and `duplicateElems`/`uniqueElems`), `Arda/Source.lean` (`102`), `Arda/Campaign.lean` (`144`), and `Arda/Hygiene.lean` (`261`, including Markdown code-span and closed-fence-aware `hasExclamationFraming` and `secretLeakMarkers`).
- **Closed domain ADTs (`335` LOC):** `Arda/Types.lean` (`335` LOC, including `ArtifactKind.priorRefereeVerdict`, `HygieneViolation.secretLeak`, `SeedRetirementRequest`, and `SeedRetireError`).
- **Combined `ArdaCore` total:** `974` LOC across the six `ArdaCore` library files (`Arda.lean` and `Arda/{Types,Seed,Source,Campaign,Hygiene}.lean`).

## Modules & Obligations

| Module | Role |
| :--- | :--- |
| `ArdaSpecification/Codes.lean` | Derived `LeanIntent.HasCode` instances for all `Arda.Types` declarations (`CodeAudit`-verified). |
| `ArdaSpecification/Healthy.lean` | Independent `Healthy*` predicates (importing only `Arda.Types`, zero refusal constructors). |
| `ArdaSpecification/Records.lean` | Five `IntentRecord` contracts (`validateSeedsRecord`, `retireHoldoutSeedsRecord`, `validatePriorArtRecord`, `validateCampaignOutcomeRecord`, `validateCleanRoomRecord`). |
| `ArdaSpecification/Adequacy.lean` | Proves `O2`, `O2Run`, `O3`, `O4`, `O5`, `not_o5_eq`, `OPair`/`PairOf`, `Verdicts` (0 reported), `WitnessVerdicts` (0 reported), `extraTest`/`refuseGood` attacks, `Healthy` positive/negative/outside/reason-classified theorems, and 44 domain entailment theorems (covering retired-only seed ledgers, holdout retirement monotonicity/refusals/pre-ledger validation, `priorRefereeVerdict`, secret-leak and public-holdout refusal, and Markdown code-span vs. prose exclamation boundaries). |
| `ArdaSpecification/BlindSecondModel.lean` | Independent blind formalization committed verbatim (module-adapted for Lean 4.37 `module` visibility with synthetic path redaction on the local-path leak witness). |
| `ArdaSpecification/Comparison.lean` | 35 formal comparative theorems mapping `BlindSecondModel` witnesses, refutations, and explicit boundary separations onto all five `IntentRecord`s. |
| `ArdaSpecification/Explanations.lean` | Plain-English restatements read from the finished predicates (`Restatement.unconfirmed`, `Settled.unsettled`). |
| `ArdaSpecification/Deliverables.lean` | Five `LeanIntent.Deliverable` values (all `AwaitingImplementation`s retired in Step 5). |
| `ArdaSpecification/Refinement.lean` | Proves bidirectional `Meets`, `Fulfilled`, and `Refines` for all five executing `ArdaCore` functions plus `duplicate_compute_run_id` deduplication. |
| `ArdaSpecification/Implementations.lean` | Binds the five bare executing `ArdaCore` constants (`Arda.Seed.validateSeeds`, `Arda.Seed.retireHoldoutSeeds`, `Arda.Source.validatePriorArt`, `Arda.Campaign.validateCampaignOutcome`, `Arda.Hygiene.validateCleanRoom`). |
| `ArdaSpecification/Required.lean` | Five `LeanIntent.Required` entries tying all obligations, blind comparisons, and refinement proofs into `Required.Read.check`. |
| `ArdaSpecification/Execution.lean` | Five `LeanIntent.Runs` declarations binding all five `ArdaCore` deliverables to the native `arda` executable (`Execution.Read.checkStrict`, `records=5`, `executed=5`, `library_not_run=0`). |
| `tools/check.lean` | Executable `spec-check` gate running `Cone.requireIndependent` against all `ArdaCore` implementation declarations, `CodeAudit.requireCodes`, zero-`OwnersLog` check, `Implementation.Read.check`, `Required.Read.check`, `Execution.Read.checkStrict`, and full standard-axiom audit (`propext`, `Classical.choice`, `Quot.sound`). |

## Step 3 Blind-Comparison Findings & Explicit Boundaries

Comparing the sealed Phase 1 specification against `BlindSecondModel` surfaced six substantive gaps that were closed in `Arda.Types`, `Records.lean`, `Healthy.lean`, `Adequacy.lean`, and `Explanations.lean` prior to Step 5 implementation:

1. **Monotonic cross-campaign holdout retirement:** Added `previousRetiredHoldoutSeeds` and `SeedError.retiredHoldoutDropped` so retired holdout seeds can never silently disappear across updates.
2. **Prior-art search scope & revision/SHA-256-pinned citations:** Added `searchScope` and `PriorArtCitation` (`sourceId`, `pinnedRevisionPin`, `pinnedSha256`, `requiresReadVerified`), catching both wrong IDs (e.g., `PC-06` vs. `PC-02`) and mismatched revision or lowercase 64-hex SHA-256 pins.
3. **Cross-round bound `RepairableDefect` tracking, integrity violations & verbatim diagnoses:** Added `openDefectIds`, `resolvedDefectIds`, `integrityViolationDetected`, non-blank `reproductionSpec`, verbatim `primaryCausalDiagnosis`, and per-hypothesis `siblingDiagnoses` bundling checks.
4. **1:1 freeze-manifest bijection & SHA-256 tamper detection:** Replaced one-way subset coverage with exact 1:1 bijection (`expectedFrozenArtifacts` <-> `stagedArtifacts`), safe relative path checks, stage-scoped `ArtifactKind` exclusions (`investigatorScratch`, `rawHoldoutPayload` in `publicHandoff`), and per-file SHA-256 + kind equality.
5. **Exclamation framing & kind-scoped anti-anchoring markers:** Added exclamation framing detection excluding `!=`, `![`, and `[!` on `narrativeDoc`, expanded machine-local path markers across all staged content, and enforced anti-anchoring markers on `narrativeDoc` and `primaryEvidence` without breaking `sourceCode` syntax.
6. **Evidence-linked compute ledger entries:** Added non-blank `evidenceRef` on every `ComputeEntry` alongside unique `runId`, exact integer sum reconciliation (`itemizedDurationMs = rawEvidenceTotalMs`), and positive budget cap enforcement.

Five explicit design boundaries remain and are proved as formal separations in `Comparison.lean`:

- **Zero seed (`0 : UInt64`):** `BlindSecondModel` requires `minSeed > 0` (`seeds_compare_zero_seed_separation`), whereas `ArdaCore` permits any `UInt64` value so long as disjointness and monotonic holdout retirement hold (`INTENT.md` does not forbid `0`).
- **Holdout-only retirement (`blindHoldout`):** `BlindSecondModel`'s `SeedRegistryStep` retires both exploratory and holdout allocations into `prior` (`retire_compare_non_holdout_separation`), whereas `ArdaCore`'s `retireHoldoutSeeds` restricts retirement strictly to pre-allocated `blindHoldout` entries and refuses exploratory or sealed-target seeds.
- **Objective domain-wide `Zero-Unread` oracle:** `BlindSecondModel` models domain-wide literature completeness via an abstract external predicate `plausiblePredating` (`priorArt_compare_objective_zero_unread_boundary_separation`). Because `ArdaCore` is a pure local validator with zero network I/O, `validatePriorArt` mechanically verifies the local ledger and non-blank `searchScope`; objective domain-wide completeness outside the local ledger remains an explicit external boundary audited by Blind Referees.
- **Closed canonical external-target grammar:** `BlindSecondModel` admits arbitrary non-blank target strings such as HTTPS URLs (`outcome_compare_non_canonical_target_separation`), whereas `ArdaCore` fail-closes `targetProject` to a single slug `[A-Za-z0-9._-]+` or `owner/repo` `[A-Za-z0-9._-]+/[A-Za-z0-9._-]+` (each segment neither `.` nor `..` and not ending in `.git` case-insensitively) while forbidding case-insensitive `arda` and `rbeauchamp/arda`; URL-to-canonical-slug normalization lives in the `ArdaCLI` shell (`Arda.Json.normalizeExternalTarget`).
- **Closed canonical relative segment paths:** `BlindSecondModel` admits POSIX path aliases such as `./remit.md` (`cleanRoom_compare_dot_slash_alias_separation`), whereas `ArdaCore` fail-closes every artifact path to non-empty canonical `/`-delimited segments (neither `.` nor `..`, no leading/trailing ASCII whitespace, printable ASCII `32..126` excluding `/`, `:`, `\`) so string uniqueness matches filesystem identity 1:1.

End-to-end execution reachability is verified via `Execution.Read.checkStrict` against the `arda` native executable (`ArdaSpecification/Execution.lean`), confirming `records=5`, `executed=5`, `library_not_run=0`, and `awaiting=0` across all five `ArdaCore` deliverables.

## Running Checks

From the repository root, build the unclaimed `ArdaCLI` library and `arda` executable first so `Execution.Read.checkStrict` can inspect `Arda.Main`'s compiled IR, then verify the isolated `specification/` sub-package:

```sh
lake build --wfail ArdaCLI
lake build --wfail arda
cd specification
lake build --wfail
env -u REGULA_FULL lake lint
lake build --wfail spec-check
lake exe spec-check
```
