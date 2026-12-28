module

public import ArdaSpecification.Adequacy

@[expose] public section

namespace ArdaSpecification.Explanations

open LeanIntent
open Arda
open ArdaSpecification.Records
open ArdaSpecification.Adequacy

def validateSeedsExplained : Explanation validateSeedsRecord where
  shape :=
    { requires := "validateSeeds is a total pure function from SeedLedger to CheckVerdict SeedError."
      rulesOut := "Subjects with side effects, partiality, or another signature."
      allows := "Any total pure function of type SeedLedger -> CheckVerdict SeedError."
      freedom := "Fixes only the pure function signature." }
  dom := []
  props :=
    [ { requires := "For every ledger, decides_valid_seeds requires f ledger = CheckVerdict.admitted iff ValidSeedLedger ledger: entries is non-empty, every entry has non-blank origin text, all seeds across exploratory, blindHoldout, and sealedTarget namespaces are pairwise distinct (Nodup), and no entry reuses a seed in retiredHoldoutSeeds."
        rulesOut := "Admitting empty seed ledgers, blank seed origins, duplicate seeds within a namespace, cross-namespace seed collisions, or reuse of permanently retired holdout seeds; or refusing a valid seed ledger."
        allows := "Any total validator returning admitted on every valid seed ledger and refused on every invalid seed ledger."
        freedom := "Fixes acceptance uniquely on every SeedLedger." }
    , { requires := "For every ledger and refused verdict (primary, extras), refusal_sound requires SeedRefusal ledger primary and SeedRefusal ledger r for every r in extras."
        rulesOut := "Fabricating a SeedError whose defect does not hold of the ledger, either as primary or in extras."
        allows := "Returning any non-empty list of holding SeedRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra SeedError diagnostics among holding defects on invalid ledgers (ValidateSeedsFreedom)." } ]
  vocab :=
    [ { requires := "ValidSeedLedger holds iff entries is non-empty, every entry has non-blank origin text, seeds are pairwise distinct across all namespaces, and no entry appears in retiredHoldoutSeeds."
        rulesOut := "Empty ledgers, blank origins, duplicate or colliding seeds, and retired holdout seed reuse."
        allows := "Any non-empty disjoint seed partition over exploratory, blindHoldout, and sealedTarget disjoint from retiredHoldoutSeeds."
        freedom := "Predicate defining exact seed-ledger admissibility." }
    , { requires := "SeedRefusal holds of (ledger, err) iff err is one of the five closed SeedError constructors and its exact defect holds of ledger."
        rulesOut := "Unfounded seed refusal reasons."
        allows := "Any holding SeedError constructor on an invalid ledger."
        freedom := "Predicate defining grounded seed refusal diagnostics." } ]
  restatement := .unconfirmed
  consequences :=
    [ { consequence := ⟨"refuses cross-namespace seed collision", .entailment,
          fun f => ∀ (ledger : SeedLedger) (i j : Nat)
            (hi : i < ledger.entries.length) (hj : j < ledger.entries.length),
            i ≠ j →
            ledger.entries[i].seed = ledger.entries[j].seed →
            ledger.entries[i].seedNamespace ≠ ledger.entries[j].seedNamespace →
            f ledger ≠ .admitted⟩
        holds := validateSeeds_refuses_cross_namespace_collision
        gloss :=
          { requires := "Any subject meeting validateSeedsRecord refuses any ledger where two entries share a UInt64 seed across distinct namespaces."
            rulesOut := "Admitting overlap between exploratory, blindHoldout, and sealedTarget spheres."
            allows := "Refusing with crossNamespaceCollision or another holding SeedRefusal."
            freedom := "Fixes refusal on every cross-namespace seed collision." }
        settled := .unsettled }
    , { consequence := ⟨"refuses reuse of permanently retired holdout seed", .entailment,
          fun f => ∀ (ledger : SeedLedger) (e : SeedEntry),
            e ∈ ledger.entries → e.seed ∈ ledger.retiredHoldoutSeeds →
            f ledger ≠ .admitted⟩
        holds := validateSeeds_refuses_retired_holdout_reuse
        gloss :=
          { requires := "Any subject meeting validateSeedsRecord refuses any ledger whose active entries reuse any seed listed in retiredHoldoutSeeds."
            rulesOut := "Re-allocating a spent blind holdout seed in any current or future campaign."
            allows := "Refusing with retiredHoldoutReuse or another holding SeedRefusal."
            freedom := "Fixes refusal on every retired holdout reuse." }
        settled := .unsettled } ]

def validatePriorArtExplained : Explanation validatePriorArtRecord where
  shape :=
    { requires := "validatePriorArt is a total pure function from PriorArtAudit to CheckVerdict PriorArtError."
      rulesOut := "Subjects with side effects, partiality, or another signature."
      allows := "Any total pure function of type PriorArtAudit -> CheckVerdict PriorArtError."
      freedom := "Fixes only the pure function signature." }
  dom := []
  props :=
    [ { requires := "For every audit, decides_valid_prior_art requires f audit = CheckVerdict.admitted iff ValidPriorArtAudit audit: every record has non-blank unique sourceId and non-blank revisionPin; readVerified records carry a 64-character lowercase hexadecimal SHA-256 provenanceSha256 and non-blank inspectedSpan while non-readVerified records carry none for both; every record in previousRecords persists with the same revisionPin, monotonically non-decreasing reading rank, and unchanged readVerified provenance and span; every referencedSourceIds entry exists in records; and when requiresZeroUnreadPredating is true, every predating record is readVerified."
        rulesOut := "Admitting blank or duplicate source IDs, blank revision pins, missing or malformed SHA-256 provenance on readVerified records, provenance attached to unread or abstractOnly records, dropped previous sources, in-place revision-pin mutation, prior-art reading downgrades, mutated verified provenance, unknown prior-art ID cross-references, or unread/abstractOnly predating sources when zero-unread blocking is required."
        allows := "Any total validator admitting every compliant monotonic prior-art ledger and refusing every violation."
        freedom := "Fixes acceptance uniquely on every PriorArtAudit." }
    , { requires := "For every audit and refused verdict (primary, extras), refusal_sound requires PriorArtRefusal audit primary and PriorArtRefusal audit r for every r in extras."
        rulesOut := "Fabricating a PriorArtError whose defect does not hold of audit."
        allows := "Returning any non-empty list of holding PriorArtRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra PriorArtError diagnostics among holding defects on invalid audits (ValidatePriorArtFreedom)." } ]
  vocab :=
    [ { requires := "ValidPriorArtAudit holds iff all source IDs, revision pins, SHA-256 provenance bindings, SM2 monotonic transitions from previousRecords, cross-references, and conditional zero-unread predating requirements hold."
        rulesOut := "Non-monotonic prior-art transitions, unverified provenance, broken cross-references, and unblocked unread predating sources."
        allows := "Every revision-pinned monotonic prior-art ledger."
        freedom := "Predicate defining exact prior-art audit admissibility." }
    , { requires := "PriorArtRefusal holds of (audit, err) iff err is one of the thirteen closed PriorArtError constructors and its exact defect holds of audit."
        rulesOut := "Unfounded prior-art refusal reasons."
        allows := "Any holding PriorArtError constructor on an invalid audit."
        freedom := "Predicate defining grounded prior-art refusal diagnostics." } ]
  restatement := .unconfirmed
  consequences :=
    [ { consequence := ⟨"refuses prior-art reading downgrade", .entailment,
          fun f => ∀ (audit : PriorArtAudit) (prev curr : PriorArtRecord),
            prev ∈ audit.previousRecords → curr ∈ audit.records →
            curr.sourceId = prev.sourceId →
            priorArtRank curr.state < priorArtRank prev.state →
            f audit ≠ .admitted⟩
        holds := validatePriorArt_refuses_downgrade
        gloss :=
          { requires := "Any subject meeting validatePriorArtRecord refuses any audit that downgrades a source from readVerified or abstractOnly to a lower state."
            rulesOut := "Non-monotonic SM2 prior-art state regression."
            allows := "Refusing with priorArtDowngrade or another holding PriorArtRefusal."
            freedom := "Fixes refusal on every SM2 reading downgrade." }
        settled := .unsettled }
    , { consequence := ⟨"refuses unknown prior-art ID cross-reference", .entailment,
          fun f => ∀ (audit : PriorArtAudit) (refId : String),
            refId ∈ audit.referencedSourceIds →
            refId ∉ audit.records.map PriorArtRecord.sourceId →
            f audit ≠ .admitted⟩
        holds := validatePriorArt_refuses_unknown_reference
        gloss :=
          { requires := "Any subject meeting validatePriorArtRecord refuses any audit whose referencedSourceIds names an ID absent from records."
            rulesOut := "Dangling or mismatched prior-art ID citations."
            allows := "Refusing with unknownPriorArtReference or another holding PriorArtRefusal."
            freedom := "Fixes refusal on every unknown prior-art ID reference." }
        settled := .unsettled }
    , { consequence := ⟨"refuses unread or abstractOnly predating source when zero-unread blocking is active", .entailment,
          fun f => ∀ (audit : PriorArtAudit) (r : PriorArtRecord),
            audit.requiresZeroUnreadPredating = true →
            r ∈ audit.records → r.predatesClaim = true → r.state ≠ .readVerified →
            f audit ≠ .admitted⟩
        holds := validatePriorArt_refuses_unread_predating
        gloss :=
          { requires := "Any subject meeting validatePriorArtRecord refuses any audit with requiresZeroUnreadPredating = true that retains a predating source in unread or abstractOnly state."
            rulesOut := "Promoting overlapping discovery claims while predating sources remain unread or abstract-only."
            allows := "Refusing with unreadPredatingSource or another holding PriorArtRefusal."
            freedom := "Fixes refusal whenever zero-unread predating blocking fails." }
        settled := .unsettled } ]

def validateCampaignOutcomeExplained : Explanation validateCampaignOutcomeRecord where
  shape :=
    { requires := "validateCampaignOutcome is a total pure function from CampaignOutcomeProposal to AdmissionResult OutcomeError OutcomeKind."
      rulesOut := "Subjects with side effects, partiality, or another signature."
      allows := "Any total pure function of type CampaignOutcomeProposal -> AdmissionResult OutcomeError OutcomeKind."
      freedom := "Fixes only the pure function signature." }
  dom := []
  props :=
    [ { requires := "For every proposal p and outcome out, decides_valid_outcome requires f p = AdmissionResult.admitted out iff ValidCampaignOutcome p and out = p.claim.proposedOutcome: external non-arda target, active campaign state, non-blank pairwise disjoint AuthOrResolver/Investigator/BlindReferee roles with assigned referees, unique (packetId, refereeId) pairs (U1), zero disqualifyingRejection verdicts across all packets, all final-packet reviews accepted meeting the outcome minimum (>= 2 for Discovery, >= 1 for Obstruction/Baseline), honest non-empty epistemic statuses with no forbidden status and at least one qualifying status, zero missing sibling causal diagnoses, mandatory reproduction specification, and all outcome-specific novelty, freeze, prior-art, rival-steelman, holdout/proof confirmation, and causal-diagnosis invariants."
        rulesOut := "Self-improvement targeting arda, non-active states teleporting to HandoffReady, role overlap or unassigned referees, duplicate referee spoofing, HandoffReady after any disqualifyingRejection, unsettled final-packet repairable defects, fewer than 2 referees on Discovery, non-structural novelty or failed holdout or missing confirmatory verification or unread predating prior art on Discovery, missing verbatim causal diagnosis on Obstruction or falsified/unresolved siblings, missing read-verified grounding or wrong novelty on Baseline, or returning an outcome different from p.claim.proposedOutcome."
        allows := "Admitting every compliant Verified Discovery Candidate, Proved Obstruction or Negative Lesson, and Verified Prior-Art Baseline proposal with its exact proposedOutcome."
        freedom := "Fixes acceptance and certified OutcomeKind uniquely on every CampaignOutcomeProposal." }
    , { requires := "For every proposal p and refused verdict (primary, extras), refusal_sound requires OutcomeRefusal p primary and OutcomeRefusal p r for every r in extras."
        rulesOut := "Fabricating an OutcomeError whose defect does not hold of p."
        allows := "Returning any non-empty list of holding OutcomeRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra OutcomeError diagnostics among holding defects on invalid proposals (ValidateCampaignOutcomeFreedom)." } ]
  vocab :=
    [ { requires := "ValidCampaignOutcome holds iff all external-target, lifecycle-state, role-separation, blind-review, epistemic-status, sibling-diagnosis, reproduction-spec, and outcome-specific completion invariants hold of p."
        rulesOut := "Proposals violating any campaign completion invariant from INTENT.md and the conceptual domain model."
        allows := "All three honest completing campaign outcomes."
        freedom := "Predicate defining exact campaign outcome admissibility." }
    , { requires := "OutcomeRefusal holds of (p, err) iff err is one of the twenty-six closed OutcomeError cases (thirteen governance, thirteen claim) and its exact defect holds of p."
        rulesOut := "Unfounded outcome refusal reasons."
        allows := "Any holding OutcomeError on an invalid proposal."
        freedom := "Predicate defining grounded outcome refusal diagnostics." } ]
  restatement := .unconfirmed
  consequences :=
    [ { consequence := ⟨"disqualifying rejection anywhere in campaign history preempts handoff", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (r : BlindReviewRecord) (out : OutcomeKind),
            r ∈ p.governance.reviews → r.verdict = .disqualifyingRejection →
            f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_disqualifying_preempts_handoff
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses admission whenever any review in p.governance.reviews carries disqualifyingRejection."
            rulesOut := "Bypassing irreversible TerminalHalt by adding later accepted packets."
            allows := "Refusing with disqualifyingVerdictPresent or another holding OutcomeRefusal."
            freedom := "Fixes campaign-level TerminalHalt preemption." }
        settled := .unsettled }
    , { consequence := ⟨"verified discovery candidate requires at least two distinct accepted referees", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (out : OutcomeKind),
            p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
            (finalPacketReviews p).length < 2 → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_discovery_requires_two_referees
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses verifiedDiscoveryCandidate proposals with fewer than two final-packet reviews."
            rulesOut := "Single-referee discovery certification."
            allows := "Refusing with insufficientAcceptedReferees or another holding OutcomeRefusal."
            freedom := "Fixes the two-referee minimum for discovery." }
        settled := .unsettled }
    , { consequence := ⟨"refuses self-improvement targeting arda", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (out : OutcomeKind),
            IsArdaTarget p.governance.targetProject → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_self_improvement
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses any proposal targeting arda or rbeauchamp/arda."
            rulesOut := "Recursive self-improvement campaigns on arda itself."
            allows := "Refusing with targetSelfImprovement or another holding OutcomeRefusal."
            freedom := "Fixes external target exclusion." }
        settled := .unsettled }
    , { consequence := ⟨"refuses per-campaign actor role overlap", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (a₁ a₂ : ActorAssignment) (out : OutcomeKind),
            a₁ ∈ p.governance.actors → a₂ ∈ p.governance.actors →
            a₁.actorId = a₂.actorId → a₁.role ≠ a₂.role → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_role_overlap
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses any proposal where the same actor holds two distinct roles."
            rulesOut := "Self-review or investigator/authorizer role collapse."
            allows := "Refusing with roleOverlap or another holding OutcomeRefusal."
            freedom := "Fixes strict pairwise role separation." }
        settled := .unsettled }
    , { consequence := ⟨"refuses non-active campaign states attempting handoff", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (out : OutcomeKind),
            p.governance.campaignState ≠ .active → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_paused_or_halted
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses proposals in pausedForOwner, terminalHalt, aborted, or handoffReady state."
            rulesOut := "Teleporting from PausedForOwner or reviving TerminalHalt/Aborted into HandoffReady."
            allows := "Refusing with campaignNotActive or another holding OutcomeRefusal."
            freedom := "Fixes SM1a Active-only admission." }
        settled := .unsettled }
    , { consequence := ⟨"refuses failed holdout for verified discovery candidate", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (out : OutcomeKind),
            p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
            p.confirmation.holdoutState = .spentFailed → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_failed_holdout_discovery
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses verifiedDiscoveryCandidate proposals with holdoutState = spentFailed."
            rulesOut := "Certifying a discovery after a failed one-shot blind holdout."
            allows := "Refusing with failedHoldoutForDiscovery or another holding OutcomeRefusal."
            freedom := "Fixes one-shot holdout failure irreversibility." }
        settled := .unsettled }
    , { consequence := ⟨"refuses non-structural novelty for verified discovery candidate", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (out : OutcomeKind),
            p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
            p.claim.noveltyClass ≠ .structuralNovelty → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_non_structural_discovery
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses verifiedDiscoveryCandidate proposals classified as parameterRetuning or priorArtAdaptation."
            rulesOut := "Inflating parameter retuning or prior-art adaptations into discovery claims."
            allows := "Refusing with invalidNoveltyForOutcome or another holding OutcomeRefusal."
            freedom := "Fixes structural-novelty requirement for discovery." }
        settled := .unsettled } ]

def validateCleanRoomExplained : Explanation validateCleanRoomRecord where
  shape :=
    { requires := "validateCleanRoom is a total pure function from StagedManifest to CheckVerdict CleanRoomError."
      rulesOut := "Subjects with side effects, partiality, or another signature."
      allows := "Any total pure function of type StagedManifest -> CheckVerdict CleanRoomError."
      freedom := "Fixes only the pure function signature." }
  dom := []
  props :=
    [ { requires := "For every manifest m, decides_valid_clean_room requires f m = CheckVerdict.admitted iff ValidCleanRoomManifest m: expectedFrozenArtifacts is non-empty, non-blank, duplicate-free, and fully covered by non-blank duplicate-free stagedArtifacts; zero staged artifacts contain machine-local path markers in path or content or anti-anchoring markers in content (case-insensitively); budgetCapMs > 0; computeLedger entries have non-blank unique runIds; itemizedDurationMs equals rawEvidenceTotalMs; and rawEvidenceTotalMs <= budgetCapMs."
        rulesOut := "Empty frozen manifest lists, blank or duplicate paths, omitted frozen artifacts during staging, machine-local path leaks, embedded anti-anchoring framing, zero compute caps, blank or duplicate run IDs, unitemized compute-ledger gaps, and budget overruns."
        allows := "Any total validator admitting every clean-room staged manifest and refusing every violation."
        freedom := "Fixes acceptance uniquely on every StagedManifest." }
    , { requires := "For every manifest m and refused verdict (primary, extras), refusal_sound requires CleanRoomRefusal m primary and CleanRoomRefusal m r for every r in extras."
        rulesOut := "Fabricating a CleanRoomError whose defect does not hold of m."
        allows := "Returning any non-empty list of holding CleanRoomRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra CleanRoomError diagnostics among holding defects on invalid manifests (ValidateCleanRoomFreedom)." } ]
  vocab :=
    [ { requires := "ValidCleanRoomManifest holds iff frozen artifact completeness, local-path and anti-anchoring hygiene, and compute-ledger reconciliation and budget bounds all hold of m."
        rulesOut := "Incomplete, contaminated, anchoring, unreconciled, or over-budget clean-room packets."
        allows := "Every clean-room manifest satisfying all staging and compute invariants."
        freedom := "Predicate defining exact clean-room manifest admissibility." }
    , { requires := "CleanRoomRefusal holds of (m, err) iff err is one of the nine closed CleanRoomError constructors (including the three HygieneViolation cases) and its exact defect holds of m."
        rulesOut := "Unfounded clean-room refusal reasons."
        allows := "Any holding CleanRoomError on an invalid manifest."
        freedom := "Predicate defining grounded clean-room refusal diagnostics." } ]
  restatement := .unconfirmed
  consequences :=
    [ { consequence := ⟨"refuses machine-local path leaks in staged artifacts", .entailment,
          fun f => ∀ (m : StagedManifest) (a : StagedArtifact) (mk : String),
            a ∈ m.stagedArtifacts → mk ∈ localPathMarkers →
            (ContainsMarker mk a.path ∨ ContainsMarker mk a.content) → f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_local_path_leak
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest whose staged artifact path or content contains a local-path marker."
            rulesOut := "Leaking machine-local filesystem paths into staged referee packets."
            allows := "Refusing with hygieneViolation (localPathLeak ...) or another holding CleanRoomRefusal."
            freedom := "Fixes public-custody local-path refusal." }
        settled := .unsettled }
    , { consequence := ⟨"refuses embedded anti-anchoring framing in staged artifacts", .entailment,
          fun f => ∀ (m : StagedManifest) (a : StagedArtifact) (mk : String),
            a ∈ m.stagedArtifacts → mk ∈ antiAnchoringMarkers →
            ContainsMarker mk a.content → f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_anti_anchoring
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest whose staged artifact content contains a closed anti-anchoring marker."
            rulesOut := "Embedding self-assessed confidence scores, unexecuted rankings, or persuasive acceptance framing inside staged artifacts."
            allows := "Refusing with hygieneViolation (embeddedAntiAnchoring ...) or another holding CleanRoomRefusal."
            freedom := "Fixes embedded anti-anchoring refusal." }
        settled := .unsettled }
    , { consequence := ⟨"refuses missing frozen artifact in staged manifest", .entailment,
          fun f => ∀ (m : StagedManifest) (p : String),
            p ∈ m.expectedFrozenArtifacts → p ∉ m.stagedArtifacts.map StagedArtifact.path →
            f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_missing_frozen_artifact
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest where an expected frozen artifact is absent from stagedArtifacts."
            rulesOut := "Omitting locked artifacts during clean-room staging."
            allows := "Refusing with hygieneViolation (missingFrozenArtifact ...) or another holding CleanRoomRefusal."
            freedom := "Fixes 1:1 frozen-artifact staging completeness." }
        settled := .unsettled }
    , { consequence := ⟨"refuses unitemized compute ledger mismatch", .entailment,
          fun f => ∀ (m : StagedManifest),
            itemizedDurationMs m.computeLedger.entries ≠ m.computeLedger.rawEvidenceTotalMs →
            f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_compute_ledger_mismatch
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest where the sum of itemized compute entries disagrees with rawEvidenceTotalMs."
            rulesOut := "Unitemized compute-ledger vs. raw-evidence gaps."
            allows := "Refusing with computeLedgerMismatch or another holding CleanRoomRefusal."
            freedom := "Fixes exact compute-ledger reconciliation." }
        settled := .unsettled }
    , { consequence := ⟨"refuses compute budget overrun", .entailment,
          fun f => ∀ (m : StagedManifest),
            m.computeLedger.rawEvidenceTotalMs > m.computeLedger.budgetCapMs →
            f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_compute_budget_exceeded
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest whose rawEvidenceTotalMs exceeds budgetCapMs."
            rulesOut := "Exceeding the declared campaign compute cap."
            allows := "Refusing with computeBudgetExceeded or another holding CleanRoomRefusal."
            freedom := "Fixes Resource Cap enforcement." }
        settled := .unsettled } ]

end ArdaSpecification.Explanations
