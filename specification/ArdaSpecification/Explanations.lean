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
    [ { requires := "For every ledger, decides_valid_seeds requires f ledger = CheckVerdict.admitted iff ValidSeedLedger ledger: entries or retiredHoldoutSeeds is non-empty, every entry has non-blank origin text, all seeds across exploratory, blindHoldout, and sealedTarget namespaces are pairwise distinct (Nodup), no entry reuses a seed in retiredHoldoutSeeds, and every seed in previousRetiredHoldoutSeeds remains in retiredHoldoutSeeds."
        rulesOut := "Admitting completely empty seed ledgers, blank seed origins, duplicate seeds within a namespace, cross-namespace seed collisions, reuse of permanently retired holdout seeds, or non-monotonic dropping of previously retired holdout seeds; or refusing a valid seed ledger (including retired-only ledgers after holdout retirement or prior-campaign retired holdout import)."
        allows := "Any total validator returning admitted on every valid seed ledger and refused on every invalid seed ledger."
        freedom := "Fixes acceptance uniquely on every SeedLedger." }
    , { requires := "For every ledger and refused verdict (primary, extras), refusal_sound requires SeedRefusal ledger primary and SeedRefusal ledger r for every r in extras."
        rulesOut := "Fabricating a SeedError whose defect does not hold of the ledger, either as primary or in extras."
        allows := "Returning any non-empty list of holding SeedRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra SeedError diagnostics among holding defects on invalid ledgers (ValidateSeedsFreedom)." } ]
  vocab :=
    [ { requires := "ValidSeedLedger holds iff entries or retiredHoldoutSeeds is non-empty, every entry has non-blank origin text, seeds are pairwise distinct across all namespaces, no entry appears in retiredHoldoutSeeds, and previousRetiredHoldoutSeeds is a subset of retiredHoldoutSeeds."
        rulesOut := "Completely empty ledgers, blank origins, duplicate or colliding seeds, retired holdout seed reuse, and non-monotonic holdout un-retirement."
        allows := "Any non-empty disjoint seed partition over exploratory, blindHoldout, and sealedTarget (or retired-only ledger) with monotonically growing retiredHoldoutSeeds."
        freedom := "Predicate defining exact seed-ledger admissibility." }
    , { requires := "SeedRefusal holds of (ledger, err) iff err is one of the six closed SeedError constructors and its exact defect holds of ledger."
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
        settled := .unsettled }
    , { consequence := ⟨"refuses dropping a previously retired holdout seed", .entailment,
          fun f => ∀ (ledger : SeedLedger) (s : UInt64),
            s ∈ ledger.previousRetiredHoldoutSeeds → s ∉ ledger.retiredHoldoutSeeds →
            f ledger ≠ .admitted⟩
        holds := validateSeeds_refuses_retired_holdout_dropped
        gloss :=
          { requires := "Any subject meeting validateSeedsRecord refuses any ledger that removes a previously retired holdout seed from retiredHoldoutSeeds."
            rulesOut := "Silently un-retiring spent holdout seeds across campaigns."
            allows := "Refusing with retiredHoldoutDropped or another holding SeedRefusal."
            freedom := "Fixes monotonic holdout retirement across campaigns." }
        settled := .unsettled } ]

def retireHoldoutSeedsExplained : Explanation retireHoldoutSeedsRecord where
  shape :=
    { requires := "retireHoldoutSeeds is a total pure function from SeedRetirementRequest to AdmissionResult SeedRetireError SeedLedger."
      rulesOut := "Subjects with side effects, partiality, or another signature."
      allows := "Any total pure function of type SeedRetirementRequest -> AdmissionResult SeedRetireError SeedLedger."
      freedom := "Fixes only the pure function signature." }
  dom := []
  props :=
    [ { requires := "For every request req and ledger post, decides_valid_seed_retirement requires f req = AdmissionResult.admitted post iff ValidSeedRetirement req and post = postRetirementLedger req: toRetire is non-empty and duplicate-free, both preRetirementLedger req and postRetirementLedger req satisfy ValidSeedLedger, and every seed in toRetire is absent from retired and present in active strictly in namespace blindHoldout."
        rulesOut := "Admitting empty or duplicate retirement requests, missing seeds, non-blindHoldout seeds, already-retired seeds, corrupt pre-retirement ledgers, invalid post-retirement ledgers, or returning a post-ledger other than postRetirementLedger req; or refusing a valid holdout retirement transition (including retiring the last remaining active holdout seed into a retired-only ledger)."
        allows := "Any total validator returning admitted (postRetirementLedger req) on every valid holdout retirement request and refused on every invalid request."
        freedom := "Fixes acceptance and emitted post-retirement SeedLedger uniquely on every SeedRetirementRequest." }
    , { requires := "For every request req and refused verdict (primary, extras), refusal_sound requires SeedRetireRefusal req primary and SeedRetireRefusal req r for every r in extras."
        rulesOut := "Fabricating a SeedRetireError whose defect does not hold of req, either as primary or in extras."
        allows := "Returning any non-empty list of holding SeedRetireRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra SeedRetireError diagnostics among holding defects on invalid requests (RetireHoldoutSeedsFreedom)." } ]
  vocab :=
    [ { requires := "ValidSeedRetirement holds iff toRetire is non-empty and Nodup, both pre- and post-retirement ledgers satisfy ValidSeedLedger, and every requested seed is an active blindHoldout seed not already retired."
        rulesOut := "Empty/duplicate retirement requests, retiring missing/non-holdout/already-retired seeds, or retiring against an invalid seed ledger."
        allows := "Any valid atomic transition of pre-allocated blindHoldout seeds into retiredHoldoutSeeds."
        freedom := "Predicate defining exact holdout-retirement admissibility." }
    , { requires := "SeedRetireRefusal holds of (req, err) iff err is one of the six closed SeedRetireError constructors (backed by seven closed refusal cases covering pre- and post-ledger SeedRefusal) and its exact defect holds of req."
        rulesOut := "Unfounded retirement refusal reasons."
        allows := "Any holding SeedRetireError constructor on an invalid request."
        freedom := "Predicate defining grounded holdout-retirement refusal diagnostics." } ]
  restatement := .unconfirmed
  consequences :=
    [ { consequence := ⟨"admitted retirement preserves monotonic holdout history and valid pre/post ledgers", .entailment,
          fun f => ∀ (req : SeedRetirementRequest) (post : SeedLedger),
            f req = .admitted post →
              ValidSeedLedger (preRetirementLedger req) ∧
              ValidSeedLedger post ∧
              req.toRetire ≠ [] ∧
              req.toRetire.Nodup ∧
              (∀ s ∈ req.retired, s ∈ post.retiredHoldoutSeeds) ∧
              (∀ s ∈ req.toRetire, s ∈ post.retiredHoldoutSeeds) ∧
              (∀ e ∈ post.entries, e.seed ∉ req.toRetire) ∧
              (∀ e ∈ req.active, e.seed ∉ req.toRetire → e ∈ post.entries)⟩
        holds := retireHoldoutSeeds_admitted_monotone_and_valid
        gloss :=
          { requires := "Any subject meeting retireHoldoutSeedsRecord admits only monotonic transitions over valid pre- and post-ledgers that remove retired seeds from active entries and preserve untouched entries."
            rulesOut := "Dropping prior retired seeds, leaving retired seeds active, or corrupting unrelated active entries."
            allows := "Admitting exact monotonic postRetirementLedger transitions."
            freedom := "Fixes monotonic transition semantics on admission." }
        settled := .unsettled }
    , { consequence := ⟨"refuses retiring non-holdout seed", .entailment,
          fun f => ∀ (req : SeedRetirementRequest) (s : UInt64) (e : SeedEntry) (post : SeedLedger),
            s ∈ req.toRetire → e ∈ req.active → e.seed = s →
            e.seedNamespace ≠ .blindHoldout → f req ≠ .admitted post⟩
        holds := retireHoldoutSeeds_refuses_non_holdout
        gloss :=
          { requires := "Any subject meeting retireHoldoutSeedsRecord refuses retiring any exploratory or sealedTarget seed."
            rulesOut := "Marking exploratory or sealedTarget seeds retired."
            allows := "Refusing with nonHoldoutSeed or another holding SeedRetireRefusal."
            freedom := "Fixes strict blindHoldout-only retirement." }
        settled := .unsettled }
    , { consequence := ⟨"refuses retiring already-retired holdout seed", .entailment,
          fun f => ∀ (req : SeedRetirementRequest) (s : UInt64) (post : SeedLedger),
            s ∈ req.toRetire → s ∈ req.retired → f req ≠ .admitted post⟩
        holds := retireHoldoutSeeds_refuses_already_retired
        gloss :=
          { requires := "Any subject meeting retireHoldoutSeedsRecord refuses retiring any seed already listed in retired."
            rulesOut := "Silently re-retiring previously spent holdout seeds."
            allows := "Refusing with alreadyRetired or another holding SeedRetireRefusal."
            freedom := "Fixes fail-closed double-retirement refusal." }
        settled := .unsettled }
    , { consequence := ⟨"refuses invalid pre-retirement seed ledger", .entailment,
          fun f => ∀ (req : SeedRetirementRequest) (err : SeedError) (post : SeedLedger),
            SeedRefusal (preRetirementLedger req) err → f req ≠ .admitted post⟩
        holds := retireHoldoutSeeds_refuses_invalid_pre_ledger
        gloss :=
          { requires := "Any subject meeting retireHoldoutSeedsRecord refuses retirement whenever preRetirementLedger req fails ValidSeedLedger."
            rulesOut := "Hiding pre-existing ledger corruption (blank origins, duplicate seeds, cross-namespace collisions) during retirement."
            allows := "Refusing with invalidSeedLedger or another holding SeedRetireRefusal."
            freedom := "Fixes fail-closed pre-state ledger validation." }
        settled := .unsettled } ]

def validatePriorArtExplained : Explanation validatePriorArtRecord where
  shape :=
    { requires := "validatePriorArt is a total pure function from PriorArtAudit to CheckVerdict PriorArtError."
      rulesOut := "Subjects with side effects, partiality, or another signature."
      allows := "Any total pure function of type PriorArtAudit -> CheckVerdict PriorArtError."
      freedom := "Fixes only the pure function signature." }
  dom := []
  props :=
    [ { requires := "For every audit, decides_valid_prior_art requires f audit = CheckVerdict.admitted iff ValidPriorArtAudit audit: searchScope is non-blank; every record has non-blank unique sourceId and non-blank revisionPin; readVerified records carry a 64-character lowercase hexadecimal SHA-256 provenanceSha256 and non-blank inspectedSpan while non-readVerified records carry none for both; every record in previousRecords persists with the same revisionPin, monotonically non-decreasing reading rank, and unchanged readVerified provenance and span; every citation in citations references a sourceId present in records matching any pinnedRevisionPin, any canonical lowercase 64-hex pinnedSha256, and any requiresReadVerified constraint; and when requiresZeroUnreadPredating is true, every predating record in the local ledger is readVerified (objective domain-wide completeness outside the local ledger remains an external boundary)."
        rulesOut := "Admitting blank search scopes, blank or duplicate source IDs, blank revision pins, missing or malformed SHA-256 provenance on readVerified records, provenance attached to unread or abstractOnly records, dropped previous sources, in-place revision-pin mutation, prior-art reading downgrades, mutated verified provenance, unknown prior-art citation IDs (such as PC-06 when only PC-02 exists), mismatched pinned revision or SHA-256 digests, unverified citations marked requiresReadVerified, or unread/abstractOnly predating sources when zero-unread blocking is active."
        allows := "Any total validator admitting every compliant monotonic prior-art ledger and refusing every violation."
        freedom := "Fixes acceptance uniquely on every PriorArtAudit." }
    , { requires := "For every audit and refused verdict (primary, extras), refusal_sound requires PriorArtRefusal audit primary and PriorArtRefusal audit r for every r in extras."
        rulesOut := "Fabricating a PriorArtError whose defect does not hold of audit."
        allows := "Returning any non-empty list of holding PriorArtRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra PriorArtError diagnostics among holding defects on invalid audits (ValidatePriorArtFreedom)." } ]
  vocab :=
    [ { requires := "ValidPriorArtAudit holds iff searchScope, source IDs, revision pins, SHA-256 provenance bindings, SM2 monotonic transitions from previousRecords, revision-pinned and SHA-256-pinned citations, and conditional local zero-unread predating requirements all hold."
        rulesOut := "Blank search scopes, non-monotonic prior-art transitions, unverified provenance, broken or mismatched citations, and unblocked unread predating sources."
        allows := "Every revision-pinned monotonic prior-art ledger."
        freedom := "Predicate defining exact prior-art audit admissibility." }
    , { requires := "PriorArtRefusal holds of (audit, err) iff err is one of the seventeen closed PriorArtError constructors and its exact defect holds of audit."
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
    , { consequence := ⟨"refuses unknown prior-art ID citation", .entailment,
          fun f => ∀ (audit : PriorArtAudit) (cit : PriorArtCitation),
            cit ∈ audit.citations →
            cit.sourceId ∉ audit.records.map PriorArtRecord.sourceId →
            f audit ≠ .admitted⟩
        holds := validatePriorArt_refuses_unknown_reference
        gloss :=
          { requires := "Any subject meeting validatePriorArtRecord refuses any audit whose citations name an ID absent from records."
            rulesOut := "Dangling or wrong-ID prior-art citations."
            allows := "Refusing with unknownPriorArtReference or another holding PriorArtRefusal."
            freedom := "Fixes refusal on every unknown prior-art citation." }
        settled := .unsettled }
    , { consequence := ⟨"refuses citation whose pinned SHA-256 disagrees with source provenance", .entailment,
          fun f => ∀ (audit : PriorArtAudit) (cit : PriorArtCitation) (r : PriorArtRecord) (h : String),
            cit ∈ audit.citations → r ∈ audit.records → r.sourceId = cit.sourceId →
            cit.pinnedSha256 = some h → r.provenanceSha256 ≠ some h →
            f audit ≠ .admitted⟩
        holds := validatePriorArt_refuses_citation_sha256_mismatch
        gloss :=
          { requires := "Any subject meeting validatePriorArtRecord refuses any audit where a citation's pinnedSha256 disagrees with the referenced record's provenanceSha256."
            rulesOut := "Stale or mismatched SHA-256 citation pins."
            allows := "Refusing with citationSha256Mismatch or another holding PriorArtRefusal."
            freedom := "Fixes refusal on every SHA-256 citation pin mismatch." }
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
            freedom := "Fixes refusal whenever local zero-unread predating blocking fails." }
        settled := .unsettled } ]

def validateCampaignOutcomeExplained : Explanation validateCampaignOutcomeRecord where
  shape :=
    { requires := "validateCampaignOutcome is a total pure function from CampaignOutcomeProposal to AdmissionResult OutcomeError OutcomeKind."
      rulesOut := "Subjects with side effects, partiality, or another signature."
      allows := "Any total pure function of type CampaignOutcomeProposal -> AdmissionResult OutcomeError OutcomeKind."
      freedom := "Fixes only the pure function signature." }
  dom := []
  props :=
    [ { requires := "For every proposal p and outcome out, decides_valid_outcome requires f p = AdmissionResult.admitted out iff ValidCampaignOutcome p and out = p.claim.proposedOutcome: closed canonical external-target syntax (single slug [A-Za-z0-9._-]+ or owner/repo [A-Za-z0-9._-]+/[A-Za-z0-9._-]+, each segment neither '.' nor '..' and not ending in '.git' case-insensitively, rejecting whitespace, control chars, URLs, colons, and leading/trailing/double slashes fail-closed) excluding case-insensitive canonical 'arda' and 'rbeauchamp/arda', active campaign state, zero detected integrity violations, non-blank pairwise disjoint AuthOrResolver/Investigator/BlindReferee roles with assigned referees, unique (packetId, refereeId) pairs (U1), zero disqualifyingRejection verdicts across all packets, well-formed non-empty non-blank openDefectIds on repairableDefect reviews and empty openDefectIds otherwise, all final-packet reviews accepted, every prior open defect ID resolved in resolvedDefectIds, final-packet referee count meeting the outcome minimum (>= 2 for Discovery, >= 1 for Obstruction/Baseline), honest non-empty epistemic statuses with no forbidden status and at least one qualifying status, verbatim non-blank bundled causal diagnoses for every falsified or unresolved sibling hypothesis, non-blank reproduction specification, and all outcome-specific novelty, freeze, prior-art, rival-steelman, holdout/proof confirmation, and verbatim primary causal-diagnosis invariants."
        rulesOut := "Non-canonical target project spellings (URLs, whitespace, control chars, colons, '.git' suffixes, '.', '..', leading/trailing/double slashes), self-improvement targeting case-insensitive 'arda' or 'rbeauchamp/arda', non-active states teleporting to HandoffReady, detected integrity violations bypassing TerminalHalt, role overlap or unassigned referees, duplicate referee spoofing, HandoffReady after any disqualifyingRejection, malformed or unresolved cross-round repairable defects, unsettled final-packet repairable defects, fewer than 2 referees on Discovery, non-structural novelty or failed holdout or missing confirmatory verification or unread predating prior art on Discovery, missing verbatim causal diagnosis on Obstruction or falsified/unresolved siblings, blank reproductionSpec, missing read-verified grounding or wrong novelty on Baseline, or returning an outcome different from p.claim.proposedOutcome."
        allows := "Admitting every compliant Verified Discovery Candidate, Proved Obstruction or Negative Lesson, and Verified Prior-Art Baseline proposal with its exact proposedOutcome."
        freedom := "Fixes acceptance and certified OutcomeKind uniquely on every CampaignOutcomeProposal." }
    , { requires := "For every proposal p and refused verdict (primary, extras), refusal_sound requires OutcomeRefusal p primary and OutcomeRefusal p r for every r in extras."
        rulesOut := "Fabricating an OutcomeError whose defect does not hold of p."
        allows := "Returning any non-empty list of holding OutcomeRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra OutcomeError diagnostics among holding defects on invalid proposals (ValidateCampaignOutcomeFreedom)." } ]
  vocab :=
    [ { requires := "ValidCampaignOutcome holds iff all external-target, lifecycle-state, integrity, role-separation, blind-review, bound-defect-resolution, epistemic-status, verbatim sibling-diagnosis, reproduction-spec, and outcome-specific completion invariants hold of p."
        rulesOut := "Proposals violating any campaign completion invariant from INTENT.md and the conceptual domain model."
        allows := "All three honest completing campaign outcomes."
        freedom := "Predicate defining exact campaign outcome admissibility." }
    , { requires := "OutcomeRefusal holds of (p, err) iff err is one of the thirty closed OutcomeError cases (seventeen governance, thirteen claim) and its exact defect holds of p."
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
            (acceptedFinalPacketReviews p).length < 2 → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_discovery_requires_two_referees
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses verifiedDiscoveryCandidate proposals with fewer than two accepted final-packet reviews."
            rulesOut := "Single-referee discovery certification or counting non-accepted final-packet reviews toward the referee minimum."
            allows := "Refusing with insufficientAcceptedReferees or another holding OutcomeRefusal."
            freedom := "Fixes the two-accepted-referee minimum for discovery." }
        settled := .unsettled }
    , { consequence := ⟨"refuses self-improvement targeting arda", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (out : OutcomeKind),
            IsArdaTarget p.governance.targetProject → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_self_improvement
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses any proposal targeting case-insensitive canonical 'arda' or 'rbeauchamp/arda'."
            rulesOut := "Recursive self-improvement campaigns on arda itself."
            allows := "Refusing with targetSelfImprovement or another holding OutcomeRefusal."
            freedom := "Fixes canonical external target self-exclusion." }
        settled := .unsettled }
    , { consequence := ⟨"refuses non-canonical target project spellings", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (out : OutcomeKind),
            ¬ ValidCanonicalTarget p.governance.targetProject → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_non_canonical_target
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses any proposal whose targetProject violates the closed canonical external-target grammar (single slug or owner/repo over [A-Za-z0-9._-]+ excluding '.', '..', and case-insensitive '.git' suffixes)."
            rulesOut := "Bypassing self-target exclusion with unnormalized URLs, whitespace, control characters, colons, or path aliases."
            allows := "Refusing with invalidTargetProject, blankTargetProject, or another holding OutcomeRefusal."
            freedom := "Fixes fail-closed canonical external-target admission." }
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
        settled := .unsettled }
    , { consequence := ⟨"refuses unresolved prior bound repairable defect", .entailment,
          fun f => ∀ (p : CampaignOutcomeProposal) (r : BlindReviewRecord) (d : String) (out : OutcomeKind),
            r ∈ p.governance.reviews → d ∈ r.openDefectIds →
            d ∉ p.governance.resolvedDefectIds → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_unresolved_prior_defect
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses any proposal with a prior bound defect ID absent from resolvedDefectIds."
            rulesOut := "Silently dropping open Repairable Defects across review rounds."
            allows := "Refusing with unresolvedPriorDefect or another holding OutcomeRefusal."
            freedom := "Fixes cross-round bound defect tracking." }
        settled := .unsettled }
    , { consequence := ⟨"refuses GitHub URL, SSH, .git, path, and control-char spellings of arda", .entailment,
          fun f => ∀ (t : String),
            t ∈ [ "rbeauchamp/arda.git"
                , "rbeauchamp/arda.GIT"
                , "rbeauchamp/arda/"
                , "https://github.com/rbeauchamp/arda"
                , "https://www.github.com/rbeauchamp/arda"
                , "http://github.com/rbeauchamp/arda/"
                , "github.com/rbeauchamp/arda.git"
                , "git@github.com:rbeauchamp/arda.git"
                , "ssh://git@github.com/rbeauchamp/arda.git"
                , "ssh://git@github.com:22/rbeauchamp/arda.git"
                , "git+https://github.com/rbeauchamp/arda.git"
                , "https://github.com/rbeauchamp/arda/tree/main"
                , "/arda"
                , "./arda"
                , "rbeauchamp/arda\x00" ] →
            ∀ (p : CampaignOutcomeProposal) (out : OutcomeKind),
              p.governance.targetProject = t → f p ≠ .admitted out⟩
        holds := validateCampaignOutcome_refuses_arda_url_and_git_suffix
        gloss :=
          { requires := "Any subject meeting validateCampaignOutcomeRecord refuses URL, SSH, RFC 3986 port, git+https, subpath, trailing-slash, .git, relative/absolute path, and control-character spellings of rbeauchamp/arda fail-closed."
            rulesOut := "Bypassing self-improvement exclusion with non-canonical repository URLs, suffixes, paths, or control characters."
            allows := "Refusing with invalidTargetProject or another holding OutcomeRefusal."
            freedom := "Fixes fail-closed rejection of non-canonical self-target spellings." }
        settled := .unsettled } ]

def validateCleanRoomExplained : Explanation validateCleanRoomRecord where
  shape :=
    { requires := "validateCleanRoom is a total pure function from StagedManifest to CheckVerdict CleanRoomError."
      rulesOut := "Subjects with side effects, partiality, or another signature."
      allows := "Any total pure function of type StagedManifest -> CheckVerdict CleanRoomError."
      freedom := "Fixes only the pure function signature." }
  dom := []
  props :=
    [ { requires := "For every manifest m, decides_valid_clean_room requires f m = CheckVerdict.admitted iff ValidCleanRoomManifest m: expectedFrozenArtifacts is non-empty; both expectedFrozenArtifacts and stagedArtifacts have duplicate-free safe canonical relative paths (splitting on '/' yields a non-empty list where every segment is non-empty, neither '.' nor '..', has no leading or trailing ASCII whitespace, and contains only printable ASCII 32..126 excluding '/', ':', and '\\'), canonical lowercase 64-hex SHA-256 digests, and stage-permitted ArtifactKinds (zero investigatorScratch anywhere, zero rawHoldoutPayload in publicHandoff, permitting priorRefereeVerdict for unedited prior-round referee verdicts) in exact 1:1 bijection with matching kind and SHA-256; zero staged artifacts contain machine-local path markers or secret-leak markers in content; narrativeDoc artifacts have zero prose exclamation framing (ignoring !=, ![, [!, closed Markdown inline backtick spans, and closed fenced code blocks while failing closed on prose bangs and unclosed spans/fences) and zero anti-anchoring markers; primaryEvidence artifacts have zero anti-anchoring markers; budgetCapMs > 0; computeLedger entries have non-blank unique runIds and non-blank evidenceRefs; itemizedDurationMs equals rawEvidenceTotalMs; and rawEvidenceTotalMs <= budgetCapMs."
        rulesOut := "Empty frozen manifests, unsafe or duplicate paths, invalid or tampered SHA-256 digests, smuggled unmanifested or scratch artifacts, raw holdout payloads in public handoffs, omitted frozen artifacts, machine-local path leaks, secret-leak markers, prose exclamation framing outside closed Markdown code spans/fences, embedded anti-anchoring framing in narrative or primary evidence, zero compute caps, blank or duplicate run IDs, unlinked compute entries, unitemized compute-ledger gaps, and budget overruns."
        allows := "Any total validator admitting every clean-room staged manifest (including unedited priorRefereeVerdict files free of path/secret leaks and Markdown code spans containing '!') and refusing every violation."
        freedom := "Fixes acceptance uniquely on every StagedManifest." }
    , { requires := "For every manifest m and refused verdict (primary, extras), refusal_sound requires CleanRoomRefusal m primary and CleanRoomRefusal m r for every r in extras."
        rulesOut := "Fabricating a CleanRoomError whose defect does not hold of m."
        allows := "Returning any non-empty list of holding CleanRoomRefusal diagnostics when multiple defects hold simultaneously."
        freedom := "Choice of primary and extra CleanRoomError diagnostics among holding defects on invalid manifests (ValidateCleanRoomFreedom)." } ]
  vocab :=
    [ { requires := "ValidCleanRoomManifest holds iff 1:1 frozen-artifact bijection, SHA-256 integrity, safe relative paths, stage-scoped artifact kinds, local-path, secret-leak, and anti-anchoring/exclamation hygiene, and evidence-linked compute-ledger reconciliation and budget bounds all hold of m."
        rulesOut := "Incomplete, unmanifested, tampered, contaminated, anchoring, unreconciled, or over-budget clean-room packets."
        allows := "Every clean-room manifest satisfying all staging and compute invariants."
        freedom := "Predicate defining exact clean-room manifest admissibility." }
    , { requires := "CleanRoomRefusal holds of (m, err) iff err is one of the twenty-one closed CleanRoomRefusal cases mapping to the nine CleanRoomError constructors (including nine HygieneViolation cases) and its exact defect holds of m."
        rulesOut := "Unfounded clean-room refusal reasons."
        allows := "Any holding CleanRoomError on an invalid manifest."
        freedom := "Predicate defining grounded clean-room refusal diagnostics." } ]
  restatement := .unconfirmed
  consequences :=
    [ { consequence := ⟨"refuses machine-local path leaks in staged artifact content", .entailment,
          fun f => ∀ (m : StagedManifest) (a : StagedArtifact) (mk : String),
            a ∈ m.stagedArtifacts → mk ∈ localPathMarkers →
            ContainsMarker mk a.content → f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_local_path_leak
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest whose staged artifact content contains a machine-local path marker."
            rulesOut := "Leaking machine-local filesystem paths into staged referee packets."
            allows := "Refusing with hygieneViolation (localPathLeak ...) or another holding CleanRoomRefusal."
            freedom := "Fixes public-custody local-path refusal." }
        settled := .unsettled }
    , { consequence := ⟨"refuses embedded anti-anchoring framing in narrative or primary evidence", .entailment,
          fun f => ∀ (m : StagedManifest) (a : StagedArtifact) (mk : String),
            a ∈ m.stagedArtifacts →
            (a.kind = .narrativeDoc ∨ a.kind = .primaryEvidence) →
            mk ∈ antiAnchoringMarkers →
            ContainsMarker mk a.content → f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_anti_anchoring
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest whose narrativeDoc or primaryEvidence artifact contains a closed anti-anchoring marker."
            rulesOut := "Embedding hype framing, self-assessed confidence scores, unexecuted projections, or persuasive acceptance framing inside staged artifacts."
            allows := "Refusing with hygieneViolation (embeddedAntiAnchoring ...) or another holding CleanRoomRefusal."
            freedom := "Fixes embedded anti-anchoring refusal." }
        settled := .unsettled }
    , { consequence := ⟨"refuses exclamation framing in narrative documents", .entailment,
          fun f => ∀ (m : StagedManifest) (a : StagedArtifact),
            a ∈ m.stagedArtifacts → a.kind = .narrativeDoc →
            HasExclamationFraming a.content = true → f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_exclamation_framing
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest whose narrativeDoc contains exclamation framing (excluding !=, ![, and [!)."
            rulesOut := "Persuasive exclamation framing in referee-facing narratives while preserving inequality, image, and alert syntax."
            allows := "Refusing with hygieneViolation (exclamationFraming ...) or another holding CleanRoomRefusal."
            freedom := "Fixes narrative exclamation framing refusal." }
        settled := .unsettled }
    , { consequence := ⟨"refuses missing frozen artifact in staged manifest", .entailment,
          fun f => ∀ (m : StagedManifest) (x : FrozenArtifactEntry),
            x ∈ m.expectedFrozenArtifacts → x.path ∉ m.stagedArtifacts.map StagedArtifact.path →
            f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_missing_frozen_artifact
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest where an expected frozen artifact is absent from stagedArtifacts."
            rulesOut := "Omitting locked artifacts during clean-room staging."
            allows := "Refusing with hygieneViolation (missingFrozenArtifact ...) or another holding CleanRoomRefusal."
            freedom := "Fixes forward frozen-artifact completeness." }
        settled := .unsettled }
    , { consequence := ⟨"refuses unmanifested staged artifact", .entailment,
          fun f => ∀ (m : StagedManifest) (a : StagedArtifact),
            a ∈ m.stagedArtifacts → a.path ∉ m.expectedFrozenArtifacts.map FrozenArtifactEntry.path →
            f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_unmanifested_staged_artifact
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest containing a staged artifact not declared in expectedFrozenArtifacts."
            rulesOut := "Smuggling unmanifested files into clean-room staging."
            allows := "Refusing with hygieneViolation (unmanifestedStagedArtifact ...) or another holding CleanRoomRefusal."
            freedom := "Fixes reverse 1:1 manifest bijection." }
        settled := .unsettled }
    , { consequence := ⟨"refuses staged artifact SHA-256 or kind mismatch", .entailment,
          fun f => ∀ (m : StagedManifest) (x : FrozenArtifactEntry) (a : StagedArtifact),
            x ∈ m.expectedFrozenArtifacts → a ∈ m.stagedArtifacts → x.path = a.path →
            (a.kind ≠ x.kind ∨ a.contentSha256 ≠ x.expectedSha256) → f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_artifact_integrity_mismatch
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest where a staged artifact's kind or SHA-256 disagrees with its frozen manifest entry."
            rulesOut := "Post-freeze tampering or kind-reclassification during staging."
            allows := "Refusing with hygieneViolation (artifactIntegrityMismatch ...) or another holding CleanRoomRefusal."
            freedom := "Fixes exact manifest-to-staged integrity matching." }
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
        settled := .unsettled }
    , { consequence := ⟨"refuses non-canonical or unsafe artifact path", .entailment,
          fun f => ∀ (m : StagedManifest) (x : FrozenArtifactEntry),
            x ∈ m.expectedFrozenArtifacts → ¬ SafeRelativePath x.path → f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_unsafe_path
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses any manifest whose expectedFrozenArtifacts contain a path failing SafeRelativePath."
            rulesOut := "Admitting aliased, directory, traversal, whitespace-padded, control/BiDi, colon, or backslash paths."
            allows := "Refusing with hygieneViolation (unsafeArtifactPath ...) or another holding CleanRoomRefusal."
            freedom := "Fixes universal closed canonical relative-path enforcement." }
        settled := .unsettled }
    , { consequence := ⟨"refuses path aliasing, directory, whitespace, control/BiDi, colon, and backslash bypasses", .entailment,
          fun f => ∀ (path : String),
            path ∈ [ " /etc/passwd"
                   , "remit.md\x00evil"
                   , "remit.md\n"
                   , "D:/secret.txt"
                   , "./remit.md"
                   , "a/./remit.md"
                   , "a//remit.md"
                   , "."
                   , ".."
                   , "dir/"
                   , "a/ b"
                   , "a\\b"
                   , "remit\u0085.md"
                   , "remit\u202e.md" ] →
            ∀ (m : StagedManifest) (x : FrozenArtifactEntry),
              x ∈ m.expectedFrozenArtifacts → x.path = path → f m ≠ .admitted⟩
        holds := validateCleanRoom_refuses_unsafe_path_bypasses
        gloss :=
          { requires := "Any subject meeting validateCleanRoomRecord refuses manifests carrying leading-space absolute paths, control bytes, drive-letter colon paths, './', '/./', '//', '.', '..', trailing-slash directory paths, segment whitespace, backslashes, or non-ASCII C1/BiDi characters."
            rulesOut := "Bypassing 1:1 freeze-manifest bijection or relative-path hygiene with POSIX path aliases, directories, control/BiDi bytes, colons, or backslashes."
            allows := "Refusing with hygieneViolation (unsafeArtifactPath ...) or another holding CleanRoomRefusal."
            freedom := "Fixes strict canonical segment SafeRelativePath enforcement." }
        settled := .unsettled } ]

end ArdaSpecification.Explanations
