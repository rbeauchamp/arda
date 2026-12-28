module

public import LeanIntent.Record
public import Arda.Types

@[expose] public section

namespace ArdaSpecification.Records

open LeanIntent
open Arda

abbrev ValidateSeedsFn : Type := SeedLedger → CheckVerdict SeedError

abbrev ValidatePriorArtFn : Type := PriorArtAudit → CheckVerdict PriorArtError

abbrev ValidateCampaignOutcomeFn : Type :=
  CampaignOutcomeProposal → AdmissionResult OutcomeError OutcomeKind

abbrev ValidateCleanRoomFn : Type := StagedManifest → CheckVerdict CleanRoomError

def HasNonWhitespace (s : String) : Prop :=
  ∃ c ∈ s.toList, c.isWhitespace = false ∧ 32 ≤ c.toNat ∧ c.toNat ≠ 127

def IsLowerHexChar (c : Char) : Prop :=
  ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f')

def IsSha256Hex (s : String) : Prop :=
  s.toList.length = 64 ∧ ∀ c ∈ s.toList, IsLowerHexChar c

def dropLeadingWs : List Char → List Char
  | c :: rest => if c.isWhitespace then dropLeadingWs rest else c :: rest
  | [] => []

def normLowerChars (s : String) : List Char :=
  (dropLeadingWs (dropLeadingWs s.toList).reverse).reverse.map Char.toLower

def IsArdaTarget (s : String) : Prop :=
  normLowerChars s = "arda".toList ∨ normLowerChars s = "rbeauchamp/arda".toList

def priorArtRank : PriorArtState → Nat
  | .unread => 0
  | .abstractOnly => 1
  | .readVerified => 2

def localPathMarkers : List String :=
  [ "/Users/", "/home/", "file:///", ":\\Users\\" ]

def antiAnchoringMarkers : List String :=
  [ "self-assessed confidence"
  , "confidence score"
  , "unexecuted ranking"
  , "strongly recommend accept"
  , "we recommend accepting"
  , "clearly deserves acceptance"
  , "guaranteed breakthrough" ]

def ContainsMarker (marker text : String) : Prop :=
  marker.toList.map Char.toLower <:+: text.toList.map Char.toLower

def itemizedDurationMs : List ComputeEntry → Nat
  | [] => 0
  | e :: rest => e.durationMs + itemizedDurationMs rest

def ValidSeedLedger (ledger : SeedLedger) : Prop :=
  ledger.entries ≠ [] ∧
  (∀ e ∈ ledger.entries, HasNonWhitespace e.origin) ∧
  (ledger.entries.map (·.seed)).Nodup ∧
  (∀ e ∈ ledger.entries, e.seed ∉ ledger.retiredHoldoutSeeds)

inductive SeedRefusal (ledger : SeedLedger) : SeedError → Prop where
  | emptySeedLedger :
      ledger.entries = [] →
      SeedRefusal ledger .emptySeedLedger
  | blankSeedOrigin {e} :
      e ∈ ledger.entries →
      ¬ HasNonWhitespace e.origin →
      SeedRefusal ledger (.blankSeedOrigin e.seed)
  | duplicateSeed {i j} (hi : i < ledger.entries.length) (hj : j < ledger.entries.length) :
      i ≠ j →
      ledger.entries[i].seed = ledger.entries[j].seed →
      ledger.entries[i].seedNamespace = ledger.entries[j].seedNamespace →
      SeedRefusal ledger (.duplicateSeed ledger.entries[i].seed)
  | crossNamespaceCollision {i j} (hi : i < ledger.entries.length) (hj : j < ledger.entries.length) :
      i ≠ j →
      ledger.entries[i].seed = ledger.entries[j].seed →
      ledger.entries[i].seedNamespace ≠ ledger.entries[j].seedNamespace →
      SeedRefusal ledger (.crossNamespaceCollision ledger.entries[i].seed)
  | retiredHoldoutReuse {e} :
      e ∈ ledger.entries →
      e.seed ∈ ledger.retiredHoldoutSeeds →
      SeedRefusal ledger (.retiredHoldoutReuse e.seed)

def validateSeedsRecord : IntentRecord ValidateSeedsFn where
  shape := .function _ _
  dom := []
  props :=
    [ ⟨"decides_valid_seeds", fun f => ∀ ledger, f ledger = .admitted ↔ ValidSeedLedger ledger⟩
    , ⟨"refusal_sound", fun f => ∀ ledger primary extras,
        f ledger = .refused primary extras →
          SeedRefusal ledger primary ∧ ∀ r ∈ extras, SeedRefusal ledger r⟩ ]
  vocab :=
    [ ⟨"ValidSeedLedger", SeedLedger, ValidSeedLedger⟩
    , ⟨"SeedRefusal", SeedLedger × SeedError, fun p => SeedRefusal p.1 p.2⟩ ]

def ValidPriorArtAudit (audit : PriorArtAudit) : Prop :=
  (∀ r ∈ audit.records, HasNonWhitespace r.sourceId) ∧
  (audit.records.map (·.sourceId)).Nodup ∧
  (∀ r ∈ audit.records, HasNonWhitespace r.revisionPin) ∧
  (∀ r ∈ audit.records, r.state = .readVerified →
    (∃ h, r.provenanceSha256 = some h ∧ IsSha256Hex h) ∧
    (∃ span, r.inspectedSpan = some span ∧ HasNonWhitespace span)) ∧
  (∀ r ∈ audit.records, r.state ≠ .readVerified →
    r.provenanceSha256 = none ∧ r.inspectedSpan = none) ∧
  (∀ prev ∈ audit.previousRecords,
    ∃ curr ∈ audit.records,
      curr.sourceId = prev.sourceId ∧
      curr.revisionPin = prev.revisionPin ∧
      priorArtRank prev.state ≤ priorArtRank curr.state ∧
      (prev.state = .readVerified →
        curr.provenanceSha256 = prev.provenanceSha256 ∧
        curr.inspectedSpan = prev.inspectedSpan)) ∧
  (∀ refId ∈ audit.referencedSourceIds, refId ∈ audit.records.map (·.sourceId)) ∧
  (audit.requiresZeroUnreadPredating = true →
    ∀ r ∈ audit.records, r.predatesClaim = true → r.state = .readVerified)

inductive PriorArtRefusal (audit : PriorArtAudit) : PriorArtError → Prop where
  | blankSourceId {r} :
      r ∈ audit.records →
      ¬ HasNonWhitespace r.sourceId →
      PriorArtRefusal audit .blankSourceId
  | duplicateSourceId {sid} :
      (audit.records.map (·.sourceId)).count sid ≥ 2 →
      PriorArtRefusal audit (.duplicateSourceId sid)
  | blankRevisionPin {r} :
      r ∈ audit.records →
      ¬ HasNonWhitespace r.revisionPin →
      PriorArtRefusal audit (.blankRevisionPin r.sourceId)
  | missingProvenance {r} :
      r ∈ audit.records →
      r.state = .readVerified →
      (r.provenanceSha256 = none ∨ r.inspectedSpan = none) →
      PriorArtRefusal audit (.missingProvenance r.sourceId)
  | invalidSha256 {r h} :
      r ∈ audit.records →
      r.state = .readVerified →
      r.provenanceSha256 = some h →
      ¬ IsSha256Hex h →
      PriorArtRefusal audit (.invalidSha256 r.sourceId)
  | blankInspectedSpan {r span} :
      r ∈ audit.records →
      r.state = .readVerified →
      r.inspectedSpan = some span →
      ¬ HasNonWhitespace span →
      PriorArtRefusal audit (.blankInspectedSpan r.sourceId)
  | unexpectedProvenance {r} :
      r ∈ audit.records →
      r.state ≠ .readVerified →
      (r.provenanceSha256 ≠ none ∨ r.inspectedSpan ≠ none) →
      PriorArtRefusal audit (.unexpectedProvenance r.sourceId)
  | missingPreviousSource {prev} :
      prev ∈ audit.previousRecords →
      prev.sourceId ∉ audit.records.map (·.sourceId) →
      PriorArtRefusal audit (.missingPreviousSource prev.sourceId)
  | revisionPinChanged {prev curr} :
      prev ∈ audit.previousRecords →
      curr ∈ audit.records →
      curr.sourceId = prev.sourceId →
      curr.revisionPin ≠ prev.revisionPin →
      PriorArtRefusal audit (.revisionPinChanged prev.sourceId)
  | priorArtDowngrade {prev curr} :
      prev ∈ audit.previousRecords →
      curr ∈ audit.records →
      curr.sourceId = prev.sourceId →
      priorArtRank curr.state < priorArtRank prev.state →
      PriorArtRefusal audit (.priorArtDowngrade prev.sourceId)
  | provenanceChanged {prev curr} :
      prev ∈ audit.previousRecords →
      curr ∈ audit.records →
      curr.sourceId = prev.sourceId →
      prev.state = .readVerified →
      (curr.provenanceSha256 ≠ prev.provenanceSha256 ∨ curr.inspectedSpan ≠ prev.inspectedSpan) →
      PriorArtRefusal audit (.provenanceChanged prev.sourceId)
  | unknownPriorArtReference {refId} :
      refId ∈ audit.referencedSourceIds →
      refId ∉ audit.records.map (·.sourceId) →
      PriorArtRefusal audit (.unknownPriorArtReference refId)
  | unreadPredatingSource {r} :
      audit.requiresZeroUnreadPredating = true →
      r ∈ audit.records →
      r.predatesClaim = true →
      r.state ≠ .readVerified →
      PriorArtRefusal audit (.unreadPredatingSource r.sourceId)

def validatePriorArtRecord : IntentRecord ValidatePriorArtFn where
  shape := .function _ _
  dom := []
  props :=
    [ ⟨"decides_valid_prior_art", fun f => ∀ audit, f audit = .admitted ↔ ValidPriorArtAudit audit⟩
    , ⟨"refusal_sound", fun f => ∀ audit primary extras,
        f audit = .refused primary extras →
          PriorArtRefusal audit primary ∧ ∀ r ∈ extras, PriorArtRefusal audit r⟩ ]
  vocab :=
    [ ⟨"ValidPriorArtAudit", PriorArtAudit, ValidPriorArtAudit⟩
    , ⟨"PriorArtRefusal", PriorArtAudit × PriorArtError, fun p => PriorArtRefusal p.1 p.2⟩ ]

def requiredMinReferees : OutcomeKind → Nat
  | .verifiedDiscoveryCandidate => 2
  | .provedObstructionOrNegativeLesson => 1
  | .verifiedPriorArtBaseline => 1

def ForbiddenStatusFor : OutcomeKind → EpistemicStatus → Prop
  | .verifiedDiscoveryCandidate, s => s = .conjectured ∨ s = .falsified ∨ s = .unresolved
  | .provedObstructionOrNegativeLesson, s => s = .conjectured ∨ s = .unresolved
  | .verifiedPriorArtBaseline, s => s = .conjectured ∨ s = .falsified ∨ s = .unresolved

def QualifyingStatusFor : OutcomeKind → EpistemicStatus → Prop
  | .verifiedDiscoveryCandidate, s => s = .observed ∨ s = .formallyArgued ∨ s = .machineChecked
  | .provedObstructionOrNegativeLesson, s => s = .formallyArgued ∨ s = .machineChecked ∨ s = .falsified
  | .verifiedPriorArtBaseline, s => s = .observed ∨ s = .formallyArgued ∨ s = .machineChecked

def finalPacketReviews (p : CampaignOutcomeProposal) : List BlindReviewRecord :=
  p.governance.reviews.filter fun r => r.packetId == p.governance.finalPacketId

def ValidDiscoveryConfirmation (p : CampaignOutcomeProposal) : Prop :=
  match p.confirmation.confirmationMode with
  | .empiricalHoldout => p.confirmation.holdoutState = .spentPassed
  | .deductiveProof =>
      p.confirmation.hasIndependentMachineCheckedProof = true ∧
      .machineChecked ∈ p.claim.epistemicStatuses
  | .dual =>
      p.confirmation.holdoutState = .spentPassed ∧
      p.confirmation.hasIndependentMachineCheckedProof = true ∧
      .machineChecked ∈ p.claim.epistemicStatuses

def ValidCampaignOutcome (p : CampaignOutcomeProposal) : Prop :=
  HasNonWhitespace p.governance.targetProject ∧
  ¬ IsArdaTarget p.governance.targetProject ∧
  p.governance.campaignState = .active ∧
  (∀ a ∈ p.governance.actors, HasNonWhitespace a.actorId) ∧
  (∃ a ∈ p.governance.actors, a.role = .authOrResolver) ∧
  (∃ a ∈ p.governance.actors, a.role = .investigator) ∧
  (∀ a₁ ∈ p.governance.actors, ∀ a₂ ∈ p.governance.actors,
    a₁.actorId = a₂.actorId → a₁.role = a₂.role) ∧
  HasNonWhitespace p.governance.finalPacketId ∧
  (∀ r ∈ p.governance.reviews, HasNonWhitespace r.packetId ∧ HasNonWhitespace r.refereeId) ∧
  (∀ r ∈ p.governance.reviews, ⟨r.refereeId, .blindReferee⟩ ∈ p.governance.actors) ∧
  (p.governance.reviews.map fun r => (r.packetId, r.refereeId)).Nodup ∧
  (∀ r ∈ p.governance.reviews, r.verdict ≠ .disqualifyingRejection) ∧
  (∀ r ∈ p.governance.reviews, r.packetId = p.governance.finalPacketId → r.verdict = .accepted) ∧
  (finalPacketReviews p).length ≥ requiredMinReferees p.claim.proposedOutcome ∧
  p.claim.epistemicStatuses ≠ [] ∧
  (∀ s ∈ p.claim.epistemicStatuses, ¬ ForbiddenStatusFor p.claim.proposedOutcome s) ∧
  (∃ s ∈ p.claim.epistemicStatuses, QualifyingStatusFor p.claim.proposedOutcome s) ∧
  p.grounding.missingSiblingCausalDiagnosisCount = 0 ∧
  p.claim.hasReproductionSpec = true ∧
  (p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
    p.claim.noveltyClass = .structuralNovelty ∧
    p.claim.hypothesisFrozen = true ∧
    p.grounding.unreadPredatingPriorArtCount = 0 ∧
    (p.confirmation.isComparative = true → p.confirmation.hasFairRivalSteelman = true) ∧
    p.confirmation.holdoutState ≠ .spentFailed ∧
    ValidDiscoveryConfirmation p) ∧
  (p.claim.proposedOutcome = .provedObstructionOrNegativeLesson →
    p.grounding.hasVerbatimCausalDiagnosis = true) ∧
  (p.claim.proposedOutcome = .verifiedPriorArtBaseline →
    p.claim.noveltyClass = .priorArtAdaptation ∧ p.grounding.readVerifiedPriorArtCount ≥ 1)

inductive OutcomeRefusal (p : CampaignOutcomeProposal) : OutcomeError → Prop where
  | blankTargetProject :
      ¬ HasNonWhitespace p.governance.targetProject →
      OutcomeRefusal p (.governance .blankTargetProject)
  | targetSelfImprovement :
      IsArdaTarget p.governance.targetProject →
      OutcomeRefusal p (.governance .targetSelfImprovement)
  | campaignNotActive :
      p.governance.campaignState ≠ .active →
      OutcomeRefusal p (.governance (.campaignNotActive p.governance.campaignState))
  | blankActorId {a} :
      a ∈ p.governance.actors →
      ¬ HasNonWhitespace a.actorId →
      OutcomeRefusal p (.governance .blankActorId)
  | missingRequiredActorRole {role} :
      (role = .authOrResolver ∨ role = .investigator) →
      (∀ a ∈ p.governance.actors, a.role ≠ role) →
      OutcomeRefusal p (.governance (.missingRequiredActorRole role))
  | roleOverlap {a₁ a₂} :
      a₁ ∈ p.governance.actors →
      a₂ ∈ p.governance.actors →
      a₁.actorId = a₂.actorId →
      a₁.role ≠ a₂.role →
      OutcomeRefusal p (.governance (.roleOverlap a₁.actorId))
  | blankFinalPacketId :
      ¬ HasNonWhitespace p.governance.finalPacketId →
      OutcomeRefusal p (.governance .blankFinalPacketId)
  | blankReviewField {r} :
      r ∈ p.governance.reviews →
      (¬ HasNonWhitespace r.packetId ∨ ¬ HasNonWhitespace r.refereeId) →
      OutcomeRefusal p (.governance .blankReviewField)
  | unassignedReferee {r} :
      r ∈ p.governance.reviews →
      ⟨r.refereeId, .blindReferee⟩ ∉ p.governance.actors →
      OutcomeRefusal p (.governance (.unassignedReferee r.refereeId))
  | duplicateRefereeOnPacket {pkt refId} :
      (p.governance.reviews.map fun r => (r.packetId, r.refereeId)).count (pkt, refId) ≥ 2 →
      OutcomeRefusal p (.governance (.duplicateRefereeOnPacket pkt refId))
  | disqualifyingVerdictPresent {r} :
      r ∈ p.governance.reviews →
      r.verdict = .disqualifyingRejection →
      OutcomeRefusal p (.governance (.disqualifyingVerdictPresent r.packetId r.refereeId))
  | unsettledRepairableDefect {r} :
      r ∈ p.governance.reviews →
      r.packetId = p.governance.finalPacketId →
      r.verdict = .repairableDefect →
      OutcomeRefusal p (.governance (.unsettledRepairableDefect r.packetId r.refereeId))
  | insufficientAcceptedReferees :
      (finalPacketReviews p).length < requiredMinReferees p.claim.proposedOutcome →
      OutcomeRefusal p (.governance (.insufficientAcceptedReferees
        (requiredMinReferees p.claim.proposedOutcome) (finalPacketReviews p).length))
  | emptyEpistemicStatus :
      p.claim.epistemicStatuses = [] →
      OutcomeRefusal p (.claim .emptyEpistemicStatus)
  | invalidEpistemicStatus {s} :
      s ∈ p.claim.epistemicStatuses →
      ForbiddenStatusFor p.claim.proposedOutcome s →
      OutcomeRefusal p (.claim (.invalidEpistemicStatus s))
  | missingQualifyingEpistemicStatus :
      (∀ s ∈ p.claim.epistemicStatuses, ¬ QualifyingStatusFor p.claim.proposedOutcome s) →
      OutcomeRefusal p (.claim .missingQualifyingEpistemicStatus)
  | invalidNoveltyForOutcome :
      ((p.claim.proposedOutcome = .verifiedDiscoveryCandidate ∧
          p.claim.noveltyClass ≠ .structuralNovelty) ∨
        (p.claim.proposedOutcome = .verifiedPriorArtBaseline ∧
          p.claim.noveltyClass ≠ .priorArtAdaptation)) →
      OutcomeRefusal p (.claim (.invalidNoveltyForOutcome p.claim.noveltyClass p.claim.proposedOutcome))
  | missingFrozenHypothesis :
      p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
      p.claim.hypothesisFrozen = false →
      OutcomeRefusal p (.claim .missingFrozenHypothesis)
  | failedHoldoutForDiscovery :
      p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
      p.confirmation.holdoutState = .spentFailed →
      OutcomeRefusal p (.claim .failedHoldoutForDiscovery)
  | missingConfirmatoryVerification :
      p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
      ¬ ValidDiscoveryConfirmation p →
      OutcomeRefusal p (.claim (.missingConfirmatoryVerification p.confirmation.confirmationMode))
  | missingRivalSteelman :
      p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
      p.confirmation.isComparative = true →
      p.confirmation.hasFairRivalSteelman = false →
      OutcomeRefusal p (.claim .missingRivalSteelman)
  | unreadPredatingSourcesRemain :
      p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
      p.grounding.unreadPredatingPriorArtCount > 0 →
      OutcomeRefusal p (.claim (.unreadPredatingSourcesRemain p.grounding.unreadPredatingPriorArtCount))
  | missingPriorArtGrounding :
      p.claim.proposedOutcome = .verifiedPriorArtBaseline →
      p.grounding.readVerifiedPriorArtCount = 0 →
      OutcomeRefusal p (.claim .missingPriorArtGrounding)
  | missingCausalDiagnosis :
      p.claim.proposedOutcome = .provedObstructionOrNegativeLesson →
      p.grounding.hasVerbatimCausalDiagnosis = false →
      OutcomeRefusal p (.claim .missingCausalDiagnosis)
  | missingSiblingCausalDiagnosis :
      p.grounding.missingSiblingCausalDiagnosisCount > 0 →
      OutcomeRefusal p (.claim (.missingSiblingCausalDiagnosis p.grounding.missingSiblingCausalDiagnosisCount))
  | missingReproductionSpec :
      p.claim.hasReproductionSpec = false →
      OutcomeRefusal p (.claim .missingReproductionSpec)

def validateCampaignOutcomeRecord : IntentRecord ValidateCampaignOutcomeFn where
  shape := .function _ _
  dom := []
  props :=
    [ ⟨"decides_valid_outcome", fun f => ∀ p out,
        f p = .admitted out ↔ ValidCampaignOutcome p ∧ out = p.claim.proposedOutcome⟩
    , ⟨"refusal_sound", fun f => ∀ p primary extras,
        f p = .refused primary extras →
          OutcomeRefusal p primary ∧ ∀ r ∈ extras, OutcomeRefusal p r⟩ ]
  vocab :=
    [ ⟨"ValidCampaignOutcome", CampaignOutcomeProposal, ValidCampaignOutcome⟩
    , ⟨"OutcomeRefusal", CampaignOutcomeProposal × OutcomeError, fun x => OutcomeRefusal x.1 x.2⟩ ]

def ValidCleanRoomManifest (m : StagedManifest) : Prop :=
  m.expectedFrozenArtifacts ≠ [] ∧
  (∀ p ∈ m.expectedFrozenArtifacts, HasNonWhitespace p) ∧
  m.expectedFrozenArtifacts.Nodup ∧
  (∀ a ∈ m.stagedArtifacts, HasNonWhitespace a.path) ∧
  (m.stagedArtifacts.map (·.path)).Nodup ∧
  (∀ p ∈ m.expectedFrozenArtifacts, p ∈ m.stagedArtifacts.map (·.path)) ∧
  (∀ a ∈ m.stagedArtifacts, ∀ mk ∈ localPathMarkers,
    ¬ ContainsMarker mk a.path ∧ ¬ ContainsMarker mk a.content) ∧
  (∀ a ∈ m.stagedArtifacts, ∀ mk ∈ antiAnchoringMarkers,
    ¬ ContainsMarker mk a.content) ∧
  m.computeLedger.budgetCapMs > 0 ∧
  (∀ e ∈ m.computeLedger.entries, HasNonWhitespace e.runId) ∧
  (m.computeLedger.entries.map (·.runId)).Nodup ∧
  itemizedDurationMs m.computeLedger.entries = m.computeLedger.rawEvidenceTotalMs ∧
  m.computeLedger.rawEvidenceTotalMs ≤ m.computeLedger.budgetCapMs

inductive CleanRoomRefusal (m : StagedManifest) : CleanRoomError → Prop where
  | emptyExpectedFrozenArtifacts :
      m.expectedFrozenArtifacts = [] →
      CleanRoomRefusal m .emptyExpectedFrozenArtifacts
  | blankExpectedArtifactPath {p} :
      p ∈ m.expectedFrozenArtifacts →
      ¬ HasNonWhitespace p →
      CleanRoomRefusal m .blankArtifactPath
  | blankStagedArtifactPath {a} :
      a ∈ m.stagedArtifacts →
      ¬ HasNonWhitespace a.path →
      CleanRoomRefusal m .blankArtifactPath
  | duplicateExpectedArtifactPath {p} :
      m.expectedFrozenArtifacts.count p ≥ 2 →
      CleanRoomRefusal m (.duplicateArtifactPath p)
  | duplicateStagedArtifactPath {p} :
      (m.stagedArtifacts.map (·.path)).count p ≥ 2 →
      CleanRoomRefusal m (.duplicateArtifactPath p)
  | missingFrozenArtifact {p} :
      p ∈ m.expectedFrozenArtifacts →
      p ∉ m.stagedArtifacts.map (·.path) →
      CleanRoomRefusal m (.hygieneViolation (.missingFrozenArtifact p))
  | localPathLeak {a mk} :
      a ∈ m.stagedArtifacts →
      mk ∈ localPathMarkers →
      (ContainsMarker mk a.path ∨ ContainsMarker mk a.content) →
      CleanRoomRefusal m (.hygieneViolation (.localPathLeak a.path mk))
  | embeddedAntiAnchoring {a mk} :
      a ∈ m.stagedArtifacts →
      mk ∈ antiAnchoringMarkers →
      ContainsMarker mk a.content →
      CleanRoomRefusal m (.hygieneViolation (.embeddedAntiAnchoring a.path mk))
  | zeroBudgetCap :
      m.computeLedger.budgetCapMs = 0 →
      CleanRoomRefusal m .zeroBudgetCap
  | blankComputeRunId {e} :
      e ∈ m.computeLedger.entries →
      ¬ HasNonWhitespace e.runId →
      CleanRoomRefusal m .blankComputeRunId
  | duplicateComputeRunId {rid} :
      (m.computeLedger.entries.map (·.runId)).count rid ≥ 2 →
      CleanRoomRefusal m (.duplicateComputeRunId rid)
  | computeLedgerMismatch :
      itemizedDurationMs m.computeLedger.entries ≠ m.computeLedger.rawEvidenceTotalMs →
      CleanRoomRefusal m (.computeLedgerMismatch
        (itemizedDurationMs m.computeLedger.entries) m.computeLedger.rawEvidenceTotalMs)
  | computeBudgetExceeded :
      m.computeLedger.rawEvidenceTotalMs > m.computeLedger.budgetCapMs →
      CleanRoomRefusal m (.computeBudgetExceeded
        m.computeLedger.rawEvidenceTotalMs m.computeLedger.budgetCapMs)

def validateCleanRoomRecord : IntentRecord ValidateCleanRoomFn where
  shape := .function _ _
  dom := []
  props :=
    [ ⟨"decides_valid_clean_room", fun f => ∀ m, f m = .admitted ↔ ValidCleanRoomManifest m⟩
    , ⟨"refusal_sound", fun f => ∀ m primary extras,
        f m = .refused primary extras →
          CleanRoomRefusal m primary ∧ ∀ r ∈ extras, CleanRoomRefusal m r⟩ ]
  vocab :=
    [ ⟨"ValidCleanRoomManifest", StagedManifest, ValidCleanRoomManifest⟩
    , ⟨"CleanRoomRefusal", StagedManifest × CleanRoomError, fun x => CleanRoomRefusal x.1 x.2⟩ ]

end ArdaSpecification.Records
