module

public import Arda.Types

@[expose] public section

namespace ArdaSpecification.Healthy

open Arda

def nonBlankText (s : String) : Prop :=
  ∃ c ∈ s.toList, c.isWhitespace = false ∧ 32 ≤ c.toNat ∧ c.toNat ≠ 127

def lowerHexDigit (c : Char) : Prop :=
  ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f')

def sha256Digest (s : String) : Prop :=
  s.toList.length = 64 ∧ ∀ c ∈ s.toList, lowerHexDigit c

def stripLeadingWs : List Char → List Char
  | c :: rest => if c.isWhitespace then stripLeadingWs rest else c :: rest
  | [] => []

def canonicalLowerChars (s : String) : List Char :=
  (stripLeadingWs (stripLeadingWs s.toList).reverse).reverse.map Char.toLower

def isSelfTargetArda (s : String) : Prop :=
  canonicalLowerChars s = "arda".toList ∨ canonicalLowerChars s = "rbeauchamp/arda".toList

def readingRank : PriorArtState → Nat
  | .unread => 0
  | .abstractOnly => 1
  | .readVerified => 2

def forbiddenLocalPathTokens : List String :=
  [ "/Users/", "/home/", "file:///", ":\\Users\\" ]

def forbiddenAnchoringTokens : List String :=
  [ "self-assessed confidence"
  , "confidence score"
  , "unexecuted ranking"
  , "strongly recommend accept"
  , "we recommend accepting"
  , "clearly deserves acceptance"
  , "guaranteed breakthrough" ]

def containsTokenCI (token text : String) : Prop :=
  token.toList.map Char.toLower <:+: text.toList.map Char.toLower

def sumDurationsMs : List ComputeEntry → Nat
  | [] => 0
  | e :: rest => e.durationMs + sumDurationsMs rest

def HealthySeedLedger (ledger : SeedLedger) : Prop :=
  ledger.entries ≠ [] ∧
  (∀ e ∈ ledger.entries, nonBlankText e.origin) ∧
  (ledger.entries.map (·.seed)).Nodup ∧
  (∀ e ∈ ledger.entries, e.seed ∉ ledger.retiredHoldoutSeeds)

def HealthyPriorArtAudit (audit : PriorArtAudit) : Prop :=
  (∀ r ∈ audit.records, nonBlankText r.sourceId) ∧
  (audit.records.map (·.sourceId)).Nodup ∧
  (∀ r ∈ audit.records, nonBlankText r.revisionPin) ∧
  (∀ r ∈ audit.records, r.state = .readVerified →
    (∃ h, r.provenanceSha256 = some h ∧ sha256Digest h) ∧
    (∃ span, r.inspectedSpan = some span ∧ nonBlankText span)) ∧
  (∀ r ∈ audit.records, r.state ≠ .readVerified →
    r.provenanceSha256 = none ∧ r.inspectedSpan = none) ∧
  (∀ prev ∈ audit.previousRecords,
    ∃ curr ∈ audit.records,
      curr.sourceId = prev.sourceId ∧
      curr.revisionPin = prev.revisionPin ∧
      readingRank prev.state ≤ readingRank curr.state ∧
      (prev.state = .readVerified →
        curr.provenanceSha256 = prev.provenanceSha256 ∧
        curr.inspectedSpan = prev.inspectedSpan)) ∧
  (∀ refId ∈ audit.referencedSourceIds, refId ∈ audit.records.map (·.sourceId)) ∧
  (audit.requiresZeroUnreadPredating = true →
    ∀ r ∈ audit.records, r.predatesClaim = true → r.state = .readVerified)

def minRefereesFor : OutcomeKind → Nat
  | .verifiedDiscoveryCandidate => 2
  | .provedObstructionOrNegativeLesson => 1
  | .verifiedPriorArtBaseline => 1

def disallowedStatusFor : OutcomeKind → EpistemicStatus → Prop
  | .verifiedDiscoveryCandidate, s => s = .conjectured ∨ s = .falsified ∨ s = .unresolved
  | .provedObstructionOrNegativeLesson, s => s = .conjectured ∨ s = .unresolved
  | .verifiedPriorArtBaseline, s => s = .conjectured ∨ s = .falsified ∨ s = .unresolved

def supportingStatusFor : OutcomeKind → EpistemicStatus → Prop
  | .verifiedDiscoveryCandidate, s => s = .observed ∨ s = .formallyArgued ∨ s = .machineChecked
  | .provedObstructionOrNegativeLesson, s => s = .formallyArgued ∨ s = .machineChecked ∨ s = .falsified
  | .verifiedPriorArtBaseline, s => s = .observed ∨ s = .formallyArgued ∨ s = .machineChecked

def HealthyCampaignOutcome (p : CampaignOutcomeProposal) : Prop :=
  nonBlankText p.governance.targetProject ∧
  ¬ isSelfTargetArda p.governance.targetProject ∧
  p.governance.campaignState = .active ∧
  (∀ a ∈ p.governance.actors, nonBlankText a.actorId) ∧
  (∃ a ∈ p.governance.actors, a.role = .authOrResolver) ∧
  (∃ a ∈ p.governance.actors, a.role = .investigator) ∧
  (∀ a₁ ∈ p.governance.actors, ∀ a₂ ∈ p.governance.actors,
    a₁.actorId = a₂.actorId → a₁.role = a₂.role) ∧
  nonBlankText p.governance.finalPacketId ∧
  (∀ r ∈ p.governance.reviews, nonBlankText r.packetId ∧ nonBlankText r.refereeId) ∧
  (∀ r ∈ p.governance.reviews, ⟨r.refereeId, .blindReferee⟩ ∈ p.governance.actors) ∧
  (p.governance.reviews.map fun r => (r.packetId, r.refereeId)).Nodup ∧
  (∀ r ∈ p.governance.reviews, r.verdict ≠ .disqualifyingRejection) ∧
  (∀ r ∈ p.governance.reviews, r.packetId = p.governance.finalPacketId → r.verdict = .accepted) ∧
  (p.governance.reviews.filter fun r => r.packetId == p.governance.finalPacketId).length ≥
    minRefereesFor p.claim.proposedOutcome ∧
  p.claim.epistemicStatuses ≠ [] ∧
  (∀ s ∈ p.claim.epistemicStatuses, ¬ disallowedStatusFor p.claim.proposedOutcome s) ∧
  (∃ s ∈ p.claim.epistemicStatuses, supportingStatusFor p.claim.proposedOutcome s) ∧
  p.grounding.missingSiblingCausalDiagnosisCount = 0 ∧
  p.claim.hasReproductionSpec = true ∧
  (p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
    p.claim.noveltyClass = .structuralNovelty ∧
    p.claim.hypothesisFrozen = true ∧
    p.grounding.unreadPredatingPriorArtCount = 0 ∧
    (p.confirmation.isComparative = true → p.confirmation.hasFairRivalSteelman = true) ∧
    p.confirmation.holdoutState ≠ .spentFailed ∧
    match p.confirmation.confirmationMode with
    | .empiricalHoldout => p.confirmation.holdoutState = .spentPassed
    | .deductiveProof =>
        p.confirmation.hasIndependentMachineCheckedProof = true ∧
        .machineChecked ∈ p.claim.epistemicStatuses
    | .dual =>
        p.confirmation.holdoutState = .spentPassed ∧
        p.confirmation.hasIndependentMachineCheckedProof = true ∧
        .machineChecked ∈ p.claim.epistemicStatuses) ∧
  (p.claim.proposedOutcome = .provedObstructionOrNegativeLesson →
    p.grounding.hasVerbatimCausalDiagnosis = true) ∧
  (p.claim.proposedOutcome = .verifiedPriorArtBaseline →
    p.claim.noveltyClass = .priorArtAdaptation ∧ p.grounding.readVerifiedPriorArtCount ≥ 1)

def HealthyCleanRoomManifest (m : StagedManifest) : Prop :=
  m.expectedFrozenArtifacts ≠ [] ∧
  (∀ p ∈ m.expectedFrozenArtifacts, nonBlankText p) ∧
  m.expectedFrozenArtifacts.Nodup ∧
  (∀ a ∈ m.stagedArtifacts, nonBlankText a.path) ∧
  (m.stagedArtifacts.map (·.path)).Nodup ∧
  (∀ p ∈ m.expectedFrozenArtifacts, p ∈ m.stagedArtifacts.map (·.path)) ∧
  (∀ a ∈ m.stagedArtifacts, ∀ tok ∈ forbiddenLocalPathTokens,
    ¬ containsTokenCI tok a.path ∧ ¬ containsTokenCI tok a.content) ∧
  (∀ a ∈ m.stagedArtifacts, ∀ tok ∈ forbiddenAnchoringTokens,
    ¬ containsTokenCI tok a.content) ∧
  m.computeLedger.budgetCapMs > 0 ∧
  (∀ e ∈ m.computeLedger.entries, nonBlankText e.runId) ∧
  (m.computeLedger.entries.map (·.runId)).Nodup ∧
  sumDurationsMs m.computeLedger.entries = m.computeLedger.rawEvidenceTotalMs ∧
  m.computeLedger.rawEvidenceTotalMs ≤ m.computeLedger.budgetCapMs

end ArdaSpecification.Healthy
