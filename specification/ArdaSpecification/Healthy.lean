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

def stripLeadingSlash : List Char → List Char
  | '/' :: rest => stripLeadingSlash rest
  | cs => cs

def dropTrailingDotGit (cs : List Char) : List Char :=
  match cs.reverse with
  | 't' :: 'i' :: 'g' :: '.' :: rest => rest.reverse
  | _ => cs

def canonicalLowerChars (s : String) : List Char :=
  let trimmed := (stripLeadingWs (stripLeadingWs s.toList).reverse).reverse.map Char.toLower
  let noSlash := (stripLeadingSlash trimmed.reverse).reverse
  let noGit := dropTrailingDotGit noSlash
  (stripLeadingSlash noGit.reverse).reverse

def forbiddenSelfTargets : List (List Char) :=
  [ "arda".toList
  , "rbeauchamp/arda".toList
  , "github.com/rbeauchamp/arda".toList
  , "https://github.com/rbeauchamp/arda".toList
  , "http://github.com/rbeauchamp/arda".toList
  , "git@github.com:rbeauchamp/arda".toList
  , "ssh://git@github.com/rbeauchamp/arda".toList
  , "ssh://git@github.com:rbeauchamp/arda".toList
  , "git://github.com/rbeauchamp/arda".toList ]

def isSelfTargetArda (s : String) : Prop :=
  canonicalLowerChars s ∈ forbiddenSelfTargets

def readingRank : PriorArtState → Nat
  | .unread => 0
  | .abstractOnly => 1
  | .readVerified => 2

def forbiddenLocalPathTokens : List String :=
  [ "/Users/"
  , "/home/"
  , "/var/folders/"
  , "/private/var/"
  , "/tmp/"
  , "/opt/homebrew/"
  , "file://"
  , "C:\\"
  , "C:/"
  , "D:\\"
  , ":\\Users\\" ]

def forbiddenAnchoringTokens : List String :=
  [ "breakthrough"
  , "revolutionary"
  , "game-changing"
  , "groundbreaking"
  , "clearly superior"
  , "obviously superior"
  , "dramatic improvement"
  , "undeniably"
  , "spectacular"
  , "confidence:"
  , "self-assessed"
  , "confidence score"
  , "confidence level"
  , "% confident"
  , "high confidence"
  , "very confident"
  , "unexecuted ranking"
  , "unexecuted projection"
  , "projected speedup"
  , "expected speedup"
  , "predicted speedup"
  , "extrapolated gain"
  , "anticipated improvement"
  , "preliminary ranking"
  , "strongly recommend accept"
  , "we recommend accepting"
  , "clearly deserves acceptance" ]

def containsTokenCI (token text : String) : Prop :=
  token.toList.map Char.toLower <:+: text.toList.map Char.toLower

def safeRelativePath (p : String) : Prop :=
  nonBlankText p ∧
  (∀ c ∈ p.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127) ∧
  (∀ c, p.toList.head? = some c → c.isWhitespace = false) ∧
  (∀ c, p.toList.reverse.head? = some c → c.isWhitespace = false) ∧
  p.toList.head? ≠ some '/' ∧
  ':' ∉ p.toList ∧
  ¬ containsTokenCI ".." p ∧
  ¬ containsTokenCI "\\" p ∧
  ∀ tok ∈ forbiddenLocalPathTokens, ¬ containsTokenCI tok p

def allowedArtifactKind : StageKind → ArtifactKind → Prop
  | _, .investigatorScratch => False
  | .publicHandoff, .rawHoldoutPayload => False
  | _, _ => True

def hasBangFramingAux : Option Char → List Char → Bool
  | _, [] => false
  | prev, '!' :: rest =>
    let isNotEq := match rest with | '=' :: _ => true | _ => false
    let isImage := match rest with | '[' :: _ => true | _ => false
    let isAlert := prev == some '['
    if isNotEq || isImage || isAlert then
      hasBangFramingAux (some '!') rest
    else
      true
  | _, c :: rest => hasBangFramingAux (some c) rest

def hasBangFraming (s : String) : Bool :=
  hasBangFramingAux none s.toList

def sumDurationsMs : List ComputeEntry → Nat
  | [] => 0
  | e :: rest => e.durationMs + sumDurationsMs rest

def HealthySeedLedger (ledger : SeedLedger) : Prop :=
  ledger.entries ≠ [] ∧
  (∀ e ∈ ledger.entries, nonBlankText e.origin) ∧
  (ledger.entries.map (·.seed)).Nodup ∧
  (∀ e ∈ ledger.entries, e.seed ∉ ledger.retiredHoldoutSeeds) ∧
  (∀ s ∈ ledger.previousRetiredHoldoutSeeds, s ∈ ledger.retiredHoldoutSeeds)

def HealthyPriorArtAudit (audit : PriorArtAudit) : Prop :=
  nonBlankText audit.searchScope ∧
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
  (∀ cit ∈ audit.citations,
    cit.sourceId ∈ audit.records.map (·.sourceId) ∧
    ∀ r ∈ audit.records, r.sourceId = cit.sourceId →
      (∀ pin, cit.pinnedRevisionPin = some pin → r.revisionPin = pin) ∧
      (∀ h, cit.pinnedSha256 = some h → sha256Digest h ∧ r.provenanceSha256 = some h) ∧
      (cit.requiresReadVerified = true → r.state = .readVerified)) ∧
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
  p.governance.integrityViolationDetected = false ∧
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
  (∀ r ∈ p.governance.reviews,
    (r.verdict = .repairableDefect →
      r.openDefectIds ≠ [] ∧ ∀ d ∈ r.openDefectIds, nonBlankText d) ∧
    (r.verdict ≠ .repairableDefect → r.openDefectIds = [])) ∧
  (∀ r ∈ p.governance.reviews, r.packetId = p.governance.finalPacketId → r.verdict = .accepted) ∧
  (∀ r ∈ p.governance.reviews, ∀ d ∈ r.openDefectIds, d ∈ p.governance.resolvedDefectIds) ∧
  (p.governance.reviews.filter fun r =>
    r.packetId == p.governance.finalPacketId && r.verdict == .accepted).length ≥
    minRefereesFor p.claim.proposedOutcome ∧
  p.claim.epistemicStatuses ≠ [] ∧
  (∀ s ∈ p.claim.epistemicStatuses, ¬ disallowedStatusFor p.claim.proposedOutcome s) ∧
  (∃ s ∈ p.claim.epistemicStatuses, supportingStatusFor p.claim.proposedOutcome s) ∧
  (∀ h ∈ p.grounding.siblingDiagnoses,
    (h.status = .falsified ∨ h.status = .unresolved) →
      nonBlankText h.hypothesisId ∧
      h.bundledInHandoff = true ∧
      ∃ diag, h.causalDiagnosis = some diag ∧ nonBlankText diag) ∧
  nonBlankText p.claim.reproductionSpec ∧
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
    ∃ diag, p.grounding.primaryCausalDiagnosis = some diag ∧ nonBlankText diag) ∧
  (p.claim.proposedOutcome = .verifiedPriorArtBaseline →
    p.claim.noveltyClass = .priorArtAdaptation ∧ p.grounding.readVerifiedPriorArtCount ≥ 1)

def HealthyCleanRoomManifest (m : StagedManifest) : Prop :=
  m.expectedFrozenArtifacts ≠ [] ∧
  (m.expectedFrozenArtifacts.map (·.path)).Nodup ∧
  (m.stagedArtifacts.map (·.path)).Nodup ∧
  (∀ f ∈ m.expectedFrozenArtifacts,
    safeRelativePath f.path ∧
    sha256Digest f.expectedSha256 ∧
    allowedArtifactKind m.stageKind f.kind ∧
    f.path ∈ m.stagedArtifacts.map (·.path)) ∧
  (∀ a ∈ m.stagedArtifacts,
    safeRelativePath a.path ∧
    sha256Digest a.contentSha256 ∧
    allowedArtifactKind m.stageKind a.kind ∧
    a.path ∈ m.expectedFrozenArtifacts.map (·.path) ∧
    (∀ tok ∈ forbiddenLocalPathTokens, ¬ containsTokenCI tok a.content) ∧
    (a.kind = .narrativeDoc →
      hasBangFraming a.content = false ∧
      ∀ tok ∈ forbiddenAnchoringTokens, ¬ containsTokenCI tok a.content) ∧
    (a.kind = .primaryEvidence →
      ∀ tok ∈ forbiddenAnchoringTokens, ¬ containsTokenCI tok a.content)) ∧
  (∀ f ∈ m.expectedFrozenArtifacts, ∀ a ∈ m.stagedArtifacts,
    f.path = a.path → a.kind = f.kind ∧ a.contentSha256 = f.expectedSha256) ∧
  m.computeLedger.budgetCapMs > 0 ∧
  (∀ e ∈ m.computeLedger.entries, nonBlankText e.runId ∧ nonBlankText e.evidenceRef) ∧
  (m.computeLedger.entries.map (·.runId)).Nodup ∧
  sumDurationsMs m.computeLedger.entries = m.computeLedger.rawEvidenceTotalMs ∧
  m.computeLedger.rawEvidenceTotalMs ≤ m.computeLedger.budgetCapMs

end ArdaSpecification.Healthy
