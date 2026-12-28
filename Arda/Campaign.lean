module

public import Arda.Seed

@[expose] public section

namespace Arda.Campaign

def dropLeadingWs : List Char → List Char
  | c :: rest => if c.isWhitespace then dropLeadingWs rest else c :: rest
  | [] => []

def dropLeadingSlash : List Char → List Char
  | '/' :: rest => dropLeadingSlash rest
  | cs => cs

def stripTrailingDotGit (cs : List Char) : List Char :=
  match cs.reverse with
  | 't' :: 'i' :: 'g' :: '.' :: rest => rest.reverse
  | _ => cs

def canonicalTargetChars (s : String) : List Char :=
  let trimmed := (dropLeadingWs (dropLeadingWs s.toList).reverse).reverse.map Char.toLower
  let noSlash := (dropLeadingSlash trimmed.reverse).reverse
  let noGit := stripTrailingDotGit noSlash
  (dropLeadingSlash noGit.reverse).reverse

def ardaTargetSpellings : List (List Char) :=
  [ "arda".toList
  , "rbeauchamp/arda".toList
  , "github.com/rbeauchamp/arda".toList
  , "https://github.com/rbeauchamp/arda".toList
  , "http://github.com/rbeauchamp/arda".toList
  , "git@github.com:rbeauchamp/arda".toList
  , "ssh://git@github.com/rbeauchamp/arda".toList
  , "ssh://git@github.com:rbeauchamp/arda".toList
  , "git://github.com/rbeauchamp/arda".toList ]

def isArdaTarget (s : String) : Bool :=
  ardaTargetSpellings.contains (canonicalTargetChars s)

def requiredMinReferees : OutcomeKind → Nat
  | .verifiedDiscoveryCandidate => 2
  | .provedObstructionOrNegativeLesson => 1
  | .verifiedPriorArtBaseline => 1

def isForbiddenStatus : OutcomeKind → EpistemicStatus → Bool
  | .verifiedDiscoveryCandidate, s => s == .conjectured || s == .falsified || s == .unresolved
  | .provedObstructionOrNegativeLesson, s => s == .conjectured || s == .unresolved
  | .verifiedPriorArtBaseline, s => s == .conjectured || s == .falsified || s == .unresolved

def isQualifyingStatus : OutcomeKind → EpistemicStatus → Bool
  | .verifiedDiscoveryCandidate, s => s == .observed || s == .formallyArgued || s == .machineChecked
  | .provedObstructionOrNegativeLesson, s => s == .formallyArgued || s == .machineChecked || s == .falsified
  | .verifiedPriorArtBaseline, s => s == .observed || s == .formallyArgued || s == .machineChecked

def acceptedFinalPacketReviews (p : CampaignOutcomeProposal) : List BlindReviewRecord :=
  p.governance.reviews.filter fun r =>
    r.packetId == p.governance.finalPacketId && r.verdict == .accepted

def isValidDiscoveryConfirmation (p : CampaignOutcomeProposal) : Bool :=
  match p.confirmation.confirmationMode with
  | .empiricalHoldout => p.confirmation.holdoutState == .spentPassed
  | .deductiveProof =>
    p.confirmation.hasIndependentMachineCheckedProof &&
      p.claim.epistemicStatuses.contains .machineChecked
  | .dual =>
    p.confirmation.holdoutState == .spentPassed &&
      p.confirmation.hasIndependentMachineCheckedProof &&
      p.claim.epistemicStatuses.contains .machineChecked

def governanceErrors (p : CampaignOutcomeProposal) : List OutcomeGovernanceError :=
  let g := p.governance
  let targetErrs :=
    (if hasNonWhitespace g.targetProject then [] else [.blankTargetProject]) ++
    (if isArdaTarget g.targetProject then [.targetSelfImprovement] else [])
  let stateErrs :=
    (if g.campaignState == .active then [] else [.campaignNotActive g.campaignState]) ++
    (if g.integrityViolationDetected then [.integrityViolationPresent] else [])
  let actorErrs :=
    (g.actors.filterMap fun a => if hasNonWhitespace a.actorId then none else some .blankActorId) ++
    (if g.actors.any (·.role == .authOrResolver) then [] else [.missingRequiredActorRole .authOrResolver]) ++
    (if g.actors.any (·.role == .investigator) then [] else [.missingRequiredActorRole .investigator]) ++
    (g.actors.flatMap fun a₁ => g.actors.filterMap fun a₂ =>
      if a₁.actorId == a₂.actorId && a₁.role != a₂.role then some (.roleOverlap a₁.actorId) else none)
  let pktErrs := if hasNonWhitespace g.finalPacketId then [] else [.blankFinalPacketId]
  let reviewKeys := g.reviews.map fun r => (r.packetId, r.refereeId)
  let dupReviewErrs := reviewKeys.filterMap fun k =>
    if reviewKeys.count k ≥ 2 then some (.duplicateRefereeOnPacket k.1 k.2) else none
  let reviewErrs := g.reviews.flatMap fun r =>
    (if hasNonWhitespace r.packetId && hasNonWhitespace r.refereeId then [] else [.blankReviewField]) ++
    (if g.actors.contains ⟨r.refereeId, .blindReferee⟩ then [] else [.unassignedReferee r.refereeId]) ++
    (if r.verdict == .disqualifyingRejection then [.disqualifyingVerdictPresent r.packetId r.refereeId] else []) ++
    (if r.verdict == .repairableDefect then
      if r.openDefectIds.isEmpty || !r.openDefectIds.all hasNonWhitespace then
        [.invalidRepairableDefects r.packetId r.refereeId]
      else []
    else if !r.openDefectIds.isEmpty then [.invalidRepairableDefects r.packetId r.refereeId] else []) ++
    (if r.packetId == g.finalPacketId && r.verdict == .repairableDefect then
      [.unsettledRepairableDefect r.packetId r.refereeId]
    else []) ++
    (r.openDefectIds.filterMap fun d =>
      if g.resolvedDefectIds.contains d then none else some (.unresolvedPriorDefect d))
  let req := requiredMinReferees p.claim.proposedOutcome
  let actual := (acceptedFinalPacketReviews p).length
  let minRefErrs := if actual < req then [.insufficientAcceptedReferees req actual] else []
  targetErrs ++ stateErrs ++ actorErrs ++ pktErrs ++ dupReviewErrs ++ reviewErrs ++ minRefErrs

def claimErrors (p : CampaignOutcomeProposal) : List OutcomeClaimError :=
  let c := p.claim
  let sts := c.epistemicStatuses
  let epErrs :=
    (if sts.isEmpty then [.emptyEpistemicStatus] else []) ++
    (sts.filterMap fun s => if isForbiddenStatus c.proposedOutcome s then some (.invalidEpistemicStatus s) else none) ++
    (if sts.any (isQualifyingStatus c.proposedOutcome) then [] else [.missingQualifyingEpistemicStatus])
  let sibErrs := p.grounding.siblingDiagnoses.filterMap fun h =>
    if (h.status == .falsified || h.status == .unresolved) &&
        !(hasNonWhitespace h.hypothesisId && h.bundledInHandoff && optionNonBlank h.causalDiagnosis) then
      some (.missingSiblingCausalDiagnosis h.hypothesisId)
    else
      none
  let reproErrs := if hasNonWhitespace c.reproductionSpec then [] else [.missingReproductionSpec]
  let outErrs :=
    match c.proposedOutcome with
    | .verifiedDiscoveryCandidate =>
      (if c.noveltyClass == .structuralNovelty then [] else [.invalidNoveltyForOutcome c.noveltyClass c.proposedOutcome]) ++
      (if c.hypothesisFrozen then [] else [.missingFrozenHypothesis]) ++
      (if p.grounding.unreadPredatingPriorArtCount > 0 then
        [.unreadPredatingSourcesRemain p.grounding.unreadPredatingPriorArtCount] else []) ++
      (if p.confirmation.isComparative && !p.confirmation.hasFairRivalSteelman then [.missingRivalSteelman] else []) ++
      (if p.confirmation.holdoutState == .spentFailed then [.failedHoldoutForDiscovery] else []) ++
      (if isValidDiscoveryConfirmation p then [] else [.missingConfirmatoryVerification p.confirmation.confirmationMode])
    | .provedObstructionOrNegativeLesson =>
      if optionNonBlank p.grounding.primaryCausalDiagnosis then [] else [.missingCausalDiagnosis]
    | .verifiedPriorArtBaseline =>
      (if c.noveltyClass == .priorArtAdaptation then [] else [.invalidNoveltyForOutcome c.noveltyClass c.proposedOutcome]) ++
      (if p.grounding.readVerifiedPriorArtCount == 0 then [.missingPriorArtGrounding] else [])
  epErrs ++ sibErrs ++ reproErrs ++ outErrs

def validateCampaignOutcome (p : CampaignOutcomeProposal) :
    AdmissionResult OutcomeError OutcomeKind :=
  let errs :=
    (governanceErrors p).map OutcomeError.governance ++
    (claimErrors p).map OutcomeError.claim
  admissionOfErrors p.claim.proposedOutcome errs

end Arda.Campaign
