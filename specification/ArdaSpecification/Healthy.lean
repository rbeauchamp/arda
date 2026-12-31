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

def splitSlashSegments : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    if c == '/' then
      [] :: splitSlashSegments rest
    else
      match splitSlashSegments rest with
      | [] => [[c]]
      | seg :: segs => (c :: seg) :: segs

def targetSlugChar (c : Char) : Prop :=
  ('a' ≤ c ∧ c ≤ 'z') ∨
  ('A' ≤ c ∧ c ≤ 'Z') ∨
  ('0' ≤ c ∧ c ≤ '9') ∨
  c = '.' ∨ c = '_' ∨ c = '-'

def hasDotGitSuffixCI (seg : List Char) : Prop :=
  ∃ rest, (seg.map Char.toLower).reverse = 't' :: 'i' :: 'g' :: '.' :: rest

def canonicalTargetSegment (seg : List Char) : Prop :=
  seg ≠ [] ∧
  seg ≠ ['.'] ∧
  seg ≠ ['.', '.'] ∧
  ¬ hasDotGitSuffixCI seg ∧
  ∀ c ∈ seg, targetSlugChar c

def canonicalExternalTarget (s : String) : Prop :=
  match splitSlashSegments s.toList with
  | [slug] => canonicalTargetSegment slug
  | [owner, repo] => canonicalTargetSegment owner ∧ canonicalTargetSegment repo
  | _ => False

def isSelfTargetArda (s : String) : Prop :=
  s.toList.map Char.toLower = "arda".toList ∨
  s.toList.map Char.toLower = "rbeauchamp/arda".toList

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
  , ":\\Users\\"
  , ":/Users/" ]

def forbiddenSecretTokens : List String :=
  [ "-----BEGIN PRIVATE KEY-----"
  , "-----BEGIN RSA PRIVATE KEY-----"
  , "-----BEGIN EC PRIVATE KEY-----"
  , "-----BEGIN OPENSSH PRIVATE KEY-----"
  , "github_pat_"
  , "ghp_"
  , "sk-ant-"
  , "AIzaSy" ]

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

def safePathChar (c : Char) : Prop :=
  32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '/' ∧ c ≠ ':' ∧ c ≠ '\\'

def safePathSegment (seg : List Char) : Prop :=
  seg ≠ [] ∧
  seg ≠ ['.'] ∧
  seg ≠ ['.', '.'] ∧
  (∀ c, seg.head? = some c → c.isWhitespace = false) ∧
  (∀ c, seg.reverse.head? = some c → c.isWhitespace = false) ∧
  ∀ c ∈ seg, safePathChar c

def safeRelativePath (p : String) : Prop :=
  let segs := splitSlashSegments p.toList
  segs ≠ [] ∧ ∀ seg ∈ segs, safePathSegment seg

def allowedArtifactKind : StageKind → ArtifactKind → Prop
  | _, .investigatorScratch => False
  | .publicHandoff, .rawHoldoutPayload => False
  | _, _ => True

def countRunChar (ch : Char) : List Char → Nat × List Char
  | c :: rest =>
    if c == ch then
      let (n, tail) := countRunChar ch rest
      (n + 1, tail)
    else
      (0, c :: rest)
  | [] => (0, [])

def lineNoBacktick : List Char → Bool
  | [] => true
  | '\n' :: _ => true
  | '`' :: _ => false
  | _ :: rest => lineNoBacktick rest

def skipToNextLine : List Char → Option (List Char)
  | [] => none
  | c :: rest =>
    if c == '\n' then some rest else skipToNextLine rest

def blankLineRest : List Char → Option (List Char)
  | [] => some []
  | c :: rest =>
    if c == '\n' then some rest
    else if c == ' ' || c == '\t' || c == '\r' then blankLineRest rest
    else none

def atBlankLine : List Char → Bool
  | '\n' :: rest => (blankLineRest rest).isSome
  | '\r' :: '\n' :: rest => (blankLineRest rest).isSome
  | _ => false

def stripLineIndent : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == ' ' || c == '\t' then stripLineIndent rest else c :: rest

def closeBackticks : Nat → Nat → List Char → Option (List Char)
  | _, _, [] => none
  | 0, _, _ :: _ => none
  | fuel + 1, n, c :: rest =>
    if c == '`' then
      let res := countRunChar '`' rest
      if res.1 + 1 == n then
        some res.2
      else
        closeBackticks fuel n res.2
    else if atBlankLine (c :: rest) then
      none
    else
      closeBackticks fuel n rest

def closeFence : Nat → Char → Nat → List Char → Option (List Char)
  | _, _, _, [] => none
  | 0, _, _, _ :: _ => none
  | fuel + 1, ch, minLen, c :: rest =>
    let res := countRunChar ch (stripLineIndent (c :: rest))
    if res.1 ≥ minLen then
      match blankLineRest res.2 with
      | some afterLine => some afterLine
      | none =>
        match skipToNextLine res.2 with
        | some nextLine => closeFence fuel ch minLen nextLine
        | none => none
    else
      match skipToNextLine (c :: rest) with
      | some nextLine => closeFence fuel ch minLen nextLine
      | none => none

def hasBangFramingAux : Nat → Bool → Option Char → List Char → Bool
  | _, _, _, [] => false
  | 0, _, _, _ :: _ => true
  | fuel + 1, atLineStart, prev, c :: rest =>
    if c == ' ' || c == '\t' then
      hasBangFramingAux fuel atLineStart (some c) rest
    else if c == '\n' then
      hasBangFramingAux fuel true (some '\n') rest
    else if c == '`' then
      let res := countRunChar '`' rest
      let n := res.1 + 1
      if atLineStart && n ≥ 3 && lineNoBacktick res.2 then
        match skipToNextLine res.2 with
        | some body =>
          match closeFence body.length '`' n body with
          | some afterFence => hasBangFramingAux fuel true none afterFence
          | none => hasBangFramingAux fuel false (some '`') res.2
        | none => hasBangFramingAux fuel false (some '`') res.2
      else
        match closeBackticks res.2.length n res.2 with
        | some afterSpan => hasBangFramingAux fuel false (some '`') afterSpan
        | none => hasBangFramingAux fuel false (some '`') res.2
    else if c == '~' then
      let res := countRunChar '~' rest
      let n := res.1 + 1
      if atLineStart && n ≥ 3 then
        match skipToNextLine res.2 with
        | some body =>
          match closeFence body.length '~' n body with
          | some afterFence => hasBangFramingAux fuel true none afterFence
          | none => hasBangFramingAux fuel false (some '~') res.2
        | none => hasBangFramingAux fuel false (some '~') res.2
      else
        hasBangFramingAux fuel false (some '~') res.2
    else if c == '!' then
      let isNotEq := match rest with | '=' :: _ => true | _ => false
      let isImage := match rest with | '[' :: _ => true | _ => false
      let isAlert := prev == some '['
      if isNotEq || isImage || isAlert then
        hasBangFramingAux fuel false (some '!') rest
      else
        true
    else
      hasBangFramingAux fuel false (some c) rest

def hasBangFraming (s : String) : Bool :=
  let cs := s.toList
  hasBangFramingAux cs.length true none cs

def sumDurationsMs : List ComputeEntry → Nat
  | [] => 0
  | e :: rest => e.durationMs + sumDurationsMs rest

def HealthySeedLedger (ledger : SeedLedger) : Prop :=
  (ledger.entries ≠ [] ∨ ledger.retiredHoldoutSeeds ≠ []) ∧
  (∀ e ∈ ledger.entries, nonBlankText e.origin) ∧
  (ledger.entries.map (·.seed)).Nodup ∧
  (∀ e ∈ ledger.entries, e.seed ∉ ledger.retiredHoldoutSeeds) ∧
  (∀ s ∈ ledger.previousRetiredHoldoutSeeds, s ∈ ledger.retiredHoldoutSeeds)

def preRetireLedger (req : SeedRetirementRequest) : SeedLedger :=
  { entries := req.active
    retiredHoldoutSeeds := req.retired
    previousRetiredHoldoutSeeds := req.retired }

def postRetireLedger (req : SeedRetirementRequest) : SeedLedger :=
  { entries := req.active.filter fun e => !req.toRetire.contains e.seed
    retiredHoldoutSeeds := req.retired ++ req.toRetire
    previousRetiredHoldoutSeeds := req.retired }

def HealthySeedRetirement (req : SeedRetirementRequest) : Prop :=
  req.toRetire ≠ [] ∧
  req.toRetire.Nodup ∧
  HealthySeedLedger (preRetireLedger req) ∧
  HealthySeedLedger (postRetireLedger req) ∧
  (∀ s ∈ req.toRetire,
    s ∉ req.retired ∧
    (∃ e ∈ req.active, e.seed = s) ∧
    (∀ e ∈ req.active, e.seed = s → e.seedNamespace = .blindHoldout))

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
  canonicalExternalTarget p.governance.targetProject ∧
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
    (∀ tok ∈ forbiddenSecretTokens, ¬ containsTokenCI tok a.content) ∧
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
