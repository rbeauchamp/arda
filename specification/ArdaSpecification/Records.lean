module

public import LeanIntent.Record
public import Arda.Types

@[expose] public section

namespace ArdaSpecification.Records

open LeanIntent
open Arda

abbrev ValidateSeedsFn : Type := SeedLedger → CheckVerdict SeedError

abbrev RetireHoldoutSeedsFn : Type :=
  SeedRetirementRequest → AdmissionResult SeedRetireError SeedLedger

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

def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    if c == '/' then
      [] :: splitSlash rest
    else
      match splitSlash rest with
      | [] => [[c]]
      | seg :: segs => (c :: seg) :: segs

def IsTargetSlugChar (c : Char) : Prop :=
  ('a' ≤ c ∧ c ≤ 'z') ∨
  ('A' ≤ c ∧ c ≤ 'Z') ∨
  ('0' ≤ c ∧ c ≤ '9') ∨
  c = '.' ∨ c = '_' ∨ c = '-'

def EndsWithDotGitCI (seg : List Char) : Prop :=
  ∃ rest, (seg.map Char.toLower).reverse = 't' :: 'i' :: 'g' :: '.' :: rest

def ValidTargetSegment (seg : List Char) : Prop :=
  seg ≠ [] ∧
  seg ≠ ['.'] ∧
  seg ≠ ['.', '.'] ∧
  ¬ EndsWithDotGitCI seg ∧
  ∀ c ∈ seg, IsTargetSlugChar c

def ValidCanonicalTarget (s : String) : Prop :=
  match splitSlash s.toList with
  | [slug] => ValidTargetSegment slug
  | [owner, repo] => ValidTargetSegment owner ∧ ValidTargetSegment repo
  | _ => False

def IsArdaTarget (s : String) : Prop :=
  s.toList.map Char.toLower = "arda".toList ∨
  s.toList.map Char.toLower = "rbeauchamp/arda".toList

def priorArtRank : PriorArtState → Nat
  | .unread => 0
  | .abstractOnly => 1
  | .readVerified => 2

def localPathMarkers : List String :=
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

def secretLeakMarkers : List String :=
  [ "-----BEGIN PRIVATE KEY-----"
  , "-----BEGIN RSA PRIVATE KEY-----"
  , "-----BEGIN EC PRIVATE KEY-----"
  , "-----BEGIN OPENSSH PRIVATE KEY-----"
  , "github_pat_"
  , "ghp_"
  , "sk-ant-"
  , "AIzaSy" ]

def antiAnchoringMarkers : List String :=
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

def ContainsMarker (marker text : String) : Prop :=
  marker.toList.map Char.toLower <:+: text.toList.map Char.toLower

def IsSafePathChar (c : Char) : Prop :=
  32 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ c ≠ '/' ∧ c ≠ ':' ∧ c ≠ '\\'

def SafePathSegment (seg : List Char) : Prop :=
  seg ≠ [] ∧
  seg ≠ ['.'] ∧
  seg ≠ ['.', '.'] ∧
  (∀ c, seg.head? = some c → c.isWhitespace = false) ∧
  (∀ c, seg.reverse.head? = some c → c.isWhitespace = false) ∧
  ∀ c ∈ seg, IsSafePathChar c

def SafeRelativePath (p : String) : Prop :=
  let segs := splitSlash p.toList
  segs ≠ [] ∧ ∀ seg ∈ segs, SafePathSegment seg

def AllowedArtifactKind : StageKind → ArtifactKind → Prop
  | _, .investigatorScratch => False
  | .publicHandoff, .rawHoldoutPayload => False
  | _, _ => True

def countLeadingChar (ch : Char) : List Char → Nat × List Char
  | c :: rest =>
    if c == ch then
      let (n, tail) := countLeadingChar ch rest
      (n + 1, tail)
    else
      (0, c :: rest)
  | [] => (0, [])

def lineHasNoBacktick : List Char → Bool
  | [] => true
  | '\n' :: _ => true
  | '`' :: _ => false
  | _ :: rest => lineHasNoBacktick rest

def dropToNextLine : List Char → Option (List Char)
  | [] => none
  | c :: rest =>
    if c == '\n' then some rest else dropToNextLine rest

def isBlankLineRest : List Char → Option (List Char)
  | [] => some []
  | c :: rest =>
    if c == '\n' then some rest
    else if c == ' ' || c == '\t' || c == '\r' then isBlankLineRest rest
    else none

def startsWithBlankLine : List Char → Bool
  | '\n' :: rest => (isBlankLineRest rest).isSome
  | '\r' :: '\n' :: rest => (isBlankLineRest rest).isSome
  | _ => false

def skipIndent : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == ' ' || c == '\t' then skipIndent rest else c :: rest

def findClosingBackticks : Nat → Nat → List Char → Option (List Char)
  | _, _, [] => none
  | 0, _, _ :: _ => none
  | fuel + 1, n, c :: rest =>
    if c == '`' then
      let res := countLeadingChar '`' rest
      if res.1 + 1 == n then
        some res.2
      else
        findClosingBackticks fuel n res.2
    else if startsWithBlankLine (c :: rest) then
      none
    else
      findClosingBackticks fuel n rest

def findClosingFence : Nat → Char → Nat → List Char → Option (List Char)
  | _, _, _, [] => none
  | 0, _, _, _ :: _ => none
  | fuel + 1, ch, minLen, c :: rest =>
    let res := countLeadingChar ch (skipIndent (c :: rest))
    if res.1 ≥ minLen then
      match isBlankLineRest res.2 with
      | some afterLine => some afterLine
      | none =>
        match dropToNextLine res.2 with
        | some nextLine => findClosingFence fuel ch minLen nextLine
        | none => none
    else
      match dropToNextLine (c :: rest) with
      | some nextLine => findClosingFence fuel ch minLen nextLine
      | none => none

def hasExclamationFramingAux : Nat → Bool → Option Char → List Char → Bool
  | _, _, _, [] => false
  | 0, _, _, _ :: _ => true
  | fuel + 1, atLineStart, prev, c :: rest =>
    if c == ' ' || c == '\t' then
      hasExclamationFramingAux fuel atLineStart (some c) rest
    else if c == '\n' then
      hasExclamationFramingAux fuel true (some '\n') rest
    else if c == '`' then
      let res := countLeadingChar '`' rest
      let n := res.1 + 1
      if atLineStart && n ≥ 3 && lineHasNoBacktick res.2 then
        match dropToNextLine res.2 with
        | some body =>
          match findClosingFence body.length '`' n body with
          | some afterFence => hasExclamationFramingAux fuel true none afterFence
          | none => hasExclamationFramingAux fuel false (some '`') res.2
        | none => hasExclamationFramingAux fuel false (some '`') res.2
      else
        match findClosingBackticks res.2.length n res.2 with
        | some afterSpan => hasExclamationFramingAux fuel false (some '`') afterSpan
        | none => hasExclamationFramingAux fuel false (some '`') res.2
    else if c == '~' then
      let res := countLeadingChar '~' rest
      let n := res.1 + 1
      if atLineStart && n ≥ 3 then
        match dropToNextLine res.2 with
        | some body =>
          match findClosingFence body.length '~' n body with
          | some afterFence => hasExclamationFramingAux fuel true none afterFence
          | none => hasExclamationFramingAux fuel false (some '~') res.2
        | none => hasExclamationFramingAux fuel false (some '~') res.2
      else
        hasExclamationFramingAux fuel false (some '~') res.2
    else if c == '!' then
      let isNotEq := match rest with | '=' :: _ => true | _ => false
      let isImage := match rest with | '[' :: _ => true | _ => false
      let isAlert := prev == some '['
      if isNotEq || isImage || isAlert then
        hasExclamationFramingAux fuel false (some '!') rest
      else
        true
    else
      hasExclamationFramingAux fuel false (some c) rest

def HasExclamationFraming (s : String) : Bool :=
  let cs := s.toList
  hasExclamationFramingAux cs.length true none cs

def itemizedDurationMs : List ComputeEntry → Nat
  | [] => 0
  | e :: rest => e.durationMs + itemizedDurationMs rest

def ValidSeedLedger (ledger : SeedLedger) : Prop :=
  (ledger.entries ≠ [] ∨ ledger.retiredHoldoutSeeds ≠ []) ∧
  (∀ e ∈ ledger.entries, HasNonWhitespace e.origin) ∧
  (ledger.entries.map (·.seed)).Nodup ∧
  (∀ e ∈ ledger.entries, e.seed ∉ ledger.retiredHoldoutSeeds) ∧
  (∀ s ∈ ledger.previousRetiredHoldoutSeeds, s ∈ ledger.retiredHoldoutSeeds)

inductive SeedRefusal (ledger : SeedLedger) : SeedError → Prop where
  | emptySeedLedger :
      ledger.entries = [] →
      ledger.retiredHoldoutSeeds = [] →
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
  | retiredHoldoutDropped {s} :
      s ∈ ledger.previousRetiredHoldoutSeeds →
      s ∉ ledger.retiredHoldoutSeeds →
      SeedRefusal ledger (.retiredHoldoutDropped s)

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

def preRetirementLedger (req : SeedRetirementRequest) : SeedLedger :=
  { entries := req.active
    retiredHoldoutSeeds := req.retired
    previousRetiredHoldoutSeeds := req.retired }

def postRetirementLedger (req : SeedRetirementRequest) : SeedLedger :=
  { entries := req.active.filter fun e => !req.toRetire.contains e.seed
    retiredHoldoutSeeds := req.retired ++ req.toRetire
    previousRetiredHoldoutSeeds := req.retired }

def ValidSeedRetirement (req : SeedRetirementRequest) : Prop :=
  req.toRetire ≠ [] ∧
  req.toRetire.Nodup ∧
  ValidSeedLedger (preRetirementLedger req) ∧
  ValidSeedLedger (postRetirementLedger req) ∧
  (∀ s ∈ req.toRetire,
    s ∉ req.retired ∧
    (∃ e ∈ req.active, e.seed = s) ∧
    (∀ e ∈ req.active, e.seed = s → e.seedNamespace = .blindHoldout))

inductive SeedRetireRefusal (req : SeedRetirementRequest) : SeedRetireError → Prop where
  | emptyRetirementRequest :
      req.toRetire = [] →
      SeedRetireRefusal req .emptyRetirementRequest
  | duplicateRetirementRequest {s} :
      req.toRetire.count s ≥ 2 →
      SeedRetireRefusal req (.duplicateRetirementRequest s)
  | alreadyRetired {s} :
      s ∈ req.toRetire →
      s ∈ req.retired →
      SeedRetireRefusal req (.alreadyRetired s)
  | seedNotFound {s} :
      s ∈ req.toRetire →
      (∀ e ∈ req.active, e.seed ≠ s) →
      SeedRetireRefusal req (.seedNotFound s)
  | nonHoldoutSeed {s e} :
      s ∈ req.toRetire →
      e ∈ req.active →
      e.seed = s →
      e.seedNamespace ≠ .blindHoldout →
      SeedRetireRefusal req (.nonHoldoutSeed s e.seedNamespace)
  | invalidPreSeedLedger {err} :
      SeedRefusal (preRetirementLedger req) err →
      SeedRetireRefusal req (.invalidSeedLedger err)
  | invalidPostSeedLedger {err} :
      SeedRefusal (postRetirementLedger req) err →
      SeedRetireRefusal req (.invalidSeedLedger err)

def retireHoldoutSeedsRecord : IntentRecord RetireHoldoutSeedsFn where
  shape := .function _ _
  dom := []
  props :=
    [ ⟨"decides_valid_seed_retirement", fun f => ∀ req post,
        f req = .admitted post ↔ ValidSeedRetirement req ∧ post = postRetirementLedger req⟩
    , ⟨"refusal_sound", fun f => ∀ req primary extras,
        f req = .refused primary extras →
          SeedRetireRefusal req primary ∧ ∀ r ∈ extras, SeedRetireRefusal req r⟩ ]
  vocab :=
    [ ⟨"ValidSeedRetirement", SeedRetirementRequest, ValidSeedRetirement⟩
    , ⟨"SeedRetireRefusal", SeedRetirementRequest × SeedRetireError, fun p => SeedRetireRefusal p.1 p.2⟩ ]

def ValidPriorArtAudit (audit : PriorArtAudit) : Prop :=
  HasNonWhitespace audit.searchScope ∧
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
  (∀ cit ∈ audit.citations,
    cit.sourceId ∈ audit.records.map (·.sourceId) ∧
    ∀ r ∈ audit.records, r.sourceId = cit.sourceId →
      (∀ pin, cit.pinnedRevisionPin = some pin → r.revisionPin = pin) ∧
      (∀ h, cit.pinnedSha256 = some h → IsSha256Hex h ∧ r.provenanceSha256 = some h) ∧
      (cit.requiresReadVerified = true → r.state = .readVerified)) ∧
  (audit.requiresZeroUnreadPredating = true →
    ∀ r ∈ audit.records, r.predatesClaim = true → r.state = .readVerified)

inductive PriorArtRefusal (audit : PriorArtAudit) : PriorArtError → Prop where
  | blankSearchScope :
      ¬ HasNonWhitespace audit.searchScope →
      PriorArtRefusal audit .blankSearchScope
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
  | unknownPriorArtReference {cit} :
      cit ∈ audit.citations →
      cit.sourceId ∉ audit.records.map (·.sourceId) →
      PriorArtRefusal audit (.unknownPriorArtReference cit.sourceId)
  | citationRevisionMismatch {cit r pin} :
      cit ∈ audit.citations →
      r ∈ audit.records →
      r.sourceId = cit.sourceId →
      cit.pinnedRevisionPin = some pin →
      r.revisionPin ≠ pin →
      PriorArtRefusal audit (.citationRevisionMismatch cit.sourceId)
  | citationSha256Mismatch {cit r h} :
      cit ∈ audit.citations →
      r ∈ audit.records →
      r.sourceId = cit.sourceId →
      cit.pinnedSha256 = some h →
      (¬ IsSha256Hex h ∨ r.provenanceSha256 ≠ some h) →
      PriorArtRefusal audit (.citationSha256Mismatch cit.sourceId)
  | citationRequiresReadVerified {cit r} :
      cit ∈ audit.citations →
      r ∈ audit.records →
      r.sourceId = cit.sourceId →
      cit.requiresReadVerified = true →
      r.state ≠ .readVerified →
      PriorArtRefusal audit (.citationRequiresReadVerified cit.sourceId)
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

def acceptedFinalPacketReviews (p : CampaignOutcomeProposal) : List BlindReviewRecord :=
  p.governance.reviews.filter fun r =>
    r.packetId == p.governance.finalPacketId && r.verdict == .accepted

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
  ValidCanonicalTarget p.governance.targetProject ∧
  ¬ IsArdaTarget p.governance.targetProject ∧
  p.governance.campaignState = .active ∧
  p.governance.integrityViolationDetected = false ∧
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
  (∀ r ∈ p.governance.reviews,
    (r.verdict = .repairableDefect →
      r.openDefectIds ≠ [] ∧ ∀ d ∈ r.openDefectIds, HasNonWhitespace d) ∧
    (r.verdict ≠ .repairableDefect → r.openDefectIds = [])) ∧
  (∀ r ∈ p.governance.reviews, r.packetId = p.governance.finalPacketId → r.verdict = .accepted) ∧
  (∀ r ∈ p.governance.reviews, ∀ d ∈ r.openDefectIds, d ∈ p.governance.resolvedDefectIds) ∧
  (acceptedFinalPacketReviews p).length ≥ requiredMinReferees p.claim.proposedOutcome ∧
  p.claim.epistemicStatuses ≠ [] ∧
  (∀ s ∈ p.claim.epistemicStatuses, ¬ ForbiddenStatusFor p.claim.proposedOutcome s) ∧
  (∃ s ∈ p.claim.epistemicStatuses, QualifyingStatusFor p.claim.proposedOutcome s) ∧
  (∀ h ∈ p.grounding.siblingDiagnoses,
    (h.status = .falsified ∨ h.status = .unresolved) →
      HasNonWhitespace h.hypothesisId ∧
      h.bundledInHandoff = true ∧
      ∃ diag, h.causalDiagnosis = some diag ∧ HasNonWhitespace diag) ∧
  HasNonWhitespace p.claim.reproductionSpec ∧
  (p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
    p.claim.noveltyClass = .structuralNovelty ∧
    p.claim.hypothesisFrozen = true ∧
    p.grounding.unreadPredatingPriorArtCount = 0 ∧
    (p.confirmation.isComparative = true → p.confirmation.hasFairRivalSteelman = true) ∧
    p.confirmation.holdoutState ≠ .spentFailed ∧
    ValidDiscoveryConfirmation p) ∧
  (p.claim.proposedOutcome = .provedObstructionOrNegativeLesson →
    ∃ diag, p.grounding.primaryCausalDiagnosis = some diag ∧ HasNonWhitespace diag) ∧
  (p.claim.proposedOutcome = .verifiedPriorArtBaseline →
    p.claim.noveltyClass = .priorArtAdaptation ∧ p.grounding.readVerifiedPriorArtCount ≥ 1)

inductive OutcomeRefusal (p : CampaignOutcomeProposal) : OutcomeError → Prop where
  | blankTargetProject :
      ¬ HasNonWhitespace p.governance.targetProject →
      OutcomeRefusal p (.governance .blankTargetProject)
  | invalidTargetProject :
      ¬ ValidCanonicalTarget p.governance.targetProject →
      OutcomeRefusal p (.governance .invalidTargetProject)
  | targetSelfImprovement :
      IsArdaTarget p.governance.targetProject →
      OutcomeRefusal p (.governance .targetSelfImprovement)
  | campaignNotActive :
      p.governance.campaignState ≠ .active →
      OutcomeRefusal p (.governance (.campaignNotActive p.governance.campaignState))
  | integrityViolationPresent :
      p.governance.integrityViolationDetected = true →
      OutcomeRefusal p (.governance .integrityViolationPresent)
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
  | invalidRepairableDefects {r} :
      r ∈ p.governance.reviews →
      ((r.verdict = .repairableDefect ∧
          (r.openDefectIds = [] ∨ ∃ d ∈ r.openDefectIds, ¬ HasNonWhitespace d)) ∨
        (r.verdict ≠ .repairableDefect ∧ r.openDefectIds ≠ [])) →
      OutcomeRefusal p (.governance (.invalidRepairableDefects r.packetId r.refereeId))
  | unsettledRepairableDefect {r} :
      r ∈ p.governance.reviews →
      r.packetId = p.governance.finalPacketId →
      r.verdict = .repairableDefect →
      OutcomeRefusal p (.governance (.unsettledRepairableDefect r.packetId r.refereeId))
  | unresolvedPriorDefect {r d} :
      r ∈ p.governance.reviews →
      d ∈ r.openDefectIds →
      d ∉ p.governance.resolvedDefectIds →
      OutcomeRefusal p (.governance (.unresolvedPriorDefect d))
  | insufficientAcceptedReferees :
      (acceptedFinalPacketReviews p).length < requiredMinReferees p.claim.proposedOutcome →
      OutcomeRefusal p (.governance (.insufficientAcceptedReferees
        (requiredMinReferees p.claim.proposedOutcome) (acceptedFinalPacketReviews p).length))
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
      (∀ diag, p.grounding.primaryCausalDiagnosis = some diag → ¬ HasNonWhitespace diag) →
      OutcomeRefusal p (.claim .missingCausalDiagnosis)
  | missingSiblingCausalDiagnosis {h} :
      h ∈ p.grounding.siblingDiagnoses →
      (h.status = .falsified ∨ h.status = .unresolved) →
      (¬ HasNonWhitespace h.hypothesisId ∨
        h.bundledInHandoff = false ∨
        ∀ diag, h.causalDiagnosis = some diag → ¬ HasNonWhitespace diag) →
      OutcomeRefusal p (.claim (.missingSiblingCausalDiagnosis h.hypothesisId))
  | missingReproductionSpec :
      ¬ HasNonWhitespace p.claim.reproductionSpec →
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
  (m.expectedFrozenArtifacts.map (·.path)).Nodup ∧
  (m.stagedArtifacts.map (·.path)).Nodup ∧
  (∀ f ∈ m.expectedFrozenArtifacts,
    SafeRelativePath f.path ∧
    IsSha256Hex f.expectedSha256 ∧
    AllowedArtifactKind m.stageKind f.kind ∧
    f.path ∈ m.stagedArtifacts.map (·.path)) ∧
  (∀ a ∈ m.stagedArtifacts,
    SafeRelativePath a.path ∧
    IsSha256Hex a.contentSha256 ∧
    AllowedArtifactKind m.stageKind a.kind ∧
    a.path ∈ m.expectedFrozenArtifacts.map (·.path) ∧
    (∀ mk ∈ localPathMarkers, ¬ ContainsMarker mk a.content) ∧
    (∀ mk ∈ secretLeakMarkers, ¬ ContainsMarker mk a.content) ∧
    (a.kind = .narrativeDoc →
      HasExclamationFraming a.content = false ∧
      ∀ mk ∈ antiAnchoringMarkers, ¬ ContainsMarker mk a.content) ∧
    (a.kind = .primaryEvidence →
      ∀ mk ∈ antiAnchoringMarkers, ¬ ContainsMarker mk a.content)) ∧
  (∀ f ∈ m.expectedFrozenArtifacts, ∀ a ∈ m.stagedArtifacts,
    f.path = a.path → a.kind = f.kind ∧ a.contentSha256 = f.expectedSha256) ∧
  m.computeLedger.budgetCapMs > 0 ∧
  (∀ e ∈ m.computeLedger.entries, HasNonWhitespace e.runId ∧ HasNonWhitespace e.evidenceRef) ∧
  (m.computeLedger.entries.map (·.runId)).Nodup ∧
  itemizedDurationMs m.computeLedger.entries = m.computeLedger.rawEvidenceTotalMs ∧
  m.computeLedger.rawEvidenceTotalMs ≤ m.computeLedger.budgetCapMs

inductive CleanRoomRefusal (m : StagedManifest) : CleanRoomError → Prop where
  | emptyExpectedFrozenArtifacts :
      m.expectedFrozenArtifacts = [] →
      CleanRoomRefusal m .emptyExpectedFrozenArtifacts
  | duplicateExpectedArtifactPath {p} :
      (m.expectedFrozenArtifacts.map (·.path)).count p ≥ 2 →
      CleanRoomRefusal m (.duplicateArtifactPath p)
  | duplicateStagedArtifactPath {p} :
      (m.stagedArtifacts.map (·.path)).count p ≥ 2 →
      CleanRoomRefusal m (.duplicateArtifactPath p)
  | invalidExpectedSha256 {f} :
      f ∈ m.expectedFrozenArtifacts →
      ¬ IsSha256Hex f.expectedSha256 →
      CleanRoomRefusal m (.invalidArtifactSha256 f.path)
  | invalidStagedSha256 {a} :
      a ∈ m.stagedArtifacts →
      ¬ IsSha256Hex a.contentSha256 →
      CleanRoomRefusal m (.invalidArtifactSha256 a.path)
  | unsafeExpectedPath {f} :
      f ∈ m.expectedFrozenArtifacts →
      ¬ SafeRelativePath f.path →
      CleanRoomRefusal m (.hygieneViolation (.unsafeArtifactPath f.path))
  | unsafeStagedPath {a} :
      a ∈ m.stagedArtifacts →
      ¬ SafeRelativePath a.path →
      CleanRoomRefusal m (.hygieneViolation (.unsafeArtifactPath a.path))
  | forbiddenExpectedKind {f} :
      f ∈ m.expectedFrozenArtifacts →
      ¬ AllowedArtifactKind m.stageKind f.kind →
      CleanRoomRefusal m (.hygieneViolation (.forbiddenArtifactKind f.path f.kind))
  | forbiddenStagedKind {a} :
      a ∈ m.stagedArtifacts →
      ¬ AllowedArtifactKind m.stageKind a.kind →
      CleanRoomRefusal m (.hygieneViolation (.forbiddenArtifactKind a.path a.kind))
  | missingFrozenArtifact {f} :
      f ∈ m.expectedFrozenArtifacts →
      f.path ∉ m.stagedArtifacts.map (·.path) →
      CleanRoomRefusal m (.hygieneViolation (.missingFrozenArtifact f.path))
  | unmanifestedStagedArtifact {a} :
      a ∈ m.stagedArtifacts →
      a.path ∉ m.expectedFrozenArtifacts.map (·.path) →
      CleanRoomRefusal m (.hygieneViolation (.unmanifestedStagedArtifact a.path))
  | artifactIntegrityMismatch {f a} :
      f ∈ m.expectedFrozenArtifacts →
      a ∈ m.stagedArtifacts →
      f.path = a.path →
      (a.kind ≠ f.kind ∨ a.contentSha256 ≠ f.expectedSha256) →
      CleanRoomRefusal m (.hygieneViolation (.artifactIntegrityMismatch f.path))
  | localPathLeak {a mk} :
      a ∈ m.stagedArtifacts →
      mk ∈ localPathMarkers →
      ContainsMarker mk a.content →
      CleanRoomRefusal m (.hygieneViolation (.localPathLeak a.path mk))
  | secretLeak {a mk} :
      a ∈ m.stagedArtifacts →
      mk ∈ secretLeakMarkers →
      ContainsMarker mk a.content →
      CleanRoomRefusal m (.hygieneViolation (.secretLeak a.path mk))
  | exclamationFraming {a} :
      a ∈ m.stagedArtifacts →
      a.kind = .narrativeDoc →
      HasExclamationFraming a.content = true →
      CleanRoomRefusal m (.hygieneViolation (.exclamationFraming a.path))
  | embeddedAntiAnchoring {a mk} :
      a ∈ m.stagedArtifacts →
      (a.kind = .narrativeDoc ∨ a.kind = .primaryEvidence) →
      mk ∈ antiAnchoringMarkers →
      ContainsMarker mk a.content →
      CleanRoomRefusal m (.hygieneViolation (.embeddedAntiAnchoring a.path mk))
  | zeroBudgetCap :
      m.computeLedger.budgetCapMs = 0 →
      CleanRoomRefusal m .zeroBudgetCap
  | blankComputeField {e} :
      e ∈ m.computeLedger.entries →
      (¬ HasNonWhitespace e.runId ∨ ¬ HasNonWhitespace e.evidenceRef) →
      CleanRoomRefusal m (.blankComputeField e.runId)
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
