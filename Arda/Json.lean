module

public import Arda.Types
public import Arda.Seed
public import Arda.Source
public import Arda.Campaign
public import Arda.Hygiene

@[expose] public section

namespace Arda.Json

open Arda

inductive Value where
  | null
  | bool (b : Bool)
  | num (raw : String) (neg : Bool) (isInt : Bool)
  | str (s : String)
  | arr (xs : List Value)
  | obj (kvs : List (String × Value))
  deriving Repr

structure StageManifestInput where
  stageKind? : Option StageKind
  expectedFrozenArtifacts : List FrozenArtifactEntry
  computeLedger : ComputeLedger
  deriving DecidableEq, Repr

def isJsonWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hex4Val (a b c d : Char) : Option Nat :=
  match hexVal a, hexVal b, hexVal c, hexVal d with
  | some ha, some hb, some hc, some hd => some (ha * 4096 + hb * 256 + hc * 16 + hd)
  | _, _, _, _ => none

def parseStrChars (acc : List Char) : List Char → Except String (String × List Char)
  | [] => .error "unterminated JSON string"
  | '"' :: rest => .ok (String.ofList acc.reverse, rest)
  | '\\' :: '"' :: rest => parseStrChars ('"' :: acc) rest
  | '\\' :: '\\' :: rest => parseStrChars ('\\' :: acc) rest
  | '\\' :: '/' :: rest => parseStrChars ('/' :: acc) rest
  | '\\' :: 'b' :: rest => parseStrChars (Char.ofNat 8 :: acc) rest
  | '\\' :: 'f' :: rest => parseStrChars (Char.ofNat 12 :: acc) rest
  | '\\' :: 'n' :: rest => parseStrChars ('\n' :: acc) rest
  | '\\' :: 'r' :: rest => parseStrChars ('\r' :: acc) rest
  | '\\' :: 't' :: rest => parseStrChars ('\t' :: acc) rest
  | '\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: rest =>
    match hex4Val a b c d with
    | none => .error "invalid \\uXXXX hex escape"
    | some u1 =>
      if u1 == 0 then .error "NUL character (\\u0000) refused in JSON string"
      else if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then
        match hex4Val e f g h with
        | none => .error "invalid \\uXXXX hex escape"
        | some u2 =>
          if 0xDC00 ≤ u2 && u2 ≤ 0xDFFF then
            let cp := 0x10000 + (u1 - 0xD800) * 1024 + (u2 - 0xDC00)
            parseStrChars (Char.ofNat cp :: acc) rest
          else .error "invalid UTF-16 low surrogate"
      else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then .error "unexpected UTF-16 low surrogate"
      else parseStrChars (Char.ofNat u1 :: acc) ('\\' :: 'u' :: e :: f :: g :: h :: rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    match hex4Val a b c d with
    | none => .error "invalid \\uXXXX hex escape"
    | some u1 =>
      if u1 == 0 then .error "NUL character (\\u0000) refused in JSON string"
      else if 0xD800 ≤ u1 && u1 ≤ 0xDBFF then .error "unpaired UTF-16 high surrogate"
      else if 0xDC00 ≤ u1 && u1 ≤ 0xDFFF then .error "unexpected UTF-16 low surrogate"
      else parseStrChars (Char.ofNat u1 :: acc) rest
  | '\\' :: 'u' :: _ => .error "truncated \\uXXXX escape"
  | '\\' :: c :: _ => .error s!"invalid JSON escape '\\{c}'"
  | ['\\'] => .error "unterminated JSON escape"
  | c :: rest =>
    if c.toNat < 32 then .error "unescaped control character in JSON string"
    else parseStrChars (c :: acc) rest

def isDigitChar (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def spanDigits (cs : List Char) : List Char × List Char :=
  let rec go (acc : List Char) : List Char → List Char × List Char
    | c :: rest => if isDigitChar c then go (c :: acc) rest else (acc.reverse, c :: rest)
    | [] => (acc.reverse, [])
  go [] cs

def parseNumber (cs : List Char) : Except String (Value × List Char) := do
  let (neg, cs1) := match cs with | '-' :: r => (true, r) | _ => (false, cs)
  let (intPart, cs2) ← match cs1 with
    | '0' :: c :: _ => if isDigitChar c then .error "leading zero in JSON number" else .ok (['0'], cs1.tail)
    | '0' :: [] => .ok (['0'], [])
    | c :: _ =>
      if '1' ≤ c && c ≤ '9' then .ok (spanDigits cs1)
      else .error "invalid JSON number"
    | [] => .error "unexpected end of JSON number"
  let (fracPart, cs3, hasFrac) ← match cs2 with
    | '.' :: r =>
      let (ds, r2) := spanDigits r
      if ds.isEmpty then .error "missing digits after decimal point"
      else .ok ('.' :: ds, r2, true)
    | _ => .ok ([], cs2, false)
  let (expPart, cs4, hasExp) ← match cs3 with
    | e :: r =>
      if e == 'e' || e == 'E' then
        let (sign, r1) := match r with
          | '+' :: t => (['+'], t)
          | '-' :: t => (['-'], t)
          | _ => ([], r)
        let (ds, r2) := spanDigits r1
        if ds.isEmpty then .error "missing digits in exponent"
        else .ok (e :: sign ++ ds, r2, true)
      else .ok ([], cs3, false)
    | [] => .ok ([], [], false)
  let raw := String.ofList ((if neg then ['-'] else []) ++ intPart ++ fracPart ++ expPart)
  return (.num raw neg (!hasFrac && !hasExp), cs4)

def skipWs : List Char → List Char
  | c :: rest => if isJsonWs c then skipWs rest else c :: rest
  | [] => []

mutual

def parseValue (depth fuel : Nat) (cs : List Char) : Except String (Value × List Char) :=
  match fuel with
  | 0 => .error "JSON token budget exceeded"
  | fuel' + 1 =>
    match skipWs cs with
    | 'n' :: 'u' :: 'l' :: 'l' :: rest => .ok (.null, rest)
    | 't' :: 'r' :: 'u' :: 'e' :: rest => .ok (.bool true, rest)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => .ok (.bool false, rest)
    | '"' :: rest => do
      let (s, rest') ← parseStrChars [] rest
      return (.str s, rest')
    | '[' :: rest =>
      match depth with
      | 0 => .error "JSON nesting depth exceeded"
      | depth' + 1 => parseArray depth' fuel' (skipWs rest) []
    | '{' :: rest =>
      match depth with
      | 0 => .error "JSON nesting depth exceeded"
      | depth' + 1 => parseObject depth' fuel' (skipWs rest) []
    | c :: rest =>
      if c == '-' || isDigitChar c then parseNumber (c :: rest)
      else .error s!"unexpected JSON character '{c}'"
    | [] => .error "unexpected end of JSON input"

def parseArray (depth fuel : Nat) (cs : List Char) (acc : List Value) : Except String (Value × List Char) :=
  match fuel with
  | 0 => .error "JSON array size exceeded"
  | fuel' + 1 =>
    match cs with
    | ']' :: rest => if acc.isEmpty then .ok (.arr [], rest) else .error "trailing comma in JSON array"
    | _ => do
      let (v, rest1) ← parseValue depth fuel' cs
      match skipWs rest1 with
      | ',' :: rest2 =>
        let r2 := skipWs rest2
        match r2 with
        | ']' :: _ => .error "trailing comma in JSON array"
        | _ => parseArray depth fuel' r2 (v :: acc)
      | ']' :: rest2 => .ok (.arr (v :: acc).reverse, rest2)
      | _ => .error "expected ',' or ']' in JSON array"

def parseObject (depth fuel : Nat) (cs : List Char) (acc : List (String × Value)) :
    Except String (Value × List Char) :=
  match fuel with
  | 0 => .error "JSON object size exceeded"
  | fuel' + 1 =>
    match cs with
    | '}' :: rest => if acc.isEmpty then .ok (.obj [], rest) else .error "trailing comma in JSON object"
    | '"' :: rest => do
      let (k, rest1) ← parseStrChars [] rest
      if acc.any (fun p => p.1 == k) then
        .error s!"duplicate JSON key '{k}'"
      else
        match skipWs rest1 with
        | ':' :: rest2 => do
          let (v, rest3) ← parseValue depth fuel' rest2
          match skipWs rest3 with
          | ',' :: rest4 =>
            let r4 := skipWs rest4
            match r4 with
            | '}' :: _ => .error "trailing comma in JSON object"
            | _ => parseObject depth fuel' r4 ((k, v) :: acc)
          | '}' :: rest4 => .ok (.obj ((k, v) :: acc).reverse, rest4)
          | _ => .error "expected ',' or '}' in JSON object"
        | _ => .error s!"expected ':' after JSON key '{k}'"
    | _ => .error "expected string key or '}' in JSON object"

end

def parse (input : String) : Except String Value := do
  let cs := input.toList
  let (v, rest) ← parseValue 64 (cs.length + 1) cs
  if (skipWs rest).isEmpty then .ok v
  else .error "trailing content after JSON value"

def parseCanonicalUInt64 (raw : String) : Except String UInt64 := do
  let cs := raw.toList
  if cs.isEmpty || !cs.all isDigitChar then
    throw s!"invalid UInt64 '{raw}'"
  if cs.length > 1 && cs.head? == some '0' then
    throw s!"non-canonical leading zero in UInt64 '{raw}'"
  let n ← match raw.toNat? with
    | some v => pure v
    | none => throw s!"invalid UInt64 '{raw}'"
  if n > UInt64.size - 1 then
    throw s!"UInt64 out of range '{raw}'"
  return UInt64.ofNat n

def parseUInt64Val : Value → Except String UInt64
  | .num raw false true => parseCanonicalUInt64 raw
  | .str s => parseCanonicalUInt64 s
  | _ => .error "expected unsigned 64-bit integer or canonical decimal string"

def parseNatVal : Value → Except String Nat
  | .num raw false true =>
    match raw.toNat? with
    | some n => .ok n
    | none => .error s!"invalid Nat '{raw}'"
  | _ => .error "expected non-negative integer"

def parseStringVal : Value → Except String String
  | .str s => .ok s
  | _ => .error "expected string"

def parseBoolVal : Value → Except String Bool
  | .bool b => .ok b
  | _ => .error "expected boolean"

def parseOptStringVal : Value → Except String (Option String)
  | .null => .ok none
  | .str s => .ok (some s)
  | _ => .error "expected string or null"

def parseListVal {α : Type} (dec : Value → Except String α) : Value → Except String (List α)
  | .arr xs => xs.mapM dec
  | _ => .error "expected JSON array"

def asObj (allowed : List String) : Value → Except String (List (String × Value))
  | .obj kvs => do
    for (k, _) in kvs do
      if !allowed.contains k then
        throw s!"unknown JSON field '{k}'"
    return kvs
  | _ => .error "expected JSON object"

def reqField {α : Type} (kvs : List (String × Value)) (key : String) (dec : Value → Except String α) :
    Except String α :=
  match kvs.find? (fun p => p.1 == key) with
  | some (_, v) => dec v
  | none => .error s!"missing required JSON field '{key}'"

def optField {α : Type} (kvs : List (String × Value)) (key : String) (dec : Value → Except String α)
    (defaultVal : α) : Except String α :=
  match kvs.find? (fun p => p.1 == key) with
  | some (_, v) => dec v
  | none => .ok defaultVal

def parseNamespaceStr : String → Except String SeedNamespace
  | "exploratory" => .ok .exploratory
  | "blind_holdout" => .ok .blindHoldout
  | "sealed_target" => .ok .sealedTarget
  | s => .error s!"invalid namespace '{s}'"

def formatNamespace : SeedNamespace → String
  | .exploratory => "exploratory"
  | .blindHoldout => "blind_holdout"
  | .sealedTarget => "sealed_target"

def parsePriorArtStateStr : String → Except String PriorArtState
  | "unread" => .ok .unread
  | "abstract_only" => .ok .abstractOnly
  | "read_verified" => .ok .readVerified
  | s => .error s!"invalid prior-art state '{s}'"

def formatPriorArtState : PriorArtState → String
  | .unread => "unread"
  | .abstractOnly => "abstract_only"
  | .readVerified => "read_verified"

def parseStageKindStr : String → Except String StageKind
  | "referee_packet" => .ok .refereePacket
  | "public_handoff" => .ok .publicHandoff
  | s => .error s!"invalid stage_kind '{s}'"

def parseArtifactKindStr : String → Except String ArtifactKind
  | "narrative_doc" => .ok .narrativeDoc
  | "source_code" => .ok .sourceCode
  | "primary_evidence" => .ok .primaryEvidence
  | "manifest_file" => .ok .manifestFile
  | "prior_referee_verdict" => .ok .priorRefereeVerdict
  | "raw_holdout_payload" => .ok .rawHoldoutPayload
  | "investigator_scratch" => .ok .investigatorScratch
  | s => .error s!"invalid artifact kind '{s}'"

def stripTrailingDotGitCI (s : String) : String :=
  if Arda.Campaign.endsWithDotGitCI s.toList then
    String.ofList (s.toList.take (s.toList.length - 4))
  else s

def stripSingleTrailingSlash (s : String) : String :=
  if s.endsWith "/" then String.ofList (s.toList.take (s.toList.length - 1)) else s

def isHostNameChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '.' || c == '-'

def isValidHostName (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty &&
  cs.all isHostNameChar &&
  cs.head? != some '.' && cs.head? != some '-' &&
  cs.reverse.head? != some '.' && cs.reverse.head? != some '-'

def isValidHostPort (s : String) : Bool :=
  match s.splitOn ":" with
  | [host] => isValidHostName host
  | [host, port] => isValidHostName host && !port.isEmpty && port.toList.all isDigitChar
  | _ => false

def isValidSshAuthority (s : String) : Bool :=
  match s.splitOn "@" with
  | [hp] => isValidHostPort hp
  | [user, hp] =>
    !user.isEmpty && user.toList.all Arda.Campaign.isTargetSlugChar && isValidHostPort hp
  | _ => false

def normalizeExternalTarget (raw : String) : String :=
  let t := raw.trimAscii.copy
  let fromUrl? : Option String :=
    if t.startsWith "https://" then
      match ((t.drop 8).copy).splitOn "/" with
      | host :: segs => if isValidHostPort host && !segs.isEmpty then some ("/".intercalate segs) else none
      | [] => none
    else if t.startsWith "http://" then
      match ((t.drop 7).copy).splitOn "/" with
      | host :: segs => if isValidHostPort host && !segs.isEmpty then some ("/".intercalate segs) else none
      | [] => none
    else if t.startsWith "ssh://" then
      match ((t.drop 6).copy).splitOn "/" with
      | auth :: segs => if isValidSshAuthority auth && !segs.isEmpty then some ("/".intercalate segs) else none
      | [] => none
    else if t.startsWith "git@" then
      match t.splitOn ":" with
      | [lhs, path] =>
        let host := (lhs.drop 4).copy
        if isValidHostName host && !path.isEmpty then some path else none
      | _ => none
    else none
  match fromUrl? with
  | some path => stripTrailingDotGitCI (stripSingleTrailingSlash path)
  | none => t

def decodeSeedEntry (v : Value) : Except String SeedEntry := do
  let kvs ← asObj ["seed", "namespace", "origin"] v
  let seed ← reqField kvs "seed" parseUInt64Val
  let nsStr ← reqField kvs "namespace" parseStringVal
  let ns ← parseNamespaceStr nsStr
  let origin ← reqField kvs "origin" parseStringVal
  return { seed, seedNamespace := ns, origin }

def decodeSeedLedger (v : Value) : Except String SeedLedger := do
  let kvs ← asObj ["entries", "retired_holdout_seeds", "previous_retired_holdout_seeds"] v
  let entries ← reqField kvs "entries" (parseListVal decodeSeedEntry)
  let retired ← optField kvs "retired_holdout_seeds" (parseListVal parseUInt64Val) []
  let prevRetired ← optField kvs "previous_retired_holdout_seeds" (parseListVal parseUInt64Val) []
  return { entries, retiredHoldoutSeeds := retired, previousRetiredHoldoutSeeds := prevRetired }

def splitAsciiWs (s : String) : List String :=
  let rec go (cur : List Char) (acc : List String) : List Char → List String
    | [] => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
    | c :: rest =>
      if isJsonWs c then
        go [] (if cur.isEmpty then acc else String.ofList cur.reverse :: acc) rest
      else go (c :: cur) acc rest
  go [] [] s.toList

def parseSeedInput (content : String) : Except String (List UInt64) := do
  let t := content.trimAscii.copy
  if t.isEmpty then return []
  if t.startsWith "[" then
    let v ← parse t
    parseListVal parseUInt64Val v
  else if t.startsWith "{" then
    let v ← parse t
    let kvs ← asObj ["seeds"] v
    reqField kvs "seeds" (parseListVal parseUInt64Val)
  else
    (splitAsciiWs t).mapM parseCanonicalUInt64

def decodePriorArtRecord (v : Value) : Except String PriorArtRecord := do
  let kvs ← asObj ["source_id", "revision_pin", "state", "provenance_sha256", "inspected_span", "predates_claim"] v
  let sourceId ← reqField kvs "source_id" parseStringVal
  let revisionPin ← reqField kvs "revision_pin" parseStringVal
  let stStr ← reqField kvs "state" parseStringVal
  let state ← parsePriorArtStateStr stStr
  let provenanceSha256 ← optField kvs "provenance_sha256" parseOptStringVal none
  let inspectedSpan ← optField kvs "inspected_span" parseOptStringVal none
  let predatesClaim ← reqField kvs "predates_claim" parseBoolVal
  return { sourceId, revisionPin, state, provenanceSha256, inspectedSpan, predatesClaim }

def decodePriorArtCitation (v : Value) : Except String PriorArtCitation := do
  let kvs ← asObj ["source_id", "pinned_revision_pin", "pinned_sha256", "requires_read_verified"] v
  let sourceId ← reqField kvs "source_id" parseStringVal
  let pinnedRevisionPin ← optField kvs "pinned_revision_pin" parseOptStringVal none
  let pinnedSha256 ← optField kvs "pinned_sha256" parseOptStringVal none
  let requiresReadVerified ← reqField kvs "requires_read_verified" parseBoolVal
  return { sourceId, pinnedRevisionPin, pinnedSha256, requiresReadVerified }

def decodePriorArtAudit (v : Value) : Except String PriorArtAudit := do
  let kvs ← asObj ["search_scope", "records", "previous_records", "citations", "requires_zero_unread_predating"] v
  let searchScope ← reqField kvs "search_scope" parseStringVal
  let records ← reqField kvs "records" (parseListVal decodePriorArtRecord)
  let previousRecords ← optField kvs "previous_records" (parseListVal decodePriorArtRecord) []
  let citations ← optField kvs "citations" (parseListVal decodePriorArtCitation) []
  let requiresZeroUnreadPredating ← optField kvs "requires_zero_unread_predating" parseBoolVal false
  return { searchScope, records, previousRecords, citations, requiresZeroUnreadPredating }

def parseCampaignState : String → Except String CampaignState
  | "active" => .ok .active
  | "paused_for_owner" => .ok .pausedForOwner
  | "handoff_ready" => .ok .handoffReady
  | "terminal_halt" => .ok .terminalHalt
  | "aborted" => .ok .aborted
  | s => .error s!"invalid campaign_state '{s}'"

def parseActorRole : String → Except String ActorRole
  | "auth_or_resolver" => .ok .authOrResolver
  | "investigator" => .ok .investigator
  | "blind_referee" => .ok .blindReferee
  | s => .error s!"invalid actor role '{s}'"

def parseVerdictKind : String → Except String VerdictKind
  | "accepted" => .ok .accepted
  | "repairable_defect" => .ok .repairableDefect
  | "disqualifying_rejection" => .ok .disqualifyingRejection
  | s => .error s!"invalid verdict '{s}'"

def parseOutcomeKind : String → Except String OutcomeKind
  | "verified_discovery_candidate" => .ok .verifiedDiscoveryCandidate
  | "proved_obstruction_or_negative_lesson" => .ok .provedObstructionOrNegativeLesson
  | "verified_prior_art_baseline" => .ok .verifiedPriorArtBaseline
  | s => .error s!"invalid proposed_outcome '{s}'"

def parseNoveltyClass : String → Except String NoveltyClass
  | "structural_novelty" => .ok .structuralNovelty
  | "parameter_retuning" => .ok .parameterRetuning
  | "prior_art_adaptation" => .ok .priorArtAdaptation
  | s => .error s!"invalid novelty_class '{s}'"

def parseEpistemicStatus : String → Except String EpistemicStatus
  | "conjectured" => .ok .conjectured
  | "constructed" => .ok .constructed
  | "assumed" => .ok .assumed
  | "observed" => .ok .observed
  | "formally_argued" => .ok .formallyArgued
  | "machine_checked" => .ok .machineChecked
  | "falsified" => .ok .falsified
  | "unresolved" => .ok .unresolved
  | s => .error s!"invalid epistemic_status '{s}'"

def parseConfirmationMode : String → Except String ConfirmationMode
  | "empirical_holdout" => .ok .empiricalHoldout
  | "deductive_proof" => .ok .deductiveProof
  | "dual" => .ok .dual
  | s => .error s!"invalid confirmation_mode '{s}'"

def parseHoldoutState : String → Except String HoldoutState
  | "untouched" => .ok .untouched
  | "spent_passed" => .ok .spentPassed
  | "spent_failed" => .ok .spentFailed
  | s => .error s!"invalid holdout_state '{s}'"

def decodeActor (v : Value) : Except String ActorAssignment := do
  let kvs ← asObj ["actor_id", "role"] v
  let actorId ← reqField kvs "actor_id" parseStringVal
  let role ← parseActorRole (← reqField kvs "role" parseStringVal)
  return { actorId, role }

def decodeReview (v : Value) : Except String BlindReviewRecord := do
  let kvs ← asObj ["packet_id", "referee_id", "verdict", "open_defect_ids"] v
  let packetId ← reqField kvs "packet_id" parseStringVal
  let refereeId ← reqField kvs "referee_id" parseStringVal
  let verdict ← parseVerdictKind (← reqField kvs "verdict" parseStringVal)
  let openDefectIds ← optField kvs "open_defect_ids" (parseListVal parseStringVal) []
  return { packetId, refereeId, verdict, openDefectIds }

def decodeDiagnosis (v : Value) : Except String HypothesisDiagnosis := do
  let kvs ← asObj ["hypothesis_id", "status", "causal_diagnosis", "bundled_in_handoff"] v
  let hypothesisId ← reqField kvs "hypothesis_id" parseStringVal
  let status ← parseEpistemicStatus (← reqField kvs "status" parseStringVal)
  let causalDiagnosis ← optField kvs "causal_diagnosis" parseOptStringVal none
  let bundledInHandoff ← reqField kvs "bundled_in_handoff" parseBoolVal
  return { hypothesisId, status, causalDiagnosis, bundledInHandoff }

def decodeCampaignOutcome (v : Value) : Except String CampaignOutcomeProposal := do
  let kvs ← asObj ["governance", "claim", "confirmation", "grounding"] v
  let gkvs ← asObj ["target_project", "campaign_state", "integrity_violation_detected",
    "actors", "final_packet_id", "reviews", "resolved_defect_ids"] (← reqField kvs "governance" pure)
  let rawTarget ← reqField gkvs "target_project" parseStringVal
  let governance : CampaignGovernance := {
    targetProject := normalizeExternalTarget rawTarget
    campaignState := ← parseCampaignState (← reqField gkvs "campaign_state" parseStringVal)
    integrityViolationDetected := ← reqField gkvs "integrity_violation_detected" parseBoolVal
    actors := ← reqField gkvs "actors" (parseListVal decodeActor)
    finalPacketId := ← reqField gkvs "final_packet_id" parseStringVal
    reviews := ← reqField gkvs "reviews" (parseListVal decodeReview)
    resolvedDefectIds := ← optField gkvs "resolved_defect_ids" (parseListVal parseStringVal) []
  }
  let ckvs ← asObj ["proposed_outcome", "novelty_class", "hypothesis_frozen",
    "epistemic_statuses", "reproduction_spec"] (← reqField kvs "claim" pure)
  let claim : ClaimProposal := {
    proposedOutcome := ← parseOutcomeKind (← reqField ckvs "proposed_outcome" parseStringVal)
    noveltyClass := ← parseNoveltyClass (← reqField ckvs "novelty_class" parseStringVal)
    hypothesisFrozen := ← reqField ckvs "hypothesis_frozen" parseBoolVal
    epistemicStatuses := ← reqField ckvs "epistemic_statuses"
      (parseListVal fun x => parseStringVal x >>= parseEpistemicStatus)
    reproductionSpec := ← reqField ckvs "reproduction_spec" parseStringVal
  }
  let ekvs ← asObj ["confirmation_mode", "holdout_state", "has_independent_machine_checked_proof",
    "is_comparative", "has_fair_rival_steelman"] (← reqField kvs "confirmation" pure)
  let confirmation : ConfirmationEvidence := {
    confirmationMode := ← parseConfirmationMode (← reqField ekvs "confirmation_mode" parseStringVal)
    holdoutState := ← parseHoldoutState (← reqField ekvs "holdout_state" parseStringVal)
    hasIndependentMachineCheckedProof := ← reqField ekvs "has_independent_machine_checked_proof" parseBoolVal
    isComparative := ← reqField ekvs "is_comparative" parseBoolVal
    hasFairRivalSteelman := ← reqField ekvs "has_fair_rival_steelman" parseBoolVal
  }
  let rkvs ← asObj ["unread_predating_prior_art_count", "read_verified_prior_art_count",
    "primary_causal_diagnosis", "sibling_diagnoses"] (← reqField kvs "grounding" pure)
  let grounding : GroundingEvidence := {
    unreadPredatingPriorArtCount := ← reqField rkvs "unread_predating_prior_art_count" parseNatVal
    readVerifiedPriorArtCount := ← reqField rkvs "read_verified_prior_art_count" parseNatVal
    primaryCausalDiagnosis := ← optField rkvs "primary_causal_diagnosis" parseOptStringVal none
    siblingDiagnoses := ← optField rkvs "sibling_diagnoses" (parseListVal decodeDiagnosis) []
  }
  return { governance, claim, confirmation, grounding }

def decodeFrozenEntry (v : Value) : Except String FrozenArtifactEntry := do
  let kvs ← asObj ["path", "kind", "expected_sha256"] v
  let path ← reqField kvs "path" parseStringVal
  let kind ← parseArtifactKindStr (← reqField kvs "kind" parseStringVal)
  let expectedSha256 ← reqField kvs "expected_sha256" parseStringVal
  return { path, kind, expectedSha256 }

def decodeStagedArtifact (v : Value) : Except String StagedArtifact := do
  let kvs ← asObj ["path", "kind", "content_sha256", "content"] v
  let path ← reqField kvs "path" parseStringVal
  let kind ← parseArtifactKindStr (← reqField kvs "kind" parseStringVal)
  let contentSha256 ← reqField kvs "content_sha256" parseStringVal
  let content ← reqField kvs "content" parseStringVal
  return { path, kind, contentSha256, content }

def decodeComputeEntry (v : Value) : Except String ComputeEntry := do
  let kvs ← asObj ["run_id", "evidence_ref", "duration_ms"] v
  let runId ← reqField kvs "run_id" parseStringVal
  let evidenceRef ← reqField kvs "evidence_ref" parseStringVal
  let durationMs ← reqField kvs "duration_ms" parseNatVal
  return { runId, evidenceRef, durationMs }

def decodeComputeLedger (v : Value) : Except String ComputeLedger := do
  let kvs ← asObj ["entries", "raw_evidence_total_ms", "budget_cap_ms"] v
  let entries ← reqField kvs "entries" (parseListVal decodeComputeEntry)
  let rawEvidenceTotalMs ← reqField kvs "raw_evidence_total_ms" parseNatVal
  let budgetCapMs ← reqField kvs "budget_cap_ms" parseNatVal
  return { entries, rawEvidenceTotalMs, budgetCapMs }

def decodeStagedManifest (v : Value) : Except String StagedManifest := do
  let kvs ← asObj ["stage_kind", "expected_frozen_artifacts", "staged_artifacts", "compute_ledger"] v
  let stageKind ← parseStageKindStr (← reqField kvs "stage_kind" parseStringVal)
  let expectedFrozenArtifacts ← reqField kvs "expected_frozen_artifacts" (parseListVal decodeFrozenEntry)
  let stagedArtifacts ← reqField kvs "staged_artifacts" (parseListVal decodeStagedArtifact)
  let computeLedger ← reqField kvs "compute_ledger" decodeComputeLedger
  return { stageKind, expectedFrozenArtifacts, stagedArtifacts, computeLedger }

def decodeStageManifestInput (v : Value) : Except String StageManifestInput := do
  let kvs ← asObj ["stage_kind", "expected_frozen_artifacts", "compute_ledger"] v
  let stageKind? ← match kvs.find? (fun p => p.1 == "stage_kind") with
    | some (_, sv) => some <$> (parseStringVal sv >>= parseStageKindStr)
    | none => pure none
  let expectedFrozenArtifacts ← reqField kvs "expected_frozen_artifacts" (parseListVal decodeFrozenEntry)
  let computeLedger ← reqField kvs "compute_ledger" decodeComputeLedger
  return { stageKind?, expectedFrozenArtifacts, computeLedger }

def formatSeedError : SeedError → String
  | .emptySeedLedger => "empty_seed_ledger"
  | .blankSeedOrigin s => s!"blank_seed_origin:{s}"
  | .duplicateSeed s => s!"duplicate_seed:{s}"
  | .crossNamespaceCollision s => s!"cross_namespace_collision:{s}"
  | .retiredHoldoutReuse s => s!"retired_holdout_reuse:{s}"
  | .retiredHoldoutDropped s => s!"retired_holdout_dropped:{s}"

def formatSeedRetireError : SeedRetireError → String
  | .emptyRetirementRequest => "empty_retirement_request"
  | .duplicateRetirementRequest s => s!"duplicate_retirement_request:{s}"
  | .seedNotFound s => s!"seed_not_found:{s}"
  | .nonHoldoutSeed s ns => s!"non_holdout_seed:{s}:{formatNamespace ns}"
  | .alreadyRetired s => s!"already_retired:{s}"
  | .invalidSeedLedger err => s!"invalid_seed_ledger:{formatSeedError err}"

def formatSeedSummary (active : List SeedEntry) (retired : List UInt64) : String :=
  let exp := (active.filter (·.seedNamespace == .exploratory)).length
  let hold := (active.filter (·.seedNamespace == .blindHoldout)).length
  let sealed := (active.filter (·.seedNamespace == .sealedTarget)).length
  s!"exploratory={exp} blind_holdout={hold} sealed_target={sealed} retired_holdout={retired.length}"

def formatSourceSummary (records : List PriorArtRecord) : String :=
  let unread := (records.filter (·.state == .unread)).length
  let abs := (records.filter (·.state == .abstractOnly)).length
  let rv := (records.filter (·.state == .readVerified)).length
  s!"unread={unread} abstract_only={abs} read_verified={rv} total={records.length}"

def formatPriorArtError : PriorArtError → String
  | .blankSearchScope => "blank_search_scope"
  | .blankSourceId => "blank_source_id"
  | .duplicateSourceId s => s!"duplicate_source_id:{s}"
  | .blankRevisionPin s => s!"blank_revision_pin:{s}"
  | .missingProvenance s => s!"missing_provenance:{s}"
  | .invalidSha256 s => s!"invalid_sha256:{s}"
  | .blankInspectedSpan s => s!"blank_inspected_span:{s}"
  | .unexpectedProvenance s => s!"unexpected_provenance:{s}"
  | .missingPreviousSource s => s!"missing_previous_source:{s}"
  | .revisionPinChanged s => s!"revision_pin_changed:{s}"
  | .priorArtDowngrade s => s!"prior_art_downgrade:{s}"
  | .provenanceChanged s => s!"provenance_changed:{s}"
  | .unknownPriorArtReference s => s!"unknown_prior_art_reference:{s}"
  | .citationRevisionMismatch s => s!"citation_revision_mismatch:{s}"
  | .citationSha256Mismatch s => s!"citation_sha256_mismatch:{s}"
  | .citationRequiresReadVerified s => s!"citation_requires_read_verified:{s}"
  | .unreadPredatingSource s => s!"unread_predating_source:{s}"

def formatOutcomeError : OutcomeError → String
  | .governance .blankTargetProject => "blank_target_project"
  | .governance .invalidTargetProject => "invalid_target_project"
  | .governance .targetSelfImprovement => "target_self_improvement"
  | .governance (.campaignNotActive st) => s!"campaign_not_active:{reprStr st}"
  | .governance .integrityViolationPresent => "integrity_violation_present"
  | .governance .blankActorId => "blank_actor_id"
  | .governance (.missingRequiredActorRole r) => s!"missing_required_actor_role:{reprStr r}"
  | .governance (.roleOverlap a) => s!"role_overlap:{a}"
  | .governance .blankFinalPacketId => "blank_final_packet_id"
  | .governance .blankReviewField => "blank_review_field"
  | .governance (.unassignedReferee r) => s!"unassigned_referee:{r}"
  | .governance (.duplicateRefereeOnPacket p r) => s!"duplicate_referee_on_packet:{p}:{r}"
  | .governance (.disqualifyingVerdictPresent p r) => s!"disqualifying_verdict_present:{p}:{r}"
  | .governance (.invalidRepairableDefects p r) => s!"invalid_repairable_defects:{p}:{r}"
  | .governance (.unsettledRepairableDefect p r) => s!"unsettled_repairable_defect:{p}:{r}"
  | .governance (.unresolvedPriorDefect d) => s!"unresolved_prior_defect:{d}"
  | .governance (.insufficientAcceptedReferees req act) => s!"insufficient_accepted_referees:{req}:{act}"
  | .claim .emptyEpistemicStatus => "empty_epistemic_status"
  | .claim (.invalidEpistemicStatus s) => s!"invalid_epistemic_status:{reprStr s}"
  | .claim .missingQualifyingEpistemicStatus => "missing_qualifying_epistemic_status"
  | .claim (.invalidNoveltyForOutcome n o) => s!"invalid_novelty_for_outcome:{reprStr n}:{reprStr o}"
  | .claim .missingFrozenHypothesis => "missing_frozen_hypothesis"
  | .claim .failedHoldoutForDiscovery => "failed_holdout_for_discovery"
  | .claim (.missingConfirmatoryVerification m) => s!"missing_confirmatory_verification:{reprStr m}"
  | .claim .missingRivalSteelman => "missing_rival_steelman"
  | .claim (.unreadPredatingSourcesRemain n) => s!"unread_predating_sources_remain:{n}"
  | .claim .missingPriorArtGrounding => "missing_prior_art_grounding"
  | .claim .missingCausalDiagnosis => "missing_causal_diagnosis"
  | .claim (.missingSiblingCausalDiagnosis h) => s!"missing_sibling_causal_diagnosis:{h}"
  | .claim .missingReproductionSpec => "missing_reproduction_spec"

def formatCleanRoomError : CleanRoomError → String
  | .emptyExpectedFrozenArtifacts => "empty_expected_frozen_artifacts"
  | .duplicateArtifactPath p => s!"duplicate_artifact_path:{p}"
  | .invalidArtifactSha256 p => s!"invalid_artifact_sha256:{p}"
  | .hygieneViolation (.unsafeArtifactPath a) => s!"unsafe_artifact_path:{a}"
  | .hygieneViolation (.forbiddenArtifactKind a k) => s!"forbidden_artifact_kind:{a}:{reprStr k}"
  | .hygieneViolation (.localPathLeak a m) => s!"local_path_leak:{a}:{m}"
  | .hygieneViolation (.secretLeak a m) => s!"secret_leak:{a}:{m}"
  | .hygieneViolation (.embeddedAntiAnchoring a m) => s!"embedded_anti_anchoring:{a}:{m}"
  | .hygieneViolation (.exclamationFraming a) => s!"exclamation_framing:{a}"
  | .hygieneViolation (.missingFrozenArtifact a) => s!"missing_frozen_artifact:{a}"
  | .hygieneViolation (.unmanifestedStagedArtifact a) => s!"unmanifested_staged_artifact:{a}"
  | .hygieneViolation (.artifactIntegrityMismatch a) => s!"artifact_integrity_mismatch:{a}"
  | .zeroBudgetCap => "zero_budget_cap"
  | .blankComputeField r => s!"blank_compute_field:{r}"
  | .duplicateComputeRunId r => s!"duplicate_compute_run_id:{r}"
  | .computeLedgerMismatch i raw => s!"compute_ledger_mismatch:{i}:{raw}"
  | .computeBudgetExceeded a c => s!"compute_budget_exceeded:{a}:{c}"

def formatOutcomeKind : OutcomeKind → String
  | .verifiedDiscoveryCandidate => "verified_discovery_candidate"
  | .provedObstructionOrNegativeLesson => "proved_obstruction_or_negative_lesson"
  | .verifiedPriorArtBaseline => "verified_prior_art_baseline"

def mergePriorArtRecords (existing incoming : List PriorArtRecord) : List PriorArtRecord :=
  let incomingIds := incoming.map (·.sourceId)
  let kept := existing.filter fun r => !incomingIds.contains r.sourceId
  kept ++ incoming

def proposeDisjointSeeds (used : List UInt64) (start : UInt64) (count : Nat) :
    Except String (List UInt64) :=
  let rec go (fuel rem : Nat) (cur : UInt64) (acc : List UInt64) : Except String (List UInt64) :=
    match rem, fuel with
    | 0, _ => .ok acc.reverse
    | _ + 1, 0 => .error "seed space exhausted"
    | r + 1, fuel' + 1 =>
      if used.contains cur || acc.contains cur then
        if cur == UInt64.ofNat (UInt64.size - 1) then .error "seed space exhausted"
        else go fuel' (r + 1) (cur + 1) acc
      else
        if r == 0 then .ok (cur :: acc).reverse
        else if cur == UInt64.ofNat (UInt64.size - 1) then .error "seed space exhausted"
        else go fuel' r (cur + 1) (cur :: acc)
  go (used.length + count + 1) count start []

def parseFlagMap (boolFlags allowed : List String) (args : List String) :
    Except String (List (String × String) × List String × List String) :=
  let rec go (kv : List (String × String)) (bf pos : List String) :
      List String → Except String (List (String × String) × List String × List String)
    | [] => .ok (kv.reverse, bf.reverse, pos.reverse)
    | a :: rest =>
      if boolFlags.contains a then
        if bf.contains a then .error s!"duplicate flag '{a}'" else go kv (a :: bf) pos rest
      else if a != "-" && a.startsWith "--" then
        if !allowed.contains a then .error s!"unknown flag '{a}'"
        else if kv.any (·.1 == a) then .error s!"duplicate flag '{a}'"
        else match rest with
        | [] => .error s!"missing value after '{a}'"
        | v :: tail => go ((a, v) :: kv) bf pos tail
      else go kv bf (a :: pos) rest
  go [] [] [] args

def reqFlag (kv : List (String × String)) (k : String) : Except String String :=
  match kv.find? (·.1 == k) with
  | some (_, v) => .ok v
  | none => .error s!"missing required flag '{k}'"

def optFlag (kv : List (String × String)) (k : String) : Option String :=
  (kv.find? (·.1 == k)).map Prod.snd

def parsePosNat (flag raw : String) : Except String Nat :=
  match raw.toNat? with
  | some n => if n > 0 then .ok n else .error s!"{flag} must be >= 1"
  | none => .error s!"invalid {flag} '{raw}'"

def pathPrefixes (rel : String) : List String :=
  let segs := rel.splitOn "/"
  let rec go (acc : String) : List String → List String
    | [] | [_] => []
    | s :: rest =>
      let next := if acc.isEmpty then s else acc ++ "/" ++ s
      next :: go next rest
  go "" segs

def stripTrailingSlashes (p : String) : String :=
  let cs := p.toList.reverse.dropWhile (· == '/') |>.reverse
  if cs.isEmpty && !p.isEmpty then "/" else String.ofList cs

end Arda.Json
