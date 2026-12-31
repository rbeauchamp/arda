module

public import Arda.Seed

@[expose] public section

namespace Arda.Hygiene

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

def isPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixChars as bs

def isInfixChars (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | c :: cs => isPrefixChars needle (c :: cs) || isInfixChars needle cs

def containsMarkerCI (marker text : String) : Bool :=
  isInfixChars (marker.toList.map Char.toLower) (text.toList.map Char.toLower)

def isSafePathChar (c : Char) : Bool :=
  32 ≤ c.toNat && c.toNat ≤ 126 && c != '/' && c != ':' && c != '\\'

def isSafePathSegment (seg : List Char) : Bool :=
  !seg.isEmpty &&
  seg != ['.'] &&
  seg != ['.', '.'] &&
  (seg.head?.map (!·.isWhitespace)).getD false &&
  (seg.reverse.head?.map (!·.isWhitespace)).getD false &&
  seg.all isSafePathChar

def isSafeRelativePath (p : String) : Bool :=
  let segs := splitSlash p.toList
  !segs.isEmpty && segs.all isSafePathSegment

def isAllowedArtifactKind : StageKind → ArtifactKind → Bool
  | _, .investigatorScratch => false
  | .publicHandoff, .rawHoldoutPayload => false
  | _, _ => true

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

def hasExclamationFraming (s : String) : Bool :=
  let cs := s.toList
  hasExclamationFramingAux cs.length true none cs

def itemizedDurationMs : List ComputeEntry → Nat
  | [] => 0
  | e :: rest => e.durationMs + itemizedDurationMs rest

def validateCleanRoom (m : StagedManifest) : CheckVerdict CleanRoomError :=
  let emptyErrs := if m.expectedFrozenArtifacts.isEmpty then [.emptyExpectedFrozenArtifacts] else []
  let expPaths := m.expectedFrozenArtifacts.map (·.path)
  let stgPaths := m.stagedArtifacts.map (·.path)
  let dupExpErrs := (duplicateElems expPaths).map .duplicateArtifactPath
  let dupStgErrs := (duplicateElems stgPaths).map .duplicateArtifactPath
  let expErrs := m.expectedFrozenArtifacts.flatMap fun f =>
    (if isSafeRelativePath f.path then [] else [.hygieneViolation (.unsafeArtifactPath f.path)]) ++
    (if isSha256Hex f.expectedSha256 then [] else [.invalidArtifactSha256 f.path]) ++
    (if isAllowedArtifactKind m.stageKind f.kind then [] else [.hygieneViolation (.forbiddenArtifactKind f.path f.kind)]) ++
    (if stgPaths.contains f.path then [] else [.hygieneViolation (.missingFrozenArtifact f.path)])
  let stgErrs := m.stagedArtifacts.flatMap fun a =>
    (if isSafeRelativePath a.path then [] else [.hygieneViolation (.unsafeArtifactPath a.path)]) ++
    (if isSha256Hex a.contentSha256 then [] else [.invalidArtifactSha256 a.path]) ++
    (if isAllowedArtifactKind m.stageKind a.kind then [] else [.hygieneViolation (.forbiddenArtifactKind a.path a.kind)]) ++
    (if expPaths.contains a.path then [] else [.hygieneViolation (.unmanifestedStagedArtifact a.path)]) ++
    (localPathMarkers.filterMap fun mk =>
      if containsMarkerCI mk a.content then some (.hygieneViolation (.localPathLeak a.path mk)) else none) ++
    (secretLeakMarkers.filterMap fun mk =>
      if containsMarkerCI mk a.content then some (.hygieneViolation (.secretLeak a.path mk)) else none) ++
    (if a.kind == .narrativeDoc && hasExclamationFraming a.content then
      [.hygieneViolation (.exclamationFraming a.path)] else []) ++
    (if a.kind == .narrativeDoc || a.kind == .primaryEvidence then
      antiAnchoringMarkers.filterMap fun mk =>
        if containsMarkerCI mk a.content then some (.hygieneViolation (.embeddedAntiAnchoring a.path mk)) else none
    else [])
  let matchErrs := m.expectedFrozenArtifacts.flatMap fun f =>
    m.stagedArtifacts.filterMap fun a =>
      if f.path == a.path && (a.kind != f.kind || a.contentSha256 != f.expectedSha256) then
        some (.hygieneViolation (.artifactIntegrityMismatch f.path))
      else
        none
  let cl := m.computeLedger
  let capErrs := if cl.budgetCapMs == 0 then [.zeroBudgetCap] else []
  let runIds := cl.entries.map (·.runId)
  let fieldErrs := cl.entries.filterMap fun e =>
    if hasNonWhitespace e.runId && hasNonWhitespace e.evidenceRef then none else some (.blankComputeField e.runId)
  let dupRunErrs := (duplicateElems runIds).map .duplicateComputeRunId
  let total := itemizedDurationMs cl.entries
  let sumErrs := if total == cl.rawEvidenceTotalMs then [] else [.computeLedgerMismatch total cl.rawEvidenceTotalMs]
  let budErrs := if cl.rawEvidenceTotalMs > cl.budgetCapMs then
    [.computeBudgetExceeded cl.rawEvidenceTotalMs cl.budgetCapMs] else []
  verdictOfErrors (emptyErrs ++ dupExpErrs ++ dupStgErrs ++ expErrs ++ stgErrs ++ matchErrs ++
    capErrs ++ fieldErrs ++ dupRunErrs ++ sumErrs ++ budErrs)

end Arda.Hygiene
