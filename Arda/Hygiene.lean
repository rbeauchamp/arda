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

def hasExclamationFramingAux : Option Char → List Char → Bool
  | _, [] => false
  | prev, '!' :: rest =>
    let isNotEq := match rest with | '=' :: _ => true | _ => false
    let isImage := match rest with | '[' :: _ => true | _ => false
    let isAlert := prev == some '['
    if isNotEq || isImage || isAlert then
      hasExclamationFramingAux (some '!') rest
    else
      true
  | _, c :: rest => hasExclamationFramingAux (some c) rest

def hasExclamationFraming (s : String) : Bool :=
  hasExclamationFramingAux none s.toList

def itemizedDurationMs : List ComputeEntry → Nat
  | [] => 0
  | e :: rest => e.durationMs + itemizedDurationMs rest

def validateCleanRoom (m : StagedManifest) : CheckVerdict CleanRoomError :=
  let emptyErrs := if m.expectedFrozenArtifacts.isEmpty then [.emptyExpectedFrozenArtifacts] else []
  let expPaths := m.expectedFrozenArtifacts.map (·.path)
  let stgPaths := m.stagedArtifacts.map (·.path)
  let dupExpErrs := expPaths.filterMap fun p =>
    if expPaths.count p ≥ 2 then some (.duplicateArtifactPath p) else none
  let dupStgErrs := stgPaths.filterMap fun p =>
    if stgPaths.count p ≥ 2 then some (.duplicateArtifactPath p) else none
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
  let dupRunErrs := runIds.filterMap fun rid =>
    if runIds.count rid ≥ 2 then some (.duplicateComputeRunId rid) else none
  let total := itemizedDurationMs cl.entries
  let sumErrs := if total == cl.rawEvidenceTotalMs then [] else [.computeLedgerMismatch total cl.rawEvidenceTotalMs]
  let budErrs := if cl.rawEvidenceTotalMs > cl.budgetCapMs then
    [.computeBudgetExceeded cl.rawEvidenceTotalMs cl.budgetCapMs] else []
  verdictOfErrors (emptyErrs ++ dupExpErrs ++ dupStgErrs ++ expErrs ++ stgErrs ++ matchErrs ++
    capErrs ++ fieldErrs ++ dupRunErrs ++ sumErrs ++ budErrs)

end Arda.Hygiene
