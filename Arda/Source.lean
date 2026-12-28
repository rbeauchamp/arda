module

public import Arda.Seed

@[expose] public section

namespace Arda.Source

def priorArtRank : PriorArtState → Nat
  | .unread => 0
  | .abstractOnly => 1
  | .readVerified => 2

def recordErrors (r : PriorArtRecord) : List PriorArtError :=
  let idErrs := if hasNonWhitespace r.sourceId then [] else [.blankSourceId]
  let pinErrs := if hasNonWhitespace r.revisionPin then [] else [.blankRevisionPin r.sourceId]
  let provErrs :=
    match r.state with
    | .readVerified =>
      let shaErrs :=
        match r.provenanceSha256 with
        | none => [.missingProvenance r.sourceId]
        | some h => if isSha256Hex h then [] else [.invalidSha256 r.sourceId]
      let spanErrs :=
        match r.inspectedSpan with
        | none => [.missingProvenance r.sourceId]
        | some sp => if hasNonWhitespace sp then [] else [.blankInspectedSpan r.sourceId]
      shaErrs ++ spanErrs
    | .unread | .abstractOnly =>
      if r.provenanceSha256.isSome || r.inspectedSpan.isSome then
        [.unexpectedProvenance r.sourceId]
      else
        []
  idErrs ++ pinErrs ++ provErrs

def monotonicErrors (records : List PriorArtRecord) (prev : PriorArtRecord) : List PriorArtError :=
  let matched := records.filter fun curr => curr.sourceId == prev.sourceId
  if matched.isEmpty then
    [.missingPreviousSource prev.sourceId]
  else
    matched.flatMap fun curr =>
      let pinErrs :=
        if curr.revisionPin == prev.revisionPin then [] else [.revisionPinChanged prev.sourceId]
      let rankErrs :=
        if priorArtRank curr.state < priorArtRank prev.state then
          [.priorArtDowngrade prev.sourceId]
        else
          []
      let provErrs :=
        if prev.state == .readVerified &&
            (curr.provenanceSha256 != prev.provenanceSha256 ||
              curr.inspectedSpan != prev.inspectedSpan) then
          [.provenanceChanged prev.sourceId]
        else
          []
      pinErrs ++ rankErrs ++ provErrs

def citationErrors (records : List PriorArtRecord) (cit : PriorArtCitation) : List PriorArtError :=
  let matched := records.filter fun r => r.sourceId == cit.sourceId
  if matched.isEmpty then
    [.unknownPriorArtReference cit.sourceId]
  else
    matched.flatMap fun r =>
      let pinErrs :=
        match cit.pinnedRevisionPin with
        | none => []
        | some pin => if r.revisionPin == pin then [] else [.citationRevisionMismatch cit.sourceId]
      let shaErrs :=
        match cit.pinnedSha256 with
        | none => []
        | some h =>
          if isSha256Hex h && r.provenanceSha256 == some h then
            []
          else
            [.citationSha256Mismatch cit.sourceId]
      let rvErrs :=
        if cit.requiresReadVerified && r.state != .readVerified then
          [.citationRequiresReadVerified cit.sourceId]
        else
          []
      pinErrs ++ shaErrs ++ rvErrs

def validatePriorArt (audit : PriorArtAudit) : CheckVerdict PriorArtError :=
  let scopeErrs := if hasNonWhitespace audit.searchScope then [] else [.blankSearchScope]
  let ids := audit.records.map (·.sourceId)
  let dupErrs := ids.filterMap fun sid =>
    if ids.count sid ≥ 2 then some (.duplicateSourceId sid) else none
  let recErrs := audit.records.flatMap recordErrors
  let monoErrs := audit.previousRecords.flatMap (monotonicErrors audit.records)
  let citErrs := audit.citations.flatMap (citationErrors audit.records)
  let zeroErrs :=
    if audit.requiresZeroUnreadPredating then
      audit.records.filterMap fun r =>
        if r.predatesClaim && r.state != .readVerified then
          some (.unreadPredatingSource r.sourceId)
        else
          none
    else
      []
  verdictOfErrors (scopeErrs ++ dupErrs ++ recErrs ++ monoErrs ++ citErrs ++ zeroErrs)

end Arda.Source
