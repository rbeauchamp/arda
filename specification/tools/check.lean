module

import Lake.Load.Package
import LeanIntent.Cone
import LeanIntent.CodeAudit
import LeanIntent.Confirmation.Read
import LeanIntent.Implementation.Read
import LeanIntent.Required.Read
import ArdaSpecification

open Lean
open LeanIntent

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def recordNames : List Name :=
  [ `ArdaSpecification.Records.validateSeedsRecord
  , `ArdaSpecification.Records.validatePriorArtRecord
  , `ArdaSpecification.Records.validateCampaignOutcomeRecord
  , `ArdaSpecification.Records.validateCleanRoomRecord ]

def excludedWitnessModels : List Name :=
  [ `ArdaSpecification.Adequacy.validateSeedsModel
  , `ArdaSpecification.Adequacy.validateSeedsModelWith
  , `ArdaSpecification.Adequacy.validatePriorArtModel
  , `ArdaSpecification.Adequacy.validatePriorArtModelWith
  , `ArdaSpecification.Adequacy.validateCampaignOutcomeModel
  , `ArdaSpecification.Adequacy.validateCampaignOutcomeModelWith
  , `ArdaSpecification.Adequacy.validateCleanRoomModel
  , `ArdaSpecification.Adequacy.validateCleanRoomModelWith ]

def hasCodeAuditTarget (ci : ConstantInfo) : Bool :=
  let consts := ci.type.getUsedConstants
  consts.contains ``LeanIntent.Verdicts ||
    consts.contains ``LeanIntent.WitnessVerdicts ||
    consts.contains ``LeanIntent.HasCode ||
    consts.contains ``LeanIntent.ExactCode

def specCheckTargets (env : Environment) : List Name :=
  env.constants.fold (init := []) fun acc n ci =>
    let s := n.toString
    if (s.startsWith "ArdaSpecification." || s.startsWith "Arda.") && !n.isInternal then
      match ci with
      | .defnInfo _ | .thmInfo _ => n :: acc
      | _ => acc
    else acc

def checkConstantAxioms (n : Name) : CoreM Unit := do
  let env ← getEnv
  unless (env.find? n).isSome do
    throwError "axiom audit target {n} is missing from environment"
  let axioms ← collectAxioms n
  for ax in axioms do
    unless allowedAxioms.contains ax do
      throwError "disallowed axiom {ax} used by {n}"

def checkAxioms (built : Array Name) : CoreM Nat := do
  let env ← getEnv
  let targets := specCheckTargets env
  if targets.isEmpty then
    throwError "discovered zero ArdaSpecification axiom targets"
  for n in targets do
    checkConstantAxioms n
  for modName in built do
    let some modIdx := env.getModuleIdx? modName
      | throwError "built specification module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    for ci in modData.constants do
      match ci with
      | .defnInfo _ | .thmInfo _ =>
        checkConstantAxioms ci.name
      | .axiomInfo _ =>
        throwError "disallowed axiom declaration {ci.name} in {modName}"
      | .opaqueInfo _ =>
        throwError "disallowed opaque declaration {ci.name} in {modName}"
      | _ => pure ()
  pure targets.length

def loadLibModules (pkgDir : System.FilePath) (libName : Name) : IO (Array Name) := do
  let out ← IO.Process.output {
    cmd := "lake"
    args := #["query", "--json", s!"@/{libName}:modules"]
    cwd := some pkgDir
  }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"lake query failed for {libName} in {pkgDir}:\n{out.stderr}"
  match Required.Read.queryModules out.stdout with
  | .ok ms =>
    if ms.isEmpty then
      throw <| IO.userError s!"lake query returned zero modules for {libName} in {pkgDir}"
    return ms
  | .error err => throw <| IO.userError s!"invalid lake module list for {libName}: {err}"

def loadPackages (cwd parentDir : System.FilePath) : IO (Lake.Package × Lake.Package) := do
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let some lean := lean? | throw <| IO.userError "Lake found no Lean installation"
  let some lake := lake? | throw <| IO.userError "Lake found no Lake installation"
  let lakeEnv ← match ← (Lake.Env.compute lake lean elan?).toBaseIO with
    | .ok e => pure e
    | .error err => throw <| IO.userError err
  let some parentPkg ← (Lake.loadPackage {
    lakeEnv, wsDir := parentDir, relConfigFile := "lakefile.toml", configLang? := some .toml
  }).toBaseIO
    | throw <| IO.userError s!"Lake could not load {parentDir / "lakefile.toml"}"
  let some specPkg ← (Lake.loadPackage {
    lakeEnv, wsDir := cwd, relConfigFile := "lakefile.toml", configLang? := some .toml
  }).toBaseIO
    | throw <| IO.userError s!"Lake could not load {cwd / "lakefile.toml"}"
  return (parentPkg, specPkg)

public unsafe def main (args : List String) : IO Unit := do
  unless args.isEmpty do
    throw <| IO.userError s!"unexpected spec-check arguments: {args}"
  let cwd ← IO.currentDir
  let parentDir := cwd / ".."
  let (parentPkg, specPkg) ← loadPackages cwd parentDir
  initSearchPath (← findSysroot) [specPkg.leanLibDir, parentPkg.leanLibDir]
  enableInitializersExecution
  let built ← loadLibModules cwd `ArdaSpecification
  let mods : Array Import :=
    #[ { module := `Arda.Types, importAll := true }
     , { module := `ArdaSpecification, importAll := true } ]
  let env ← importModules mods {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<check>", fileMap := default }
  let ((auditCount, axCount, awaitingCount), _) ←
      (Meta.MetaM.run' (do
    for recName in recordNames do
      Cone.requireIndependent recName excludedWitnessModels
    let auditTargets := env.constants.fold (init := []) fun acc n ci =>
      let userName := privateToUserName n
      if userName.toString.startsWith "ArdaSpecification." && !userName.isInternal &&
          hasCodeAuditTarget ci then
        n :: acc
      else acc
    unless auditTargets.length ≥ 8 do
      throwError "expected at least 8 CodeAudit targets (4 Verdicts + 4 WitnessVerdicts), found {auditTargets.length}"
    for tgt in auditTargets do
      CodeAudit.requireCodes tgt
    let ownersLogs ← Confirmation.Read.declaredIn built ``LeanIntent.OwnersLog
    unless ownersLogs.isEmpty do
      throwError "unexpected OwnersLog declaration(s) in built specification: {ownersLogs.toList}"
    let implemented ← Implementation.Read.check built
    unless implemented.findings.isEmpty do
      throwError "implementation findings: {repr implemented.findings}"
    unless implemented.implementations.isEmpty do
      throwError "unexpected Phase 1 implementation declarations: {repr implemented.implementations}"
    unless implemented.awaiting.length == recordNames.length do
      throwError "awaiting count mismatch: expected {recordNames.length}, got {implemented.awaiting.length}"
    let axCount ← checkAxioms built
    pure (auditTargets.length, axCount, implemented.awaiting.length)
    : Meta.MetaM (Nat × Nat × Nat))).toIO ctx { env := env }
  IO.println s!"spec-check ok (Phase 1 sealed): records={recordNames.length} code_audited={auditCount} awaiting={awaitingCount} axiom_checked={axCount}"
