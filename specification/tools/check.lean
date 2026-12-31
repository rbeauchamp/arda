module

import Lake.Load.Package
import LeanIntent.Cone
import LeanIntent.CodeAudit
import LeanIntent.Confirmation.Read
import LeanIntent.Implementation.Read
import LeanIntent.Required.Lake
import LeanIntent.Required.Read
import LeanIntent.Execution.Lake
import LeanIntent.Execution.Read
import ArdaSpecification

open Lean
open LeanIntent

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

def recordNames : List Name :=
  [ `ArdaSpecification.Records.validateSeedsRecord
  , `ArdaSpecification.Records.retireHoldoutSeedsRecord
  , `ArdaSpecification.Records.validatePriorArtRecord
  , `ArdaSpecification.Records.validateCampaignOutcomeRecord
  , `ArdaSpecification.Records.validateCleanRoomRecord ]

def implModules : List Name :=
  [ `Arda.Seed
  , `Arda.Source
  , `Arda.Campaign
  , `Arda.Hygiene ]

def hasMatchComponent : Name → Bool
  | .anonymous => false
  | .str parent s => s.startsWith "match_" || hasMatchComponent parent
  | .num parent _ => hasMatchComponent parent

def isExcludedImplName (userName : Name) : Bool :=
  hasMatchComponent userName ||
  match userName with
  | .str _ last =>
      last == "mk" || last == "inj" || last == "injEq" ||
      last == "rec" || last == "recOn" || last == "casesOn" ||
      last == "noConfusion" || last == "noConfusionType" ||
      last == "sizeOf_spec" || last == "elim" ||
      last == "below" || last == "ibelow" ||
      last == "brecOn" || last == "binductionOn"
  | _ => false

def implDecls (env : Environment) : CoreM (List Name) := do
  let mut acc : List Name := []
  for modName in implModules do
    let some modIdx := env.getModuleIdx? modName
      | throwError "implementation module {modName} is not imported in environment"
    let some modData := env.header.moduleData[modIdx.toNat]?
      | throwError "missing moduleData for {modName}"
    let mut modCount := 0
    for ci in modData.constants do
      match ci with
      | .defnInfo _ | .thmInfo _ | .opaqueInfo _ | .axiomInfo _ =>
        let userName := privateToUserName ci.name
        if env.isProjectionFn ci.name || userName.isInternalDetail ||
            isExcludedImplName userName then
          pure ()
        else
          unless (env.find? ci.name).isSome do
            throwError "implementation constant {ci.name} from {modName} is missing from environment"
          acc := ci.name :: acc
          modCount := modCount + 1
      | _ => pure ()
    if modCount == 0 then
      throwError "no implementation declarations found in {modName}"
  return acc.reverse

section ExpectedRequired

open ArdaSpecification.Adequacy
open ArdaSpecification.Comparison
open ArdaSpecification.Refinement

def expectedRequired : List (Name × Name × List Name) :=
  [ (``ArdaSpecification.Required.validateSeedsRequired,
      ``ArdaSpecification.Deliverables.validateSeedsDeliverable,
      [ ``validateSeeds_o2, ``validateSeeds_o2Run, ``validateSeeds_o3
      , ``validateSeeds_o4, ``validateSeeds_o5
      , ``seeds_compare_valid_allocation
      , ``seeds_compare_exploratory_holdout_overlap
      , ``seeds_compare_retired_prior_overlap
      , ``seeds_compare_monotonic_retirement_dropped
      , ``seeds_compare_zero_seed_separation
      , ``validateSeeds_not_o5_eq
      , ``validateSeeds_verdicts
      , ``validateSeeds_oPair_whole
      , ``validateSeeds_perInput_pairOf, ``validateSeeds_perInput_oPair
      , ``validateSeeds_whole_witnessVerdicts
      , ``validateSeeds_extraTest_attack_fails, ``validateSeeds_refuseGood_attack_fails
      , ``validateSeeds_healthy_owed, ``validateSeeds_positive_model
      , ``validateSeeds_negative_model, ``validateSeeds_outside_healthy
      , ``validateSeeds_reason_classified
      , ``validateSeeds_refuses_cross_namespace_collision
      , ``validateSeeds_refuses_retired_holdout_reuse
      , ``validateSeeds_refuses_retired_holdout_dropped
      , ``validateSeeds_admits_retired_only_ledger
      , ``validateSeeds_refuses_completely_empty_ledger
      , ``validateSeeds_meets, ``validateSeeds_fulfilled, ``validateSeeds_refines ])
  , (``ArdaSpecification.Required.retireHoldoutSeedsRequired,
      ``ArdaSpecification.Deliverables.retireHoldoutSeedsDeliverable,
      [ ``retireHoldoutSeeds_o2, ``retireHoldoutSeeds_o2Run, ``retireHoldoutSeeds_o3
      , ``retireHoldoutSeeds_o4, ``retireHoldoutSeeds_o5
      , ``retire_compare_valid_step
      , ``retire_compare_already_retired_refused
      , ``retire_compare_empty_request_refused
      , ``retire_compare_duplicate_request_refused
      , ``retire_compare_non_holdout_separation
      , ``retireHoldoutSeeds_not_o5_eq
      , ``retireHoldoutSeeds_verdicts
      , ``retireHoldoutSeeds_oPair_whole
      , ``retireHoldoutSeeds_perInput_pairOf, ``retireHoldoutSeeds_perInput_oPair
      , ``retireHoldoutSeeds_whole_witnessVerdicts
      , ``retireHoldoutSeeds_extraTest_attack_fails, ``retireHoldoutSeeds_refuseGood_attack_fails
      , ``retireHoldoutSeeds_healthy_owed, ``retireHoldoutSeeds_positive_model
      , ``retireHoldoutSeeds_negative_model, ``retireHoldoutSeeds_outside_healthy
      , ``retireHoldoutSeeds_reason_classified
      , ``retireHoldoutSeeds_admitted_monotone_and_valid
      , ``retireHoldoutSeeds_refuses_empty
      , ``retireHoldoutSeeds_refuses_duplicate_request
      , ``retireHoldoutSeeds_refuses_missing
      , ``retireHoldoutSeeds_refuses_non_holdout
      , ``retireHoldoutSeeds_refuses_already_retired
      , ``retireHoldoutSeeds_refuses_invalid_pre_ledger
      , ``retireHoldoutSeeds_admits_valid_single_and_all_holdout
      , ``retireHoldoutSeeds_meets, ``retireHoldoutSeeds_fulfilled, ``retireHoldoutSeeds_refines ])
  , (``ArdaSpecification.Required.validatePriorArtRequired,
      ``ArdaSpecification.Deliverables.validatePriorArtDeliverable,
      [ ``validatePriorArt_o2, ``validatePriorArt_o2Run, ``validatePriorArt_o3
      , ``validatePriorArt_o4, ``validatePriorArt_o5
      , ``priorArt_compare_valid_ledger
      , ``priorArt_compare_wrong_citation_pc06
      , ``priorArt_compare_wrong_pinned_sha256
      , ``priorArt_compare_sm2_downgrade
      , ``priorArt_compare_objective_zero_unread_boundary_separation
      , ``validatePriorArt_not_o5_eq
      , ``validatePriorArt_verdicts
      , ``validatePriorArt_oPair_whole
      , ``validatePriorArt_perInput_pairOf, ``validatePriorArt_perInput_oPair
      , ``validatePriorArt_whole_witnessVerdicts
      , ``validatePriorArt_extraTest_attack_fails, ``validatePriorArt_refuseGood_attack_fails
      , ``validatePriorArt_healthy_owed, ``validatePriorArt_positive_model
      , ``validatePriorArt_negative_model, ``validatePriorArt_outside_healthy
      , ``validatePriorArt_reason_classified
      , ``validatePriorArt_refuses_downgrade
      , ``validatePriorArt_refuses_unknown_reference
      , ``validatePriorArt_refuses_citation_sha256_mismatch
      , ``validatePriorArt_refuses_unread_predating
      , ``validatePriorArt_meets, ``validatePriorArt_fulfilled, ``validatePriorArt_refines ])
  , (``ArdaSpecification.Required.validateCampaignOutcomeRequired,
      ``ArdaSpecification.Deliverables.validateCampaignOutcomeDeliverable,
      [ ``validateCampaignOutcome_o2, ``validateCampaignOutcome_o2Run, ``validateCampaignOutcome_o3
      , ``validateCampaignOutcome_o4, ``validateCampaignOutcome_o5
      , ``outcome_compare_formal_discovery_valid
      , ``outcome_compare_self_target_arda
      , ``outcome_compare_disqualifying_preempts
      , ``outcome_compare_single_referee_discovery
      , ``outcome_compare_unresolved_prior_defect
      , ``outcome_compare_dropped_falsified_sibling
      , ``outcome_compare_parameter_retuning_discovery
      , ``outcome_compare_paused_cannot_handoff
      , ``outcome_compare_non_canonical_target_separation
      , ``validateCampaignOutcome_not_o5_eq
      , ``validateCampaignOutcome_verdicts
      , ``validateCampaignOutcome_oPair_whole
      , ``validateCampaignOutcome_perInput_pairOf, ``validateCampaignOutcome_perInput_oPair
      , ``validateCampaignOutcome_whole_witnessVerdicts
      , ``validateCampaignOutcome_extraTest_attack_fails, ``validateCampaignOutcome_refuseGood_attack_fails
      , ``validateCampaignOutcome_healthy_owed, ``validateCampaignOutcome_positive_model
      , ``validateCampaignOutcome_negative_model, ``validateCampaignOutcome_outside_healthy
      , ``validateCampaignOutcome_reason_classified
      , ``validateCampaignOutcome_disqualifying_preempts_handoff
      , ``validateCampaignOutcome_discovery_requires_two_referees
      , ``validateCampaignOutcome_refuses_self_improvement
      , ``validateCampaignOutcome_refuses_non_canonical_target
      , ``validateCampaignOutcome_refuses_role_overlap
      , ``validateCampaignOutcome_refuses_paused_or_halted
      , ``validateCampaignOutcome_refuses_failed_holdout_discovery
      , ``validateCampaignOutcome_refuses_non_structural_discovery
      , ``validateCampaignOutcome_refuses_unresolved_prior_defect
      , ``validateCampaignOutcome_refuses_arda_url_and_git_suffix
      , ``validateCampaignOutcome_meets, ``validateCampaignOutcome_fulfilled
      , ``validateCampaignOutcome_refines ])
  , (``ArdaSpecification.Required.validateCleanRoomRequired,
      ``ArdaSpecification.Deliverables.validateCleanRoomDeliverable,
      [ ``validateCleanRoom_o2, ``validateCleanRoom_o2Run, ``validateCleanRoom_o3
      , ``validateCleanRoom_o4, ``validateCleanRoom_o5
      , ``cleanRoom_compare_valid_stage
      , ``cleanRoom_compare_non_framing_bang_allowed
      , ``cleanRoom_compare_exclamation_framing_refused
      , ``cleanRoom_compare_local_path_leak_refused
      , ``cleanRoom_compare_evidence_projection_refused
      , ``cleanRoom_compare_scratch_refused
      , ``cleanRoom_compare_sha256_tamper_refused
      , ``cleanRoom_compare_public_raw_holdout_refused
      , ``cleanRoom_compare_unitemized_compute_gap_refused
      , ``cleanRoom_compare_compute_cap_refused
      , ``cleanRoom_compare_dot_slash_alias_separation
      , ``validateCleanRoom_not_o5_eq
      , ``validateCleanRoom_verdicts
      , ``validateCleanRoom_oPair_whole
      , ``validateCleanRoom_perInput_pairOf, ``validateCleanRoom_perInput_oPair
      , ``validateCleanRoom_whole_witnessVerdicts
      , ``validateCleanRoom_extraTest_attack_fails, ``validateCleanRoom_refuseGood_attack_fails
      , ``validateCleanRoom_healthy_owed, ``validateCleanRoom_positive_model
      , ``validateCleanRoom_negative_model, ``validateCleanRoom_outside_healthy
      , ``validateCleanRoom_reason_classified
      , ``validateCleanRoom_refuses_local_path_leak
      , ``validateCleanRoom_refuses_anti_anchoring
      , ``validateCleanRoom_refuses_exclamation_framing
      , ``validateCleanRoom_refuses_missing_frozen_artifact
      , ``validateCleanRoom_refuses_unmanifested_staged_artifact
      , ``validateCleanRoom_refuses_artifact_integrity_mismatch
      , ``validateCleanRoom_refuses_compute_ledger_mismatch
      , ``validateCleanRoom_refuses_compute_budget_exceeded
      , ``validateCleanRoom_refuses_unsafe_path
      , ``validateCleanRoom_refuses_unsafe_path_bypasses
      , ``validateCleanRoom_refuses_secret_leak
      , ``validateCleanRoom_refuses_public_raw_holdout
      , ``validateCleanRoom_priorRefereeVerdict_admits_quoted_markers
      , ``validateCleanRoom_priorRefereeVerdict_refuses_local_path_leak
      , ``validateCleanRoom_priorRefereeVerdict_refuses_secret_leak
      , ``validateCleanRoom_admits_code_span_bang
      , ``validateCleanRoom_refuses_prose_bang_outside_code
      , ``validateCleanRoom_meets, ``validateCleanRoom_fulfilled, ``validateCleanRoom_refines
      , ``validateCleanRoom_dupRunErrs_dedup ]) ]

end ExpectedRequired

def checkRequiredMembership (built : Array Name)
    (actual : List (Name × Implementation.Constant)) : MetaM Unit := do
  let expectedEntries := expectedRequired.map Prod.fst
  let expectedDelivs := expectedRequired.map (·.2.1)
  unless expectedDelivs.Nodup do
    throwError "duplicate deliverable in expectedRequired"
  let builtDelivs ← Confirmation.Read.declaredIn built ``LeanIntent.Deliverable
  unless (builtDelivs.qsort Name.lt).toList == (expectedDelivs.toArray.qsort Name.lt).toList do
    throwError "built deliverables mismatch expectedRequired deliverables"
  for (r, _) in actual do
    unless expectedEntries.contains r do
      throwError "unexpected Required entry in report: {r}"
  for (reqName, delivName, expectedThms) in expectedRequired do
    let ci ← getConstInfo reqName
    let reqType ← LeanIntent.Render.readWhnf ci.type
    unless reqType.isAppOfArity ``LeanIntent.Required 2 do
      throwError "{reqName} does not have type LeanIntent.Required <deliverable>"
    unless reqType.appArg!.consumeMData.isConstOf delivName do
      throwError "{reqName} is bound to wrong deliverable (expected {delivName})"
    unless expectedThms.Nodup do
      throwError "duplicate theorem in expectedRequired for {reqName}"
    let foundThms := actual.filterMap fun (r, c) => if r == reqName then some c.name else none
    for thm in expectedThms do
      unless foundThms.contains thm do
        throwError "missing required theorem {thm} under {reqName}"
    for thm in foundThms do
      unless expectedThms.contains thm do
        throwError "unexpected required theorem {thm} under {reqName}"
    unless foundThms.length == expectedThms.length do
      throwError "required theorem count mismatch under {reqName}: expected {expectedThms.length}, got {foundThms.length}"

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
    throwError "discovered zero ArdaSpecification/Arda axiom targets"
  for n in targets do
    checkConstantAxioms n
  for modName in built ++ (`Arda.Types :: implModules).toArray do
    let some modIdx := env.getModuleIdx? modName
      | throwError "built module {modName} is not imported in environment"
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
  let exes := Execution.lakeExecutables parentPkg
  let mods : Array Import :=
    #[ { module := `Arda.Types, importAll := true }
     , { module := `Arda.Seed, importAll := true }
     , { module := `Arda.Source, importAll := true }
     , { module := `Arda.Campaign, importAll := true }
     , { module := `Arda.Hygiene, importAll := true }
     , { module := `ArdaSpecification, importAll := true } ]
  let env ← importModules mods {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<check>", fileMap := default }
  let ((implCountDecls, auditCount, implCount, awaitingCount, reqCount, casesCount, execCount, notRunCount, axCount), _) ←
      (Meta.MetaM.run' (do
    let impl ← implDecls (← getEnv)
    for recName in recordNames do
      Cone.requireIndependent recName impl
    let auditTargets := env.constants.fold (init := []) fun acc n ci =>
      let userName := privateToUserName n
      if userName.toString.startsWith "ArdaSpecification." && !userName.isInternal &&
          hasCodeAuditTarget ci then
        n :: acc
      else acc
    unless auditTargets.length ≥ 10 do
      throwError "expected at least 10 CodeAudit targets (5 Verdicts + 5 WitnessVerdicts), found {auditTargets.length}"
    for tgt in auditTargets do
      CodeAudit.requireCodes tgt
    let ownersLogs ← Confirmation.Read.declaredIn built ``LeanIntent.OwnersLog
    unless ownersLogs.isEmpty do
      throwError "unexpected OwnersLog declaration(s) in built specification: {ownersLogs.toList}"
    let implemented ← Implementation.Read.check built
    unless implemented.findings.isEmpty do
      throwError "implementation findings: {repr implemented.findings}"
    unless implemented.awaiting.isEmpty do
      throwError "deliverables still awaiting implementation: {repr implemented.awaiting}"
    unless implemented.implementations.length == recordNames.length do
      throwError "implementation count mismatch: expected {recordNames.length}, got {implemented.implementations.length}"
    let required ← Required.Read.check built (Required.lakePackageId specPkg)
    unless required.findings.isEmpty do
      throwError "required-theorems findings:\n{"\n".intercalate (required.findings.map (·.message))}"
    unless required.deferredO2Run.isEmpty do
      throwError "deliverables still defer O2Run: {repr required.deferredO2Run}"
    unless required.unprovedComparisons.isEmpty do
      throwError "deliverables have unproved comparison directions: {repr required.unprovedComparisons}"
    unless required.casesComparisons.length == recordNames.length do
      throwError "expected {recordNames.length} concrete-cases blind comparisons, got {required.casesComparisons.length}"
    checkRequiredMembership built required.theorems
    let executed ← Execution.Read.checkStrict built exes
    unless executed.findings.isEmpty do
      throwError "execution findings: {repr executed.findings}"
    unless executed.notRun.isEmpty do
      throwError "deliverables not claimed by any executable: {repr executed.notRun}"
    unless executed.reached.length == recordNames.length do
      throwError "execution count mismatch: expected {recordNames.length}, got {executed.reached.length}"
    unless executed.reached.all (fun (_, exe, _) => exe == `arda) do
      throwError "unexpected executable in execution report: {repr executed.reached}"
    let axCount ← checkAxioms built
    pure (impl.length, auditTargets.length, implemented.implementations.length,
      implemented.awaiting.length, required.theorems.length,
      required.casesComparisons.length, executed.reached.length, executed.notRun.length, axCount)
    : Meta.MetaM (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat))).toIO ctx { env := env }
  IO.println s!"spec-check ok: records={recordNames.length} impl_excluded={implCountDecls} code_audited={auditCount} implemented={implCount} awaiting={awaitingCount} required_theorems={reqCount} blind_cases_records={casesCount} executed={execCount} library_not_run={notRunCount} axiom_checked={axCount}"
