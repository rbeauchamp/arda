module

@[expose] public section

namespace Arda.Help

def usageText : String :=
  "Usage:\n" ++
  "  arda --version | --help\n" ++
  "  arda seeds import --db <path> [--namespace <ns>] --origin <label> --campaign <id> [--retire-holdout] <file|->\n" ++
  "  arda seeds allocate --db <path> --namespace <ns> --origin <label> --campaign <id> --count <N> [--start <UInt64>] [--retire-holdout]\n" ++
  "  arda seeds retire --db <path> <file|->\n" ++
  "  arda seeds check --db <path>\n" ++
  "  arda sources upsert --db <path> --audit <json|->\n" ++
  "  arda sources check --db <path> [--audit <json|->]\n" ++
  "  arda check --seeds|--prior-art|--outcome|--clean-room <json|->\n" ++
  "  arda referee stage --manifest <json|-> --source-dir <dir> --out-dir <dir> [--stage-kind <kind>]\n" ++
  "  arda referee unseal --verdicts-dir <dir> --min-referees <N>\n" ++
  "  arda exec -- <cmd> [args...]\n" ++
  "\nRun 'arda <subcommand> --help' for JSON input schemas and enum values."

def seedInputHint : String :=
  "Seed input (<file|->): whitespace/newline UInt64s, JSON array [101,102], or {\"seeds\":[101,102]}.\n" ++
  "Namespaces (<ns>): exploratory | blind_holdout | sealed_target"

def seedsHelp : String :=
  "Usage:\n" ++
  "  arda seeds import --db <path> [--namespace <ns>] --origin <label> --campaign <id> [--retire-holdout] <file|->\n" ++
  "  arda seeds allocate --db <path> --namespace <ns> --origin <label> --campaign <id> --count <N> [--start <UInt64>] [--retire-holdout]\n" ++
  "  arda seeds retire --db <path> <file|->\n" ++
  "  arda seeds check --db <path>\n\n" ++
  seedInputHint ++ "\n" ++
  "Notes:\n" ++
  "  --retire-holdout requires blind_holdout (defaults --namespace to blind_holdout on seeds import).\n" ++
  "  seeds retire atomically transitions pre-allocated blind_holdout rows from retired=0 to retired=1.\n" ++
  "  ADMITTED prints: ADMITTED exploratory=<N> blind_holdout=<N> sealed_target=<N> retired_holdout=<N>"

def seedsImportHelp : String :=
  "Usage:\n" ++
  "  arda seeds import --db <path> [--namespace <ns>] --origin <label> --campaign <id> [--retire-holdout] <file|->\n\n" ++
  seedInputHint ++ "\n" ++
  "With --retire-holdout, imports previously spent blind_holdout seeds directly as retired=1 (--namespace defaults to blind_holdout)."

def seedsAllocateHelp : String :=
  "Usage:\n" ++
  "  arda seeds allocate --db <path> --namespace <ns> --origin <label> --campaign <id> --count <N> [--start <UInt64>] [--retire-holdout]\n\n" ++
  "Namespaces (<ns>): exploratory | blind_holdout | sealed_target\n" ++
  "--retire-holdout requires --namespace blind_holdout. Prints ADMITTED counts followed by allocated seeds."

def seedsRetireHelp : String :=
  "Usage:\n" ++
  "  arda seeds retire --db <path> <file|->\n\n" ++
  seedInputHint ++ "\n" ++
  "Atomically transitions matching pre-allocated blind_holdout rows from retired=0 to retired=1.\n" ++
  "Fails closed if any seed is missing, duplicated, non-blind_holdout, or already retired."

def seedsCheckHelp : String :=
  "Usage:\n" ++
  "  arda seeds check --db <path>\n\n" ++
  "Validates the persisted seeds table via Arda.Seed.validateSeeds and prints namespace/retirement counts."

def priorArtSchema : String :=
  "PriorArtAudit JSON schema:\n" ++
  "  {\"search_scope\":\"...\",\"records\":[{\"source_id\":\"S1\",\"revision_pin\":\"v1\"," ++
  "\"state\":\"unread|abstract_only|read_verified\",\"provenance_sha256\":null,\"inspected_span\":null," ++
  "\"predates_claim\":true}],\"previous_records\":[],\"citations\":[{\"source_id\":\"S1\"," ++
  "\"pinned_revision_pin\":null,\"pinned_sha256\":null,\"requires_read_verified\":false}]," ++
  "\"requires_zero_unread_predating\":false}\n" ++
  "States: unread | abstract_only | read_verified (read_verified requires 64-hex lowercase provenance_sha256 and non-blank inspected_span)."

def sourcesHelp : String :=
  "Usage:\n" ++
  "  arda sources upsert --db <path> --audit <json|->\n" ++
  "  arda sources check --db <path> [--audit <json|->]\n\n" ++
  priorArtSchema ++ "\n" ++
  "Without --audit, sources check validates the persisted sources table directly.\n" ++
  "ADMITTED prints: ADMITTED unread=<N> abstract_only=<N> read_verified=<N> total=<N>"

def checkSeedsSchema : String :=
  "SeedLedger JSON schema:\n" ++
  "  {\"entries\":[{\"seed\":101,\"namespace\":\"exploratory|blind_holdout|sealed_target\",\"origin\":\"exp-1\"}]," ++
  "\"retired_holdout_seeds\":[901],\"previous_retired_holdout_seeds\":[901]}"

def checkOutcomeSchema : String :=
  "CampaignOutcomeProposal JSON schema:\n" ++
  "  {\"governance\":{\"target_project\":\"owner/repo\",\"campaign_state\":\"active|paused_for_owner|handoff_ready|terminal_halt|aborted\"," ++
  "\"integrity_violation_detected\":false,\"actors\":[{\"actor_id\":\"a1\",\"role\":\"auth_or_resolver|investigator|blind_referee\"}]," ++
  "\"final_packet_id\":\"pkt-1\",\"reviews\":[{\"packet_id\":\"pkt-1\",\"referee_id\":\"r1\"," ++
  "\"verdict\":\"accepted|repairable_defect|disqualifying_rejection\",\"open_defect_ids\":[]}],\"resolved_defect_ids\":[]}," ++
  "\"claim\":{\"proposed_outcome\":\"verified_discovery_candidate|proved_obstruction_or_negative_lesson|verified_prior_art_baseline\"," ++
  "\"novelty_class\":\"structural_novelty|parameter_retuning|prior_art_adaptation\",\"hypothesis_frozen\":true," ++
  "\"epistemic_statuses\":[\"conjectured|constructed|assumed|observed|formally_argued|machine_checked|falsified|unresolved\"]," ++
  "\"reproduction_spec\":\"...\"}," ++
  "\"confirmation\":{\"confirmation_mode\":\"empirical_holdout|deductive_proof|dual\"," ++
  "\"holdout_state\":\"untouched|spent_passed|spent_failed\",\"has_independent_machine_checked_proof\":false," ++
  "\"is_comparative\":true,\"has_fair_rival_steelman\":true}," ++
  "\"grounding\":{\"unread_predating_prior_art_count\":0,\"read_verified_prior_art_count\":1," ++
  "\"primary_causal_diagnosis\":null,\"sibling_diagnoses\":[{\"hypothesis_id\":\"h2\",\"status\":\"falsified\"," ++
  "\"causal_diagnosis\":\"...\",\"bundled_in_handoff\":true}]}}"

def artifactKindsLine : String :=
  "Artifact kinds: narrative_doc | source_code | primary_evidence | manifest_file | prior_referee_verdict | raw_holdout_payload | investigator_scratch"

def checkCleanRoomSchema : String :=
  "StagedManifest JSON schema:\n" ++
  "  {\"stage_kind\":\"referee_packet|public_handoff\"," ++
  "\"expected_frozen_artifacts\":[{\"path\":\"remit.md\",\"kind\":\"narrative_doc\",\"expected_sha256\":\"<64-hex>\"}]," ++
  "\"staged_artifacts\":[{\"path\":\"remit.md\",\"kind\":\"narrative_doc\",\"content_sha256\":\"<64-hex>\",\"content\":\"...\"}]," ++
  "\"compute_ledger\":{\"entries\":[{\"run_id\":\"r1\",\"evidence_ref\":\"ev-1\",\"duration_ms\":100}],\"raw_evidence_total_ms\":100,\"budget_cap_ms\":1000}}\n" ++
  artifactKindsLine

def checkHelp : String :=
  "Usage:\n" ++
  "  arda check --seeds <json|->\n" ++
  "  arda check --prior-art <json|->\n" ++
  "  arda check --outcome <json|->\n" ++
  "  arda check --clean-room <json|->\n\n" ++
  checkSeedsSchema ++ "\n\n" ++
  priorArtSchema ++ "\n\n" ++
  checkOutcomeSchema ++ "\n\n" ++
  checkCleanRoomSchema

def refereeStageHelp : String :=
  "Usage:\n" ++
  "  arda referee stage --manifest <json|-> --source-dir <dir> --out-dir <dir> [--stage-kind <referee_packet|public_handoff>]\n\n" ++
  "StageManifestInput JSON schema:\n" ++
  "  {\"stage_kind\":\"referee_packet|public_handoff\"," ++
  "\"expected_frozen_artifacts\":[{\"path\":\"remit.md\",\"kind\":\"narrative_doc\",\"expected_sha256\":\"<64-hex>\"}]," ++
  "\"compute_ledger\":{\"entries\":[{\"run_id\":\"r1\",\"evidence_ref\":\"ev-1\",\"duration_ms\":100}],\"raw_evidence_total_ms\":100,\"budget_cap_ms\":1000}}\n" ++
  artifactKindsLine

def refereeUnsealHelp : String :=
  "Usage:\n" ++
  "  arda referee unseal --verdicts-dir <dir> --min-referees <N>\n\n" ++
  "Verifies >= N regular non-empty UTF-8 verdict files and prints them simultaneously in sorted order with SHA-256 digests."

def refereeHelp : String :=
  refereeStageHelp ++ "\n\n" ++ refereeUnsealHelp

def execHelp : String :=
  "Usage:\n" ++
  "  arda exec -- <cmd> [args...]\n\n" ++
  "Places the child command in a fresh isolated process group via setpgid(0, 0) and returns its exit code."

def hasHelpFlag (args : List String) : Bool :=
  args.contains "--help" || args.contains "-h"

def helpFor : List String → Option String
  | ["--help"] | ["-h"] => some usageText
  | "seeds" :: rest =>
    if hasHelpFlag rest then
      match rest with
      | "import" :: _ => some seedsImportHelp
      | "allocate" :: _ => some seedsAllocateHelp
      | "retire" :: _ => some seedsRetireHelp
      | "check" :: _ => some seedsCheckHelp
      | _ => some seedsHelp
    else none
  | "sources" :: rest =>
    if hasHelpFlag rest then some sourcesHelp else none
  | "check" :: rest =>
    if hasHelpFlag rest then
      if rest.contains "--seeds" then some ("Usage: arda check --seeds <json|->\n\n" ++ checkSeedsSchema)
      else if rest.contains "--prior-art" then some ("Usage: arda check --prior-art <json|->\n\n" ++ priorArtSchema)
      else if rest.contains "--outcome" then some ("Usage: arda check --outcome <json|->\n\n" ++ checkOutcomeSchema)
      else if rest.contains "--clean-room" then some ("Usage: arda check --clean-room <json|->\n\n" ++ checkCleanRoomSchema)
      else some checkHelp
    else none
  | "referee" :: rest =>
    if hasHelpFlag rest then
      match rest with
      | "stage" :: _ => some refereeStageHelp
      | "unseal" :: _ => some refereeUnsealHelp
      | _ => some refereeHelp
    else none
  | "exec" :: "--help" :: _ | "exec" :: "-h" :: _ => some execHelp
  | _ => none

end Arda.Help
