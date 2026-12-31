module

public import LeanIntent.Required
public import ArdaSpecification.Comparison
public import ArdaSpecification.Deliverables
public import ArdaSpecification.Refinement

@[expose] public section

namespace ArdaSpecification.Required

open LeanIntent
open ArdaSpecification.Adequacy
open ArdaSpecification.Comparison
open ArdaSpecification.Deliverables
open ArdaSpecification.Refinement

noncomputable def validateSeedsRequired : Required validateSeedsDeliverable where
  o2 := validateSeeds_o2
  o2Run := .proved validateSeeds_o2Run
  o3 := validateSeeds_o3
  o4 := validateSeeds_o4
  freedom := ValidateSeedsFreedom
  o5 := validateSeeds_o5
  comparison := .cases
    [ ⟨seeds_compare_valid_allocation⟩
    , ⟨seeds_compare_exploratory_holdout_overlap⟩
    , ⟨seeds_compare_retired_prior_overlap⟩
    , ⟨seeds_compare_monotonic_retirement_dropped⟩
    , ⟨seeds_compare_zero_seed_separation⟩ ]
    "Independent blind formalization (BlindSecondModel) authored its own SeedRegistry/SeedAllocation types without seeing Arda.Types; concrete cases map blind-model witnesses, refutations, and the zero-seed separation directly onto validateSeedsRecord."
  additional :=
    [ ⟨validateSeeds_not_o5_eq⟩
    , ⟨validateSeeds_verdicts⟩
    , ⟨validateSeeds_oPair_whole⟩
    , ⟨validateSeeds_perInput_pairOf⟩
    , ⟨validateSeeds_perInput_oPair⟩
    , ⟨validateSeeds_whole_witnessVerdicts⟩
    , ⟨validateSeeds_extraTest_attack_fails⟩
    , ⟨validateSeeds_refuseGood_attack_fails⟩
    , ⟨validateSeeds_healthy_owed⟩
    , ⟨validateSeeds_positive_model⟩
    , ⟨validateSeeds_negative_model⟩
    , ⟨validateSeeds_outside_healthy⟩
    , ⟨validateSeeds_reason_classified⟩
    , ⟨validateSeeds_refuses_cross_namespace_collision⟩
    , ⟨validateSeeds_refuses_retired_holdout_reuse⟩
    , ⟨validateSeeds_refuses_retired_holdout_dropped⟩
    , ⟨validateSeeds_admits_retired_only_ledger⟩
    , ⟨validateSeeds_refuses_completely_empty_ledger⟩
    , ⟨validateSeeds_meets⟩
    , ⟨validateSeeds_fulfilled⟩
    , ⟨validateSeeds_refines⟩ ]

noncomputable def retireHoldoutSeedsRequired : Required retireHoldoutSeedsDeliverable where
  o2 := retireHoldoutSeeds_o2
  o2Run := .proved retireHoldoutSeeds_o2Run
  o3 := retireHoldoutSeeds_o3
  o4 := retireHoldoutSeeds_o4
  freedom := RetireHoldoutSeedsFreedom
  o5 := retireHoldoutSeeds_o5
  comparison := .cases
    [ ⟨retire_compare_valid_step⟩
    , ⟨retire_compare_already_retired_refused⟩
    , ⟨retire_compare_empty_request_refused⟩
    , ⟨retire_compare_duplicate_request_refused⟩
    , ⟨retire_compare_non_holdout_separation⟩ ]
    "Independent blind formalization (BlindSecondModel) models seed retirement via SeedRegistryStep; concrete cases prove agreement on monotonic retirement transitions, already-retired refusal, empty-request refusal, and duplicate-request refusal, plus explicit separation on ArdaCore restricting retirement strictly to pre-allocated blindHoldout entries."
  additional :=
    [ ⟨retireHoldoutSeeds_not_o5_eq⟩
    , ⟨retireHoldoutSeeds_verdicts⟩
    , ⟨retireHoldoutSeeds_oPair_whole⟩
    , ⟨retireHoldoutSeeds_perInput_pairOf⟩
    , ⟨retireHoldoutSeeds_perInput_oPair⟩
    , ⟨retireHoldoutSeeds_whole_witnessVerdicts⟩
    , ⟨retireHoldoutSeeds_extraTest_attack_fails⟩
    , ⟨retireHoldoutSeeds_refuseGood_attack_fails⟩
    , ⟨retireHoldoutSeeds_healthy_owed⟩
    , ⟨retireHoldoutSeeds_positive_model⟩
    , ⟨retireHoldoutSeeds_negative_model⟩
    , ⟨retireHoldoutSeeds_outside_healthy⟩
    , ⟨retireHoldoutSeeds_reason_classified⟩
    , ⟨retireHoldoutSeeds_admitted_monotone_and_valid⟩
    , ⟨retireHoldoutSeeds_refuses_empty⟩
    , ⟨retireHoldoutSeeds_refuses_duplicate_request⟩
    , ⟨retireHoldoutSeeds_refuses_missing⟩
    , ⟨retireHoldoutSeeds_refuses_non_holdout⟩
    , ⟨retireHoldoutSeeds_refuses_already_retired⟩
    , ⟨retireHoldoutSeeds_refuses_invalid_pre_ledger⟩
    , ⟨retireHoldoutSeeds_admits_valid_single_and_all_holdout⟩
    , ⟨retireHoldoutSeeds_meets⟩
    , ⟨retireHoldoutSeeds_fulfilled⟩
    , ⟨retireHoldoutSeeds_refines⟩ ]

noncomputable def validatePriorArtRequired : Required validatePriorArtDeliverable where
  o2 := validatePriorArt_o2
  o2Run := .proved validatePriorArt_o2Run
  o3 := validatePriorArt_o3
  o4 := validatePriorArt_o4
  freedom := ValidatePriorArtFreedom
  o5 := validatePriorArt_o5
  comparison := .cases
    [ ⟨priorArt_compare_valid_ledger⟩
    , ⟨priorArt_compare_wrong_citation_pc06⟩
    , ⟨priorArt_compare_wrong_pinned_sha256⟩
    , ⟨priorArt_compare_sm2_downgrade⟩
    , ⟨priorArt_compare_objective_zero_unread_boundary_separation⟩ ]
    "Independent blind formalization (BlindSecondModel) authored its own PriorArtLedger/CitationRef types and domain-wide oracle predicate without seeing Arda.Types; concrete cases prove agreement on valid ledgers, wrong citation IDs, pinned SHA-256 mismatches, and SM2 downgrades, plus explicit separation on the external domain-wide zero-unread oracle."
  additional :=
    [ ⟨validatePriorArt_not_o5_eq⟩
    , ⟨validatePriorArt_verdicts⟩
    , ⟨validatePriorArt_oPair_whole⟩
    , ⟨validatePriorArt_perInput_pairOf⟩
    , ⟨validatePriorArt_perInput_oPair⟩
    , ⟨validatePriorArt_whole_witnessVerdicts⟩
    , ⟨validatePriorArt_extraTest_attack_fails⟩
    , ⟨validatePriorArt_refuseGood_attack_fails⟩
    , ⟨validatePriorArt_healthy_owed⟩
    , ⟨validatePriorArt_positive_model⟩
    , ⟨validatePriorArt_negative_model⟩
    , ⟨validatePriorArt_outside_healthy⟩
    , ⟨validatePriorArt_reason_classified⟩
    , ⟨validatePriorArt_refuses_downgrade⟩
    , ⟨validatePriorArt_refuses_unknown_reference⟩
    , ⟨validatePriorArt_refuses_citation_sha256_mismatch⟩
    , ⟨validatePriorArt_refuses_unread_predating⟩
    , ⟨validatePriorArt_meets⟩
    , ⟨validatePriorArt_fulfilled⟩
    , ⟨validatePriorArt_refines⟩ ]

noncomputable def validateCampaignOutcomeRequired : Required validateCampaignOutcomeDeliverable where
  o2 := validateCampaignOutcome_o2
  o2Run := .proved validateCampaignOutcome_o2Run
  o3 := validateCampaignOutcome_o3
  o4 := validateCampaignOutcome_o4
  freedom := ValidateCampaignOutcomeFreedom
  o5 := validateCampaignOutcome_o5
  comparison := .cases
    [ ⟨outcome_compare_formal_discovery_valid⟩
    , ⟨outcome_compare_self_target_arda⟩
    , ⟨outcome_compare_disqualifying_preempts⟩
    , ⟨outcome_compare_single_referee_discovery⟩
    , ⟨outcome_compare_unresolved_prior_defect⟩
    , ⟨outcome_compare_dropped_falsified_sibling⟩
    , ⟨outcome_compare_parameter_retuning_discovery⟩
    , ⟨outcome_compare_paused_cannot_handoff⟩
    , ⟨outcome_compare_non_canonical_target_separation⟩ ]
    "Independent blind formalization (BlindSecondModel) authored its own Campaign/SM1aStep types without seeing Arda.Types; concrete cases map blind-model discovery, self-target, disqualification preemption, two-referee minimum, bound repairable-defect resolution, falsified sibling diagnosis bundling, parameter retuning, and paused-state teleportation directly onto validateCampaignOutcomeRecord, plus explicit separation on ArdaCore's stricter closed canonical external-target grammar."
  additional :=
    [ ⟨validateCampaignOutcome_not_o5_eq⟩
    , ⟨validateCampaignOutcome_verdicts⟩
    , ⟨validateCampaignOutcome_oPair_whole⟩
    , ⟨validateCampaignOutcome_perInput_pairOf⟩
    , ⟨validateCampaignOutcome_perInput_oPair⟩
    , ⟨validateCampaignOutcome_whole_witnessVerdicts⟩
    , ⟨validateCampaignOutcome_extraTest_attack_fails⟩
    , ⟨validateCampaignOutcome_refuseGood_attack_fails⟩
    , ⟨validateCampaignOutcome_healthy_owed⟩
    , ⟨validateCampaignOutcome_positive_model⟩
    , ⟨validateCampaignOutcome_negative_model⟩
    , ⟨validateCampaignOutcome_outside_healthy⟩
    , ⟨validateCampaignOutcome_reason_classified⟩
    , ⟨validateCampaignOutcome_disqualifying_preempts_handoff⟩
    , ⟨validateCampaignOutcome_discovery_requires_two_referees⟩
    , ⟨validateCampaignOutcome_refuses_self_improvement⟩
    , ⟨validateCampaignOutcome_refuses_non_canonical_target⟩
    , ⟨validateCampaignOutcome_refuses_role_overlap⟩
    , ⟨validateCampaignOutcome_refuses_paused_or_halted⟩
    , ⟨validateCampaignOutcome_refuses_failed_holdout_discovery⟩
    , ⟨validateCampaignOutcome_refuses_non_structural_discovery⟩
    , ⟨validateCampaignOutcome_refuses_unresolved_prior_defect⟩
    , ⟨validateCampaignOutcome_refuses_arda_url_and_git_suffix⟩
    , ⟨validateCampaignOutcome_meets⟩
    , ⟨validateCampaignOutcome_fulfilled⟩
    , ⟨validateCampaignOutcome_refines⟩ ]

noncomputable def validateCleanRoomRequired : Required validateCleanRoomDeliverable where
  o2 := validateCleanRoom_o2
  o2Run := .proved validateCleanRoom_o2Run
  o3 := validateCleanRoom_o3
  o4 := validateCleanRoom_o4
  freedom := ValidateCleanRoomFreedom
  o5 := validateCleanRoom_o5
  comparison := .cases
    [ ⟨cleanRoom_compare_valid_stage⟩
    , ⟨cleanRoom_compare_non_framing_bang_allowed⟩
    , ⟨cleanRoom_compare_exclamation_framing_refused⟩
    , ⟨cleanRoom_compare_local_path_leak_refused⟩
    , ⟨cleanRoom_compare_evidence_projection_refused⟩
    , ⟨cleanRoom_compare_scratch_refused⟩
    , ⟨cleanRoom_compare_sha256_tamper_refused⟩
    , ⟨cleanRoom_compare_public_raw_holdout_refused⟩
    , ⟨cleanRoom_compare_unitemized_compute_gap_refused⟩
    , ⟨cleanRoom_compare_compute_cap_refused⟩
    , ⟨cleanRoom_compare_dot_slash_alias_separation⟩ ]
    "Independent blind formalization (BlindSecondModel) authored its own CleanRoomStage/ComputeLedger types without seeing Arda.Types; concrete cases verify agreement across valid clean-room staging, non-framing exclamation syntax, exclamation framing refusal, local-path leaks, primary-evidence projections, scratch-file blocking, SHA-256 tamper detection, public holdout exclusion, and compute-ledger reconciliation and budget caps, plus explicit separation on ArdaCore's stricter canonical segment relative-path grammar rejecting './' aliases."
  additional :=
    [ ⟨validateCleanRoom_not_o5_eq⟩
    , ⟨validateCleanRoom_verdicts⟩
    , ⟨validateCleanRoom_oPair_whole⟩
    , ⟨validateCleanRoom_perInput_pairOf⟩
    , ⟨validateCleanRoom_perInput_oPair⟩
    , ⟨validateCleanRoom_whole_witnessVerdicts⟩
    , ⟨validateCleanRoom_extraTest_attack_fails⟩
    , ⟨validateCleanRoom_refuseGood_attack_fails⟩
    , ⟨validateCleanRoom_healthy_owed⟩
    , ⟨validateCleanRoom_positive_model⟩
    , ⟨validateCleanRoom_negative_model⟩
    , ⟨validateCleanRoom_outside_healthy⟩
    , ⟨validateCleanRoom_reason_classified⟩
    , ⟨validateCleanRoom_refuses_local_path_leak⟩
    , ⟨validateCleanRoom_refuses_anti_anchoring⟩
    , ⟨validateCleanRoom_refuses_exclamation_framing⟩
    , ⟨validateCleanRoom_refuses_missing_frozen_artifact⟩
    , ⟨validateCleanRoom_refuses_unmanifested_staged_artifact⟩
    , ⟨validateCleanRoom_refuses_artifact_integrity_mismatch⟩
    , ⟨validateCleanRoom_refuses_compute_ledger_mismatch⟩
    , ⟨validateCleanRoom_refuses_compute_budget_exceeded⟩
    , ⟨validateCleanRoom_refuses_unsafe_path⟩
    , ⟨validateCleanRoom_refuses_unsafe_path_bypasses⟩
    , ⟨validateCleanRoom_refuses_secret_leak⟩
    , ⟨validateCleanRoom_refuses_public_raw_holdout⟩
    , ⟨validateCleanRoom_priorRefereeVerdict_admits_quoted_markers⟩
    , ⟨validateCleanRoom_priorRefereeVerdict_refuses_local_path_leak⟩
    , ⟨validateCleanRoom_priorRefereeVerdict_refuses_secret_leak⟩
    , ⟨validateCleanRoom_admits_code_span_bang⟩
    , ⟨validateCleanRoom_refuses_prose_bang_outside_code⟩
    , ⟨validateCleanRoom_meets⟩
    , ⟨validateCleanRoom_fulfilled⟩
    , ⟨validateCleanRoom_refines⟩
    , ⟨validateCleanRoom_dupRunErrs_dedup⟩ ]

end ArdaSpecification.Required
