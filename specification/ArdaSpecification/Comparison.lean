module

public import ArdaSpecification.Adequacy
public import ArdaSpecification.BlindSecondModel

@[expose] public section

namespace ArdaSpecification.Comparison

open LeanIntent
open Arda
open ArdaSpecification.Records
open ArdaSpecification.Adequacy
open ArdaSpecification.BlindSecondModel

section SeedComparison

def mappedValidSeedLedger : SeedLedger where
  entries :=
    [ ⟨201, .exploratory, "camp-01"⟩
    , ⟨202, .exploratory, "camp-01"⟩
    , ⟨301, .blindHoldout, "camp-01"⟩
    , ⟨900001, .sealedTarget, "rbeauchamp/acorn"⟩
    , ⟨900002, .sealedTarget, "rbeauchamp/acorn"⟩ ]
  retiredHoldoutSeeds := [101, 102]
  previousRetiredHoldoutSeeds := [101, 102]

def mappedOverlapSeedLedger : SeedLedger :=
  { mappedValidSeedLedger with
    entries :=
      [ ⟨201, .exploratory, "camp-01"⟩
      , ⟨201, .blindHoldout, "camp-01"⟩ ] }

def mappedRetiredSeedLedger : SeedLedger :=
  { mappedValidSeedLedger with
    entries :=
      [ ⟨101, .exploratory, "camp-01"⟩
      , ⟨301, .blindHoldout, "camp-01"⟩ ] }

def mappedDroppedRetiredSeedLedger : SeedLedger :=
  { mappedValidSeedLedger with
    retiredHoldoutSeeds := [101]
    previousRetiredHoldoutSeeds := [101, 102] }

def mappedZeroSeedLedger : SeedLedger :=
  { mappedValidSeedLedger with
    entries :=
      [ ⟨0, .exploratory, "camp-01"⟩
      , ⟨301, .blindHoldout, "camp-01"⟩ ] }

theorem mappedValidSeedLedger_valid : ValidSeedLedger mappedValidSeedLedger := by
  refine ⟨.inl (by decide), ?_, by decide, ?_, fun _ hs => hs⟩
  · intro e he
    simp only [mappedValidSeedLedger, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨'c', by decide, by decide⟩
  · intro e he
    simp only [mappedValidSeedLedger, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide

theorem mappedZeroSeedLedger_valid : ValidSeedLedger mappedZeroSeedLedger := by
  refine ⟨.inl (by decide), ?_, by decide, ?_, fun _ hs => hs⟩
  · intro e he
    simp only [mappedZeroSeedLedger, mappedValidSeedLedger, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl <;> exact ⟨'c', by decide, by decide⟩
  · intro e he
    simp only [mappedZeroSeedLedger, mappedValidSeedLedger, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl <;> decide

theorem seeds_compare_valid_allocation :
    BlindArdaSpec.SeedContract.ValidAllocation
        BlindArdaSpec.SeedContract.sampleRegistry
        BlindArdaSpec.SeedContract.sampleAllocation ∧
      ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
        f mappedValidSeedLedger = .admitted :=
  ⟨BlindArdaSpec.SeedContract.witness_valid_seed_allocation, fun _ hf =>
    (hf.2 _ List.mem_cons_self mappedValidSeedLedger).mpr mappedValidSeedLedger_valid⟩

theorem seeds_compare_exploratory_holdout_overlap :
    ¬ BlindArdaSpec.SeedContract.ValidAllocation
        BlindArdaSpec.SeedContract.sampleRegistry
        { BlindArdaSpec.SeedContract.sampleAllocation with
          exploratory := [⟨201⟩], holdout := [⟨201⟩] } ∧
      ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
        f mappedOverlapSeedLedger ≠ .admitted :=
  ⟨BlindArdaSpec.SeedContract.refute_exploratory_holdout_overlap, fun _ hf hok =>
    validSeedLedger_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedOverlapSeedLedger).mp hok)
      (.crossNamespaceCollision (i := 0) (j := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide))⟩

theorem seeds_compare_retired_prior_overlap :
    ¬ BlindArdaSpec.SeedContract.ValidAllocation
        BlindArdaSpec.SeedContract.sampleRegistry
        { BlindArdaSpec.SeedContract.sampleAllocation with exploratory := [⟨101⟩] } ∧
      ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
        f mappedRetiredSeedLedger ≠ .admitted :=
  ⟨BlindArdaSpec.SeedContract.refute_prior_overlap, fun _ hf hok =>
    validSeedLedger_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedRetiredSeedLedger).mp hok)
      (.retiredHoldoutReuse (e := ⟨101, .exploratory, "camp-01"⟩) (by decide) (by decide))⟩

theorem seeds_compare_monotonic_retirement_dropped :
    (¬ BlindArdaSpec.SeedContract.SeedRegistryStep
        BlindArdaSpec.SeedContract.sampleRegistry
        { BlindArdaSpec.SeedContract.sampleRegistry with prior := [⟨101⟩] }
        BlindArdaSpec.SeedContract.sampleAllocation) ∧
      ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
        f mappedDroppedRetiredSeedLedger ≠ .admitted := by
  refine ⟨fun hstep => ?_, fun _ hf hok =>
    validSeedLedger_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedDroppedRetiredSeedLedger).mp hok)
      (.retiredHoldoutDropped (s := 102) (by decide) (by decide))⟩
  have h102 := hstep.priorRetained ⟨102⟩ (by decide)
  revert h102
  decide

theorem seeds_compare_zero_seed_separation :
    ¬ BlindArdaSpec.SeedContract.ValidAllocation
        BlindArdaSpec.SeedContract.sampleRegistry
        { BlindArdaSpec.SeedContract.sampleAllocation with exploratory := [⟨0⟩] } ∧
      ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
        f mappedZeroSeedLedger = .admitted :=
  ⟨BlindArdaSpec.SeedContract.refute_zero_seed, fun _ hf =>
    (hf.2 _ List.mem_cons_self mappedZeroSeedLedger).mpr mappedZeroSeedLedger_valid⟩

end SeedComparison

section SeedRetirementComparison

def mappedValidRetirement : SeedRetirementRequest where
  active :=
    [ ⟨201, .exploratory, "camp-01"⟩
    , ⟨202, .exploratory, "camp-01"⟩
    , ⟨301, .blindHoldout, "camp-01"⟩
    , ⟨900001, .sealedTarget, "rbeauchamp/acorn"⟩
    , ⟨900002, .sealedTarget, "rbeauchamp/acorn"⟩ ]
  retired := [101, 102]
  toRetire := [301]

def mappedAlreadyRetiredRequest : SeedRetirementRequest :=
  { mappedValidRetirement with toRetire := [101] }

def mappedEmptyRetirementRequest : SeedRetirementRequest :=
  { mappedValidRetirement with toRetire := [] }

def mappedDupRetirementRequest : SeedRetirementRequest :=
  { mappedValidRetirement with toRetire := [301, 301] }

def mappedExploratoryRetirementRequest : SeedRetirementRequest :=
  { mappedValidRetirement with toRetire := [201] }

theorem mappedValidRetirement_valid : ValidSeedRetirement mappedValidRetirement := by
  have hfilt : (postRetirementLedger mappedValidRetirement).entries =
      [ ⟨201, .exploratory, "camp-01"⟩
      , ⟨202, .exploratory, "camp-01"⟩
      , ⟨900001, .sealedTarget, "rbeauchamp/acorn"⟩
      , ⟨900002, .sealedTarget, "rbeauchamp/acorn"⟩ ] := by decide
  refine ⟨by decide, by decide, mappedValidSeedLedger_valid, ?_, ?_⟩
  · refine ⟨.inl (by decide), ?_, by decide, ?_, ?_⟩
    · intro e he
      rw [hfilt] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> exact ⟨'c', by decide, by decide⟩
    · intro e he
      rw [hfilt] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · intro s hs
      simp only [postRetirementLedger, mappedValidRetirement, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> decide
  · intro s hs
    simp only [mappedValidRetirement, List.mem_singleton] at hs
    subst hs
    refine ⟨by decide, ⟨⟨301, .blindHoldout, "camp-01"⟩, by decide, rfl⟩, ?_⟩
    intro e he hseed
    simp only [mappedValidRetirement, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · cases hseed
    · cases hseed
    · rfl
    · cases hseed
    · cases hseed

def sampleAfterBlindRegistry : BlindArdaSpec.SeedContract.SeedRegistry :=
  { BlindArdaSpec.SeedContract.sampleRegistry with
    prior := [⟨101⟩, ⟨102⟩, ⟨201⟩, ⟨202⟩, ⟨301⟩] }

theorem retire_compare_valid_step :
    BlindArdaSpec.SeedContract.SeedRegistryStep
        BlindArdaSpec.SeedContract.sampleRegistry
        sampleAfterBlindRegistry
        BlindArdaSpec.SeedContract.sampleAllocation ∧
      ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
        f mappedValidRetirement = .admitted (postRetirementLedger mappedValidRetirement) := by
  refine ⟨⟨rfl, rfl, BlindArdaSpec.SeedContract.witness_valid_seed_allocation,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    fun _ hf => (hf.2 _ List.mem_cons_self _ _).mpr ⟨mappedValidRetirement_valid, rfl⟩⟩

theorem retire_compare_already_retired_refused :
    ¬ BlindArdaSpec.SeedContract.ValidAllocation
        BlindArdaSpec.SeedContract.sampleRegistry
        { BlindArdaSpec.SeedContract.sampleAllocation with exploratory := [⟨101⟩] } ∧
      ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
        ∀ post, f mappedAlreadyRetiredRequest ≠ .admitted post :=
  ⟨BlindArdaSpec.SeedContract.refute_prior_overlap, fun _ hf _ hok =>
    validSeedRetirement_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self _ _).mp hok).1
      (.alreadyRetired (s := 101) (by decide) (by decide))⟩

theorem retire_compare_empty_request_refused :
    ¬ BlindArdaSpec.SeedContract.ValidAllocation
        BlindArdaSpec.SeedContract.sampleRegistry
        { BlindArdaSpec.SeedContract.sampleAllocation with exploratory := [], holdout := [] } ∧
      ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
        ∀ post, f mappedEmptyRetirementRequest ≠ .admitted post :=
  ⟨BlindArdaSpec.SeedContract.refute_empty_scheduled, fun _ hf _ hok =>
    validSeedRetirement_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self _ _).mp hok).1
      (.emptyRetirementRequest rfl)⟩

theorem retire_compare_duplicate_request_refused :
    ¬ BlindArdaSpec.SeedContract.ValidAllocation
        BlindArdaSpec.SeedContract.sampleRegistry
        { BlindArdaSpec.SeedContract.sampleAllocation with exploratory := [⟨201⟩, ⟨201⟩] } ∧
      ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
        ∀ post, f mappedDupRetirementRequest ≠ .admitted post :=
  ⟨BlindArdaSpec.SeedContract.refute_duplicate_scheduled, fun _ hf _ hok =>
    validSeedRetirement_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self _ _).mp hok).1
      (.duplicateRetirementRequest (s := 301) (by decide))⟩

theorem retire_compare_non_holdout_separation :
    (BlindArdaSpec.SeedContract.SeedRegistryStep
        BlindArdaSpec.SeedContract.sampleRegistry
        sampleAfterBlindRegistry
        BlindArdaSpec.SeedContract.sampleAllocation ∧
      ⟨201⟩ ∈ sampleAfterBlindRegistry.prior) ∧
      ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
        ∀ post, f mappedExploratoryRetirementRequest ≠ .admitted post :=
  ⟨⟨retire_compare_valid_step.1, by decide⟩, fun _ hf _ hok =>
    validSeedRetirement_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self _ _).mp hok).1
      (.nonHoldoutSeed (e := ⟨201, .exploratory, "camp-01"⟩)
        (by decide) (by decide) rfl (by decide))⟩

end SeedRetirementComparison

section PriorArtComparison

def mappedValidPriorArt : PriorArtAudit where
  searchScope := "Exhaustive survey of arXiv cs.LO and ACM DL 1990 to 2026"
  records :=
    [ { sourceId := "PC-02"
        revisionPin := sampleSha256
        state := .readVerified
        provenanceSha256 := some sampleSha256
        inspectedSpan := some "sections 1 to 6 and appendix A"
        predatesClaim := true } ]
  previousRecords := []
  citations := [⟨"PC-02", some sampleSha256, some sampleSha256, true⟩]
  requiresZeroUnreadPredating := true

def mappedBadCitationPc06 : PriorArtAudit :=
  { mappedValidPriorArt with citations := [⟨"PC-06", none, none, false⟩] }

def mappedBadPinnedSha256 : PriorArtAudit :=
  { mappedValidPriorArt with citations := [⟨"PC-02", some sampleSha256, some sampleSha256Alt, true⟩] }

def mappedDowngradePriorArt : PriorArtAudit where
  searchScope := mappedValidPriorArt.searchScope
  records :=
    [ { sourceId := "PC-02"
        revisionPin := sampleSha256
        state := .abstractOnly
        provenanceSha256 := none
        inspectedSpan := none
        predatesClaim := true } ]
  previousRecords := mappedValidPriorArt.records
  citations := []
  requiresZeroUnreadPredating := false

theorem mappedValidPriorArt_valid : ValidPriorArtAudit mappedValidPriorArt := by
  refine ⟨⟨'E', by decide, by decide⟩, ?_, by decide, ?_, ?_, ?_,
    (fun _ h => nomatch h), ?_, ?_⟩
  · intro r hr
    simp only [mappedValidPriorArt, List.mem_singleton] at hr
    subst hr; exact ⟨'P', by decide, by decide⟩
  · intro r hr
    simp only [mappedValidPriorArt, List.mem_singleton] at hr
    subst hr; exact ⟨'0', by decide, by decide⟩
  · intro r hr _
    simp only [mappedValidPriorArt, List.mem_singleton] at hr
    subst hr
    exact ⟨⟨sampleSha256, rfl, sampleSha256_valid⟩,
      ⟨"sections 1 to 6 and appendix A", rfl, ⟨'s', by decide, by decide⟩⟩⟩
  · intro r hr hne
    simp only [mappedValidPriorArt, List.mem_singleton] at hr
    subst hr; exact absurd rfl hne
  · intro cit hcit
    simp only [mappedValidPriorArt, List.mem_singleton] at hcit
    subst hcit
    refine ⟨by decide, fun r hr _ => ?_⟩
    simp only [mappedValidPriorArt, List.mem_singleton] at hr
    subst hr
    exact ⟨fun pin hp => by cases hp; rfl,
      fun h hh => by cases hh; exact ⟨sampleSha256_valid, rfl⟩,
      fun _ => rfl⟩
  · intro _ r hr _
    simp only [mappedValidPriorArt, List.mem_singleton] at hr
    subst hr; rfl

theorem priorArt_compare_valid_ledger :
    BlindArdaSpec.PriorArtContract.ValidPriorArtLedger
        ["hyp-a1"] BlindArdaSpec.PriorArtContract.sampleLedger ∧
      ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
        f mappedValidPriorArt = .admitted :=
  ⟨BlindArdaSpec.PriorArtContract.witness_valid_prior_art_ledger, fun _ hf =>
    (hf.2 _ List.mem_cons_self mappedValidPriorArt).mpr mappedValidPriorArt_valid⟩

theorem priorArt_compare_wrong_citation_pc06 :
    ¬ BlindArdaSpec.PriorArtContract.ValidPriorArtLedger ["hyp-a1"]
        { BlindArdaSpec.PriorArtContract.sampleLedger with
          citations := [⟨"PC-06", none, false⟩] } ∧
      ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
        f mappedBadCitationPc06 ≠ .admitted :=
  ⟨BlindArdaSpec.PriorArtContract.refute_wrong_citation_id_pc06, fun _ hf hok =>
    validPriorArtAudit_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedBadCitationPc06).mp hok)
      (.unknownPriorArtReference (cit := ⟨"PC-06", none, none, false⟩) (by decide) (by decide))⟩

theorem priorArt_compare_wrong_pinned_sha256 :
    ¬ BlindArdaSpec.PriorArtContract.ValidPriorArtLedger ["hyp-a1"]
        { BlindArdaSpec.PriorArtContract.sampleLedger with
          citations := [⟨"PC-02", some BlindArdaSpec.PriorArtContract.hashB, true⟩] } ∧
      ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
        f mappedBadPinnedSha256 ≠ .admitted :=
  ⟨BlindArdaSpec.PriorArtContract.refute_wrong_pinned_revision_citation, fun _ hf hok =>
    validPriorArtAudit_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedBadPinnedSha256).mp hok)
      (.citationSha256Mismatch
        (cit := ⟨"PC-02", some sampleSha256, some sampleSha256Alt, true⟩)
        (r := ⟨"PC-02", sampleSha256, .readVerified, some sampleSha256,
          some "sections 1 to 6 and appendix A", true⟩)
        (h := sampleSha256Alt) (by decide) (by decide) rfl rfl (.inr (by decide)))⟩

theorem priorArt_compare_sm2_downgrade :
    ¬ BlindArdaSpec.PriorArtContract.SM2SourceStep
        BlindArdaSpec.PriorArtContract.sampleReadVerifiedSource
        { BlindArdaSpec.PriorArtContract.sampleReadVerifiedSource with
          status := .abstractOnly, provenance := none } ∧
      ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
        f mappedDowngradePriorArt ≠ .admitted :=
  ⟨BlindArdaSpec.PriorArtContract.refute_downgrade_readVerified_to_abstractOnly, fun _ hf hok =>
    validPriorArtAudit_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedDowngradePriorArt).mp hok)
      (.priorArtDowngrade
        (prev := ⟨"PC-02", sampleSha256, .readVerified, some sampleSha256,
          some "sections 1 to 6 and appendix A", true⟩)
        (curr := ⟨"PC-02", sampleSha256, .abstractOnly, none, none, true⟩)
        (by decide) (by decide) rfl (by decide))⟩

theorem priorArt_compare_objective_zero_unread_boundary_separation :
    ¬ BlindArdaSpec.PriorArtContract.ObjectiveZeroUnreadForDiscovery
        (fun hid sid => hid = "hyp-a1" ∧ (sid = "PC-02" ∨ sid = "PC-99"))
        BlindArdaSpec.PriorArtContract.sampleLedger "hyp-a1" ∧
      ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
        f mappedValidPriorArt = .admitted :=
  ⟨BlindArdaSpec.PriorArtContract.refute_omitted_plausible_predating_blocks_discovery,
    fun _ hf => (hf.2 _ List.mem_cons_self mappedValidPriorArt).mpr mappedValidPriorArt_valid⟩

end PriorArtComparison

section CampaignOutcomeComparison

def mappedDisqualifyingProposal : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    governance :=
      { sampleValidDiscovery.governance with
        reviews :=
          [ ⟨"pkt-00", "ref-1", .disqualifyingRejection, []⟩
          , ⟨"pkt-02", "ref-1", .accepted, []⟩
          , ⟨"pkt-02", "ref-2", .accepted, []⟩ ] } }

def mappedSingleRefereeProposal : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    governance :=
      { sampleValidDiscovery.governance with
        reviews := [⟨"pkt-02", "ref-1", .accepted, []⟩]
        resolvedDefectIds := [] } }

def mappedUnresolvedDefectProposal : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    governance := { sampleValidDiscovery.governance with resolvedDefectIds := [] } }

def mappedDroppedSiblingProposal : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    grounding :=
      { sampleValidDiscovery.grounding with
        siblingDiagnoses := [⟨"hyp-failed-sibling", .falsified, none, false⟩] } }

def mappedParamRetuningProposal : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    claim := { sampleValidDiscovery.claim with noveltyClass := .parameterRetuning } }

def mappedPausedProposal : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    governance := { sampleValidDiscovery.governance with campaignState := .pausedForOwner } }

def mappedUrlTargetProposal : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    governance :=
      { sampleValidDiscovery.governance with
        targetProject := "https://github.com/rbeauchamp/acorn" } }

theorem outcome_compare_formal_discovery_valid :
    BlindArdaSpec.CampaignContract.ValidCampaignSnapshot
        BlindArdaSpec.CampaignContract.samplePredating
        BlindArdaSpec.CampaignContract.sampleFormalDiscoveryCampaign ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        f sampleValidDiscovery = .admitted .verifiedDiscoveryCandidate :=
  ⟨BlindArdaSpec.CampaignContract.witness_formal_discovery_handoffReady, fun _ hf =>
    (hf.2 _ List.mem_cons_self sampleValidDiscovery .verifiedDiscoveryCandidate).mpr
      ⟨sampleValidDiscovery_valid, rfl⟩⟩

theorem outcome_compare_self_target_arda :
    ¬ BlindArdaSpec.CampaignContract.ValidExternalTarget
        { BlindArdaSpec.CampaignContract.acornTarget with id := "arda" } ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        ∀ out, f sampleBadOutcomeSelfTarget ≠ .admitted out :=
  ⟨BlindArdaSpec.CampaignContract.refute_self_target_arda, fun _ hf out hok =>
    validCampaignOutcome_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self sampleBadOutcomeSelfTarget out).mp hok).1
      sampleBadOutcomeSelfTarget_refusal⟩

theorem outcome_compare_disqualifying_preempts :
    ¬ BlindArdaSpec.CampaignContract.ValidCampaignSnapshot
        BlindArdaSpec.CampaignContract.samplePredating
        { BlindArdaSpec.CampaignContract.sampleFormalDiscoveryCampaign with
          packets :=
            [ { BlindArdaSpec.CampaignContract.sampleDiscoveryPacket with
                id := "pkt-00"
                reviews := [⟨"pkt-00", "ref-1", true, true, true,
                  .disqualifyingRejection "hidden retuning"⟩]
                reviewState := .disqualified },
              BlindArdaSpec.CampaignContract.sampleDiscoveryPacket ] } ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        ∀ out, f mappedDisqualifyingProposal ≠ .admitted out :=
  ⟨BlindArdaSpec.CampaignContract.refute_prior_packet_disqualifying_blocks_handoffReady,
    fun _ hf out hok =>
      validCampaignOutcome_and_refusal_disjoint
        ((hf.2 _ List.mem_cons_self mappedDisqualifyingProposal out).mp hok).1
        (.disqualifyingVerdictPresent
          (r := ⟨"pkt-00", "ref-1", .disqualifyingRejection, []⟩) (by decide) rfl)⟩

theorem outcome_compare_single_referee_discovery :
    ¬ BlindArdaSpec.CampaignContract.ValidDiscoveryAdmission
        BlindArdaSpec.CampaignContract.samplePredating
        BlindArdaSpec.CampaignContract.sampleFormalDiscoveryCampaign
        { BlindArdaSpec.CampaignContract.sampleDiscoveryPacket with
          assignedReferees := ["ref-1"]
          reviews := [⟨"pkt-01", "ref-1", true, true, true, .accepted⟩] }
        "hyp-a1" ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        ∀ out, f mappedSingleRefereeProposal ≠ .admitted out :=
  ⟨BlindArdaSpec.CampaignContract.refute_single_referee_for_discovery, fun _ hf out hok =>
    validCampaignOutcome_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedSingleRefereeProposal out).mp hok).1
      (.insufficientAcceptedReferees (by decide))⟩

theorem outcome_compare_unresolved_prior_defect :
    ¬ BlindArdaSpec.CampaignContract.FinalPacketAccepted
        BlindArdaSpec.CampaignContract.sampleBoundedRepairCampaign
        { BlindArdaSpec.CampaignContract.sampleRepairRound2Packet with resolvedDefectIds := [] } 2 ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        ∀ out, f mappedUnresolvedDefectProposal ≠ .admitted out :=
  ⟨BlindArdaSpec.CampaignContract.refute_unresolved_prior_bound_defect, fun _ hf out hok =>
    validCampaignOutcome_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedUnresolvedDefectProposal out).mp hok).1
      (.unresolvedPriorDefect
        (r := ⟨"pkt-01", "ref-1", .repairableDefect, ["DEF-01"]⟩) (d := "DEF-01")
        (by decide) (by decide) (by decide))⟩

theorem outcome_compare_dropped_falsified_sibling :
    ¬ BlindArdaSpec.CampaignContract.AllFailedOrUnresolvedBundled
        { BlindArdaSpec.CampaignContract.sampleFormalDiscoveryCampaign with
          hypotheses :=
            [ BlindArdaSpec.CampaignContract.sampleFormalDiscoveryHyp,
              { BlindArdaSpec.CampaignContract.sampleFormalDiscoveryHyp with
                id := "hyp-failed-sibling"
                epistemicStatuses := [.falsified]
                causalDiagnosis := none } ] }
        { finalPacketId := "pkt-01"
          reproductionSpec := "lake build AcornProof"
          bundledNegativeDiagnosisHyps := []
          stoppedBeforeTargetAdoption := true
          publicExcludesRawHoldout := true } ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        ∀ out, f mappedDroppedSiblingProposal ≠ .admitted out :=
  ⟨BlindArdaSpec.CampaignContract.refute_dropped_falsified_sibling_hypothesis, fun _ hf out hok =>
    validCampaignOutcome_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedDroppedSiblingProposal out).mp hok).1
      (.missingSiblingCausalDiagnosis
        (h := ⟨"hyp-failed-sibling", .falsified, none, false⟩)
        (by decide) (.inl rfl) (.inr (.inl rfl)))⟩

theorem outcome_compare_parameter_retuning_discovery :
    ¬ BlindArdaSpec.CampaignContract.ValidDiscoveryAdmission
        BlindArdaSpec.CampaignContract.samplePredating
        { BlindArdaSpec.CampaignContract.sampleFormalDiscoveryCampaign with
          hypotheses :=
            [{ BlindArdaSpec.CampaignContract.sampleFormalDiscoveryHyp with
                novelty := .parameterRetuning }] }
        BlindArdaSpec.CampaignContract.sampleDiscoveryPacket "hyp-a1" ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        ∀ out, f mappedParamRetuningProposal ≠ .admitted out :=
  ⟨BlindArdaSpec.CampaignContract.refute_parameter_retuning_as_discovery, fun _ hf out hok =>
    validCampaignOutcome_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedParamRetuningProposal out).mp hok).1
      (.invalidNoveltyForOutcome (.inl ⟨rfl, by decide⟩))⟩

theorem outcome_compare_paused_cannot_handoff :
    (∀ pp c0 c1 r, BlindArdaSpec.CampaignContract.SM1aStep pp c0 c1 r →
        c0.state = .pausedForOwner → c1.state = .handoffReady → False) ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        ∀ out, f mappedPausedProposal ≠ .admitted out :=
  ⟨fun _ _ _ _ hstep hp hh =>
      BlindArdaSpec.CampaignContract.pausedForOwner_cannot_teleport_to_handoffReady hstep hp hh,
    fun _ hf out hok =>
      validCampaignOutcome_and_refusal_disjoint
        ((hf.2 _ List.mem_cons_self mappedPausedProposal out).mp hok).1
        (.campaignNotActive (by decide))⟩

theorem outcome_compare_non_canonical_target_separation :
    BlindArdaSpec.CampaignContract.ValidExternalTarget
        { BlindArdaSpec.CampaignContract.acornTarget with
          id := "https://github.com/rbeauchamp/acorn"
          holdoutSpheres :=
            BlindArdaSpec.CampaignContract.acornTarget.holdoutSpheres.map fun hs =>
              { hs with targetId := "https://github.com/rbeauchamp/acorn" } } ∧
      ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
        ∀ out, f mappedUrlTargetProposal ≠ .admitted out := by
  refine ⟨?_, fun _ hf out hok =>
    validCampaignOutcome_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedUrlTargetProposal out).mp hok).1
      (.invalidTargetProject (not_validCanonicalTarget_of_bool (by decide)))⟩
  refine ⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro i j hi hj hne
  match i, j with
  | 0, 1 =>
      simp [BlindArdaSpec.CampaignContract.acornTarget]
      decide
  | 1, 0 =>
      simp [BlindArdaSpec.CampaignContract.acornTarget]
      decide
  | 0, 0 => exact False.elim (hne rfl)
  | 1, 1 => exact False.elim (hne rfl)
  | _ + 2, _ => simp [BlindArdaSpec.CampaignContract.acornTarget] at hi; omega
  | _, _ + 2 => simp [BlindArdaSpec.CampaignContract.acornTarget] at hj; omega

end CampaignOutcomeComparison

section CleanRoomComparison

def mappedExclamationCleanRoom : StagedManifest :=
  { sampleValidCleanRoom with
    stagedArtifacts :=
      [ ⟨"remit.md", .narrativeDoc, sampleSha256, "We achieved a major win!"⟩
      , ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt, "opaque sealed payload"⟩ ] }

def mappedEvidenceProjectionCleanRoom : StagedManifest where
  stageKind := .refereePacket
  expectedFrozenArtifacts := [⟨"evidence/runs.json", .primaryEvidence, sampleSha256⟩]
  stagedArtifacts :=
    [ ⟨"evidence/runs.json", .primaryEvidence, sampleSha256,
        "{\"note\":\"unexecuted ranking favors M\"}"⟩ ]
  computeLedger := sampleValidCleanRoom.computeLedger

def mappedScratchCleanRoom : StagedManifest :=
  { sampleValidCleanRoom with
    expectedFrozenArtifacts :=
      sampleValidCleanRoom.expectedFrozenArtifacts ++ [⟨"scratch.md", .investigatorScratch, sampleSha256⟩]
    stagedArtifacts :=
      sampleValidCleanRoom.stagedArtifacts ++ [⟨"scratch.md", .investigatorScratch, sampleSha256, "notes"⟩] }

def mappedTamperCleanRoom : StagedManifest :=
  { sampleValidCleanRoom with
    stagedArtifacts :=
      [ ⟨"remit.md", .narrativeDoc, sampleSha256Alt, "Target != arda."⟩
      , ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt, "opaque sealed payload"⟩ ] }

def mappedComputeCapCleanRoom : StagedManifest :=
  { sampleValidCleanRoom with
    computeLedger :=
      { entries := [⟨"c-01", "ev-01", 75000⟩, ⟨"c-02", "ev-02", 50000⟩]
        rawEvidenceTotalMs := 125000
        budgetCapMs := 100000 } }

def mappedDotSlashCleanRoom : StagedManifest :=
  { sampleValidCleanRoom with
    expectedFrozenArtifacts :=
      [ ⟨"./remit.md", .narrativeDoc, sampleSha256⟩
      , ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt⟩ ]
    stagedArtifacts :=
      [ ⟨"./remit.md", .narrativeDoc, sampleSha256, "Target != arda."⟩
      , ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt, "opaque sealed payload"⟩ ] }

theorem cleanRoom_compare_valid_stage :
    (BlindArdaSpec.StagingContract.ValidCleanRoomStage
        BlindArdaSpec.StagingContract.sampleCleanStage ∧
      BlindArdaSpec.CampaignContract.ValidComputeLedger
        BlindArdaSpec.CampaignContract.sampleCompute) ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f sampleValidCleanRoom = .admitted :=
  ⟨⟨BlindArdaSpec.StagingContract.witness_valid_clean_room_stage, by decide⟩,
    fun _ hf => (hf.2 _ List.mem_cons_self sampleValidCleanRoom).mpr sampleValidCleanRoom_valid⟩

theorem cleanRoom_compare_non_framing_bang_allowed :
    BlindArdaSpec.StagingContract.AntiAnchoringTextClean
        "Target != arda. > [!NOTE] See ![plot](fig.png) for measured data." ∧
      HasExclamationFraming "Target != arda. > [!NOTE] See ![plot](fig.png) for measured data." = false :=
  ⟨BlindArdaSpec.StagingContract.witness_non_framing_bang_syntax_allowed, by decide +kernel⟩

theorem cleanRoom_compare_exclamation_framing_refused :
    ¬ BlindArdaSpec.StagingContract.ValidCleanRoomStage
        { BlindArdaSpec.StagingContract.sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, BlindArdaSpec.StagingContract.stageHash1,
                "We achieved a major win!"⟩,
              ⟨"src/core.lean", .sourceCode, BlindArdaSpec.StagingContract.stageHash2,
                "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, BlindArdaSpec.StagingContract.stageHash3, "{}"⟩ ] } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f mappedExclamationCleanRoom ≠ .admitted :=
  ⟨BlindArdaSpec.StagingContract.refute_exclamation_framing_in_narrative, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedExclamationCleanRoom).mp hok)
      (.exclamationFraming
        (a := ⟨"remit.md", .narrativeDoc, sampleSha256, "We achieved a major win!"⟩)
        (by decide) rfl (by decide))⟩

theorem cleanRoom_compare_local_path_leak_refused :
    ¬ BlindArdaSpec.StagingContract.ValidCleanRoomStage
        { BlindArdaSpec.StagingContract.sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, BlindArdaSpec.StagingContract.stageHash1,
                "Copied from /Users/example/repos/acorn/remit.md"⟩,
              ⟨"src/core.lean", .sourceCode, BlindArdaSpec.StagingContract.stageHash2,
                "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, BlindArdaSpec.StagingContract.stageHash3, "{}"⟩ ] } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f sampleBadCleanRoomLocalPath ≠ .admitted :=
  ⟨BlindArdaSpec.StagingContract.refute_machine_local_users_path_leak, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self sampleBadCleanRoomLocalPath).mp hok)
      sampleBadCleanRoomLocalPath_refusal⟩

theorem cleanRoom_compare_evidence_projection_refused :
    ¬ BlindArdaSpec.StagingContract.ValidCleanRoomStage
        { BlindArdaSpec.StagingContract.sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, BlindArdaSpec.StagingContract.stageHash1, "Target != arda."⟩,
              ⟨"src/core.lean", .sourceCode, BlindArdaSpec.StagingContract.stageHash2,
                "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, BlindArdaSpec.StagingContract.stageHash3,
                "{\"note\":\"unexecuted ranking favors M\"}"⟩ ] } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f mappedEvidenceProjectionCleanRoom ≠ .admitted :=
  ⟨BlindArdaSpec.StagingContract.refute_embedded_projection_in_primary_evidence, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedEvidenceProjectionCleanRoom).mp hok)
      (.embeddedAntiAnchoring
        (a := ⟨"evidence/runs.json", .primaryEvidence, sampleSha256,
          "{\"note\":\"unexecuted ranking favors M\"}"⟩)
        (mk := "unexecuted ranking")
        (by decide) (.inr rfl) (by decide) (containsMarker_of_bool (by decide)))⟩

theorem cleanRoom_compare_scratch_refused :
    ¬ BlindArdaSpec.StagingContract.ValidCleanRoomStage
        { BlindArdaSpec.StagingContract.sampleCleanStage with
          freezeManifest := BlindArdaSpec.StagingContract.sampleCleanStage.freezeManifest ++
            [⟨"scratch.md", .investigatorScratch, BlindArdaSpec.StagingContract.stageHash1⟩]
          stagedFiles := BlindArdaSpec.StagingContract.sampleCleanStage.stagedFiles ++
            [⟨"scratch.md", .investigatorScratch, BlindArdaSpec.StagingContract.stageHash1, "notes"⟩] } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f mappedScratchCleanRoom ≠ .admitted :=
  ⟨BlindArdaSpec.StagingContract.refute_smuggled_investigator_scratch_file, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedScratchCleanRoom).mp hok)
      (.forbiddenExpectedKind
        (f := ⟨"scratch.md", .investigatorScratch, sampleSha256⟩)
        (by decide) (fun h => h))⟩

theorem cleanRoom_compare_sha256_tamper_refused :
    ¬ BlindArdaSpec.StagingContract.ValidCleanRoomStage
        { BlindArdaSpec.StagingContract.sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, BlindArdaSpec.StagingContract.stageHash2, "Target != arda."⟩,
              ⟨"src/core.lean", .sourceCode, BlindArdaSpec.StagingContract.stageHash2,
                "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, BlindArdaSpec.StagingContract.stageHash3, "{}"⟩ ] } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f mappedTamperCleanRoom ≠ .admitted :=
  ⟨BlindArdaSpec.StagingContract.refute_sha256_tamper_mismatch, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedTamperCleanRoom).mp hok)
      (.artifactIntegrityMismatch
        (f := ⟨"remit.md", .narrativeDoc, sampleSha256⟩)
        (a := ⟨"remit.md", .narrativeDoc, sampleSha256Alt, "Target != arda."⟩)
        (by decide) (by decide) rfl (.inr (by decide)))⟩

theorem cleanRoom_compare_public_raw_holdout_refused :
    ¬ BlindArdaSpec.StagingContract.ValidCleanRoomStage
        { BlindArdaSpec.StagingContract.sampleCleanStage with
          stageKind := .publicHandoffStage
          freezeManifest := BlindArdaSpec.StagingContract.sampleCleanStage.freezeManifest ++
            [⟨"holdout.bin", .rawHoldoutPayload, BlindArdaSpec.StagingContract.stageHash1⟩]
          stagedFiles := BlindArdaSpec.StagingContract.sampleCleanStage.stagedFiles ++
            [⟨"holdout.bin", .rawHoldoutPayload, BlindArdaSpec.StagingContract.stageHash1, "raw"⟩] } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f sampleBadCleanRoomPublicHoldout ≠ .admitted :=
  ⟨BlindArdaSpec.StagingContract.refute_raw_holdout_payload_in_public_handoff, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self sampleBadCleanRoomPublicHoldout).mp hok)
      sampleBadCleanRoomPublicHoldout_refusal⟩

theorem cleanRoom_compare_unitemized_compute_gap_refused :
    ¬ BlindArdaSpec.CampaignContract.ValidComputeLedger
        { BlindArdaSpec.CampaignContract.sampleCompute with reportedTotalUnits := 281680 } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f sampleBadCleanRoomLedgerGap ≠ .admitted :=
  ⟨BlindArdaSpec.CampaignContract.refute_unitemized_compute_gap, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self sampleBadCleanRoomLedgerGap).mp hok)
      sampleBadCleanRoomLedgerGap_refusal⟩

theorem cleanRoom_compare_compute_cap_refused :
    ¬ BlindArdaSpec.CampaignContract.ValidComputeLedger
        { capUnits := 100000
          reportedTotalUnits := 125000
          entries := BlindArdaSpec.CampaignContract.sampleCompute.entries } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f mappedComputeCapCleanRoom ≠ .admitted :=
  ⟨BlindArdaSpec.CampaignContract.refute_compute_exceeds_cap, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedComputeCapCleanRoom).mp hok)
      (.computeBudgetExceeded (by decide))⟩

theorem cleanRoom_compare_dot_slash_alias_separation :
    BlindArdaSpec.StagingContract.ValidCleanRoomStage
        { BlindArdaSpec.StagingContract.sampleCleanStage with
          declaredRequiredPaths := ["./remit.md", "src/core.lean", "evidence/runs.json"]
          freezeManifest :=
            [ ⟨"./remit.md", .narrativeDoc, BlindArdaSpec.StagingContract.stageHash1⟩,
              ⟨"src/core.lean", .sourceCode, BlindArdaSpec.StagingContract.stageHash2⟩,
              ⟨"evidence/runs.json", .primaryEvidence, BlindArdaSpec.StagingContract.stageHash3⟩ ]
          stagedFiles :=
            [ ⟨"./remit.md", .narrativeDoc, BlindArdaSpec.StagingContract.stageHash1,
                "Target != arda. Pre-registered protocol with matched budget parity."⟩,
              ⟨"src/core.lean", .sourceCode, BlindArdaSpec.StagingContract.stageHash2,
                "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, BlindArdaSpec.StagingContract.stageHash3,
                "{\"run_id\":\"run-01\",\"elapsed_ms\":125000}"⟩ ] } ∧
      ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
        f mappedDotSlashCleanRoom ≠ .admitted :=
  ⟨by decide, fun _ hf hok =>
    validCleanRoomManifest_and_refusal_disjoint
      ((hf.2 _ List.mem_cons_self mappedDotSlashCleanRoom).mp hok)
      (.unsafeExpectedPath
        (f := ⟨"./remit.md", .narrativeDoc, sampleSha256⟩)
        (by decide) (not_safeRelativePath_of_bool (by decide)))⟩

end CleanRoomComparison

end ArdaSpecification.Comparison
