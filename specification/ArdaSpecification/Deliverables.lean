module

public import LeanIntent.Implementation
public import ArdaSpecification.Explanations

@[expose] public section

namespace ArdaSpecification.Deliverables

open LeanIntent
open ArdaSpecification.Records
open ArdaSpecification.Explanations

theorem emptyKeeps {W : Type} (r : IntentRecord W) : Keeps r [] :=
  (keeps_iff r []).mpr fun _ h => nomatch h

def validateSeedsDeliverable : Deliverable ValidateSeedsFn where
  record := validateSeedsRecord
  explanation := validateSeedsExplained
  answers := []
  keeps := emptyKeeps _

def validatePriorArtDeliverable : Deliverable ValidatePriorArtFn where
  record := validatePriorArtRecord
  explanation := validatePriorArtExplained
  answers := []
  keeps := emptyKeeps _

def validateCampaignOutcomeDeliverable : Deliverable ValidateCampaignOutcomeFn where
  record := validateCampaignOutcomeRecord
  explanation := validateCampaignOutcomeExplained
  answers := []
  keeps := emptyKeeps _

def validateCleanRoomDeliverable : Deliverable ValidateCleanRoomFn where
  record := validateCleanRoomRecord
  explanation := validateCleanRoomExplained
  answers := []
  keeps := emptyKeeps _

def validateSeedsAwaiting : AwaitingImplementation validateSeedsDeliverable where
  reason := "Tracked in rbeauchamp/arda#5 Phase 1: specification sealed before Step 3 blind comparison and Step 5 ArdaCore implementation."

def validatePriorArtAwaiting : AwaitingImplementation validatePriorArtDeliverable where
  reason := "Tracked in rbeauchamp/arda#5 Phase 1: specification sealed before Step 3 blind comparison and Step 5 ArdaCore implementation."

def validateCampaignOutcomeAwaiting : AwaitingImplementation validateCampaignOutcomeDeliverable where
  reason := "Tracked in rbeauchamp/arda#5 Phase 1: specification sealed before Step 3 blind comparison and Step 5 ArdaCore implementation."

def validateCleanRoomAwaiting : AwaitingImplementation validateCleanRoomDeliverable where
  reason := "Tracked in rbeauchamp/arda#5 Phase 1: specification sealed before Step 3 blind comparison and Step 5 ArdaCore implementation."

end ArdaSpecification.Deliverables
