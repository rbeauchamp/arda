module

public import LeanIntent.Execution
public import ArdaSpecification.Deliverables

@[expose] public section

namespace ArdaSpecification.Execution

open LeanIntent
open ArdaSpecification.Deliverables

def validateSeedsRuns : Runs validateSeedsDeliverable where
  executable := `arda

def retireHoldoutSeedsRuns : Runs retireHoldoutSeedsDeliverable where
  executable := `arda

def validatePriorArtRuns : Runs validatePriorArtDeliverable where
  executable := `arda

def validateCampaignOutcomeRuns : Runs validateCampaignOutcomeDeliverable where
  executable := `arda

def validateCleanRoomRuns : Runs validateCleanRoomDeliverable where
  executable := `arda

end ArdaSpecification.Execution
