module

public import ArdaSpecification.Deliverables
public import ArdaSpecification.Refinement

@[expose] public section

namespace ArdaSpecification.Implementations

open LeanIntent
open ArdaSpecification.Deliverables
open ArdaSpecification.Refinement

def validateSeedsImplementation : Implementation validateSeedsDeliverable where
  subject := Arda.Seed.validateSeeds
  meets := validateSeeds_meets

def retireHoldoutSeedsImplementation : Implementation retireHoldoutSeedsDeliverable where
  subject := Arda.Seed.retireHoldoutSeeds
  meets := retireHoldoutSeeds_meets

def validatePriorArtImplementation : Implementation validatePriorArtDeliverable where
  subject := Arda.Source.validatePriorArt
  meets := validatePriorArt_meets

def validateCampaignOutcomeImplementation : Implementation validateCampaignOutcomeDeliverable where
  subject := Arda.Campaign.validateCampaignOutcome
  meets := validateCampaignOutcome_meets

def validateCleanRoomImplementation : Implementation validateCleanRoomDeliverable where
  subject := Arda.Hygiene.validateCleanRoom
  meets := validateCleanRoom_meets

end ArdaSpecification.Implementations
