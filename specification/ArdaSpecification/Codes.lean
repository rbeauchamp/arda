module

public import LeanIntent.Declared
public import Arda.Types

@[expose] public section

namespace ArdaSpecification.Codes

deriving instance LeanIntent.HasCode for Arda.NoveltyClass
deriving instance LeanIntent.HasCode for Arda.PriorArtState
deriving instance LeanIntent.HasCode for Arda.PriorArtRecord
deriving instance LeanIntent.HasCode for Arda.PriorArtCitation
deriving instance LeanIntent.HasCode for Arda.PriorArtAudit
deriving instance LeanIntent.HasCode for Arda.EpistemicStatus
deriving instance LeanIntent.HasCode for Arda.HoldoutState
deriving instance LeanIntent.HasCode for Arda.ConfirmationMode
deriving instance LeanIntent.HasCode for Arda.VerdictKind
deriving instance LeanIntent.HasCode for Arda.OutcomeKind
deriving instance LeanIntent.HasCode for Arda.CampaignState
deriving instance LeanIntent.HasCode for Arda.ActorRole
deriving instance LeanIntent.HasCode for Arda.ActorAssignment
deriving instance LeanIntent.HasCode for Arda.BlindReviewRecord
deriving instance LeanIntent.HasCode for Arda.CampaignGovernance
deriving instance LeanIntent.HasCode for Arda.ClaimProposal
deriving instance LeanIntent.HasCode for Arda.ConfirmationEvidence
deriving instance LeanIntent.HasCode for Arda.HypothesisDiagnosis
deriving instance LeanIntent.HasCode for Arda.GroundingEvidence
deriving instance LeanIntent.HasCode for Arda.CampaignOutcomeProposal
deriving instance LeanIntent.HasCode for Arda.SeedNamespace
deriving instance LeanIntent.HasCode for Arda.SeedEntry
deriving instance LeanIntent.HasCode for Arda.SeedLedger
deriving instance LeanIntent.HasCode for Arda.SeedRetirementRequest
deriving instance LeanIntent.HasCode for Arda.ComputeEntry
deriving instance LeanIntent.HasCode for Arda.ComputeLedger
deriving instance LeanIntent.HasCode for Arda.StageKind
deriving instance LeanIntent.HasCode for Arda.ArtifactKind
deriving instance LeanIntent.HasCode for Arda.FrozenArtifactEntry
deriving instance LeanIntent.HasCode for Arda.StagedArtifact
deriving instance LeanIntent.HasCode for Arda.StagedManifest
deriving instance LeanIntent.HasCode for Arda.HygieneViolation
deriving instance LeanIntent.HasCode for Arda.SeedError
deriving instance LeanIntent.HasCode for Arda.SeedRetireError
deriving instance LeanIntent.HasCode for Arda.PriorArtError
deriving instance LeanIntent.HasCode for Arda.OutcomeGovernanceError
deriving instance LeanIntent.HasCode for Arda.OutcomeClaimError
deriving instance LeanIntent.HasCode for Arda.OutcomeError
deriving instance LeanIntent.HasCode for Arda.CleanRoomError
deriving instance LeanIntent.HasCode for Arda.CheckVerdict
deriving instance LeanIntent.HasCode for Arda.AdmissionResult

end ArdaSpecification.Codes
