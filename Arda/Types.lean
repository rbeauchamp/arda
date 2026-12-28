module

public section

namespace Arda

inductive NoveltyClass where
  | structuralNovelty
  | parameterRetuning
  | priorArtAdaptation
  deriving @[expose] DecidableEq, @[expose] Repr

inductive PriorArtState where
  | unread
  | abstractOnly
  | readVerified
  deriving @[expose] DecidableEq, @[expose] Repr

structure PriorArtRecord where
  sourceId : String
  revisionPin : String
  state : PriorArtState
  provenanceSha256 : Option String
  inspectedSpan : Option String
  predatesClaim : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure PriorArtAudit where
  records : List PriorArtRecord
  previousRecords : List PriorArtRecord
  referencedSourceIds : List String
  requiresZeroUnreadPredating : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

inductive EpistemicStatus where
  | conjectured
  | constructed
  | assumed
  | observed
  | formallyArgued
  | machineChecked
  | falsified
  | unresolved
  deriving @[expose] DecidableEq, @[expose] Repr

inductive HoldoutState where
  | untouched
  | spentPassed
  | spentFailed
  deriving @[expose] DecidableEq, @[expose] Repr

inductive ConfirmationMode where
  | empiricalHoldout
  | deductiveProof
  | dual
  deriving @[expose] DecidableEq, @[expose] Repr

inductive VerdictKind where
  | accepted
  | repairableDefect
  | disqualifyingRejection
  deriving @[expose] DecidableEq, @[expose] Repr

inductive OutcomeKind where
  | verifiedDiscoveryCandidate
  | provedObstructionOrNegativeLesson
  | verifiedPriorArtBaseline
  deriving @[expose] DecidableEq, @[expose] Repr

inductive CampaignState where
  | active
  | pausedForOwner
  | handoffReady
  | terminalHalt
  | aborted
  deriving @[expose] DecidableEq, @[expose] Repr

inductive ActorRole where
  | authOrResolver
  | investigator
  | blindReferee
  deriving @[expose] DecidableEq, @[expose] Repr

structure ActorAssignment where
  actorId : String
  role : ActorRole
  deriving @[expose] DecidableEq, @[expose] Repr

structure BlindReviewRecord where
  packetId : String
  refereeId : String
  verdict : VerdictKind
  deriving @[expose] DecidableEq, @[expose] Repr

structure CampaignGovernance where
  targetProject : String
  campaignState : CampaignState
  actors : List ActorAssignment
  finalPacketId : String
  reviews : List BlindReviewRecord
  deriving @[expose] DecidableEq, @[expose] Repr

structure ClaimProposal where
  proposedOutcome : OutcomeKind
  noveltyClass : NoveltyClass
  hypothesisFrozen : Bool
  epistemicStatuses : List EpistemicStatus
  hasReproductionSpec : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure ConfirmationEvidence where
  confirmationMode : ConfirmationMode
  holdoutState : HoldoutState
  hasIndependentMachineCheckedProof : Bool
  isComparative : Bool
  hasFairRivalSteelman : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure GroundingEvidence where
  unreadPredatingPriorArtCount : Nat
  readVerifiedPriorArtCount : Nat
  hasVerbatimCausalDiagnosis : Bool
  missingSiblingCausalDiagnosisCount : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure CampaignOutcomeProposal where
  governance : CampaignGovernance
  claim : ClaimProposal
  confirmation : ConfirmationEvidence
  grounding : GroundingEvidence
  deriving @[expose] DecidableEq, @[expose] Repr

inductive SeedNamespace where
  | exploratory
  | blindHoldout
  | sealedTarget
  deriving @[expose] DecidableEq, @[expose] Repr

structure SeedEntry where
  seed : UInt64
  seedNamespace : SeedNamespace
  origin : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure SeedLedger where
  entries : List SeedEntry
  retiredHoldoutSeeds : List UInt64
  deriving @[expose] DecidableEq, @[expose] Repr

structure ComputeEntry where
  runId : String
  durationMs : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure ComputeLedger where
  entries : List ComputeEntry
  rawEvidenceTotalMs : Nat
  budgetCapMs : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

inductive HygieneViolation where
  | localPathLeak (artifact : String) (marker : String)
  | embeddedAntiAnchoring (artifact : String) (marker : String)
  | missingFrozenArtifact (artifact : String)
  deriving @[expose] DecidableEq, @[expose] Repr

structure StagedArtifact where
  path : String
  content : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure StagedManifest where
  expectedFrozenArtifacts : List String
  stagedArtifacts : List StagedArtifact
  computeLedger : ComputeLedger
  deriving @[expose] DecidableEq, @[expose] Repr

inductive SeedError where
  | emptySeedLedger
  | blankSeedOrigin (seed : UInt64)
  | duplicateSeed (seed : UInt64)
  | crossNamespaceCollision (seed : UInt64)
  | retiredHoldoutReuse (seed : UInt64)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive PriorArtError where
  | blankSourceId
  | duplicateSourceId (sourceId : String)
  | blankRevisionPin (sourceId : String)
  | missingProvenance (sourceId : String)
  | invalidSha256 (sourceId : String)
  | blankInspectedSpan (sourceId : String)
  | unexpectedProvenance (sourceId : String)
  | missingPreviousSource (sourceId : String)
  | revisionPinChanged (sourceId : String)
  | priorArtDowngrade (sourceId : String)
  | provenanceChanged (sourceId : String)
  | unknownPriorArtReference (sourceId : String)
  | unreadPredatingSource (sourceId : String)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive OutcomeGovernanceError where
  | blankTargetProject
  | targetSelfImprovement
  | campaignNotActive (state : CampaignState)
  | blankActorId
  | missingRequiredActorRole (role : ActorRole)
  | roleOverlap (actorId : String)
  | blankFinalPacketId
  | blankReviewField
  | unassignedReferee (refereeId : String)
  | duplicateRefereeOnPacket (packetId : String) (refereeId : String)
  | disqualifyingVerdictPresent (packetId : String) (refereeId : String)
  | unsettledRepairableDefect (packetId : String) (refereeId : String)
  | insufficientAcceptedReferees (required : Nat) (actual : Nat)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive OutcomeClaimError where
  | emptyEpistemicStatus
  | invalidEpistemicStatus (status : EpistemicStatus)
  | missingQualifyingEpistemicStatus
  | invalidNoveltyForOutcome (novelty : NoveltyClass) (outcome : OutcomeKind)
  | missingFrozenHypothesis
  | failedHoldoutForDiscovery
  | missingConfirmatoryVerification (mode : ConfirmationMode)
  | missingRivalSteelman
  | unreadPredatingSourcesRemain (count : Nat)
  | missingPriorArtGrounding
  | missingCausalDiagnosis
  | missingSiblingCausalDiagnosis (count : Nat)
  | missingReproductionSpec
  deriving @[expose] DecidableEq, @[expose] Repr

inductive OutcomeError where
  | governance (err : OutcomeGovernanceError)
  | claim (err : OutcomeClaimError)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive CleanRoomError where
  | emptyExpectedFrozenArtifacts
  | blankArtifactPath
  | duplicateArtifactPath (path : String)
  | hygieneViolation (violation : HygieneViolation)
  | zeroBudgetCap
  | blankComputeRunId
  | duplicateComputeRunId (runId : String)
  | computeLedgerMismatch (itemizedMs : Nat) (rawMs : Nat)
  | computeBudgetExceeded (actualMs : Nat) (capMs : Nat)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive RefusalReason where
  | seed (err : SeedError)
  | priorArt (err : PriorArtError)
  | outcome (err : OutcomeError)
  | cleanRoom (err : CleanRoomError)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive CheckVerdict (ε : Type) where
  | admitted
  | refused (primary : ε) (extras : List ε)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive AdmissionResult (ε α : Type) where
  | admitted (value : α)
  | refused (primary : ε) (extras : List ε)
  deriving @[expose] DecidableEq, @[expose] Repr

end Arda
