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

structure PriorArtCitation where
  sourceId : String
  pinnedRevisionPin : Option String
  pinnedSha256 : Option String
  requiresReadVerified : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure PriorArtAudit where
  searchScope : String
  records : List PriorArtRecord
  previousRecords : List PriorArtRecord
  citations : List PriorArtCitation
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
  openDefectIds : List String
  deriving @[expose] DecidableEq, @[expose] Repr

structure CampaignGovernance where
  targetProject : String
  campaignState : CampaignState
  integrityViolationDetected : Bool
  actors : List ActorAssignment
  finalPacketId : String
  reviews : List BlindReviewRecord
  resolvedDefectIds : List String
  deriving @[expose] DecidableEq, @[expose] Repr

structure ClaimProposal where
  proposedOutcome : OutcomeKind
  noveltyClass : NoveltyClass
  hypothesisFrozen : Bool
  epistemicStatuses : List EpistemicStatus
  reproductionSpec : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure ConfirmationEvidence where
  confirmationMode : ConfirmationMode
  holdoutState : HoldoutState
  hasIndependentMachineCheckedProof : Bool
  isComparative : Bool
  hasFairRivalSteelman : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure HypothesisDiagnosis where
  hypothesisId : String
  status : EpistemicStatus
  causalDiagnosis : Option String
  bundledInHandoff : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure GroundingEvidence where
  unreadPredatingPriorArtCount : Nat
  readVerifiedPriorArtCount : Nat
  primaryCausalDiagnosis : Option String
  siblingDiagnoses : List HypothesisDiagnosis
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
  previousRetiredHoldoutSeeds : List UInt64
  deriving @[expose] DecidableEq, @[expose] Repr

structure SeedRetirementRequest where
  active : List SeedEntry
  retired : List UInt64
  toRetire : List UInt64
  deriving @[expose] DecidableEq, @[expose] Repr

structure ComputeEntry where
  runId : String
  evidenceRef : String
  durationMs : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure ComputeLedger where
  entries : List ComputeEntry
  rawEvidenceTotalMs : Nat
  budgetCapMs : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

inductive StageKind where
  | refereePacket
  | publicHandoff
  deriving @[expose] DecidableEq, @[expose] Repr

inductive ArtifactKind where
  | narrativeDoc
  | sourceCode
  | primaryEvidence
  | manifestFile
  | priorRefereeVerdict
  | rawHoldoutPayload
  | investigatorScratch
  deriving @[expose] DecidableEq, @[expose] Repr

structure FrozenArtifactEntry where
  path : String
  kind : ArtifactKind
  expectedSha256 : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure StagedArtifact where
  path : String
  kind : ArtifactKind
  contentSha256 : String
  content : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure StagedManifest where
  stageKind : StageKind
  expectedFrozenArtifacts : List FrozenArtifactEntry
  stagedArtifacts : List StagedArtifact
  computeLedger : ComputeLedger
  deriving @[expose] DecidableEq, @[expose] Repr

inductive HygieneViolation where
  | unsafeArtifactPath (artifact : String)
  | forbiddenArtifactKind (artifact : String) (kind : ArtifactKind)
  | localPathLeak (artifact : String) (marker : String)
  | secretLeak (artifact : String) (marker : String)
  | embeddedAntiAnchoring (artifact : String) (marker : String)
  | exclamationFraming (artifact : String)
  | missingFrozenArtifact (artifact : String)
  | unmanifestedStagedArtifact (artifact : String)
  | artifactIntegrityMismatch (artifact : String)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive SeedError where
  | emptySeedLedger
  | blankSeedOrigin (seed : UInt64)
  | duplicateSeed (seed : UInt64)
  | crossNamespaceCollision (seed : UInt64)
  | retiredHoldoutReuse (seed : UInt64)
  | retiredHoldoutDropped (seed : UInt64)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive SeedRetireError where
  | emptyRetirementRequest
  | duplicateRetirementRequest (seed : UInt64)
  | seedNotFound (seed : UInt64)
  | nonHoldoutSeed (seed : UInt64) (seedNamespace : SeedNamespace)
  | alreadyRetired (seed : UInt64)
  | invalidSeedLedger (err : SeedError)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive PriorArtError where
  | blankSearchScope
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
  | citationRevisionMismatch (sourceId : String)
  | citationSha256Mismatch (sourceId : String)
  | citationRequiresReadVerified (sourceId : String)
  | unreadPredatingSource (sourceId : String)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive OutcomeGovernanceError where
  | blankTargetProject
  | invalidTargetProject
  | targetSelfImprovement
  | campaignNotActive (state : CampaignState)
  | integrityViolationPresent
  | blankActorId
  | missingRequiredActorRole (role : ActorRole)
  | roleOverlap (actorId : String)
  | blankFinalPacketId
  | blankReviewField
  | unassignedReferee (refereeId : String)
  | duplicateRefereeOnPacket (packetId : String) (refereeId : String)
  | disqualifyingVerdictPresent (packetId : String) (refereeId : String)
  | invalidRepairableDefects (packetId : String) (refereeId : String)
  | unsettledRepairableDefect (packetId : String) (refereeId : String)
  | unresolvedPriorDefect (defectId : String)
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
  | missingSiblingCausalDiagnosis (hypothesisId : String)
  | missingReproductionSpec
  deriving @[expose] DecidableEq, @[expose] Repr

inductive OutcomeError where
  | governance (err : OutcomeGovernanceError)
  | claim (err : OutcomeClaimError)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive CleanRoomError where
  | emptyExpectedFrozenArtifacts
  | duplicateArtifactPath (path : String)
  | invalidArtifactSha256 (path : String)
  | hygieneViolation (violation : HygieneViolation)
  | zeroBudgetCap
  | blankComputeField (runId : String)
  | duplicateComputeRunId (runId : String)
  | computeLedgerMismatch (itemizedMs : Nat) (rawMs : Nat)
  | computeBudgetExceeded (actualMs : Nat) (capMs : Nat)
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
