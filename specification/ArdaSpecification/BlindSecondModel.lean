module

@[expose] public section

namespace ArdaSpecification.BlindSecondModel

namespace BlindArdaSpec

namespace Common

def NoDup {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def decNoDup {α : Type} [DecidableEq α] : (xs : List α) → Decidable (NoDup xs)
  | [] => isTrue trivial
  | x :: xs =>
      match inferInstanceAs (Decidable (x ∉ xs)), decNoDup xs with
      | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
      | isFalse h1, _ => isFalse (fun h => h1 h.1)
      | _, isFalse h2 => isFalse (fun h => h2 h.2)

instance {α : Type} [DecidableEq α] (xs : List α) : Decidable (NoDup xs) :=
  decNoDup xs

def Disjoint {α : Type} (xs ys : List α) : Prop :=
  ∀ x ∈ xs, x ∉ ys

instance {α : Type} [DecidableEq α] (xs ys : List α) : Decidable (Disjoint xs ys) :=
  inferInstanceAs (Decidable (∀ x ∈ xs, x ∉ ys))

def ListSubset {α : Type} (xs ys : List α) : Prop :=
  ∀ x ∈ xs, x ∈ ys

instance {α : Type} [DecidableEq α] (xs ys : List α) : Decidable (ListSubset xs ys) :=
  inferInstanceAs (Decidable (∀ x ∈ xs, x ∈ ys))

def SameSet {α : Type} (xs ys : List α) : Prop :=
  ListSubset xs ys ∧ ListSubset ys xs

instance {α : Type} [DecidableEq α] (xs ys : List α) : Decidable (SameSet xs ys) :=
  inferInstanceAs (Decidable (ListSubset xs ys ∧ ListSubset ys xs))

theorem disjoint_symm {α : Type} {xs ys : List α} (h : Disjoint xs ys) : Disjoint ys xs := by
  intro y hy hyx
  exact h y hyx hy

theorem subset_trans {α : Type} {xs ys zs : List α} (h1 : ListSubset xs ys) (h2 : ListSubset ys zs) :
    ListSubset xs zs := by
  intro x hx
  exact h2 x (h1 x hx)

theorem noDup_ge_two_distinct {α : Type} {xs : List α} (hnd : NoDup xs) (hlen : xs.length ≥ 2) :
    ∃ a b, a ∈ xs ∧ b ∈ xs ∧ a ≠ b := by
  cases xs with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b tail =>
          refine ⟨a, b, List.Mem.head _, List.Mem.tail _ (List.Mem.head _), ?_⟩
          intro hab
          subst hab
          exact hnd.1 (List.Mem.head _)

def OptionSatisfies {α : Type} (p : α → Prop) : Option α → Prop
  | none => False
  | some x => p x

instance {α : Type} {p : α → Prop} [∀ x, Decidable (p x)] :
    (o : Option α) → Decidable (OptionSatisfies p o)
  | none => isFalse id
  | some x => inferInstanceAs (Decidable (p x))

def OptionSatisfiesOrNone {α : Type} (p : α → Prop) : Option α → Prop
  | none => True
  | some x => p x

instance {α : Type} {p : α → Prop} [∀ x, Decidable (p x)] :
    (o : Option α) → Decidable (OptionSatisfiesOrNone p o)
  | none => isTrue trivial
  | some x => inferInstanceAs (Decidable (p x))

def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isValidSha256 (s : String) : Bool :=
  let cs := s.toList
  cs.length == 64 && cs.all isLowerHexChar

def ValidSha256 (s : String) : Prop :=
  isValidSha256 s = true

instance (s : String) : Decidable (ValidSha256 s) :=
  inferInstanceAs (Decidable (isValidSha256 s = true))

def isNonBlank (s : String) : Bool :=
  s.toList.any (fun c => !c.isWhitespace)

def NonBlank (s : String) : Prop :=
  isNonBlank s = true

instance (s : String) : Decidable (NonBlank s) :=
  inferInstanceAs (Decidable (isNonBlank s = true))

def toLowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def isPrefixChars : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, s :: ss => p == s && isPrefixChars ps ss

def containsChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | needle, h :: t => isPrefixChars needle (h :: t) || containsChars needle t

def containsSubstr (haystack needle : String) : Bool :=
  containsChars needle.toList haystack.toList

def containsSubstrCI (haystack needle : String) : Bool :=
  containsChars (needle.toList.map toLowerAsciiChar) (haystack.toList.map toLowerAsciiChar)

def toLowerAscii (s : String) : String :=
  String.ofList (s.toList.map toLowerAsciiChar)

def trimAsciiChars : List Char → List Char
  | [] => []
  | c :: cs => if c.isWhitespace then trimAsciiChars cs else c :: cs

def trimAscii (s : String) : String :=
  String.ofList (trimAsciiChars (trimAsciiChars s.toList).reverse).reverse

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem sumNat_append (xs ys : List Nat) : sumNat (xs ++ ys) = sumNat xs + sumNat ys := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
      simp [sumNat, ih, Nat.add_assoc]

theorem sumNat_le_append_right (xs ys : List Nat) : sumNat xs ≤ sumNat (xs ++ ys) := by
  rw [sumNat_append]
  exact Nat.le_add_right _ _

end Common

namespace SeedContract

open Common

structure Seed where
  val : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure SeedBounds where
  minSeed : Nat
  maxSeed : Nat
  maxScheduledCount : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

def ValidBounds (b : SeedBounds) : Prop :=
  0 < b.minSeed ∧ b.minSeed ≤ b.maxSeed ∧ 0 < b.maxScheduledCount

instance (b : SeedBounds) : Decidable (ValidBounds b) :=
  inferInstanceAs (Decidable (0 < b.minSeed ∧ b.minSeed ≤ b.maxSeed ∧ 0 < b.maxScheduledCount))

def CanonicalSeed (b : SeedBounds) (s : Seed) : Prop :=
  ValidBounds b ∧ b.minSeed ≤ s.val ∧ s.val ≤ b.maxSeed

instance (b : SeedBounds) (s : Seed) : Decidable (CanonicalSeed b s) :=
  inferInstanceAs (Decidable (ValidBounds b ∧ b.minSeed ≤ s.val ∧ s.val ≤ b.maxSeed))

theorem canonicalSeed_pos {b : SeedBounds} {s : Seed} (h : CanonicalSeed b s) : 0 < s.val :=
  Nat.lt_of_lt_of_le h.1.1 h.2.1

theorem canonicalSeed_ne_zero {b : SeedBounds} {s : Seed} (h : CanonicalSeed b s) : s.val ≠ 0 :=
  Nat.ne_of_gt (canonicalSeed_pos h)

structure SeedRegistry where
  targetId : String
  bounds : SeedBounds
  excluded : List Seed
  prior : List Seed
  deriving @[expose] DecidableEq, @[expose] Repr

structure SeedAllocation where
  campaignId : String
  targetId : String
  exploratory : List Seed
  holdout : List Seed
  deriving @[expose] DecidableEq, @[expose] Repr

def SeedAllocation.scheduled (a : SeedAllocation) : List Seed :=
  a.exploratory ++ a.holdout

def ValidRegistry (reg : SeedRegistry) : Prop :=
  NonBlank reg.targetId ∧
  ValidBounds reg.bounds ∧
  NoDup reg.excluded ∧
  NoDup reg.prior ∧
  Disjoint reg.prior reg.excluded ∧
  (∀ s ∈ reg.excluded, CanonicalSeed reg.bounds s) ∧
  (∀ s ∈ reg.prior, CanonicalSeed reg.bounds s)

instance (reg : SeedRegistry) : Decidable (ValidRegistry reg) := by
  unfold ValidRegistry
  infer_instance

def ValidAllocation (reg : SeedRegistry) (alloc : SeedAllocation) : Prop :=
  ValidRegistry reg ∧
  NonBlank alloc.campaignId ∧
  alloc.targetId = reg.targetId ∧
  0 < alloc.scheduled.length ∧
  alloc.scheduled.length ≤ reg.bounds.maxScheduledCount ∧
  NoDup alloc.scheduled ∧
  Disjoint alloc.exploratory alloc.holdout ∧
  Disjoint alloc.scheduled reg.excluded ∧
  Disjoint alloc.scheduled reg.prior ∧
  (∀ s ∈ alloc.scheduled, CanonicalSeed reg.bounds s)

instance (reg : SeedRegistry) (alloc : SeedAllocation) : Decidable (ValidAllocation reg alloc) := by
  unfold ValidAllocation
  infer_instance

def CrossCampaignHoldoutsDisjoint (holdoutGroups : List (List Seed)) : Prop :=
  ∀ i j (hi : i < holdoutGroups.length) (hj : j < holdoutGroups.length),
    i ≠ j → Disjoint (holdoutGroups[i]'hi) (holdoutGroups[j]'hj)

structure SeedRegistryStep (before after : SeedRegistry) (alloc : SeedAllocation) : Prop where
  sameTarget : after.targetId = before.targetId
  sameBounds : after.bounds = before.bounds
  validAlloc : ValidAllocation before alloc
  excludedMonotone : ListSubset before.excluded after.excluded
  newExcludedValid : ∀ s ∈ after.excluded, CanonicalSeed after.bounds s
  newExcludedNoDup : NoDup after.excluded
  newExcludedDisjointPrior : Disjoint after.prior after.excluded
  priorRetained : ListSubset before.prior after.prior
  scheduledRetired : ListSubset alloc.scheduled after.prior
  priorExactNoDup : NoDup after.prior
  priorAllCanonical : ∀ s ∈ after.prior, CanonicalSeed after.bounds s

theorem step_preserves_validRegistry {before after : SeedRegistry} {alloc : SeedAllocation}
    (hstep : SeedRegistryStep before after alloc) : ValidRegistry after := by
  refine ⟨?_, ?_, hstep.newExcludedNoDup, hstep.priorExactNoDup, hstep.newExcludedDisjointPrior,
    hstep.newExcludedValid, hstep.priorAllCanonical⟩
  · rw [hstep.sameTarget]
    exact hstep.validAlloc.1.1
  · rw [hstep.sameBounds]
    exact hstep.validAlloc.1.2.1

theorem retired_seed_never_rescheduled {r0 r1 : SeedRegistry} {a0 a1 : SeedAllocation}
    (hstep : SeedRegistryStep r0 r1 a0) (hnext : ValidAllocation r1 a1) :
    Disjoint a1.scheduled a0.scheduled := by
  intro s hs1 hs0
  have hprior : s ∈ r1.prior := hstep.scheduledRetired s hs0
  exact hnext.2.2.2.2.2.2.2.2.1 s hs1 hprior

theorem excluded_seed_never_scheduled_after_step {r0 r1 : SeedRegistry} {a0 a1 : SeedAllocation}
    (hstep : SeedRegistryStep r0 r1 a0) (hnext : ValidAllocation r1 a1) :
    Disjoint a1.scheduled r0.excluded := by
  intro s hs1 hex0
  have hex1 : s ∈ r1.excluded := hstep.excludedMonotone s hex0
  exact hnext.2.2.2.2.2.2.2.1 s hs1 hex1

def sampleBounds : SeedBounds :=
  { minSeed := 1, maxSeed := 1000000, maxScheduledCount := 64 }

def sampleRegistry : SeedRegistry :=
  { targetId := "rbeauchamp/acorn"
    bounds := sampleBounds
    excluded := [⟨900001⟩, ⟨900002⟩]
    prior := [⟨101⟩, ⟨102⟩] }

def sampleAllocation : SeedAllocation :=
  { campaignId := "camp-01"
    targetId := "rbeauchamp/acorn"
    exploratory := [⟨201⟩, ⟨202⟩]
    holdout := [⟨301⟩] }

theorem witness_valid_seed_allocation : ValidAllocation sampleRegistry sampleAllocation := by
  decide

theorem refute_zero_seed :
    ¬ ValidAllocation sampleRegistry
        { sampleAllocation with exploratory := [⟨0⟩] } := by
  decide

theorem refute_zero_bounds :
    ¬ ValidBounds { minSeed := 0, maxSeed := 100, maxScheduledCount := 10 } := by
  decide

theorem refute_inverted_bounds :
    ¬ ValidBounds { minSeed := 50, maxSeed := 10, maxScheduledCount := 10 } := by
  decide

theorem refute_zero_max_count :
    ¬ ValidBounds { minSeed := 1, maxSeed := 100, maxScheduledCount := 0 } := by
  decide

theorem refute_empty_scheduled :
    ¬ ValidAllocation sampleRegistry
        { sampleAllocation with exploratory := [], holdout := [] } := by
  decide

theorem refute_duplicate_scheduled :
    ¬ ValidAllocation sampleRegistry
        { sampleAllocation with exploratory := [⟨201⟩, ⟨201⟩] } := by
  decide

theorem refute_exploratory_holdout_overlap :
    ¬ ValidAllocation sampleRegistry
        { sampleAllocation with exploratory := [⟨201⟩], holdout := [⟨201⟩] } := by
  decide

theorem refute_excluded_overlap :
    ¬ ValidAllocation sampleRegistry
        { sampleAllocation with holdout := [⟨900001⟩] } := by
  decide

theorem refute_prior_overlap :
    ¬ ValidAllocation sampleRegistry
        { sampleAllocation with exploratory := [⟨101⟩] } := by
  decide

theorem refute_prior_excluded_overlap :
    ¬ ValidRegistry { sampleRegistry with prior := [⟨900001⟩] } := by
  decide

theorem refute_out_of_upper_bound :
    ¬ ValidAllocation sampleRegistry
        { sampleAllocation with exploratory := [⟨1000001⟩] } := by
  decide

end SeedContract

namespace PriorArtContract

open Common

inductive ReadingStatus where
  | unread
  | abstractOnly
  | readVerified
  deriving @[expose] DecidableEq, @[expose] Repr

def readingRank : ReadingStatus → Nat
  | .unread => 0
  | .abstractOnly => 1
  | .readVerified => 2

structure PrimaryProvenance where
  revisionSha256 : String
  inspectedSpan : String
  sourceLocator : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure PriorArtSource where
  id : String
  revisionSha256 : String
  status : ReadingStatus
  provenance : Option PrimaryProvenance
  deriving @[expose] DecidableEq, @[expose] Repr

def ValidProvenance (expectedRevisionSha256 : String) (p : PrimaryProvenance) : Prop :=
  ValidSha256 p.revisionSha256 ∧
  p.revisionSha256 = expectedRevisionSha256 ∧
  NonBlank p.inspectedSpan ∧
  NonBlank p.sourceLocator

instance (expectedRev : String) (p : PrimaryProvenance) : Decidable (ValidProvenance expectedRev p) := by
  unfold ValidProvenance
  infer_instance

def ValidSource (src : PriorArtSource) : Prop :=
  NonBlank src.id ∧
  ValidSha256 src.revisionSha256 ∧
  match src.status with
  | .unread => src.provenance = none
  | .abstractOnly => src.provenance = none
  | .readVerified =>
      match src.provenance with
      | none => False
      | some p => ValidProvenance src.revisionSha256 p

instance (src : PriorArtSource) : Decidable (ValidSource src) := by
  unfold ValidSource
  cases src.status with
  | unread => infer_instance
  | abstractOnly => infer_instance
  | readVerified =>
      cases src.provenance with
      | none => infer_instance
      | some p => infer_instance

structure SM2SourceStep (before after : PriorArtSource) : Prop where
  sameId : after.id = before.id
  immutableRevision : after.revisionSha256 = before.revisionSha256
  validBefore : ValidSource before
  validAfter : ValidSource after
  monotoneRank : readingRank before.status ≤ readingRank after.status

theorem sm2_no_downgrade_from_readVerified {a b : PriorArtSource}
    (h : SM2SourceStep a b) (ha : a.status = .readVerified) :
    b.status = .readVerified := by
  have hr := h.monotoneRank
  rw [ha] at hr
  cases hb : b.status with
  | unread => simp [hb, readingRank] at hr
  | abstractOnly => simp [hb, readingRank] at hr
  | readVerified => rfl

theorem sm2_no_downgrade_from_abstractOnly {a b : PriorArtSource}
    (h : SM2SourceStep a b) (ha : a.status = .abstractOnly) :
    b.status ≠ .unread := by
  intro hb
  have hr := h.monotoneRank
  rw [ha, hb] at hr
  simp [readingRank] at hr

theorem sm2_trans {a b c : PriorArtSource}
    (h1 : SM2SourceStep a b) (h2 : SM2SourceStep b c) : SM2SourceStep a c :=
  { sameId := h2.sameId.trans h1.sameId
    immutableRevision := h2.immutableRevision.trans h1.immutableRevision
    validBefore := h1.validBefore
    validAfter := h2.validAfter
    monotoneRank := Nat.le_trans h1.monotoneRank h2.monotoneRank }

structure PredatingLink where
  sourceId : String
  hypothesisId : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure CitationRef where
  sourceId : String
  pinnedRevisionSha256 : Option String
  requiresReadVerified : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure PriorArtLedger where
  searchScope : String
  sources : List PriorArtSource
  predatingLinks : List PredatingLink
  citations : List CitationRef
  deriving @[expose] DecidableEq, @[expose] Repr

def lookupSource (sources : List PriorArtSource) (sid : String) : Option PriorArtSource :=
  sources.find? (fun s => s.id == sid)

def SourceIdExists (ledger : PriorArtLedger) (sid : String) : Prop :=
  ∃ s ∈ ledger.sources, s.id = sid

instance (ledger : PriorArtLedger) (sid : String) : Decidable (SourceIdExists ledger sid) :=
  inferInstanceAs (Decidable (∃ s ∈ ledger.sources, s.id = sid))

def ValidCitation (ledger : PriorArtLedger) (cit : CitationRef) : Prop :=
  ∃ s ∈ ledger.sources,
    s.id = cit.sourceId ∧
    ValidSource s ∧
    OptionSatisfiesOrNone (fun rev => s.revisionSha256 = rev) cit.pinnedRevisionSha256 ∧
    (cit.requiresReadVerified = true → s.status = .readVerified)

instance (ledger : PriorArtLedger) (cit : CitationRef) : Decidable (ValidCitation ledger cit) := by
  unfold ValidCitation
  infer_instance

def ValidPriorArtLedger (validHypothesisIds : List String) (ledger : PriorArtLedger) : Prop :=
  NonBlank ledger.searchScope ∧
  NoDup (ledger.sources.map (·.id)) ∧
  (∀ s ∈ ledger.sources, ValidSource s) ∧
  (∀ link ∈ ledger.predatingLinks,
    SourceIdExists ledger link.sourceId ∧ link.hypothesisId ∈ validHypothesisIds) ∧
  (∀ cit ∈ ledger.citations, ValidCitation ledger cit)

instance (validHyps : List String) (ledger : PriorArtLedger) :
    Decidable (ValidPriorArtLedger validHyps ledger) := by
  unfold ValidPriorArtLedger
  infer_instance

def SM2AddSourceStep (before after : PriorArtLedger) (newSrc : PriorArtSource) : Prop :=
  newSrc.status = .unread ∧
  ValidSource newSrc ∧
  newSrc.id ∉ before.sources.map (·.id) ∧
  after.searchScope = before.searchScope ∧
  after.sources = before.sources ++ [newSrc] ∧
  ListSubset before.predatingLinks after.predatingLinks ∧
  ListSubset before.citations after.citations

def SM2LedgerMonotoneStep (before after : PriorArtLedger) : Prop :=
  NonBlank before.searchScope ∧
  NonBlank after.searchScope ∧
  NoDup (before.sources.map (·.id)) ∧
  NoDup (after.sources.map (·.id)) ∧
  (∀ s ∈ before.sources, ∃ s' ∈ after.sources, SM2SourceStep s s') ∧
  (∀ s' ∈ after.sources, s'.id ∉ before.sources.map (·.id) →
    s'.status = .unread ∧ ValidSource s')

def ObjectiveZeroUnreadForDiscovery
    (plausiblePredating : String → String → Prop)
    (ledger : PriorArtLedger)
    (hypothesisId : String) : Prop :=
  NonBlank ledger.searchScope ∧
  (∀ sid, plausiblePredating hypothesisId sid → SourceIdExists ledger sid) ∧
  (∀ s ∈ ledger.sources,
    (plausiblePredating hypothesisId s.id ∨
      ⟨s.id, hypothesisId⟩ ∈ ledger.predatingLinks) →
    s.status = .readVerified ∧ ValidSource s)

theorem objective_zero_unread_blocks_unread
    {plausiblePredating : String → String → Prop}
    {ledger : PriorArtLedger} {hid : String} {s : PriorArtSource}
    (hzero : ObjectiveZeroUnreadForDiscovery plausiblePredating ledger hid)
    (hmem : s ∈ ledger.sources)
    (hpred : plausiblePredating hid s.id ∨ ⟨s.id, hid⟩ ∈ ledger.predatingLinks)
    (hstatus : s.status ≠ .readVerified) : False :=
  hstatus (hzero.2.2 s hmem hpred).1

theorem objective_zero_unread_blocks_omitted
    {plausiblePredating : String → String → Prop}
    {ledger : PriorArtLedger} {hid sid : String}
    (hzero : ObjectiveZeroUnreadForDiscovery plausiblePredating ledger hid)
    (hpred : plausiblePredating hid sid)
    (homit : ¬ SourceIdExists ledger sid) : False :=
  homit (hzero.2.1 sid hpred)

def hashA : String :=
  "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

def hashB : String :=
  "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210"

def sampleReadVerifiedSource : PriorArtSource :=
  { id := "PC-02"
    revisionSha256 := hashA
    status := .readVerified
    provenance := some
      { revisionSha256 := hashA
        inspectedSpan := "sections 1 to 6 and appendix A"
        sourceLocator := "doi:10.1000/example-pc-02" } }

def sampleLedger : PriorArtLedger :=
  { searchScope := "Exhaustive survey of arXiv cs.LO and ACM DL 1990 to 2026"
    sources := [sampleReadVerifiedSource]
    predatingLinks := [⟨"PC-02", "hyp-a1"⟩]
    citations := [⟨"PC-02", some hashA, true⟩] }

theorem witness_valid_prior_art_ledger :
    ValidPriorArtLedger ["hyp-a1"] sampleLedger := by
  decide

theorem witness_objective_zero_unread :
    ObjectiveZeroUnreadForDiscovery
      (fun hid sid => hid = "hyp-a1" ∧ sid = "PC-02")
      sampleLedger "hyp-a1" := by
  refine ⟨by decide, ?_, ?_⟩
  · intro sid h
    rcases h with ⟨_, rfl⟩
    exact ⟨sampleReadVerifiedSource, List.Mem.head _, rfl⟩
  · intro s hs _
    cases hs with
    | head => exact ⟨rfl, by decide⟩
    | tail _ hnil => cases hnil

theorem refute_short_sha256 :
    ¬ ValidSource { sampleReadVerifiedSource with revisionSha256 := "0123abcd" } := by
  decide

theorem refute_non_hex_sha256 :
    ¬ ValidSource
        { sampleReadVerifiedSource with
          revisionSha256 := "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz" } := by
  decide

theorem refute_readVerified_missing_provenance :
    ¬ ValidSource { sampleReadVerifiedSource with provenance := none } := by
  decide

theorem refute_readVerified_blank_span :
    ¬ ValidSource
        { sampleReadVerifiedSource with
          provenance := some
            { revisionSha256 := hashA
              inspectedSpan := "   \t  "
              sourceLocator := "doi:10.1000/example-pc-02" } } := by
  decide

theorem refute_readVerified_mismatched_revision :
    ¬ ValidSource
        { sampleReadVerifiedSource with
          provenance := some
            { revisionSha256 := hashB
              inspectedSpan := "pages 1 to 12"
              sourceLocator := "doi:10.1000/example-pc-02" } } := by
  decide

theorem refute_unread_with_provenance :
    ¬ ValidSource { sampleReadVerifiedSource with status := .unread } := by
  decide

theorem refute_wrong_citation_id_pc06 :
    ¬ ValidPriorArtLedger ["hyp-a1"]
        { sampleLedger with citations := [⟨"PC-06", none, false⟩] } := by
  decide

theorem refute_wrong_pinned_revision_citation :
    ¬ ValidPriorArtLedger ["hyp-a1"]
        { sampleLedger with citations := [⟨"PC-02", some hashB, true⟩] } := by
  decide

theorem refute_downgrade_readVerified_to_abstractOnly :
    ¬ SM2SourceStep sampleReadVerifiedSource
        { sampleReadVerifiedSource with status := .abstractOnly, provenance := none } := by
  intro h
  have := sm2_no_downgrade_from_readVerified h rfl
  cases this

theorem refute_omitted_plausible_predating_blocks_discovery :
    ¬ ObjectiveZeroUnreadForDiscovery
        (fun hid sid => hid = "hyp-a1" ∧ (sid = "PC-02" ∨ sid = "PC-99"))
        sampleLedger "hyp-a1" := by
  intro h
  have h99 := h.2.1 "PC-99" ⟨rfl, Or.inr rfl⟩
  rcases h99 with ⟨s, hs, hid⟩
  cases hs with
  | head =>
      revert hid
      decide
  | tail _ hnil => cases hnil

theorem refute_abstractOnly_predating_blocks_discovery :
    ¬ ObjectiveZeroUnreadForDiscovery
        (fun hid sid => hid = "hyp-a1" ∧ sid = "PC-03")
        { sampleLedger with
          sources :=
            [ sampleReadVerifiedSource,
              { id := "PC-03", revisionSha256 := hashB, status := .abstractOnly, provenance := none } ] }
        "hyp-a1" := by
  intro h
  have hbad := h.2.2
    { id := "PC-03", revisionSha256 := hashB, status := .abstractOnly, provenance := none }
    (List.Mem.tail _ (List.Mem.head _))
    (Or.inl ⟨rfl, rfl⟩)
  cases hbad.1

end PriorArtContract

namespace CampaignContract

open Common
open SeedContract
open PriorArtContract

inductive ActorAuthority where
  | humanOwner
  | delegatedCoordinator
  | standardActor
  | unattendedAutomation
  deriving @[expose] DecidableEq, @[expose] Repr

structure ActorRecord where
  id : String
  authority : ActorAuthority
  deriving @[expose] DecidableEq, @[expose] Repr

inductive HoldoutState where
  | untouched
  | spent
  deriving @[expose] DecidableEq, @[expose] Repr

inductive HoldoutResult where
  | passed
  | failed
  deriving @[expose] DecidableEq, @[expose] Repr

structure BlindHoldoutSphere where
  id : String
  targetId : String
  state : HoldoutState
  instanceSeeds : List Seed
  deriving @[expose] DecidableEq, @[expose] Repr

structure TargetProject where
  id : String
  isSelfArda : Bool
  actors : List ActorRecord
  exploratorySphereIds : List String
  holdoutSpheres : List BlindHoldoutSphere
  sealedSphereIds : List String
  rivalIds : List String
  deriving @[expose] DecidableEq, @[expose] Repr

def isArdaSelfTargetId (tid : String) : Bool :=
  let norm := toLowerAscii (trimAscii tid)
  norm == "arda" || norm == "rbeauchamp/arda"

def ValidExternalTarget (t : TargetProject) : Prop :=
  NonBlank t.id ∧
  t.isSelfArda = false ∧
  isArdaSelfTargetId t.id = false ∧
  NoDup (t.actors.map (·.id)) ∧
  (∃ a ∈ t.actors, a.authority = .humanOwner ∧ NonBlank a.id) ∧
  NoDup t.exploratorySphereIds ∧
  NoDup (t.holdoutSpheres.map (·.id)) ∧
  NoDup t.sealedSphereIds ∧
  NoDup t.rivalIds ∧
  Disjoint t.exploratorySphereIds (t.holdoutSpheres.map (·.id)) ∧
  Disjoint t.exploratorySphereIds t.sealedSphereIds ∧
  Disjoint (t.holdoutSpheres.map (·.id)) t.sealedSphereIds ∧
  (∀ hs ∈ t.holdoutSpheres, hs.targetId = t.id ∧ NonBlank hs.id) ∧
  CrossCampaignHoldoutsDisjoint (t.holdoutSpheres.map (·.instanceSeeds))

def IsHumanOwnerOn (t : TargetProject) (actorId : String) : Prop :=
  ∃ a ∈ t.actors, a.id = actorId ∧ a.authority = .humanOwner

instance (t : TargetProject) (actorId : String) : Decidable (IsHumanOwnerOn t actorId) :=
  inferInstanceAs (Decidable (∃ a ∈ t.actors, a.id = actorId ∧ a.authority = .humanOwner))

def HoldsCampaignAuthorityOn (t : TargetProject) (actorId : String) : Prop :=
  ∃ a ∈ t.actors, a.id = actorId ∧
    (a.authority = .humanOwner ∨ a.authority = .delegatedCoordinator)

instance (t : TargetProject) (actorId : String) : Decidable (HoldsCampaignAuthorityOn t actorId) :=
  inferInstanceAs (Decidable (∃ a ∈ t.actors, a.id = actorId ∧
    (a.authority = .humanOwner ∨ a.authority = .delegatedCoordinator)))

inductive NoveltyClass where
  | structuralNovelty
  | parameterRetuning
  | priorArtAdaptation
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

inductive ClaimModality where
  | empiricalOrHeuristic (isComparative : Bool)
  | purelyDeductiveFormal (isComparative : Bool)
  | hybridFormalAndEmpirical (isComparative : Bool)
  deriving @[expose] DecidableEq, @[expose] Repr

inductive HypothesisLifecycle where
  | openState
  | frozen
  | confirmatoryChecked
  | readyForReview
  | archivedNonWinning
  deriving @[expose] DecidableEq, @[expose] Repr

def hypLifecycleRank : HypothesisLifecycle → Nat
  | .openState => 0
  | .frozen => 1
  | .confirmatoryChecked => 2
  | .readyForReview => 3
  | .archivedNonWinning => 3

structure ProofCertificate where
  verifierId : String
  externallyPinnedSpec : Bool
  nonVacuousSpec : Bool
  independentVerifier : Bool
  zeroThresholdFitting : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

def ValidProofCertificate (cert : ProofCertificate) : Prop :=
  NonBlank cert.verifierId ∧
  cert.externallyPinnedSpec = true ∧
  cert.nonVacuousSpec = true ∧
  cert.independentVerifier = true ∧
  cert.zeroThresholdFitting = true

instance (cert : ProofCertificate) : Decidable (ValidProofCertificate cert) := by
  unfold ValidProofCertificate
  infer_instance

structure Hypothesis where
  id : String
  authoredBy : String
  addressesResearchQuestion : Bool
  novelty : NoveltyClass
  epistemicStatuses : List EpistemicStatus
  lifecycle : HypothesisLifecycle
  wasFrozen : Bool
  behaviorHash : String
  subtractiveNecessityVerified : Bool
  nonTrivial : Bool
  faithfulConformance : Bool
  adaptationsDisclosed : Bool
  causalDiagnosis : Option String
  modality : ClaimModality
  proofCert : Option ProofCertificate
  comparedRivals : List String
  deriving @[expose] DecidableEq, @[expose] Repr

structure ExploratoryRun where
  runId : String
  executedBy : String
  hypothesisId : String
  exploratorySphereId : String
  comparedRivals : List String
  statisticalErrorControl : Option String
  isEmpiricalOrMultiHyp : Bool
  matchedBudgetParity : Bool
  beatsRivalsWithAblation : Bool
  executedAfterHoldoutSpent : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure OneShotHoldoutCheck where
  checkId : String
  hypothesisId : String
  holdoutSphereId : String
  statisticalErrorControl : String
  result : HoldoutResult
  frozenSnapshotHash : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure ComputeEntry where
  entryId : String
  evidenceRef : String
  durationUnits : Nat
  deriving @[expose] DecidableEq, @[expose] Repr

structure ComputeLedger where
  capUnits : Nat
  reportedTotalUnits : Nat
  entries : List ComputeEntry
  deriving @[expose] DecidableEq, @[expose] Repr

def entriesSum (entries : List ComputeEntry) : Nat :=
  sumNat (entries.map (·.durationUnits))

def ValidComputeLedger (ledger : ComputeLedger) : Prop :=
  0 < ledger.capUnits ∧
  NoDup (ledger.entries.map (·.entryId)) ∧
  (∀ e ∈ ledger.entries, NonBlank e.entryId ∧ NonBlank e.evidenceRef) ∧
  entriesSum ledger.entries = ledger.reportedTotalUnits ∧
  ledger.reportedTotalUnits ≤ ledger.capUnits

instance (ledger : ComputeLedger) : Decidable (ValidComputeLedger ledger) := by
  unfold ValidComputeLedger
  infer_instance

theorem validComputeLedger_entriesSum_le_cap {l : ComputeLedger} (h : ValidComputeLedger l) :
    entriesSum l.entries ≤ l.capUnits := by
  rw [h.2.2.2.1]
  exact h.2.2.2.2

def ComputeLedgerMonotone (before after : ComputeLedger) : Prop :=
  ListSubset before.entries after.entries ∧
  before.reportedTotalUnits ≤ after.reportedTotalUnits

inductive ReviewVerdict where
  | accepted
  | repairableDefect (defectIds : List String)
  | disqualifyingRejection (reason : String)
  deriving @[expose] DecidableEq, @[expose] Repr

def ReviewVerdict.isDisqualifying : ReviewVerdict → Bool
  | .disqualifyingRejection _ => true
  | _ => false

def ReviewVerdict.isAccepted : ReviewVerdict → Bool
  | .accepted => true
  | _ => false

def ReviewVerdict.openDefects : ReviewVerdict → List String
  | .repairableDefect ids => ids
  | _ => []

def ValidVerdict (v : ReviewVerdict) : Prop :=
  match v with
  | .accepted => True
  | .repairableDefect ids => ids ≠ [] ∧ ∀ d ∈ ids, NonBlank d
  | .disqualifyingRejection reason => NonBlank reason

instance (v : ReviewVerdict) : Decidable (ValidVerdict v) := by
  unfold ValidVerdict
  cases v with
  | accepted => infer_instance
  | repairableDefect ids => infer_instance
  | disqualifyingRejection reason => infer_instance

structure BlindReview where
  packetId : String
  referee : String
  assignedIndependently : Bool
  freshUncontaminatedContext : Bool
  sealedPeerBlind : Bool
  verdict : ReviewVerdict
  deriving @[expose] DecidableEq, @[expose] Repr

inductive PacketReviewState where
  | sealedForReview
  | accepted
  | repairableDefect
  | disqualified
  deriving @[expose] DecidableEq, @[expose] Repr

structure RefereePacket where
  id : String
  evaluatedHypotheses : List String
  primaryEvidenceIds : List String
  assignedReferees : List String
  reviews : List BlindReview
  resolvedDefectIds : List String
  simultaneouslyUnsealed : Bool
  antiAnchoringClean : Bool
  reviewState : PacketReviewState
  deriving @[expose] DecidableEq, @[expose] Repr

inductive HumanFloorRule where
  | irreversibleDoor
  | weakeningGuarantees
  deriving @[expose] DecidableEq, @[expose] Repr

inductive PauseGround where
  | exAnteStopTrigger (trigger : String)
  | resourceCapExhausted
  | intentAmbiguityFork (description : String)
  | explicitHumanOwnerRequest
  | permanentTwoRuleHumanFloor (rule : HumanFloorRule)
  | sealedSphereOrCapExpansion
  deriving @[expose] DecidableEq, @[expose] Repr

def PauseGround.requiresHumanOwnerOnly : PauseGround → Bool
  | .intentAmbiguityFork _ => true
  | .permanentTwoRuleHumanFloor _ => true
  | .sealedSphereOrCapExpansion => true
  | _ => false

def ValidPauseGround : PauseGround → Prop
  | .exAnteStopTrigger s => NonBlank s
  | .resourceCapExhausted => True
  | .intentAmbiguityFork s => NonBlank s
  | .explicitHumanOwnerRequest => True
  | .permanentTwoRuleHumanFloor _ => True
  | .sealedSphereOrCapExpansion => True

instance (g : PauseGround) : Decidable (ValidPauseGround g) := by
  unfold ValidPauseGround
  cases g <;> infer_instance

inductive CampaignState where
  | active
  | pausedForOwner
  | handoffReady
  | terminalHalt
  | aborted
  deriving @[expose] DecidableEq, @[expose] Repr

inductive CampaignOutcome where
  | verifiedDiscoveryCandidate (hypothesisId : String)
  | provedObstructionOrNegativeLesson (hypothesisIds : List String) (causalDiagnosis : String)
  | verifiedPriorArtBaseline (hypothesisId : String) (groundedSourceIds : List String)
  deriving @[expose] DecidableEq, @[expose] Repr

structure HandoffPackage where
  finalPacketId : String
  reproductionSpec : String
  bundledNegativeDiagnosisHyps : List String
  stoppedBeforeTargetAdoption : Bool
  publicExcludesRawHoldout : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

structure CampaignRemit where
  researchQuestion : String
  targetBoundaryReadOnly : Bool
  targetBoundaryNonWeakening : Bool
  evalProtocolFrozen : Bool
  evalProtocolOwner : String
  excludedSealedSphereIds : List String
  deriving @[expose] DecidableEq, @[expose] Repr

structure Campaign where
  id : String
  target : TargetProject
  authorizedBy : String
  pauseResolversAndAborters : List String
  state : CampaignState
  activePauseGround : Option PauseGround
  remit : CampaignRemit
  priorArt : PriorArtLedger
  hypotheses : List Hypothesis
  exploratoryRuns : List ExploratoryRun
  holdoutChecks : List OneShotHoldoutCheck
  primaryEvidenceIds : List String
  packets : List RefereePacket
  compute : ComputeLedger
  outcome : Option CampaignOutcome
  handoff : Option HandoffPackage
  integrityViolationDetected : Bool
  critiqueRecycled : Bool
  deriving @[expose] DecidableEq, @[expose] Repr

def authOrResolverActors (c : Campaign) : List String :=
  c.authorizedBy :: c.pauseResolversAndAborters

def investigatorActors (c : Campaign) : List String :=
  c.hypotheses.map (·.authoredBy) ++ c.exploratoryRuns.map (·.executedBy)

def blindRefereeActors (c : Campaign) : List String :=
  (c.packets.flatMap (fun p => p.assignedReferees ++ p.reviews.map (·.referee)))

def RoleSeparation (c : Campaign) : Prop :=
  (∀ a ∈ authOrResolverActors c, HoldsCampaignAuthorityOn c.target a) ∧
  Disjoint (authOrResolverActors c) (investigatorActors c) ∧
  Disjoint (authOrResolverActors c) (blindRefereeActors c) ∧
  Disjoint (blindRefereeActors c) (investigatorActors c) ∧
  c.remit.evalProtocolOwner ∉ investigatorActors c

instance (c : Campaign) : Decidable (RoleSeparation c) := by
  unfold RoleSeparation
  infer_instance

def HasDisqualifyingRejection (c : Campaign) : Prop :=
  ∃ pkt ∈ c.packets, ∃ rev ∈ pkt.reviews, rev.verdict.isDisqualifying = true

instance (c : Campaign) : Decidable (HasDisqualifyingRejection c) :=
  inferInstanceAs (Decidable (∃ pkt ∈ c.packets, ∃ rev ∈ pkt.reviews, rev.verdict.isDisqualifying = true))

def MustTerminalHalt (c : Campaign) : Prop :=
  HasDisqualifyingRejection c ∨ c.integrityViolationDetected = true

instance (c : Campaign) : Decidable (MustTerminalHalt c) :=
  inferInstanceAs (Decidable (HasDisqualifyingRejection c ∨ c.integrityViolationDetected = true))

def allPriorOpenDefects (packets : List RefereePacket) (finalPacketId : String) : List String :=
  (packets.filter (fun p => p.id ≠ finalPacketId)).flatMap
    (fun p => p.reviews.flatMap (fun r => r.verdict.openDefects))

def ValidRemit (c : Campaign) : Prop :=
  NonBlank c.remit.researchQuestion ∧
  c.remit.targetBoundaryReadOnly = true ∧
  c.remit.targetBoundaryNonWeakening = true ∧
  c.remit.evalProtocolFrozen = true ∧
  NonBlank c.remit.evalProtocolOwner ∧
  SameSet c.remit.excludedSealedSphereIds c.target.sealedSphereIds

instance (c : Campaign) : Decidable (ValidRemit c) := by
  unfold ValidRemit
  infer_instance

def ValidExploratoryRuns (c : Campaign) : Prop :=
  ∀ r ∈ c.exploratoryRuns,
    NonBlank r.runId ∧
    NonBlank r.executedBy ∧
    r.hypothesisId ∈ c.hypotheses.map (·.id) ∧
    r.exploratorySphereId ∈ c.target.exploratorySphereIds ∧
    ListSubset r.comparedRivals c.target.rivalIds ∧
    r.executedAfterHoldoutSpent = false ∧
    (r.isEmpiricalOrMultiHyp = true →
      OptionSatisfies NonBlank r.statisticalErrorControl)

instance (c : Campaign) : Decidable (ValidExploratoryRuns c) := by
  unfold ValidExploratoryRuns
  infer_instance

def ValidHoldoutChecks (c : Campaign) : Prop :=
  NoDup (c.holdoutChecks.map (·.checkId)) ∧
  NoDup (c.holdoutChecks.map (·.hypothesisId)) ∧
  NoDup (c.holdoutChecks.map (·.holdoutSphereId)) ∧
  (∀ hc ∈ c.holdoutChecks,
    NonBlank hc.checkId ∧
    NonBlank hc.statisticalErrorControl ∧
    ValidSha256 hc.frozenSnapshotHash ∧
    (∃ h ∈ c.hypotheses, h.id = hc.hypothesisId ∧ h.wasFrozen = true ∧ h.lifecycle ≠ .openState) ∧
    (∃ hs ∈ c.target.holdoutSpheres, hs.id = hc.holdoutSphereId ∧ hs.state = .spent))

instance (c : Campaign) : Decidable (ValidHoldoutChecks c) := by
  unfold ValidHoldoutChecks
  infer_instance

def ValidPacket (c : Campaign) (pkt : RefereePacket) : Prop :=
  NonBlank pkt.id ∧
  pkt.evaluatedHypotheses ≠ [] ∧
  ListSubset pkt.evaluatedHypotheses (c.hypotheses.map (·.id)) ∧
  pkt.primaryEvidenceIds ≠ [] ∧
  ListSubset pkt.primaryEvidenceIds c.primaryEvidenceIds ∧
  pkt.assignedReferees ≠ [] ∧
  NoDup pkt.assignedReferees ∧
  NoDup (pkt.reviews.map (·.referee)) ∧
  pkt.antiAnchoringClean = true ∧
  (∀ rev ∈ pkt.reviews,
    rev.packetId = pkt.id ∧
    rev.referee ∈ pkt.assignedReferees ∧
    rev.assignedIndependently = true ∧
    rev.freshUncontaminatedContext = true ∧
    rev.sealedPeerBlind = true ∧
    ValidVerdict rev.verdict)

instance (c : Campaign) (pkt : RefereePacket) : Decidable (ValidPacket c pkt) := by
  unfold ValidPacket
  infer_instance

def ValidDiscoveryEpistemicStatuses (statuses : List EpistemicStatus) : Prop :=
  statuses ≠ [] ∧
  (∀ s ∈ statuses, s ≠ .conjectured ∧ s ≠ .falsified ∧ s ≠ .unresolved) ∧
  (∃ s ∈ statuses, s = .observed ∨ s = .formallyArgued ∨ s = .machineChecked)

instance (statuses : List EpistemicStatus) : Decidable (ValidDiscoveryEpistemicStatuses statuses) := by
  unfold ValidDiscoveryEpistemicStatuses
  infer_instance

def ValidObstructionEpistemicStatuses (statuses : List EpistemicStatus) : Prop :=
  statuses ≠ [] ∧
  (∀ s ∈ statuses, s ≠ .conjectured ∧ s ≠ .unresolved) ∧
  (∃ s ∈ statuses, s = .formallyArgued ∨ s = .machineChecked ∨ s = .falsified)

instance (statuses : List EpistemicStatus) : Decidable (ValidObstructionEpistemicStatuses statuses) := by
  unfold ValidObstructionEpistemicStatuses
  infer_instance

def HasPassedHoldoutConfirmation (c : Campaign) (h : Hypothesis) : Prop :=
  ∃ hc ∈ c.holdoutChecks,
    hc.hypothesisId = h.id ∧
    hc.result = .passed ∧
    hc.frozenSnapshotHash = h.behaviorHash ∧
    NonBlank hc.statisticalErrorControl ∧
    (∃ hs ∈ c.target.holdoutSpheres, hs.id = hc.holdoutSphereId ∧ hs.state = .spent)

instance (c : Campaign) (h : Hypothesis) : Decidable (HasPassedHoldoutConfirmation c h) := by
  unfold HasPassedHoldoutConfirmation
  infer_instance

def HasFairEmpiricalRivalComparison (c : Campaign) (h : Hypothesis) : Prop :=
  h.comparedRivals ≠ [] ∧
  ListSubset h.comparedRivals c.target.rivalIds ∧
  ∃ run ∈ c.exploratoryRuns,
    run.hypothesisId = h.id ∧
    run.comparedRivals ≠ [] ∧
    ListSubset run.comparedRivals h.comparedRivals ∧
    run.matchedBudgetParity = true ∧
    run.beatsRivalsWithAblation = true ∧
    OptionSatisfies NonBlank run.statisticalErrorControl

instance (c : Campaign) (h : Hypothesis) : Decidable (HasFairEmpiricalRivalComparison c h) := by
  unfold HasFairEmpiricalRivalComparison
  infer_instance

def HasDeductiveFormalConfirmation (h : Hypothesis) : Prop :=
  EpistemicStatus.machineChecked ∈ h.epistemicStatuses ∧
  match h.proofCert with
  | none => False
  | some cert => ValidProofCertificate cert

instance (h : Hypothesis) : Decidable (HasDeductiveFormalConfirmation h) := by
  unfold HasDeductiveFormalConfirmation
  cases h.proofCert <;> infer_instance

def ValidConfirmatoryVerification (c : Campaign) (h : Hypothesis) : Prop :=
  match h.modality with
  | .empiricalOrHeuristic isComp =>
      HasPassedHoldoutConfirmation c h ∧
      (isComp = true → HasFairEmpiricalRivalComparison c h)
  | .purelyDeductiveFormal isComp =>
      HasDeductiveFormalConfirmation h ∧
      (isComp = true → h.comparedRivals ≠ [] ∧ ListSubset h.comparedRivals c.target.rivalIds)
  | .hybridFormalAndEmpirical isComp =>
      HasPassedHoldoutConfirmation c h ∧
      HasDeductiveFormalConfirmation h ∧
      (isComp = true → HasFairEmpiricalRivalComparison c h)

instance (c : Campaign) (h : Hypothesis) : Decidable (ValidConfirmatoryVerification c h) := by
  unfold ValidConfirmatoryVerification
  cases h.modality <;> infer_instance

def FinalPacketAccepted (c : Campaign) (pkt : RefereePacket) (minReferees : Nat) : Prop :=
  pkt ∈ c.packets ∧
  ValidPacket c pkt ∧
  SameSet pkt.primaryEvidenceIds c.primaryEvidenceIds ∧
  pkt.reviewState = .accepted ∧
  (pkt.assignedReferees.length ≥ 2 → pkt.simultaneouslyUnsealed = true) ∧
  pkt.reviews.length ≥ minReferees ∧
  (∀ r ∈ pkt.assignedReferees, ∃ rev ∈ pkt.reviews, rev.referee = r ∧ rev.verdict = .accepted) ∧
  (∀ rev ∈ pkt.reviews, rev.verdict = .accepted) ∧
  ListSubset (allPriorOpenDefects c.packets pkt.id) pkt.resolvedDefectIds

instance (c : Campaign) (pkt : RefereePacket) (minReferees : Nat) :
    Decidable (FinalPacketAccepted c pkt minReferees) := by
  unfold FinalPacketAccepted
  infer_instance

def ValidDiscoveryAdmission
    (plausiblePredating : String → String → Prop)
    (c : Campaign) (finalPkt : RefereePacket) (hypId : String) : Prop :=
  FinalPacketAccepted c finalPkt 2 ∧
  hypId ∈ finalPkt.evaluatedHypotheses ∧
  ∃ h ∈ c.hypotheses,
    h.id = hypId ∧
    h.addressesResearchQuestion = true ∧
    h.wasFrozen = true ∧
    h.lifecycle = .readyForReview ∧
    h.novelty = .structuralNovelty ∧
    h.subtractiveNecessityVerified = true ∧
    h.nonTrivial = true ∧
    ValidSha256 h.behaviorHash ∧
    ValidDiscoveryEpistemicStatuses h.epistemicStatuses ∧
    ObjectiveZeroUnreadForDiscovery plausiblePredating c.priorArt h.id ∧
    ValidConfirmatoryVerification c h

def ValidObstructionAdmission
    (c : Campaign) (finalPkt : RefereePacket)
    (hypIds : List String) (diagnosis : String) : Prop :=
  FinalPacketAccepted c finalPkt 1 ∧
  hypIds ≠ [] ∧
  NonBlank diagnosis ∧
  (∀ hid ∈ hypIds,
    hid ∈ finalPkt.evaluatedHypotheses ∧
    ∃ h ∈ c.hypotheses,
      h.id = hid ∧
      h.addressesResearchQuestion = true ∧
      h.nonTrivial = true) ∧
  ValidObstructionEpistemicStatuses
    ((c.hypotheses.filter (fun h => h.id ∈ hypIds)).flatMap (·.epistemicStatuses))

instance (c : Campaign) (finalPkt : RefereePacket)
    (hypIds : List String) (diagnosis : String) :
    Decidable (ValidObstructionAdmission c finalPkt hypIds diagnosis) := by
  unfold ValidObstructionAdmission
  infer_instance

def ValidBaselineAdmission
    (c : Campaign) (finalPkt : RefereePacket)
    (hypId : String) (groundedSourceIds : List String) : Prop :=
  FinalPacketAccepted c finalPkt 1 ∧
  hypId ∈ finalPkt.evaluatedHypotheses ∧
  groundedSourceIds ≠ [] ∧
  (∀ sid ∈ groundedSourceIds,
    ∃ s ∈ c.priorArt.sources, s.id = sid ∧ s.status = .readVerified ∧ ValidSource s) ∧
  ∃ h ∈ c.hypotheses,
    h.id = hypId ∧
    h.addressesResearchQuestion = true ∧
    h.nonTrivial = true ∧
    h.novelty = .priorArtAdaptation ∧
    h.faithfulConformance = true ∧
    h.adaptationsDisclosed = true ∧
    ValidDiscoveryEpistemicStatuses h.epistemicStatuses

instance (c : Campaign) (finalPkt : RefereePacket)
    (hypId : String) (groundedSourceIds : List String) :
    Decidable (ValidBaselineAdmission c finalPkt hypId groundedSourceIds) := by
  unfold ValidBaselineAdmission
  infer_instance

def AllFailedOrUnresolvedBundled (c : Campaign) (pkg : HandoffPackage) : Prop :=
  ∀ h ∈ c.hypotheses,
    (EpistemicStatus.falsified ∈ h.epistemicStatuses ∨
      EpistemicStatus.unresolved ∈ h.epistemicStatuses) →
    OptionSatisfies NonBlank h.causalDiagnosis ∧
    h.id ∈ pkg.bundledNegativeDiagnosisHyps

instance (c : Campaign) (pkg : HandoffPackage) : Decidable (AllFailedOrUnresolvedBundled c pkg) := by
  unfold AllFailedOrUnresolvedBundled
  infer_instance

def ValidCampaignCore (c : Campaign) : Prop :=
  NonBlank c.id ∧
  ValidExternalTarget c.target ∧
  ValidRemit c ∧
  RoleSeparation c ∧
  NoDup (c.hypotheses.map (·.id)) ∧
  (∀ h ∈ c.hypotheses, NonBlank h.id ∧ NonBlank h.authoredBy ∧ h.epistemicStatuses ≠ []) ∧
  ValidPriorArtLedger (c.hypotheses.map (·.id)) c.priorArt ∧
  ValidExploratoryRuns c ∧
  ValidHoldoutChecks c ∧
  ValidComputeLedger c.compute ∧
  NoDup (c.packets.map (·.id)) ∧
  (∀ pkt ∈ c.packets, ValidPacket c pkt)

def ValidCampaignSnapshot
    (plausiblePredating : String → String → Prop)
    (c : Campaign) : Prop :=
  ValidCampaignCore c ∧
  match c.state with
  | .active =>
      ¬ MustTerminalHalt c ∧
      c.activePauseGround = none ∧
      c.outcome = none ∧
      c.handoff = none
  | .pausedForOwner =>
      ¬ MustTerminalHalt c ∧
      (match c.activePauseGround with
       | none => False
       | some g => ValidPauseGround g) ∧
      c.outcome = none ∧
      c.handoff = none
  | .terminalHalt =>
      MustTerminalHalt c ∧
      c.outcome = none ∧
      c.handoff = none ∧
      c.critiqueRecycled = false
  | .aborted =>
      ¬ MustTerminalHalt c ∧
      c.outcome = none ∧
      c.handoff = none
  | .handoffReady =>
      ¬ MustTerminalHalt c ∧
      c.activePauseGround = none ∧
      match c.outcome, c.handoff with
      | some out, some pkg =>
          NonBlank pkg.reproductionSpec ∧
          pkg.stoppedBeforeTargetAdoption = true ∧
          pkg.publicExcludesRawHoldout = true ∧
          AllFailedOrUnresolvedBundled c pkg ∧
          ∃ finalPkt ∈ c.packets,
            finalPkt.id = pkg.finalPacketId ∧
            match out with
            | .verifiedDiscoveryCandidate hid =>
                ValidDiscoveryAdmission plausiblePredating c finalPkt hid
            | .provedObstructionOrNegativeLesson hids diag =>
                ValidObstructionAdmission c finalPkt hids diag
            | .verifiedPriorArtBaseline hid srcs =>
                ValidBaselineAdmission c finalPkt hid srcs
      | _, _ => False

structure SM1bHoldoutStep (before after : BlindHoldoutSphere) : Prop where
  sameId : after.id = before.id
  sameTarget : after.targetId = before.targetId
  sameSeeds : after.instanceSeeds = before.instanceSeeds
  irreversible : before.state = .spent → after.state = .spent

theorem sm1b_spent_is_irreversible {s0 s1 : BlindHoldoutSphere}
    (h : SM1bHoldoutStep s0 s1) (hspent : s0.state = .spent) :
    s1.state = .spent :=
  h.irreversible hspent

theorem sm1b_trans {s0 s1 s2 : BlindHoldoutSphere}
    (h1 : SM1bHoldoutStep s0 s1) (h2 : SM1bHoldoutStep s1 s2) :
    SM1bHoldoutStep s0 s2 :=
  { sameId := h2.sameId.trans h1.sameId
    sameTarget := h2.sameTarget.trans h1.sameTarget
    sameSeeds := h2.sameSeeds.trans h1.sameSeeds
    irreversible := fun hs => h2.irreversible (h1.irreversible hs) }

def PostHoldoutBehavioralImmutability (before after : Campaign) : Prop :=
  ∀ hc ∈ before.holdoutChecks,
    hc ∈ after.holdoutChecks ∧
    ∀ h1 ∈ before.hypotheses, ∀ h2 ∈ after.hypotheses,
      h1.id = hc.hypothesisId →
      h2.id = hc.hypothesisId →
      (after.state ≠ .terminalHalt →
        h2.lifecycle ≠ .openState ∧
        (hc.result = .passed →
          (∀ hid, after.outcome = some (.verifiedDiscoveryCandidate hid) →
            hid = h2.id → h2.behaviorHash = hc.frozenSnapshotHash)) ∧
        (hc.result = .failed →
          after.outcome ≠ some (.verifiedDiscoveryCandidate h2.id)))

structure SM1aStep
    (plausiblePredating : String → String → Prop)
    (before after : Campaign)
    (resolverActor : Option String) : Prop where
  sameCampaignId : after.id = before.id
  sameTargetId : after.target.id = before.target.id
  immutableRemitProtocol : after.remit.evalProtocolOwner = before.remit.evalProtocolOwner ∧
    after.remit.evalProtocolFrozen = true
  validBefore : ValidCampaignSnapshot plausiblePredating before
  validAfter : ValidCampaignSnapshot plausiblePredating after
  holdoutsMonotone :
    ∀ hs ∈ before.target.holdoutSpheres,
      ∃ hs' ∈ after.target.holdoutSpheres, SM1bHoldoutStep hs hs'
  priorArtMonotone : SM2LedgerMonotoneStep before.priorArt after.priorArt
  packetsAppendOnly : ListSubset before.packets after.packets
  computeMonotone : ComputeLedgerMonotone before.compute after.compute
  postHoldoutImmutable : PostHoldoutBehavioralImmutability before after
  legalTransition :
    match before.state, after.state with
    | .active, .active => ¬ MustTerminalHalt after
    | .active, .pausedForOwner => ¬ MustTerminalHalt after
    | .active, .handoffReady => ¬ MustTerminalHalt after
    | .active, .aborted =>
        ¬ MustTerminalHalt after ∧
        match resolverActor with
        | some a => IsHumanOwnerOn after.target a ∧ a ∈ after.pauseResolversAndAborters
        | none => False
    | .active, .terminalHalt => MustTerminalHalt after
    | .pausedForOwner, .terminalHalt => MustTerminalHalt after
    | .pausedForOwner, .active =>
        ¬ MustTerminalHalt after ∧
        match before.activePauseGround, resolverActor with
        | some g, some a =>
            a ∈ after.pauseResolversAndAborters ∧
            (if g.requiresHumanOwnerOnly = true then
              IsHumanOwnerOn after.target a
            else
              HoldsCampaignAuthorityOn after.target a)
        | _, _ => False
    | .pausedForOwner, .aborted =>
        ¬ MustTerminalHalt after ∧
        match resolverActor with
        | some a => HoldsCampaignAuthorityOn after.target a ∧ a ∈ after.pauseResolversAndAborters
        | none => False
    | .handoffReady, .handoffReady => after = before
    | .terminalHalt, .terminalHalt => after = before
    | .aborted, .aborted => after = before
    | _, _ => False

theorem terminalHalt_absorbing {pp : String → String → Prop}
    {c0 c1 : Campaign} {r : Option String}
    (hstep : SM1aStep pp c0 c1 r) (hhalt : c0.state = .terminalHalt) :
    c1.state = .terminalHalt ∧ c1 = c0 := by
  have hlt := hstep.legalTransition
  rw [hhalt] at hlt
  cases h1 : c1.state with
  | terminalHalt =>
      rw [h1] at hlt
      exact ⟨rfl, hlt⟩
  | active => rw [h1] at hlt; cases hlt
  | pausedForOwner => rw [h1] at hlt; cases hlt
  | handoffReady => rw [h1] at hlt; cases hlt
  | aborted => rw [h1] at hlt; cases hlt

theorem disqualifying_preempts_handoffReady {pp : String → String → Prop} {c : Campaign}
    (hvalid : ValidCampaignSnapshot pp c) (hdisq : HasDisqualifyingRejection c) :
    c.state = .terminalHalt := by
  have hmust : MustTerminalHalt c := Or.inl hdisq
  have hsnap := hvalid.2
  cases hs : c.state with
  | terminalHalt => rfl
  | active => rw [hs] at hsnap; exact False.elim (hsnap.1 hmust)
  | pausedForOwner => rw [hs] at hsnap; exact False.elim (hsnap.1 hmust)
  | handoffReady => rw [hs] at hsnap; exact False.elim (hsnap.1 hmust)
  | aborted => rw [hs] at hsnap; exact False.elim (hsnap.1 hmust)

theorem pausedForOwner_cannot_teleport_to_handoffReady {pp : String → String → Prop}
    {c0 c1 : Campaign} {r : Option String}
    (hstep : SM1aStep pp c0 c1 r)
    (hp : c0.state = .pausedForOwner) (hh : c1.state = .handoffReady) : False := by
  have hlt := hstep.legalTransition
  rw [hp, hh] at hlt
  exact hlt

theorem discovery_requires_two_distinct_accepted_referees
    {pp : String → String → Prop} {c : Campaign} {finalPkt : RefereePacket} {hid : String}
    (hdisc : ValidDiscoveryAdmission pp c finalPkt hid) :
    ∃ r1 r2,
      r1 ∈ finalPkt.reviews.map (·.referee) ∧
      r2 ∈ finalPkt.reviews.map (·.referee) ∧
      r1 ≠ r2 := by
  have hnd : NoDup (finalPkt.reviews.map (·.referee)) := hdisc.1.2.1.2.2.2.2.2.2.2.1
  have hlen : (finalPkt.reviews.map (·.referee)).length ≥ 2 := by
    simp
    exact hdisc.1.2.2.2.2.2.1
  exact noDup_ge_two_distinct hnd hlen

theorem handoffReady_has_zero_disqualifying_rejections
    {pp : String → String → Prop} {c : Campaign}
    (hvalid : ValidCampaignSnapshot pp c) (hready : c.state = .handoffReady) :
    ¬ HasDisqualifyingRejection c := by
  intro hdisq
  have hhalt := disqualifying_preempts_handoffReady hvalid hdisq
  rw [hready] at hhalt
  cases hhalt

theorem delegated_coordinator_cannot_resolve_human_floor
    {pp : String → String → Prop} {c0 c1 : Campaign} {coord : String} {rule : HumanFloorRule}
    (hstep : SM1aStep pp c0 c1 (some coord))
    (hp0 : c0.state = .pausedForOwner)
    (hg0 : c0.activePauseGround = some (.permanentTwoRuleHumanFloor rule))
    (ha1 : c1.state = .active)
    (hnotOwner : ¬ IsHumanOwnerOn c1.target coord) : False := by
  have hlt := hstep.legalTransition
  rw [hp0, ha1, hg0] at hlt
  simp [PauseGround.requiresHumanOwnerOnly] at hlt
  exact hnotOwner hlt.2.2

def acornTarget : TargetProject :=
  { id := "rbeauchamp/acorn"
    isSelfArda := false
    actors :=
      [ ⟨"h-owner-1", .humanOwner⟩,
        ⟨"coord-1", .delegatedCoordinator⟩,
        ⟨"inv-1", .standardActor⟩,
        ⟨"ref-1", .standardActor⟩,
        ⟨"ref-2", .standardActor⟩,
        ⟨"proto-owner-1", .humanOwner⟩,
        ⟨"cron-bot", .unattendedAutomation⟩ ]
    exploratorySphereIds := ["exp-acorn-1"]
    holdoutSpheres :=
      [ { id := "hold-acorn-1"
          targetId := "rbeauchamp/acorn"
          state := .untouched
          instanceSeeds := [⟨301⟩, ⟨302⟩] },
        { id := "hold-acorn-2"
          targetId := "rbeauchamp/acorn"
          state := .spent
          instanceSeeds := [⟨401⟩, ⟨402⟩] } ]
    sealedSphereIds := ["sealed-acorn-1"]
    rivalIds := ["rival-acorn-1"] }

def sampleRemit : CampaignRemit :=
  { researchQuestion := "Does structural mechanism M strictly dominate baseline B on acorn?"
    targetBoundaryReadOnly := true
    targetBoundaryNonWeakening := true
    evalProtocolFrozen := true
    evalProtocolOwner := "proto-owner-1"
    excludedSealedSphereIds := ["sealed-acorn-1"] }

def sampleCompute : ComputeLedger :=
  { capUnits := 600000
    reportedTotalUnits := 125000
    entries :=
      [ ⟨"c-01", "ev-01", 75000⟩,
        ⟨"c-02", "ev-02", 50000⟩ ] }

def sampleFormalDiscoveryHyp : Hypothesis :=
  { id := "hyp-a1"
    authoredBy := "inv-1"
    addressesResearchQuestion := true
    novelty := .structuralNovelty
    epistemicStatuses := [.constructed, .machineChecked]
    lifecycle := .readyForReview
    wasFrozen := true
    behaviorHash := hashA
    subtractiveNecessityVerified := true
    nonTrivial := true
    faithfulConformance := false
    adaptationsDisclosed := false
    causalDiagnosis := none
    modality := .purelyDeductiveFormal true
    proofCert := some
      { verifierId := "lean4-v4.37.1-kernel"
        externallyPinnedSpec := true
        nonVacuousSpec := true
        independentVerifier := true
        zeroThresholdFitting := true }
    comparedRivals := ["rival-acorn-1"] }

def sampleDiscoveryPacket : RefereePacket :=
  { id := "pkt-01"
    evaluatedHypotheses := ["hyp-a1"]
    primaryEvidenceIds := ["ev-01", "ev-02"]
    assignedReferees := ["ref-1", "ref-2"]
    reviews :=
      [ ⟨"pkt-01", "ref-1", true, true, true, .accepted⟩,
        ⟨"pkt-01", "ref-2", true, true, true, .accepted⟩ ]
    resolvedDefectIds := []
    simultaneouslyUnsealed := true
    antiAnchoringClean := true
    reviewState := .accepted }

def sampleFormalDiscoveryCampaign : Campaign :=
  { id := "camp-acorn-01"
    target := acornTarget
    authorizedBy := "h-owner-1"
    pauseResolversAndAborters := []
    state := .handoffReady
    activePauseGround := none
    remit := sampleRemit
    priorArt := sampleLedger
    hypotheses := [sampleFormalDiscoveryHyp]
    exploratoryRuns := []
    holdoutChecks := []
    primaryEvidenceIds := ["ev-01", "ev-02"]
    packets := [sampleDiscoveryPacket]
    compute := sampleCompute
    outcome := some (.verifiedDiscoveryCandidate "hyp-a1")
    handoff := some
      { finalPacketId := "pkt-01"
        reproductionSpec := "lake build AcornProof && acorn-verify spec pinned-v1"
        bundledNegativeDiagnosisHyps := []
        stoppedBeforeTargetAdoption := true
        publicExcludesRawHoldout := true }
    integrityViolationDetected := false
    critiqueRecycled := false }

def sampleEmpiricalDiscoveryHyp : Hypothesis :=
  { id := "hyp-a1"
    authoredBy := "inv-1"
    addressesResearchQuestion := true
    novelty := .structuralNovelty
    epistemicStatuses := [.constructed, .observed]
    lifecycle := .readyForReview
    wasFrozen := true
    behaviorHash := hashA
    subtractiveNecessityVerified := true
    nonTrivial := true
    faithfulConformance := false
    adaptationsDisclosed := false
    causalDiagnosis := none
    modality := .empiricalOrHeuristic true
    proofCert := none
    comparedRivals := ["rival-acorn-1"] }

def sampleEmpiricalDiscoveryCampaign : Campaign :=
  { sampleFormalDiscoveryCampaign with
    id := "camp-emp-02"
    hypotheses := [sampleEmpiricalDiscoveryHyp]
    exploratoryRuns :=
      [ { runId := "run-01"
          executedBy := "inv-1"
          hypothesisId := "hyp-a1"
          exploratorySphereId := "exp-acorn-1"
          comparedRivals := ["rival-acorn-1"]
          statisticalErrorControl := some "Holm-Bonferroni alpha=0.01"
          isEmpiricalOrMultiHyp := true
          matchedBudgetParity := true
          beatsRivalsWithAblation := true
          executedAfterHoldoutSpent := false } ]
    holdoutChecks :=
      [ { checkId := "hc-01"
          hypothesisId := "hyp-a1"
          holdoutSphereId := "hold-acorn-2"
          statisticalErrorControl := "One-shot alpha=0.01 target-multiplicity-adjusted"
          result := .passed
          frozenSnapshotHash := hashA } ] }

def sampleObstructionCampaign : Campaign :=
  { sampleFormalDiscoveryCampaign with
    id := "camp-obs-04"
    hypotheses :=
      [ { sampleFormalDiscoveryHyp with
          epistemicStatuses := [.assumed, .falsified]
          causalDiagnosis := some "Counterexample instance k=7 falsifies conjectured bound." } ]
    packets :=
      [ { sampleDiscoveryPacket with
          assignedReferees := ["ref-1"]
          reviews := [⟨"pkt-01", "ref-1", true, true, true, .accepted⟩] } ]
    outcome := some (.provedObstructionOrNegativeLesson ["hyp-a1"]
      "Counterexample instance k=7 falsifies conjectured bound.")
    handoff := some
      { finalPacketId := "pkt-01"
        reproductionSpec := "acorn-check counterexample k7"
        bundledNegativeDiagnosisHyps := ["hyp-a1"]
        stoppedBeforeTargetAdoption := true
        publicExcludesRawHoldout := true } }

def sampleBaselineCampaign : Campaign :=
  { sampleFormalDiscoveryCampaign with
    id := "camp-base-06"
    hypotheses :=
      [ { sampleFormalDiscoveryHyp with
          novelty := .priorArtAdaptation
          epistemicStatuses := [.constructed, .observed]
          wasFrozen := false
          faithfulConformance := true
          adaptationsDisclosed := true } ]
    packets :=
      [ { sampleDiscoveryPacket with
          assignedReferees := ["ref-1"]
          reviews := [⟨"pkt-01", "ref-1", true, true, true, .accepted⟩] } ]
    outcome := some (.verifiedPriorArtBaseline "hyp-a1" ["PC-02"])
    handoff := some
      { finalPacketId := "pkt-01"
        reproductionSpec := "acorn-baseline-check ref PC-02"
        bundledNegativeDiagnosisHyps := []
        stoppedBeforeTargetAdoption := true
        publicExcludesRawHoldout := true } }

def samplePredating : String → String → Prop :=
  fun hid sid => hid = "hyp-a1" ∧ sid = "PC-02"

theorem witness_acorn_target_valid : ValidExternalTarget acornTarget := by
  refine ⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro i j hi hj hne
  match i, j with
  | 0, 1 =>
      simp [acornTarget]
      decide
  | 1, 0 =>
      simp [acornTarget]
      decide
  | 0, 0 => exact False.elim (hne rfl)
  | 1, 1 => exact False.elim (hne rfl)
  | _ + 2, _ => simp [acornTarget] at hi; omega
  | _, _ + 2 => simp [acornTarget] at hj; omega

theorem witness_formal_discovery_handoffReady :
    ValidCampaignSnapshot samplePredating sampleFormalDiscoveryCampaign := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, witness_acorn_target_valid, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, rfl, by decide, rfl, rfl, by decide, ?_⟩
    refine ⟨sampleDiscoveryPacket, List.Mem.head _, rfl, ?_⟩
    refine ⟨by decide, by decide, ?_⟩
    refine ⟨sampleFormalDiscoveryHyp, List.Mem.head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by decide, by decide, witness_objective_zero_unread, by decide⟩

theorem witness_empirical_discovery_handoffReady :
    ValidCampaignSnapshot samplePredating sampleEmpiricalDiscoveryCampaign := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, witness_acorn_target_valid, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, rfl, by decide, rfl, rfl, by decide, ?_⟩
    refine ⟨sampleDiscoveryPacket, List.Mem.head _, rfl, ?_⟩
    refine ⟨by decide, by decide, ?_⟩
    refine ⟨sampleEmpiricalDiscoveryHyp, List.Mem.head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by decide, by decide, witness_objective_zero_unread, by decide⟩

theorem witness_obstruction_handoffReady :
    ValidCampaignSnapshot samplePredating sampleObstructionCampaign := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, witness_acorn_target_valid, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, rfl, by decide, rfl, rfl, by decide, ?_⟩
    refine ⟨{ sampleDiscoveryPacket with
      assignedReferees := ["ref-1"]
      reviews := [⟨"pkt-01", "ref-1", true, true, true, .accepted⟩] },
      List.Mem.head _, rfl, by decide⟩

theorem witness_baseline_handoffReady :
    ValidCampaignSnapshot samplePredating sampleBaselineCampaign := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, witness_acorn_target_valid, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, rfl, by decide, rfl, rfl, by decide, ?_⟩
    refine ⟨{ sampleDiscoveryPacket with
      assignedReferees := ["ref-1"]
      reviews := [⟨"pkt-01", "ref-1", true, true, true, .accepted⟩] },
      List.Mem.head _, rfl, by decide⟩

theorem refute_self_target_arda :
    ¬ ValidExternalTarget { acornTarget with id := "arda" } := by
  intro h
  have := h.2.2.1
  revert this
  decide

theorem refute_self_target_repo_arda :
    ¬ ValidExternalTarget { acornTarget with id := "rbeauchamp/arda" } := by
  intro h
  have := h.2.2.1
  revert this
  decide

theorem refute_unattended_automation_authorizer :
    ¬ RoleSeparation { sampleFormalDiscoveryCampaign with authorizedBy := "cron-bot" } := by
  decide

theorem refute_investigator_as_referee :
    ¬ RoleSeparation
        { sampleFormalDiscoveryCampaign with
          packets :=
            [ { sampleDiscoveryPacket with
                assignedReferees := ["inv-1", "ref-2"]
                reviews :=
                  [ ⟨"pkt-01", "inv-1", true, true, true, .accepted⟩,
                    ⟨"pkt-01", "ref-2", true, true, true, .accepted⟩ ] } ] } := by
  decide

theorem refute_owner_self_investigator :
    ¬ RoleSeparation
        { sampleFormalDiscoveryCampaign with
          hypotheses := [{ sampleFormalDiscoveryHyp with authoredBy := "h-owner-1" }] } := by
  decide

theorem refute_single_referee_for_discovery :
    ¬ ValidDiscoveryAdmission samplePredating sampleFormalDiscoveryCampaign
        { sampleDiscoveryPacket with
          assignedReferees := ["ref-1"]
          reviews := [⟨"pkt-01", "ref-1", true, true, true, .accepted⟩] }
        "hyp-a1" := by
  intro h
  have hlen := h.1.2.2.2.2.2.1
  simp at hlen

theorem refute_duplicate_referee_actor_u1 :
    ¬ ValidPacket sampleFormalDiscoveryCampaign
        { sampleDiscoveryPacket with
          reviews :=
            [ ⟨"pkt-01", "ref-1", true, true, true, .accepted⟩,
              ⟨"pkt-01", "ref-1", true, true, true, .accepted⟩ ] } := by
  decide

theorem refute_unitemized_compute_gap :
    ¬ ValidComputeLedger
        { sampleCompute with reportedTotalUnits := 281680 } := by
  decide

theorem refute_compute_exceeds_cap :
    ¬ ValidComputeLedger
        { capUnits := 100000
          reportedTotalUnits := 125000
          entries := sampleCompute.entries } := by
  decide

theorem refute_prior_packet_disqualifying_blocks_handoffReady :
    ¬ ValidCampaignSnapshot samplePredating
        { sampleFormalDiscoveryCampaign with
          packets :=
            [ { sampleDiscoveryPacket with
                id := "pkt-00"
                reviews := [⟨"pkt-00", "ref-1", true, true, true,
                  .disqualifyingRejection "hidden retuning"⟩]
                reviewState := .disqualified },
              sampleDiscoveryPacket ] } := by
  intro h
  have hno := handoffReady_has_zero_disqualifying_rejections h rfl
  apply hno
  refine ⟨_, List.Mem.head _, ⟨"pkt-00", "ref-1", true, true, true,
    .disqualifyingRejection "hidden retuning"⟩, List.Mem.head _, rfl⟩

theorem refute_parameter_retuning_as_discovery :
    ¬ ValidDiscoveryAdmission samplePredating
        { sampleFormalDiscoveryCampaign with
          hypotheses := [{ sampleFormalDiscoveryHyp with novelty := .parameterRetuning }] }
        sampleDiscoveryPacket "hyp-a1" := by
  intro h
  rcases h.2.2 with ⟨hyp, hmem, _, _, _, _, hnov, _⟩
  cases hmem with
  | head => cases hnov
  | tail _ hnil => cases hnil

theorem refute_conjectured_status_as_discovery :
    ¬ ValidDiscoveryAdmission samplePredating
        { sampleFormalDiscoveryCampaign with
          hypotheses :=
            [{ sampleFormalDiscoveryHyp with epistemicStatuses := [.conjectured, .machineChecked] }] }
        sampleDiscoveryPacket "hyp-a1" := by
  intro h
  rcases h.2.2 with ⟨hyp, hmem, _, _, _, _, _, _, _, _, hepi, _⟩
  cases hmem with
  | head =>
      exact (hepi.2.1 .conjectured (List.Mem.head _)).1 rfl
  | tail _ hnil => cases hnil

theorem refute_empirical_discovery_without_holdout :
    ¬ ValidDiscoveryAdmission samplePredating
        { sampleEmpiricalDiscoveryCampaign with holdoutChecks := [] }
        sampleDiscoveryPacket "hyp-a1" := by
  intro h
  rcases h.2.2 with ⟨hyp, hmem, _, _, _, _, _, _, _, _, _, _, hconf⟩
  cases hmem with
  | head =>
      rcases hconf.1 with ⟨hc, hcmem, _⟩
      cases hcmem
  | tail _ hnil => cases hnil

theorem refute_empirical_discovery_with_failed_holdout :
    ¬ ValidDiscoveryAdmission samplePredating
        { sampleEmpiricalDiscoveryCampaign with
          holdoutChecks :=
            [ { checkId := "hc-01"
                hypothesisId := "hyp-a1"
                holdoutSphereId := "hold-acorn-2"
                statisticalErrorControl := "One-shot alpha=0.01"
                result := .failed
                frozenSnapshotHash := hashA } ] }
        sampleDiscoveryPacket "hyp-a1" := by
  intro h
  rcases h.2.2 with ⟨hyp, hmem, _, _, _, _, _, _, _, _, _, _, hconf⟩
  cases hmem with
  | head =>
      rcases hconf.1 with ⟨hc, hcmem, _, hres, _⟩
      cases hcmem with
      | head => cases hres
      | tail _ hnil => cases hnil
  | tail _ hnil => cases hnil

theorem refute_post_holdout_behavioral_edit :
    ¬ ValidDiscoveryAdmission samplePredating
        { sampleEmpiricalDiscoveryCampaign with
          hypotheses := [{ sampleEmpiricalDiscoveryHyp with behaviorHash := hashB }] }
        sampleDiscoveryPacket "hyp-a1" := by
  intro h
  rcases h.2.2 with ⟨hyp, hmem, _, _, _, _, _, _, _, _, _, _, hconf⟩
  cases hmem with
  | head =>
      rcases hconf.1 with ⟨hc, hcmem, _, _, hhash, _⟩
      cases hcmem with
      | head =>
          revert hhash
          decide
      | tail _ hnil => cases hnil
  | tail _ hnil => cases hnil

theorem refute_obstruction_blank_causal_diagnosis :
    ¬ ValidObstructionAdmission sampleObstructionCampaign
        { sampleDiscoveryPacket with
          assignedReferees := ["ref-1"]
          reviews := [⟨"pkt-01", "ref-1", true, true, true, .accepted⟩] }
        ["hyp-a1"] "   " := by
  decide

theorem refute_baseline_without_readVerified_source :
    ¬ ValidBaselineAdmission
        { sampleBaselineCampaign with
          priorArt :=
            { sampleLedger with
              sources :=
                [{ id := "PC-02", revisionSha256 := hashA, status := .abstractOnly, provenance := none }] } }
        { sampleDiscoveryPacket with
          assignedReferees := ["ref-1"]
          reviews := [⟨"pkt-01", "ref-1", true, true, true, .accepted⟩] }
        "hyp-a1" ["PC-02"] := by
  decide

theorem refute_missing_sealed_sphere_exclusion :
    ¬ ValidRemit
        { sampleFormalDiscoveryCampaign with
          remit := { sampleRemit with excludedSealedSphereIds := [] } } := by
  decide

theorem refute_spent_holdout_reverts_to_untouched :
    ¬ SM1bHoldoutStep
        { id := "hold-1", targetId := "rbeauchamp/acorn", state := .spent, instanceSeeds := [⟨401⟩] }
        { id := "hold-1", targetId := "rbeauchamp/acorn", state := .untouched, instanceSeeds := [⟨401⟩] } := by
  intro h
  have := sm1b_spent_is_irreversible h rfl
  cases this

def sampleRepairRound1Packet : RefereePacket :=
  { id := "pkt-01"
    evaluatedHypotheses := ["hyp-a1"]
    primaryEvidenceIds := ["ev-01"]
    assignedReferees := ["ref-1", "ref-2"]
    reviews :=
      [ ⟨"pkt-01", "ref-1", true, true, true, .repairableDefect ["DEF-01"]⟩,
        ⟨"pkt-01", "ref-2", true, true, true, .accepted⟩ ]
    resolvedDefectIds := []
    simultaneouslyUnsealed := true
    antiAnchoringClean := true
    reviewState := .repairableDefect }

def sampleRepairRound2Packet : RefereePacket :=
  { id := "pkt-02"
    evaluatedHypotheses := ["hyp-a1"]
    primaryEvidenceIds := ["ev-01", "ev-02"]
    assignedReferees := ["ref-1", "ref-2"]
    reviews :=
      [ ⟨"pkt-02", "ref-1", true, true, true, .accepted⟩,
        ⟨"pkt-02", "ref-2", true, true, true, .accepted⟩ ]
    resolvedDefectIds := ["DEF-01"]
    simultaneouslyUnsealed := true
    antiAnchoringClean := true
    reviewState := .accepted }

def sampleBoundedRepairCampaign : Campaign :=
  { sampleFormalDiscoveryCampaign with
    id := "camp-rep-03"
    packets := [sampleRepairRound1Packet, sampleRepairRound2Packet]
    handoff := some
      { finalPacketId := "pkt-02"
        reproductionSpec := "lake build AcornProof"
        bundledNegativeDiagnosisHyps := []
        stoppedBeforeTargetAdoption := true
        publicExcludesRawHoldout := true } }

theorem witness_bounded_repair_round2_handoffReady :
    ValidCampaignSnapshot samplePredating sampleBoundedRepairCampaign := by
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, witness_acorn_target_valid, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, rfl, by decide, rfl, rfl, by decide, ?_⟩
    refine ⟨sampleRepairRound2Packet, List.Mem.tail _ (List.Mem.head _), rfl, ?_⟩
    refine ⟨by decide, by decide, ?_⟩
    refine ⟨sampleFormalDiscoveryHyp, List.Mem.head _, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by decide, by decide, witness_objective_zero_unread, by decide⟩

theorem refute_unresolved_prior_bound_defect :
    ¬ FinalPacketAccepted sampleBoundedRepairCampaign
        { sampleRepairRound2Packet with resolvedDefectIds := [] } 2 := by
  decide

theorem refute_unsettled_repairable_defect_on_final_packet :
    ¬ FinalPacketAccepted
        { sampleFormalDiscoveryCampaign with
          packets :=
            [ { sampleDiscoveryPacket with
                assignedReferees := ["ref-1", "ref-2", "ref-3"]
                reviews :=
                  [ ⟨"pkt-01", "ref-1", true, true, true, .accepted⟩,
                    ⟨"pkt-01", "ref-2", true, true, true, .accepted⟩,
                    ⟨"pkt-01", "ref-3", true, true, true, .repairableDefect ["DEF-99"]⟩ ] } ] }
        { sampleDiscoveryPacket with
          assignedReferees := ["ref-1", "ref-2", "ref-3"]
          reviews :=
            [ ⟨"pkt-01", "ref-1", true, true, true, .accepted⟩,
              ⟨"pkt-01", "ref-2", true, true, true, .accepted⟩,
              ⟨"pkt-01", "ref-3", true, true, true, .repairableDefect ["DEF-99"]⟩ ] }
        2 := by
  decide

theorem refute_cherry_picked_evidence_on_final_packet :
    ¬ FinalPacketAccepted
        { sampleFormalDiscoveryCampaign with
          packets := [{ sampleDiscoveryPacket with primaryEvidenceIds := ["ev-01"] }] }
        { sampleDiscoveryPacket with primaryEvidenceIds := ["ev-01"] } 2 := by
  decide

theorem refute_dropped_falsified_sibling_hypothesis :
    ¬ AllFailedOrUnresolvedBundled
        { sampleFormalDiscoveryCampaign with
          hypotheses :=
            [ sampleFormalDiscoveryHyp,
              { sampleFormalDiscoveryHyp with
                id := "hyp-failed-sibling"
                epistemicStatuses := [.falsified]
                causalDiagnosis := none } ] }
        { finalPacketId := "pkt-01"
          reproductionSpec := "lake build AcornProof"
          bundledNegativeDiagnosisHyps := []
          stoppedBeforeTargetAdoption := true
          publicExcludesRawHoldout := true } := by
  decide

theorem refute_exploratory_run_after_holdout_spent :
    ¬ ValidExploratoryRuns
        { sampleEmpiricalDiscoveryCampaign with
          exploratoryRuns :=
            [ { runId := "run-leak"
                executedBy := "inv-1"
                hypothesisId := "hyp-a1"
                exploratorySphereId := "exp-acorn-1"
                comparedRivals := ["rival-acorn-1"]
                statisticalErrorControl := some "Holm-Bonferroni alpha=0.01"
                isEmpiricalOrMultiHyp := true
                matchedBudgetParity := true
                beatsRivalsWithAblation := true
                executedAfterHoldoutSpent := true } ] } := by
  decide

theorem refute_holdout_check_on_untouched_sphere :
    ¬ ValidHoldoutChecks
        { sampleEmpiricalDiscoveryCampaign with
          holdoutChecks :=
            [ { checkId := "hc-untouched"
                hypothesisId := "hyp-a1"
                holdoutSphereId := "hold-acorn-1"
                statisticalErrorControl := "One-shot alpha=0.01"
                result := .passed
                frozenSnapshotHash := hashA } ] } := by
  decide

end CampaignContract

namespace StagingContract

open Common

inductive StageKind where
  | refereePacketStage
  | publicHandoffStage
  deriving @[expose] DecidableEq, @[expose] Repr

inductive ArtifactKind where
  | textDoc
  | narrativeDoc
  | sourceCode
  | primaryEvidence
  | manifestFile
  | rawHoldoutPayload
  | investigatorScratch
  deriving @[expose] DecidableEq, @[expose] Repr

structure StagedFile where
  relPath : String
  kind : ArtifactKind
  contentSha256 : String
  content : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure FreezeManifestEntry where
  relPath : String
  kind : ArtifactKind
  expectedSha256 : String
  deriving @[expose] DecidableEq, @[expose] Repr

structure CleanRoomStage where
  stageKind : StageKind
  readOnlyBundle : Bool
  declaredRequiredPaths : List String
  freezeManifest : List FreezeManifestEntry
  stagedFiles : List StagedFile
  deriving @[expose] DecidableEq, @[expose] Repr

def machineLocalPathPatterns : List String :=
  [ "/Users/",
    "/home/",
    "/var/folders/",
    "/private/var/",
    "/tmp/",
    "/opt/homebrew/",
    "file://",
    "C:\\",
    "C:/",
    "D:\\" ]

def hypeFramingPatterns : List String :=
  [ "breakthrough",
    "revolutionary",
    "game-changing",
    "groundbreaking",
    "clearly superior",
    "obviously superior",
    "dramatic improvement",
    "undeniably",
    "spectacular" ]

def selfAssessedConfidencePatterns : List String :=
  [ "confidence:",
    "self-assessed",
    "confidence score",
    "confidence level",
    "% confident",
    "high confidence",
    "very confident" ]

def unexecutedProjectionPatterns : List String :=
  [ "unexecuted ranking",
    "unexecuted projection",
    "projected speedup",
    "expected speedup",
    "predicted speedup",
    "extrapolated gain",
    "anticipated improvement",
    "preliminary ranking" ]

def hasExclamationFramingAux : Option Char → List Char → Bool
  | _, [] => false
  | prev, '!' :: rest =>
      let isNotEq := match rest with | '=' :: _ => true | _ => false
      let isImage := match rest with | '[' :: _ => true | _ => false
      let isAlert := prev == some '['
      if isNotEq || isImage || isAlert then
        hasExclamationFramingAux (some '!') rest
      else
        true
  | _, c :: rest => hasExclamationFramingAux (some c) rest

def hasExclamationFraming (s : String) : Bool :=
  hasExclamationFramingAux none s.toList

def MachineLocalPathFree (s : String) : Prop :=
  ∀ pat ∈ machineLocalPathPatterns, containsSubstrCI s pat = false

instance (s : String) : Decidable (MachineLocalPathFree s) :=
  inferInstanceAs (Decidable (∀ pat ∈ machineLocalPathPatterns, containsSubstrCI s pat = false))

def ValidSafeRelPath (p : String) : Prop :=
  NonBlank p ∧
  !(p.toList.head? == some '/') ∧
  containsSubstr p ".." = false ∧
  containsSubstr p "\\" = false ∧
  MachineLocalPathFree p

instance (p : String) : Decidable (ValidSafeRelPath p) := by
  unfold ValidSafeRelPath
  infer_instance

def AntiAnchoringPhrasesClean (text : String) : Prop :=
  (∀ pat ∈ hypeFramingPatterns, containsSubstrCI text pat = false) ∧
  (∀ pat ∈ selfAssessedConfidencePatterns, containsSubstrCI text pat = false) ∧
  (∀ pat ∈ unexecutedProjectionPatterns, containsSubstrCI text pat = false)

instance (text : String) : Decidable (AntiAnchoringPhrasesClean text) := by
  unfold AntiAnchoringPhrasesClean
  infer_instance

def AntiAnchoringTextClean (text : String) : Prop :=
  hasExclamationFraming text = false ∧
  AntiAnchoringPhrasesClean text

instance (text : String) : Decidable (AntiAnchoringTextClean text) := by
  unfold AntiAnchoringTextClean
  infer_instance

def ArtifactKindAllowed (stageKind : StageKind) (kind : ArtifactKind) : Prop :=
  match stageKind, kind with
  | _, .investigatorScratch => False
  | .publicHandoffStage, .rawHoldoutPayload => False
  | _, _ => True

instance (sk : StageKind) (ak : ArtifactKind) : Decidable (ArtifactKindAllowed sk ak) := by
  unfold ArtifactKindAllowed
  cases sk <;> cases ak <;> infer_instance

def RequiresNarrativeAntiAnchoring (kind : ArtifactKind) : Bool :=
  match kind with
  | .narrativeDoc => true
  | .textDoc => true
  | _ => false

def CompleteFreezeManifest (stage : CleanRoomStage) : Prop :=
  stage.declaredRequiredPaths ≠ [] ∧
  NoDup stage.declaredRequiredPaths ∧
  NoDup (stage.freezeManifest.map (·.relPath)) ∧
  NoDup (stage.stagedFiles.map (·.relPath)) ∧
  (∀ p ∈ stage.declaredRequiredPaths,
    ∃ m ∈ stage.freezeManifest, m.relPath = p ∧ ValidSha256 m.expectedSha256) ∧
  (∀ m ∈ stage.freezeManifest,
    ValidSafeRelPath m.relPath ∧
    ValidSha256 m.expectedSha256 ∧
    ArtifactKindAllowed stage.stageKind m.kind ∧
    ∃ f ∈ stage.stagedFiles,
      f.relPath = m.relPath ∧
      f.kind = m.kind ∧
      f.contentSha256 = m.expectedSha256) ∧
  (∀ f ∈ stage.stagedFiles,
    ∃ m ∈ stage.freezeManifest,
      m.relPath = f.relPath ∧
      m.kind = f.kind ∧
      m.expectedSha256 = f.contentSha256)

instance (stage : CleanRoomStage) : Decidable (CompleteFreezeManifest stage) := by
  unfold CompleteFreezeManifest
  infer_instance

def ValidCleanRoomStage (stage : CleanRoomStage) : Prop :=
  stage.readOnlyBundle = true ∧
  CompleteFreezeManifest stage ∧
  (∀ f ∈ stage.stagedFiles,
    ValidSafeRelPath f.relPath ∧
    ValidSha256 f.contentSha256 ∧
    ArtifactKindAllowed stage.stageKind f.kind ∧
    MachineLocalPathFree f.content ∧
    (RequiresNarrativeAntiAnchoring f.kind = true → AntiAnchoringTextClean f.content) ∧
    (f.kind = .primaryEvidence → AntiAnchoringPhrasesClean f.content))

instance (stage : CleanRoomStage) : Decidable (ValidCleanRoomStage stage) := by
  unfold ValidCleanRoomStage
  infer_instance

theorem complete_manifest_guarantees_every_declared_file_staged
    {stage : CleanRoomStage} (h : CompleteFreezeManifest stage) :
    ∀ p ∈ stage.declaredRequiredPaths, ∃ f ∈ stage.stagedFiles, f.relPath = p := by
  intro p hp
  rcases h.2.2.2.2.1 p hp with ⟨m, hm, hmp, _⟩
  rcases (h.2.2.2.2.2.1 m hm).2.2.2 with ⟨f, hf, hfm, _⟩
  exact ⟨f, hf, hfm.trans hmp⟩

theorem valid_stage_has_zero_machine_local_paths
    {stage : CleanRoomStage} (h : ValidCleanRoomStage stage) :
    ∀ f ∈ stage.stagedFiles, MachineLocalPathFree f.relPath ∧ MachineLocalPathFree f.content := by
  intro f hf
  have hfile := h.2.2 f hf
  exact ⟨hfile.1.2.2.2.2, hfile.2.2.2.1⟩

def stageHash1 : String :=
  "1111111111111111111111111111111111111111111111111111111111111111"

def stageHash2 : String :=
  "2222222222222222222222222222222222222222222222222222222222222222"

def stageHash3 : String :=
  "3333333333333333333333333333333333333333333333333333333333333333"

def sampleCleanStage : CleanRoomStage :=
  { stageKind := .refereePacketStage
    readOnlyBundle := true
    declaredRequiredPaths := ["remit.md", "src/core.lean", "evidence/runs.json"]
    freezeManifest :=
      [ ⟨"remit.md", .narrativeDoc, stageHash1⟩,
        ⟨"src/core.lean", .sourceCode, stageHash2⟩,
        ⟨"evidence/runs.json", .primaryEvidence, stageHash3⟩ ]
    stagedFiles :=
      [ ⟨"remit.md", .narrativeDoc, stageHash1,
          "Target != arda. Pre-registered protocol with matched budget parity."⟩,
        ⟨"src/core.lean", .sourceCode, stageHash2,
          "def check (b : Bool) : Bool := !b"⟩,
        ⟨"evidence/runs.json", .primaryEvidence, stageHash3,
          "{\"run_id\":\"run-01\",\"elapsed_ms\":125000}"⟩ ] }

theorem witness_valid_clean_room_stage : ValidCleanRoomStage sampleCleanStage := by
  decide

theorem witness_public_handoff_stage :
    ValidCleanRoomStage { sampleCleanStage with stageKind := .publicHandoffStage } := by
  decide

theorem witness_non_framing_bang_syntax_allowed :
    AntiAnchoringTextClean "Target != arda. > [!NOTE] See ![plot](fig.png) for measured data." := by
  decide

theorem refute_embedded_projection_in_primary_evidence :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash1, "Target != arda."⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, stageHash3,
                "{\"note\":\"unexecuted ranking favors M\"}"⟩ ] } := by
  decide

theorem refute_machine_local_users_path_leak :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash1,
                "Copied from /Users/example/repos/acorn/remit.md"⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, stageHash3, "{}"⟩ ] } := by
  decide

theorem refute_file_uri_leak :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash1,
                "See file:///tmp/notes.md for details."⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, stageHash3, "{}"⟩ ] } := by
  decide

theorem refute_exclamation_framing_in_narrative :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash1,
                "We achieved a major win!"⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, stageHash3, "{}"⟩ ] } := by
  decide

theorem refute_hype_framing_in_narrative :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash1,
                "This method is a Breakthrough for the domain."⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, stageHash3, "{}"⟩ ] } := by
  decide

theorem refute_unexecuted_projection_in_narrative :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash1,
                "Projected speedup is 4.2x on unseen benchmarks."⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, stageHash3, "{}"⟩ ] } := by
  decide

theorem refute_self_assessed_confidence_in_narrative :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash1,
                "Author confidence: 95% that the result generalizes."⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, stageHash3, "{}"⟩ ] } := by
  decide

theorem refute_missing_declared_file_in_manifest :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          declaredRequiredPaths := ["remit.md", "src/core.lean", "evidence/runs.json", "docs/missing.md"] } := by
  decide

theorem refute_omitted_staged_file_vs_manifest :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash1, "Target != arda."⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩ ] } := by
  decide

theorem refute_sha256_tamper_mismatch :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stagedFiles :=
            [ ⟨"remit.md", .narrativeDoc, stageHash2, "Target != arda."⟩,
              ⟨"src/core.lean", .sourceCode, stageHash2, "def check (b : Bool) : Bool := !b"⟩,
              ⟨"evidence/runs.json", .primaryEvidence, stageHash3, "{}"⟩ ] } := by
  decide

theorem refute_smuggled_investigator_scratch_file :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          freezeManifest := sampleCleanStage.freezeManifest ++ [⟨"scratch.md", .investigatorScratch, stageHash1⟩]
          stagedFiles := sampleCleanStage.stagedFiles ++ [⟨"scratch.md", .investigatorScratch, stageHash1, "notes"⟩] } := by
  decide

theorem refute_raw_holdout_payload_in_public_handoff :
    ¬ ValidCleanRoomStage
        { sampleCleanStage with
          stageKind := .publicHandoffStage
          freezeManifest := sampleCleanStage.freezeManifest ++ [⟨"holdout.bin", .rawHoldoutPayload, stageHash1⟩]
          stagedFiles := sampleCleanStage.stagedFiles ++ [⟨"holdout.bin", .rawHoldoutPayload, stageHash1, "raw"⟩] } := by
  decide

end StagingContract

namespace CombinedContract

open Common
open SeedContract
open PriorArtContract
open CampaignContract
open StagingContract

structure FullArdaCampaignRecord where
  seedRegistry : SeedRegistry
  seedAllocation : SeedAllocation
  campaign : Campaign
  cleanRoomStage : CleanRoomStage
  deriving @[expose] DecidableEq, @[expose] Repr

def ValidFullArdaCampaignRecord
    (plausiblePredating : String → String → Prop)
    (rec : FullArdaCampaignRecord) : Prop :=
  ValidAllocation rec.seedRegistry rec.seedAllocation ∧
  rec.seedRegistry.targetId = rec.campaign.target.id ∧
  rec.seedAllocation.campaignId = rec.campaign.id ∧
  (∀ hc ∈ rec.campaign.holdoutChecks,
    ∃ hs ∈ rec.campaign.target.holdoutSpheres,
      hs.id = hc.holdoutSphereId ∧
      Disjoint hs.instanceSeeds rec.seedRegistry.excluded ∧
      Disjoint hs.instanceSeeds rec.seedAllocation.exploratory) ∧
  ValidCampaignSnapshot plausiblePredating rec.campaign ∧
  ValidCleanRoomStage rec.cleanRoomStage ∧
  (rec.campaign.state = .handoffReady → rec.cleanRoomStage.stageKind = .publicHandoffStage)

theorem witness_full_arda_campaign_record :
    ValidFullArdaCampaignRecord samplePredating
      { seedRegistry := sampleRegistry
        seedAllocation := { sampleAllocation with campaignId := "camp-acorn-01" }
        campaign := sampleFormalDiscoveryCampaign
        cleanRoomStage := { sampleCleanStage with stageKind := .publicHandoffStage } } := by
  refine ⟨by decide, rfl, rfl, by decide, witness_formal_discovery_handoffReady,
    witness_public_handoff_stage, fun _ => rfl⟩

end CombinedContract

end BlindArdaSpec

end ArdaSpecification.BlindSecondModel
