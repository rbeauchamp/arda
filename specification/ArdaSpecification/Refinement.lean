module

public import LeanIntent.Refinement
public import Arda
public import ArdaSpecification.Adequacy

@[expose] public section

namespace ArdaSpecification.Refinement

open LeanIntent
open Arda
open ArdaSpecification.Records
open ArdaSpecification.Adequacy

section SharedHelpers

theorem hasNonWhitespace_eq_true_iff (s : String) :
    Arda.hasNonWhitespace s = true ↔ HasNonWhitespace s := by
  unfold Arda.hasNonWhitespace HasNonWhitespace
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    bne_iff_ne, ne_eq, and_assoc]

theorem optionNonBlank_eq_true_iff (o : Option String) :
    Arda.optionNonBlank o = true ↔ ∃ s, o = some s ∧ HasNonWhitespace s := by
  cases o with
  | none => simp [Arda.optionNonBlank]
  | some s => simp [Arda.optionNonBlank, hasNonWhitespace_eq_true_iff]

theorem isLowerHexChar_eq_true_iff (c : Char) :
    Arda.isLowerHexChar c = true ↔ IsLowerHexChar c := by
  unfold Arda.isLowerHexChar IsLowerHexChar
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem isSha256Hex_eq_true_iff (s : String) :
    Arda.isSha256Hex s = true ↔ IsSha256Hex s := by
  unfold Arda.isSha256Hex IsSha256Hex
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, isLowerHexChar_eq_true_iff]

theorem splitSlash_eq (cs : List Char) :
    Arda.splitSlash cs = Records.splitSlash cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [Arda.splitSlash, Records.splitSlash, ih]
    cases Records.splitSlash rest <;> rfl

theorem verdictOfErrors_eq_admitted_iff {ε : Type} (errs : List ε) :
    Arda.verdictOfErrors errs = .admitted ↔ errs = [] := by
  cases errs <;> simp [Arda.verdictOfErrors]

theorem verdictOfErrors_refused_mem {ε : Type} {errs : List ε} {primary : ε} {extras : List ε}
    (h : Arda.verdictOfErrors errs = .refused primary extras) :
    primary ∈ errs ∧ ∀ r ∈ extras, r ∈ errs := by
  cases errs with
  | nil => cases h
  | cons e es =>
    cases h
    exact ⟨List.mem_cons_self, fun r hr => List.mem_cons_of_mem _ hr⟩

theorem admissionOfErrors_eq_admitted_iff {ε α : Type} (val out : α) (errs : List ε) :
    Arda.admissionOfErrors val errs = .admitted out ↔ errs = [] ∧ out = val := by
  cases errs with
  | nil => simp [Arda.admissionOfErrors, eq_comm]
  | cons e es => simp [Arda.admissionOfErrors]

theorem admissionOfErrors_refused_mem {ε α : Type} {val : α} {errs : List ε}
    {primary : ε} {extras : List ε}
    (h : Arda.admissionOfErrors val errs = .refused primary extras) :
    primary ∈ errs ∧ ∀ r ∈ extras, r ∈ errs := by
  cases errs with
  | nil => cases h
  | cons e es =>
    cases h
    exact ⟨List.mem_cons_self, fun r hr => List.mem_cons_of_mem _ hr⟩

theorem filterMap_eq_nil_iff {α β : Type} (f : α → Option β) (xs : List α) :
    xs.filterMap f = [] ↔ ∀ x ∈ xs, f x = none := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.mem_cons, forall_eq_or_imp]
    cases hfa : f a with
    | none => simp [ih]
    | some b => simp

theorem count_dup_filterMap_eq_nil_iff {α β : Type} [DecidableEq α] (f : α → β) (xs : List α) :
    (xs.filterMap fun x => if xs.count x ≥ 2 then some (f x) else none) = [] ↔ xs.Nodup := by
  rw [filterMap_eq_nil_iff, list_nodup_iff_count_le_one]
  constructor
  · intro h x
    by_cases hmem : x ∈ xs
    · have hnone := h x hmem
      split at hnone
      · cases hnone
      · omega
    · have hz := List.count_eq_zero.mpr hmem
      omega
  · intro h x _
    have hle := h x
    have hng : ¬ (xs.count x ≥ 2) := by omega
    simp [hng]

theorem flatMap_eq_nil_iff {α β : Type} (f : α → List β) (xs : List α) :
    xs.flatMap f = [] ↔ ∀ x ∈ xs, f x = [] :=
  List.flatMap_eq_nil_iff

theorem mem_duplicateElems_iff {α : Type} [DecidableEq α] (xs : List α) (y : α) :
    y ∈ Arda.duplicateElems xs ↔ xs.count y ≥ 2 := by
  induction xs with
  | nil => simp [Arda.duplicateElems]
  | cons a rest ih =>
    unfold Arda.duplicateElems
    dsimp only
    cases hcond : (rest.contains a && !(Arda.duplicateElems rest).contains a) with
    | true =>
      simp only [↓reduceIte, List.mem_cons]
      simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hcond
      by_cases hya : y = a
      · subst hya
        have hpos : 0 < rest.count y := List.count_pos_iff.mpr hcond.1
        simp only [true_or, true_iff, List.count_cons_self]
        omega
      · rw [List.count_cons_of_ne (Ne.symm hya), ih]
        simp [hya]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hya : y = a
      · subst hya
        simp only [List.count_cons_self]
        by_cases hm : y ∈ rest
        · have htail : y ∈ Arda.duplicateElems rest :=
            Classical.byContradiction fun hnt => by
              have hc1 : rest.contains y = true := List.contains_iff_mem.mpr hm
              have hc2 : (Arda.duplicateElems rest).contains y = false :=
                Bool.eq_false_iff.mpr fun hc => hnt (List.contains_iff_mem.mp hc)
              rw [hc1, hc2] at hcond
              cases hcond
          have hge := ih.mp htail
          constructor <;> intro _ <;> omega
        · have hz : rest.count y = 0 := List.count_eq_zero.mpr hm
          rw [hz]
          decide
      · rw [List.count_cons_of_ne (Ne.symm hya)]

theorem duplicateElems_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (Arda.duplicateElems xs).Nodup := by
  induction xs with
  | nil => simp [Arda.duplicateElems]
  | cons a rest ih =>
    unfold Arda.duplicateElems
    dsimp only
    cases hcond : (rest.contains a && !(Arda.duplicateElems rest).contains a) with
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      refine ⟨?_, ih⟩
      intro hm
      rw [List.contains_iff_mem.mpr hm] at hcond
      cases hcond.2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih

theorem duplicateElems_eq_nil_iff {α : Type} [DecidableEq α] (xs : List α) :
    Arda.duplicateElems xs = [] ↔ xs.Nodup := by
  rw [list_nodup_iff_count_le_one]
  constructor
  · intro h x
    exact Classical.byContradiction fun hgt => by
      have hmem : x ∈ Arda.duplicateElems xs := (mem_duplicateElems_iff xs x).mpr (by omega)
      rw [h] at hmem
      cases hmem
  · intro h
    cases hd : Arda.duplicateElems xs with
    | nil => rfl
    | cons x _ =>
      have hge := (mem_duplicateElems_iff xs x).mp (hd ▸ List.mem_cons_self)
      have hle := h x
      omega

theorem mem_uniqueElems_iff {α : Type} [DecidableEq α] (xs : List α) :
    ∀ y, y ∈ Arda.uniqueElems xs ↔ y ∈ xs := by
  induction xs with
  | nil => intro y; simp [Arda.uniqueElems]
  | cons a rest ih =>
    intro y
    unfold Arda.uniqueElems
    dsimp only
    cases hc : (Arda.uniqueElems rest).contains a with
    | true =>
      simp only [↓reduceIte, ih, List.mem_cons]
      have ha : a ∈ rest := (ih a).mp (List.contains_iff_mem.mp hc)
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact ha
        · exact h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

end SharedHelpers

section SeedRefinement

theorem collisionErrors_eq_nil_iff (es : List SeedEntry) :
    Arda.Seed.collisionErrors es = [] ↔ (es.map (·.seed)).Nodup := by
  induction es with
  | nil => simp [Arda.Seed.collisionErrors]
  | cons e rest ih =>
    unfold Arda.Seed.collisionErrors
    rw [List.append_eq_nil_iff, filterMap_eq_nil_iff, ih, List.map_cons, List.nodup_cons]
    refine and_congr_left fun _ => ?_
    constructor
    · intro h hmem
      obtain ⟨other, hother, heq⟩ := List.mem_map.mp hmem
      have hnone := h other hother
      have hbeq : (e.seed == other.seed) = true := beq_iff_eq.mpr heq.symm
      simp only [hbeq, ↓reduceIte] at hnone
      split at hnone <;> cases hnone
    · intro hnot other hother
      have hne : e.seed ≠ other.seed := fun heq =>
        hnot (List.mem_map.mpr ⟨other, hother, heq.symm⟩)
      have hbf : (e.seed == other.seed) = false := beq_eq_false_iff_ne.mpr hne
      simp [hbf]

theorem collisionErrors_sound (es : List SeedEntry) {err : SeedError}
    (h : err ∈ Arda.Seed.collisionErrors es) :
    ∃ (i j : Nat) (hi : i < es.length) (hj : j < es.length),
      i ≠ j ∧ es[i].seed = es[j].seed ∧
      ((es[i].seedNamespace = es[j].seedNamespace ∧ err = .duplicateSeed es[i].seed) ∨
       (es[i].seedNamespace ≠ es[j].seedNamespace ∧ err = .crossNamespaceCollision es[i].seed)) := by
  induction es with
  | nil => cases h
  | cons e rest ih =>
    unfold Arda.Seed.collisionErrors at h
    rcases List.mem_append.mp h with hhit | hrest
    · obtain ⟨other, hother, hres⟩ := List.mem_filterMap.mp hhit
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hother
      by_cases hseed : e.seed == other.seed
      · have hseedEq : e.seed = other.seed := beq_iff_eq.mp hseed
        simp only [hseed, ↓reduceIte] at hres
        by_cases hns : e.seedNamespace == other.seedNamespace
        · have hnsEq : e.seedNamespace = other.seedNamespace := beq_iff_eq.mp hns
          simp only [hns, ↓reduceIte, Option.some.injEq] at hres
          refine ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, by omega, ?_, .inl ⟨?_, ?_⟩⟩
          · simpa [hjEq] using hseedEq
          · simpa [hjEq] using hnsEq
          · simpa using hres.symm
        · have hnsNe : e.seedNamespace ≠ other.seedNamespace := fun heq => hns (beq_iff_eq.mpr heq)
          have hnsF : (e.seedNamespace == other.seedNamespace) = false := Bool.eq_false_iff.mpr hns
          simp only [hnsF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
          refine ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, by omega, ?_, .inr ⟨?_, ?_⟩⟩
          · simpa [hjEq] using hseedEq
          · simpa [hjEq] using hnsNe
          · simpa using hres.symm
      · have hseedF : (e.seed == other.seed) = false := Bool.eq_false_iff.mpr hseed
        simp [hseedF] at hres
    · obtain ⟨i, j, hi, hj, hne, hseed, hkind⟩ := ih hrest
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, by omega,
        by simpa using hseed, by simpa using hkind⟩

theorem validateSeeds_meets : validateSeedsRecord.Meets Arda.Seed.validateSeeds := by
  refine ⟨(fun _ h => nomatch h), fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro ledger
    unfold Arda.Seed.validateSeeds ValidSeedLedger
    rw [verdictOfErrors_eq_admitted_iff]
    simp only [List.append_eq_nil_iff, filterMap_eq_nil_iff, collisionErrors_eq_nil_iff]
    have h1 : (if (ledger.entries.isEmpty && ledger.retiredHoldoutSeeds.isEmpty) = true then [SeedError.emptySeedLedger] else []) = [] ↔
        (ledger.entries ≠ [] ∨ ledger.retiredHoldoutSeeds ≠ []) := by
      cases ledger.entries <;> cases ledger.retiredHoldoutSeeds <;> simp
    have h2 : (∀ e ∈ ledger.entries, (if hasNonWhitespace e.origin = true then none else some (SeedError.blankSeedOrigin e.seed)) = none) ↔
        ∀ e ∈ ledger.entries, HasNonWhitespace e.origin := by
      refine forall₂_congr fun e _ => ?_
      rw [← hasNonWhitespace_eq_true_iff]
      cases hasNonWhitespace e.origin <;> simp
    have h4 : (∀ e ∈ ledger.entries, (if ledger.retiredHoldoutSeeds.contains e.seed = true then some (SeedError.retiredHoldoutReuse e.seed) else none) = none) ↔
        ∀ e ∈ ledger.entries, e.seed ∉ ledger.retiredHoldoutSeeds := by
      refine forall₂_congr fun e _ => ?_
      by_cases hm : e.seed ∈ ledger.retiredHoldoutSeeds
      · simp [hm]
      · simp [hm]
    have h5 : (∀ s ∈ ledger.previousRetiredHoldoutSeeds, (if ledger.retiredHoldoutSeeds.contains s = true then none else some (SeedError.retiredHoldoutDropped s)) = none) ↔
        ∀ s ∈ ledger.previousRetiredHoldoutSeeds, s ∈ ledger.retiredHoldoutSeeds := by
      refine forall₂_congr fun s _ => ?_
      by_cases hm : s ∈ ledger.retiredHoldoutSeeds
      · simp [hm]
      · simp [hm]
    rw [h1, h2, h4, h5]
    simp only [and_assoc]
  rcases List.mem_cons.mp hp with rfl | hp
  · intro ledger primary extras hres
    unfold Arda.Seed.validateSeeds at hres
    obtain ⟨hpm, hem⟩ := verdictOfErrors_refused_mem hres
    have hsound : ∀ err, err ∈
        ((if ledger.entries.isEmpty && ledger.retiredHoldoutSeeds.isEmpty then [SeedError.emptySeedLedger] else []) ++
         (ledger.entries.filterMap fun e => if hasNonWhitespace e.origin then none else some (.blankSeedOrigin e.seed)) ++
         Arda.Seed.collisionErrors ledger.entries ++
         (ledger.entries.filterMap fun e => if ledger.retiredHoldoutSeeds.contains e.seed then some (.retiredHoldoutReuse e.seed) else none) ++
         (ledger.previousRetiredHoldoutSeeds.filterMap fun s => if ledger.retiredHoldoutSeeds.contains s then none else some (.retiredHoldoutDropped s))) →
        SeedRefusal ledger err := by
      intro err herr
      simp only [List.mem_append] at herr
      rcases herr with (((he | horig) | hcol) | hret) | hdrop
      · cases hle : ledger.entries with
        | nil =>
          cases hlr : ledger.retiredHoldoutSeeds with
          | nil =>
            simp only [hle, hlr, List.isEmpty_nil, Bool.and_self, ↓reduceIte, List.mem_singleton] at he
            subst he; exact .emptySeedLedger hle hlr
          | cons _ _ => simp [hle, hlr] at he
        | cons _ _ => simp [hle] at he
      · obtain ⟨e, hmem, hopt⟩ := List.mem_filterMap.mp horig
        split at hopt
        · cases hopt
        · next hnf =>
          cases hopt
          exact .blankSeedOrigin hmem (fun h => hnf ((hasNonWhitespace_eq_true_iff _).mpr h))
      · obtain ⟨i, j, hi, hj, hne, hseed, hkind⟩ := collisionErrors_sound ledger.entries hcol
        rcases hkind with ⟨hns, rfl⟩ | ⟨hns, rfl⟩
        · exact .duplicateSeed hi hj hne hseed hns
        · exact .crossNamespaceCollision hi hj hne hseed hns
      · obtain ⟨e, hmem, hopt⟩ := List.mem_filterMap.mp hret
        split at hopt
        · next hc =>
          cases hopt
          exact .retiredHoldoutReuse hmem (List.contains_iff_mem.mp hc)
        · cases hopt
      · obtain ⟨s, hmem, hopt⟩ := List.mem_filterMap.mp hdrop
        split at hopt
        · cases hopt
        · next hnc =>
          cases hopt
          exact .retiredHoldoutDropped hmem (fun hm => hnc (List.contains_iff_mem.mpr hm))
    exact ⟨hsound primary hpm, fun r hr => hsound r (hem r hr)⟩
  exact nomatch hp

theorem validateSeeds_fulfilled : validateSeedsRecord.Fulfilled Arda.Seed.validateSeeds :=
  fun _ => validateSeeds_meets.2

theorem validateSeeds_refines :
    Refines validateSeedsRecord id (fun f => f = Arda.Seed.validateSeeds) := by
  intro f hf; subst hf; exact validateSeeds_fulfilled

theorem preRetirementLedger_eq (req : SeedRetirementRequest) :
    Arda.Seed.preRetirementLedger req = Records.preRetirementLedger req := rfl

theorem postRetirementLedger_eq (req : SeedRetirementRequest) :
    Arda.Seed.postRetirementLedger req = Records.postRetirementLedger req := rfl

theorem retireHoldoutSeeds_meets :
    retireHoldoutSeedsRecord.Meets Arda.Seed.retireHoldoutSeeds := by
  refine ⟨(fun _ h => nomatch h), fun prop hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro req post
    unfold Arda.Seed.retireHoldoutSeeds ValidSeedRetirement
    rw [admissionOfErrors_eq_admitted_iff, postRetirementLedger_eq]
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, duplicateElems_eq_nil_iff,
      flatMap_eq_nil_iff]
    constructor
    · rintro ⟨⟨⟨⟨⟨hemp, hnodup⟩, hreq⟩, hpre⟩, hpost⟩, hpostEq⟩
      have hne : req.toRetire ≠ [] := by
        cases htr : req.toRetire with
        | nil => simp [htr] at hemp
        | cons _ _ => simp
      have hmemReq : ∀ s ∈ req.toRetire,
          s ∉ req.retired ∧ (∃ e ∈ req.active, e.seed = s) ∧
          (∀ e ∈ req.active, e.seed = s → e.seedNamespace = .blindHoldout) := by
        intro s hs
        have hsu := hreq s ((mem_uniqueElems_iff req.toRetire s).mpr hs)
        cases hret : req.retired.contains s with
        | true =>
          rw [hret] at hsu; simp at hsu
        | false =>
          have hnotRet : s ∉ req.retired := fun hm => by rw [List.contains_iff_mem.mpr hm] at hret; cases hret
          rw [hret] at hsu
          simp only [Bool.false_eq_true, ↓reduceIte] at hsu
          cases hfilt : req.active.filter (·.seed == s) with
          | nil => simp [hfilt] at hsu
          | cons e0 rest =>
            simp only [hfilt, filterMap_eq_nil_iff] at hsu
            have he0Mem : e0 ∈ req.active.filter (·.seed == s) := hfilt ▸ List.mem_cons_self
            obtain ⟨he0Act, he0Seed⟩ := List.mem_filter.mp he0Mem
            refine ⟨hnotRet, ⟨e0, he0Act, beq_iff_eq.mp he0Seed⟩, fun e he hseed => ?_⟩
            have heFilt : e ∈ e0 :: rest := hfilt ▸ List.mem_filter.mpr ⟨he, beq_iff_eq.mpr hseed⟩
            have hcheck := hsu e heFilt
            cases hns : e.seedNamespace with
            | blindHoldout => rfl
            | exploratory => simp [hns] at hcheck
            | sealedTarget => simp [hns] at hcheck
      have hactNe : req.active ≠ [] := by
        cases htr : req.toRetire with
        | nil => exact absurd htr hne
        | cons s0 _ =>
          obtain ⟨_, ⟨e0, he0Act, _⟩, _⟩ := hmemReq s0 (htr ▸ List.mem_cons_self)
          intro hnil; rw [hnil] at he0Act; cases he0Act
      have hpreValid : ValidSeedLedger (Records.preRetirementLedger req) := by
        have hactNotEmp : req.active.isEmpty = false := by
          cases ha : req.active with
          | nil => exact absurd ha hactNe
          | cons _ _ => rfl
        simp only [hactNotEmp, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          preRetirementLedger_eq] at hpre
        cases hv : Arda.Seed.validateSeeds (Records.preRetirementLedger req) with
        | admitted => exact (validateSeeds_meets.2 _ List.mem_cons_self _).mp hv
        | refused e es => rw [hv] at hpre; cases hpre
      have hpostValid : ValidSeedLedger (Records.postRetirementLedger req) := by
        have htrNotEmp : req.toRetire.isEmpty = false := by
          cases htr : req.toRetire with
          | nil => exact absurd htr hne
          | cons _ _ => rfl
        simp only [htrNotEmp, Bool.false_eq_true, ↓reduceIte] at hpost
        cases hv : Arda.Seed.validateSeeds (Records.postRetirementLedger req) with
        | admitted => exact (validateSeeds_meets.2 _ List.mem_cons_self _).mp hv
        | refused e es => rw [hv] at hpost; cases hpost
      exact ⟨⟨hne, hnodup, hpreValid, hpostValid, hmemReq⟩, hpostEq⟩
    · rintro ⟨⟨hne, hnodup, hpreValid, hpostValid, hmemReq⟩, hpostEq⟩
      have htrNotEmp : req.toRetire.isEmpty = false := by
        cases htr : req.toRetire with
        | nil => exact absurd htr hne
        | cons _ _ => rfl
      refine ⟨⟨⟨⟨⟨?_, hnodup⟩, ?_⟩, ?_⟩, ?_⟩, hpostEq⟩
      · simp [htrNotEmp]
      · intro s hsU
        have hs : s ∈ req.toRetire := (mem_uniqueElems_iff req.toRetire s).mp hsU
        obtain ⟨hnotRet, ⟨e0, he0Act, he0Seed⟩, hallNs⟩ := hmemReq s hs
        have hretF : req.retired.contains s = false :=
          Bool.eq_false_iff.mpr fun hc => hnotRet (List.contains_iff_mem.mp hc)
        rw [hretF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have he0Filt : e0 ∈ req.active.filter (·.seed == s) :=
          List.mem_filter.mpr ⟨he0Act, beq_iff_eq.mpr he0Seed⟩
        cases hfilt : req.active.filter (·.seed == s) with
        | nil => rw [hfilt] at he0Filt; cases he0Filt
        | cons e1 rest =>
          rw [filterMap_eq_nil_iff]
          intro e he
          have heOrig : e ∈ req.active.filter (·.seed == s) := hfilt ▸ he
          obtain ⟨heAct, heSeed⟩ := List.mem_filter.mp heOrig
          have hns := hallNs e heAct (beq_iff_eq.mp heSeed)
          simp [hns]
      · rw [preRetirementLedger_eq]
        have hv : Arda.Seed.validateSeeds (Records.preRetirementLedger req) = .admitted :=
          (validateSeeds_meets.2 _ List.mem_cons_self _).mpr hpreValid
        cases (req.active.isEmpty && req.retired.isEmpty) <;> simp [hv]
      · have hv : Arda.Seed.validateSeeds (Records.postRetirementLedger req) = .admitted :=
          (validateSeeds_meets.2 _ List.mem_cons_self _).mpr hpostValid
        simp [htrNotEmp, hv]
  rcases List.mem_cons.mp hp with rfl | hp
  · intro req primary extras hres
    unfold Arda.Seed.retireHoldoutSeeds at hres
    obtain ⟨hpm, hem⟩ := admissionOfErrors_refused_mem hres
    have hsound : ∀ err, err ∈
        ((if req.toRetire.isEmpty then [SeedRetireError.emptyRetirementRequest] else []) ++
         ((Arda.duplicateElems req.toRetire).map SeedRetireError.duplicateRetirementRequest) ++
         ((Arda.uniqueElems req.toRetire).flatMap fun s =>
           if req.retired.contains s then [SeedRetireError.alreadyRetired s]
           else
             match req.active.filter (·.seed == s) with
             | [] => [SeedRetireError.seedNotFound s]
             | matched =>
               matched.filterMap fun e =>
                 if e.seedNamespace == .blindHoldout then none
                 else some (SeedRetireError.nonHoldoutSeed s e.seedNamespace)) ++
         (if req.active.isEmpty && req.retired.isEmpty then []
          else
            match Arda.Seed.validateSeeds (Arda.Seed.preRetirementLedger req) with
            | .admitted => []
            | .refused e es => (e :: es).map SeedRetireError.invalidSeedLedger) ++
         (if req.toRetire.isEmpty then []
          else
            match Arda.Seed.validateSeeds (Arda.Seed.postRetirementLedger req) with
            | .admitted => []
            | .refused e es => (e :: es).map SeedRetireError.invalidSeedLedger)) →
        SeedRetireRefusal req err := by
      intro err herr
      simp only [List.mem_append] at herr
      rcases herr with (((he | hdup) | hreq) | hpre) | hpost
      · split at he
        · next hemp =>
          rw [List.mem_singleton.mp he]
          exact .emptyRetirementRequest (List.isEmpty_iff.mp hemp)
        · cases he
      · obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hdup
        exact .duplicateRetirementRequest ((mem_duplicateElems_iff _ _).mp hsMem)
      · obtain ⟨s, hsU, hsErr⟩ := List.mem_flatMap.mp hreq
        have hs : s ∈ req.toRetire := (mem_uniqueElems_iff req.toRetire s).mp hsU
        cases hret : req.retired.contains s with
        | true =>
          rw [hret] at hsErr
          simp only [↓reduceIte, List.mem_singleton] at hsErr
          subst hsErr
          exact .alreadyRetired hs (List.contains_iff_mem.mp hret)
        | false =>
          rw [hret] at hsErr
          simp only [Bool.false_eq_true, ↓reduceIte] at hsErr
          cases hfilt : req.active.filter (·.seed == s) with
          | nil =>
            rw [hfilt] at hsErr
            rw [List.mem_singleton.mp hsErr]
            refine .seedNotFound hs fun e heAct hseed => ?_
            have hmem : e ∈ req.active.filter (·.seed == s) :=
              List.mem_filter.mpr ⟨heAct, beq_iff_eq.mpr hseed⟩
            rw [hfilt] at hmem; cases hmem
          | cons e0 rest =>
            rw [hfilt] at hsErr
            obtain ⟨e, heMem, hopt⟩ := List.mem_filterMap.mp hsErr
            have heOrig : e ∈ req.active.filter (·.seed == s) := hfilt ▸ heMem
            obtain ⟨heAct, heSeed⟩ := List.mem_filter.mp heOrig
            split at hopt
            · cases hopt
            · next hns =>
              cases hopt
              exact .nonHoldoutSeed hs heAct (beq_iff_eq.mp heSeed)
                (fun h => hns (beq_iff_eq.mpr h))
      · split at hpre
        · cases hpre
        · rw [preRetirementLedger_eq] at hpre
          cases hv : Arda.Seed.validateSeeds (Records.preRetirementLedger req) with
          | admitted => rw [hv] at hpre; cases hpre
          | refused e es =>
            rw [hv] at hpre
            obtain ⟨se, hseMem, rfl⟩ := List.mem_map.mp hpre
            have ⟨hpRef, heRef⟩ :=
              validateSeeds_meets.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ e es hv
            rcases List.mem_cons.mp hseMem with rfl | hrest
            · exact .invalidPreSeedLedger hpRef
            · exact .invalidPreSeedLedger (heRef se hrest)
      · split at hpost
        · cases hpost
        · rw [postRetirementLedger_eq] at hpost
          cases hv : Arda.Seed.validateSeeds (Records.postRetirementLedger req) with
          | admitted => rw [hv] at hpost; cases hpost
          | refused e es =>
            rw [hv] at hpost
            obtain ⟨se, hseMem, rfl⟩ := List.mem_map.mp hpost
            have ⟨hpRef, heRef⟩ :=
              validateSeeds_meets.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ e es hv
            rcases List.mem_cons.mp hseMem with rfl | hrest
            · exact .invalidPostSeedLedger hpRef
            · exact .invalidPostSeedLedger (heRef se hrest)
    exact ⟨hsound primary hpm, fun r hr => hsound r (hem r hr)⟩
  exact nomatch hp

theorem retireHoldoutSeeds_fulfilled :
    retireHoldoutSeedsRecord.Fulfilled Arda.Seed.retireHoldoutSeeds :=
  fun _ => retireHoldoutSeeds_meets.2

theorem retireHoldoutSeeds_refines :
    Refines retireHoldoutSeedsRecord id (fun f => f = Arda.Seed.retireHoldoutSeeds) := by
  intro f hf; subst hf; exact retireHoldoutSeeds_fulfilled

end SeedRefinement

section PriorArtRefinement

theorem source_priorArtRank_eq (st : PriorArtState) :
    Arda.Source.priorArtRank st = Records.priorArtRank st := by
  cases st <;> rfl

theorem recordErrors_eq_nil_iff (r : PriorArtRecord) :
    Arda.Source.recordErrors r = [] ↔
      HasNonWhitespace r.sourceId ∧
      HasNonWhitespace r.revisionPin ∧
      (r.state = .readVerified →
        (∃ h, r.provenanceSha256 = some h ∧ IsSha256Hex h) ∧
        (∃ sp, r.inspectedSpan = some sp ∧ HasNonWhitespace sp)) ∧
      (r.state ≠ .readVerified → r.provenanceSha256 = none ∧ r.inspectedSpan = none) := by
  unfold Arda.Source.recordErrors
  simp only [List.append_eq_nil_iff]
  have hid : (if hasNonWhitespace r.sourceId = true then [] else [PriorArtError.blankSourceId]) = [] ↔
      HasNonWhitespace r.sourceId := by
    rw [← hasNonWhitespace_eq_true_iff]; cases hasNonWhitespace r.sourceId <;> simp
  have hpin : (if hasNonWhitespace r.revisionPin = true then [] else [PriorArtError.blankRevisionPin r.sourceId]) = [] ↔
      HasNonWhitespace r.revisionPin := by
    rw [← hasNonWhitespace_eq_true_iff]; cases hasNonWhitespace r.revisionPin <;> simp
  rw [hid, hpin]
  cases hst : r.state with
  | readVerified =>
    dsimp only
    simp only [List.append_eq_nil_iff, true_implies, ne_eq, not_true_eq_false, false_implies, and_true]
    cases r.provenanceSha256 with
    | none => simp
    | some h =>
      cases r.inspectedSpan with
      | none => simp
      | some sp =>
        simp only [Option.some.injEq, exists_eq_left']
        rw [← isSha256Hex_eq_true_iff h, ← hasNonWhitespace_eq_true_iff sp]
        cases isSha256Hex h <;> cases hasNonWhitespace sp <;> simp
  | unread =>
    simp only [reduceCtorEq, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]
    cases r.provenanceSha256 <;> cases r.inspectedSpan <;> simp
  | abstractOnly =>
    simp only [reduceCtorEq, false_implies, ne_eq, not_false_eq_true, true_implies, true_and]
    cases r.provenanceSha256 <;> cases r.inspectedSpan <;> simp

theorem recordErrors_sound (audit : PriorArtAudit) {r : PriorArtRecord} (hmem : r ∈ audit.records)
    {err : PriorArtError} (herr : err ∈ Arda.Source.recordErrors r) :
    PriorArtRefusal audit err := by
  unfold Arda.Source.recordErrors at herr
  simp only [List.mem_append] at herr
  rcases herr with (hid | hpin) | hprov
  · split at hid
    · cases hid
    · next hnf =>
      rw [List.mem_singleton.mp hid]
      exact .blankSourceId hmem (fun h => hnf ((hasNonWhitespace_eq_true_iff _).mpr h))
  · split at hpin
    · cases hpin
    · next hnf =>
      rw [List.mem_singleton.mp hpin]
      exact .blankRevisionPin hmem (fun h => hnf ((hasNonWhitespace_eq_true_iff _).mpr h))
  · cases hst : r.state with
    | readVerified =>
      simp only [hst, List.mem_append] at hprov
      rcases hprov with hsha | hsp
      · cases h : r.provenanceSha256 with
        | none =>
          simp only [h, List.mem_singleton] at hsha
          subst hsha; exact .missingProvenance hmem hst (.inl h)
        | some s =>
          simp only [h] at hsha
          split at hsha
          · cases hsha
          · next hnf =>
            rw [List.mem_singleton.mp hsha]
            exact .invalidSha256 hmem hst h (fun hx => hnf ((isSha256Hex_eq_true_iff _).mpr hx))
      · cases h : r.inspectedSpan with
        | none =>
          simp only [h, List.mem_singleton] at hsp
          subst hsp; exact .missingProvenance hmem hst (.inr h)
        | some sp =>
          simp only [h] at hsp
          split at hsp
          · cases hsp
          · next hnf =>
            rw [List.mem_singleton.mp hsp]
            exact .blankInspectedSpan hmem hst h (fun hx => hnf ((hasNonWhitespace_eq_true_iff _).mpr hx))
    | unread =>
      simp only [hst] at hprov
      split at hprov
      · next hor =>
        rw [List.mem_singleton.mp hprov]
        refine .unexpectedProvenance hmem (by rw [hst]; decide) ?_
        rcases Bool.or_eq_true_iff.mp hor with h1 | h2
        · exact .inl (Option.isSome_iff_ne_none.mp h1)
        · exact .inr (Option.isSome_iff_ne_none.mp h2)
      · cases hprov
    | abstractOnly =>
      simp only [hst] at hprov
      split at hprov
      · next hor =>
        rw [List.mem_singleton.mp hprov]
        refine .unexpectedProvenance hmem (by rw [hst]; decide) ?_
        rcases Bool.or_eq_true_iff.mp hor with h1 | h2
        · exact .inl (Option.isSome_iff_ne_none.mp h1)
        · exact .inr (Option.isSome_iff_ne_none.mp h2)
      · cases hprov

theorem monotonicErrors_eq_nil_iff {records : List PriorArtRecord}
    (hnodup : (records.map (·.sourceId)).Nodup) (prev : PriorArtRecord) :
    Arda.Source.monotonicErrors records prev = [] ↔
      ∃ curr ∈ records,
        curr.sourceId = prev.sourceId ∧
        curr.revisionPin = prev.revisionPin ∧
        Records.priorArtRank prev.state ≤ Records.priorArtRank curr.state ∧
        (prev.state = .readVerified →
          curr.provenanceSha256 = prev.provenanceSha256 ∧
          curr.inspectedSpan = prev.inspectedSpan) := by
  unfold Arda.Source.monotonicErrors
  let matched := records.filter fun curr => curr.sourceId == prev.sourceId
  change (if matched.isEmpty then [PriorArtError.missingPreviousSource prev.sourceId]
    else matched.flatMap _) = [] ↔ _
  constructor
  · intro h
    cases hm : matched with
    | nil => simp [hm] at h
    | cons curr rest =>
      simp only [hm, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, flatMap_eq_nil_iff] at h
      have hcm : curr ∈ matched := hm ▸ List.mem_cons_self
      obtain ⟨hcurrMem, hcurrEq⟩ := List.mem_filter.mp hcm
      have hce := h curr List.mem_cons_self
      simp only [List.append_eq_nil_iff] at hce
      obtain ⟨⟨hpin, hrank⟩, hprov⟩ := hce
      refine ⟨curr, hcurrMem, beq_iff_eq.mp hcurrEq, ?_, ?_, ?_⟩
      · by_cases hp : curr.revisionPin == prev.revisionPin
        · exact beq_iff_eq.mp hp
        · simp [hp] at hpin
      · rw [← source_priorArtRank_eq, ← source_priorArtRank_eq]
        by_cases hlt : Arda.Source.priorArtRank curr.state < Arda.Source.priorArtRank prev.state
        · simp [hlt] at hrank
        · omega
      · intro hrv
        by_cases hchg : curr.provenanceSha256 != prev.provenanceSha256 ||
            curr.inspectedSpan != prev.inspectedSpan
        · simp [hrv, hchg] at hprov
        · simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hchg
          exact hchg
  · rintro ⟨curr, hcurrMem, hid, hpin, hrank, hprov⟩
    have hcm : curr ∈ matched := List.mem_filter.mpr ⟨hcurrMem, beq_iff_eq.mpr hid⟩
    have hne : matched.isEmpty = false := by
      cases hm : matched with
      | nil => rw [hm] at hcm; cases hcm
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, flatMap_eq_nil_iff]
    intro c hc
    obtain ⟨hcMem, hcEq⟩ := List.mem_filter.mp hc
    have hsame : c = curr := priorArt_unique_by_id hnodup hcMem hcurrMem ((beq_iff_eq.mp hcEq).trans hid.symm)
    subst c
    simp only [List.append_eq_nil_iff]
    have h1 : (if curr.revisionPin == prev.revisionPin then [] else [PriorArtError.revisionPinChanged prev.sourceId]) = [] := by
      simp [hpin]
    have h2 : (if Arda.Source.priorArtRank curr.state < Arda.Source.priorArtRank prev.state then
        [PriorArtError.priorArtDowngrade prev.sourceId] else []) = [] := by
      rw [source_priorArtRank_eq, source_priorArtRank_eq]
      have hnl : ¬ (Records.priorArtRank curr.state < Records.priorArtRank prev.state) := by omega
      simp [hnl]
    have h3 : (if (prev.state == PriorArtState.readVerified &&
        (curr.provenanceSha256 != prev.provenanceSha256 || curr.inspectedSpan != prev.inspectedSpan)) = true then
        [PriorArtError.provenanceChanged prev.sourceId] else []) = [] := by
      cases hst : prev.state with
      | readVerified =>
        obtain ⟨hp1, hp2⟩ := hprov hst
        simp [hp1, hp2]
      | unread => simp
      | abstractOnly => simp
    exact ⟨⟨h1, h2⟩, h3⟩

theorem monotonicErrors_sound (audit : PriorArtAudit) {prev : PriorArtRecord}
    (hprev : prev ∈ audit.previousRecords) {err : PriorArtError}
    (herr : err ∈ Arda.Source.monotonicErrors audit.records prev) :
    PriorArtRefusal audit err := by
  unfold Arda.Source.monotonicErrors at herr
  dsimp only at herr
  split at herr
  · next hemp =>
    rw [List.mem_singleton.mp herr]
    refine .missingPreviousSource hprev fun hmem => ?_
    obtain ⟨curr, hcurr, heq⟩ := List.mem_map.mp hmem
    have hcm : curr ∈ audit.records.filter fun c => c.sourceId == prev.sourceId :=
      List.mem_filter.mpr ⟨hcurr, beq_iff_eq.mpr heq⟩
    rw [List.isEmpty_iff.mp hemp] at hcm
    cases hcm
  · obtain ⟨curr, hcm, hcErr⟩ := List.mem_flatMap.mp herr
    obtain ⟨hcurr, heq⟩ := List.mem_filter.mp hcm
    have heq' := beq_iff_eq.mp heq
    simp only [List.mem_append] at hcErr
    rcases hcErr with (hpin | hrank) | hprov
    · split at hpin
      · cases hpin
      · next hne =>
        rw [List.mem_singleton.mp hpin]
        exact .revisionPinChanged hprev hcurr heq' (fun h => hne (beq_iff_eq.mpr h))
    · split at hrank
      · next hlt =>
        rw [List.mem_singleton.mp hrank]
        rw [source_priorArtRank_eq, source_priorArtRank_eq] at hlt
        exact .priorArtDowngrade hprev hcurr heq' hlt
      · cases hrank
    · split at hprov
      · next hcond =>
        rw [List.mem_singleton.mp hprov]
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hcond
        exact .provenanceChanged hprev hcurr heq' hcond.1 hcond.2
      · cases hprov

theorem citationErrors_eq_nil_iff (records : List PriorArtRecord) (cit : PriorArtCitation) :
    Arda.Source.citationErrors records cit = [] ↔
      cit.sourceId ∈ records.map (·.sourceId) ∧
      ∀ r ∈ records, r.sourceId = cit.sourceId →
        (∀ pin, cit.pinnedRevisionPin = some pin → r.revisionPin = pin) ∧
        (∀ h, cit.pinnedSha256 = some h → IsSha256Hex h ∧ r.provenanceSha256 = some h) ∧
        (cit.requiresReadVerified = true → r.state = .readVerified) := by
  unfold Arda.Source.citationErrors
  let matched := records.filter fun r => r.sourceId == cit.sourceId
  change (if matched.isEmpty then [PriorArtError.unknownPriorArtReference cit.sourceId]
    else matched.flatMap _) = [] ↔ _
  constructor
  · intro h
    cases hm : matched with
    | nil => simp [hm] at h
    | cons r0 rest =>
      simp only [hm, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, flatMap_eq_nil_iff] at h
      have hr0 : r0 ∈ matched := hm ▸ List.mem_cons_self
      obtain ⟨hr0Mem, hr0Eq⟩ := List.mem_filter.mp hr0
      refine ⟨List.mem_map.mpr ⟨r0, hr0Mem, beq_iff_eq.mp hr0Eq⟩, fun r hr heq => ?_⟩
      have hrm : r ∈ r0 :: rest := hm ▸ List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr heq⟩
      have hre := h r hrm
      simp only [List.append_eq_nil_iff] at hre
      obtain ⟨⟨hpin, hsha⟩, hrv⟩ := hre
      refine ⟨?_, ?_, ?_⟩
      · intro pin hp
        rw [hp] at hpin
        by_cases hpe : r.revisionPin == pin
        · exact beq_iff_eq.mp hpe
        · simp [hpe] at hpin
      · intro s hs
        rw [hs] at hsha
        by_cases hok : (isSha256Hex s && r.provenanceSha256 == some s) = true
        · simp only [Bool.and_eq_true, isSha256Hex_eq_true_iff, beq_iff_eq] at hok
          exact hok
        · simp [hok] at hsha
      · intro hreq
        by_cases hne : r.state != .readVerified
        · simp [hreq, hne] at hrv
        · simpa [bne_iff_ne] using hne
  · rintro ⟨hmem, hall⟩
    obtain ⟨r0, hr0Mem, hr0Eq⟩ := List.mem_map.mp hmem
    have hr0m : r0 ∈ matched := List.mem_filter.mpr ⟨hr0Mem, beq_iff_eq.mpr hr0Eq⟩
    have hne : matched.isEmpty = false := by
      cases hm : matched with
      | nil => rw [hm] at hr0m; cases hr0m
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, flatMap_eq_nil_iff]
    intro r hr
    obtain ⟨hrMem, hrEq⟩ := List.mem_filter.mp hr
    obtain ⟨hpin, hsha, hrv⟩ := hall r hrMem (beq_iff_eq.mp hrEq)
    simp only [List.append_eq_nil_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases hp : cit.pinnedRevisionPin with
      | none => rfl
      | some pin => simp [hpin pin hp]
    · cases hs : cit.pinnedSha256 with
      | none => rfl
      | some s =>
        obtain ⟨hhex, hmatch⟩ := hsha s hs
        simp [(isSha256Hex_eq_true_iff s).mpr hhex, hmatch]
    · cases hreq : cit.requiresReadVerified with
      | false => simp
      | true => simp [hrv hreq]

theorem citationErrors_sound (audit : PriorArtAudit) {cit : PriorArtCitation}
    (hcit : cit ∈ audit.citations) {err : PriorArtError}
    (herr : err ∈ Arda.Source.citationErrors audit.records cit) :
    PriorArtRefusal audit err := by
  unfold Arda.Source.citationErrors at herr
  dsimp only at herr
  split at herr
  · next hemp =>
    rw [List.mem_singleton.mp herr]
    refine .unknownPriorArtReference hcit fun hmem => ?_
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
    have hrm : r ∈ audit.records.filter fun c => c.sourceId == cit.sourceId :=
      List.mem_filter.mpr ⟨hr, beq_iff_eq.mpr heq⟩
    rw [List.isEmpty_iff.mp hemp] at hrm
    cases hrm
  · obtain ⟨r, hrm, hrErr⟩ := List.mem_flatMap.mp herr
    obtain ⟨hrMem, heq⟩ := List.mem_filter.mp hrm
    have heq' := beq_iff_eq.mp heq
    simp only [List.mem_append] at hrErr
    rcases hrErr with (hpin | hsha) | hrv
    · cases hp : cit.pinnedRevisionPin with
      | none => simp [hp] at hpin
      | some pin =>
        simp only [hp] at hpin
        split at hpin
        · cases hpin
        · next hne =>
          rw [List.mem_singleton.mp hpin]
          exact .citationRevisionMismatch hcit hrMem heq' hp (fun h => hne (beq_iff_eq.mpr h))
    · cases hs : cit.pinnedSha256 with
      | none => simp [hs] at hsha
      | some s =>
        simp only [hs] at hsha
        split at hsha
        · cases hsha
        · next hbad =>
          rw [List.mem_singleton.mp hsha]
          have hnot : ¬ (IsSha256Hex s ∧ r.provenanceSha256 = some s) := by
            rintro ⟨h1, h2⟩
            exact hbad (by simp [(isSha256Hex_eq_true_iff s).mpr h1, h2])
          exact .citationSha256Mismatch hcit hrMem heq' hs (Classical.not_and_iff_not_or_not.mp hnot)
    · split at hrv
      · next hcond =>
        rw [List.mem_singleton.mp hrv]
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        exact .citationRequiresReadVerified hcit hrMem heq' hcond.1 hcond.2
      · cases hrv

theorem validatePriorArt_meets : validatePriorArtRecord.Meets Arda.Source.validatePriorArt := by
  refine ⟨(fun _ h => nomatch h), fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro audit
    unfold Arda.Source.validatePriorArt ValidPriorArtAudit
    rw [verdictOfErrors_eq_admitted_iff]
    simp only [List.append_eq_nil_iff, count_dup_filterMap_eq_nil_iff, flatMap_eq_nil_iff,
      recordErrors_eq_nil_iff, citationErrors_eq_nil_iff]
    have hscope : (if hasNonWhitespace audit.searchScope = true then [] else [PriorArtError.blankSearchScope]) = [] ↔
        HasNonWhitespace audit.searchScope := by
      rw [← hasNonWhitespace_eq_true_iff]; cases hasNonWhitespace audit.searchScope <;> simp
    have hzero : (if audit.requiresZeroUnreadPredating = true then
        audit.records.filterMap fun r =>
          if (r.predatesClaim && r.state != PriorArtState.readVerified) = true then
            some (PriorArtError.unreadPredatingSource r.sourceId) else none
        else []) = [] ↔
        (audit.requiresZeroUnreadPredating = true →
          ∀ r ∈ audit.records, r.predatesClaim = true → r.state = .readVerified) := by
      cases audit.requiresZeroUnreadPredating with
      | false => simp
      | true =>
        simp only [↓reduceIte, filterMap_eq_nil_iff, true_implies]
        constructor
        · intro h r hr hpred
          have hnone := h r hr
          by_cases hne : r.state != .readVerified
          · simp [hpred, hne] at hnone
          · simpa [bne_iff_ne] using hne
        · intro h r hr
          by_cases hpred : r.predatesClaim = true
          · simp [hpred, h r hr hpred]
          · simp [Bool.eq_false_iff.mpr hpred]
    rw [hscope, hzero]
    constructor
    · rintro ⟨⟨⟨⟨⟨hs, hnd⟩, hrec⟩, hmono⟩, hcit⟩, hz⟩
      refine ⟨hs, fun r hr => (hrec r hr).1, hnd, fun r hr => (hrec r hr).2.1,
        fun r hr => (hrec r hr).2.2.1, fun r hr => (hrec r hr).2.2.2,
        fun prev hp' => (monotonicErrors_eq_nil_iff hnd prev).mp (hmono prev hp'), hcit, hz⟩
    · rintro ⟨hs, hsid, hnd, hpin, hrv, hnonrv, hmono, hcit, hz⟩
      refine ⟨⟨⟨⟨⟨hs, hnd⟩, fun r hr => ⟨hsid r hr, hpin r hr, hrv r hr, hnonrv r hr⟩⟩,
        fun prev hp' => (monotonicErrors_eq_nil_iff hnd prev).mpr (hmono prev hp')⟩, hcit⟩, hz⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro audit primary extras hres
    unfold Arda.Source.validatePriorArt at hres
    obtain ⟨hpm, hem⟩ := verdictOfErrors_refused_mem hres
    have hsound : ∀ err, err ∈
        ((if hasNonWhitespace audit.searchScope then [] else [PriorArtError.blankSearchScope]) ++
         ((audit.records.map (·.sourceId)).filterMap fun sid =>
           if (audit.records.map (·.sourceId)).count sid ≥ 2 then some (.duplicateSourceId sid) else none) ++
         (audit.records.flatMap Arda.Source.recordErrors) ++
         (audit.previousRecords.flatMap (Arda.Source.monotonicErrors audit.records)) ++
         (audit.citations.flatMap (Arda.Source.citationErrors audit.records)) ++
         (if audit.requiresZeroUnreadPredating then
           audit.records.filterMap fun r =>
             if r.predatesClaim && r.state != .readVerified then some (.unreadPredatingSource r.sourceId) else none
          else [])) →
        PriorArtRefusal audit err := by
      intro err herr
      simp only [List.mem_append] at herr
      rcases herr with ((((hs | hdup) | hrec) | hmono) | hcit) | hz
      · split at hs
        · cases hs
        · next hnf =>
          rw [List.mem_singleton.mp hs]
          exact .blankSearchScope (fun h => hnf ((hasNonWhitespace_eq_true_iff _).mpr h))
      · obtain ⟨sid, _, hopt⟩ := List.mem_filterMap.mp hdup
        split at hopt
        · next hge =>
          cases hopt; exact .duplicateSourceId hge
        · cases hopt
      · obtain ⟨r, hr, hre⟩ := List.mem_flatMap.mp hrec
        exact recordErrors_sound audit hr hre
      · obtain ⟨prev, hp', hme⟩ := List.mem_flatMap.mp hmono
        exact monotonicErrors_sound audit hp' hme
      · obtain ⟨cit, hc', hce⟩ := List.mem_flatMap.mp hcit
        exact citationErrors_sound audit hc' hce
      · split at hz
        · next hreq =>
          obtain ⟨r, hr, hopt⟩ := List.mem_filterMap.mp hz
          split at hopt
          · next hcond =>
            cases hopt
            simp only [Bool.and_eq_true, bne_iff_ne] at hcond
            exact .unreadPredatingSource hreq hr hcond.1 hcond.2
          · cases hopt
        · cases hz
    exact ⟨hsound primary hpm, fun r hr => hsound r (hem r hr)⟩
  exact nomatch hp

theorem validatePriorArt_fulfilled : validatePriorArtRecord.Fulfilled Arda.Source.validatePriorArt :=
  fun _ => validatePriorArt_meets.2

theorem validatePriorArt_refines :
    Refines validatePriorArtRecord id (fun f => f = Arda.Source.validatePriorArt) := by
  intro f hf; subst hf; exact validatePriorArt_fulfilled

end PriorArtRefinement

section CampaignOutcomeRefinement

theorem campaign_isTargetSlugChar_iff (c : Char) :
    Arda.Campaign.isTargetSlugChar c = true ↔ IsTargetSlugChar c := by
  unfold Arda.Campaign.isTargetSlugChar IsTargetSlugChar
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc]

theorem campaign_endsWithDotGitCI_iff (seg : List Char) :
    Arda.Campaign.endsWithDotGitCI seg = true ↔ EndsWithDotGitCI seg := by
  unfold Arda.Campaign.endsWithDotGitCI EndsWithDotGitCI
  cases (seg.map Char.toLower).reverse with
  | nil => simp
  | cons c1 r1 =>
    cases r1 with
    | nil => simp
    | cons c2 r2 =>
      cases r2 with
      | nil => simp
      | cons c3 r3 =>
        cases r3 with
        | nil => simp
        | cons c4 r4 =>
          simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem campaign_isTargetSlugSegment_iff (seg : List Char) :
    Arda.Campaign.isTargetSlugSegment seg = true ↔ ValidTargetSegment seg := by
  unfold Arda.Campaign.isTargetSlugSegment ValidTargetSegment
  cases seg with
  | nil => simp
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true, campaign_isTargetSlugChar_iff,
      List.cons_ne_nil, not_false_eq_true, true_and]
    have hgit : Arda.Campaign.endsWithDotGitCI (c :: cs) = false ↔ ¬ EndsWithDotGitCI (c :: cs) := by
      rw [← campaign_endsWithDotGitCI_iff]
      cases Arda.Campaign.endsWithDotGitCI (c :: cs) <;> simp
    rw [hgit]
    simp only [and_assoc]

theorem campaign_isCanonicalTarget_iff (s : String) :
    Arda.Campaign.isCanonicalTarget s = true ↔ ValidCanonicalTarget s := by
  unfold Arda.Campaign.isCanonicalTarget ValidCanonicalTarget
  rw [splitSlash_eq]
  cases Records.splitSlash s.toList with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => exact campaign_isTargetSlugSegment_iff a
    | cons b rest' =>
      cases rest' with
      | nil => simp [Bool.and_eq_true, campaign_isTargetSlugSegment_iff]
      | cons _ _ => simp

theorem campaign_isArdaTarget_iff (s : String) :
    Arda.Campaign.isArdaTarget s = true ↔ IsArdaTarget s := by
  unfold Arda.Campaign.isArdaTarget IsArdaTarget
  simp only [Bool.or_eq_true, beq_iff_eq]

theorem campaign_requiredMinReferees_eq (o : OutcomeKind) :
    Arda.Campaign.requiredMinReferees o = Records.requiredMinReferees o := by
  cases o <;> rfl

theorem campaign_isForbiddenStatus_iff (o : OutcomeKind) (s : EpistemicStatus) :
    Arda.Campaign.isForbiddenStatus o s = true ↔ ForbiddenStatusFor o s := by
  cases o <;> simp [Arda.Campaign.isForbiddenStatus, ForbiddenStatusFor, Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem campaign_isQualifyingStatus_iff (o : OutcomeKind) (s : EpistemicStatus) :
    Arda.Campaign.isQualifyingStatus o s = true ↔ QualifyingStatusFor o s := by
  cases o <;> simp [Arda.Campaign.isQualifyingStatus, QualifyingStatusFor, Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem campaign_acceptedFinalPacketReviews_eq (p : CampaignOutcomeProposal) :
    Arda.Campaign.acceptedFinalPacketReviews p = Records.acceptedFinalPacketReviews p := rfl

theorem campaign_isValidDiscoveryConfirmation_iff (p : CampaignOutcomeProposal) :
    Arda.Campaign.isValidDiscoveryConfirmation p = true ↔ ValidDiscoveryConfirmation p := by
  unfold Arda.Campaign.isValidDiscoveryConfirmation ValidDiscoveryConfirmation
  cases p.confirmation.confirmationMode with
  | empiricalHoldout => simp [beq_iff_eq]
  | deductiveProof => simp [Bool.and_eq_true]
  | dual => simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem governanceErrors_eq_nil_iff (p : CampaignOutcomeProposal) :
    Arda.Campaign.governanceErrors p = [] ↔
      ValidCanonicalTarget p.governance.targetProject ∧
      ¬ IsArdaTarget p.governance.targetProject ∧
      p.governance.campaignState = .active ∧
      p.governance.integrityViolationDetected = false ∧
      (∀ a ∈ p.governance.actors, HasNonWhitespace a.actorId) ∧
      (∃ a ∈ p.governance.actors, a.role = .authOrResolver) ∧
      (∃ a ∈ p.governance.actors, a.role = .investigator) ∧
      (∀ a₁ ∈ p.governance.actors, ∀ a₂ ∈ p.governance.actors,
        a₁.actorId = a₂.actorId → a₁.role = a₂.role) ∧
      HasNonWhitespace p.governance.finalPacketId ∧
      (∀ r ∈ p.governance.reviews, HasNonWhitespace r.packetId ∧ HasNonWhitespace r.refereeId) ∧
      (∀ r ∈ p.governance.reviews, ⟨r.refereeId, .blindReferee⟩ ∈ p.governance.actors) ∧
      (p.governance.reviews.map fun r => (r.packetId, r.refereeId)).Nodup ∧
      (∀ r ∈ p.governance.reviews, r.verdict ≠ .disqualifyingRejection) ∧
      (∀ r ∈ p.governance.reviews,
        (r.verdict = .repairableDefect →
          r.openDefectIds ≠ [] ∧ ∀ d ∈ r.openDefectIds, HasNonWhitespace d) ∧
        (r.verdict ≠ .repairableDefect → r.openDefectIds = [])) ∧
      (∀ r ∈ p.governance.reviews, r.packetId = p.governance.finalPacketId → r.verdict = .accepted) ∧
      (∀ r ∈ p.governance.reviews, ∀ d ∈ r.openDefectIds, d ∈ p.governance.resolvedDefectIds) ∧
      (Records.acceptedFinalPacketReviews p).length ≥ Records.requiredMinReferees p.claim.proposedOutcome := by
  unfold Arda.Campaign.governanceErrors
  simp only [List.append_eq_nil_iff, count_dup_filterMap_eq_nil_iff]
  simp only [filterMap_eq_nil_iff, flatMap_eq_nil_iff, List.append_eq_nil_iff,
    campaign_acceptedFinalPacketReviews_eq, campaign_requiredMinReferees_eq]
  have htnb : (if hasNonWhitespace p.governance.targetProject = true then
        if Arda.Campaign.isCanonicalTarget p.governance.targetProject = true then []
        else [OutcomeGovernanceError.invalidTargetProject]
      else [OutcomeGovernanceError.blankTargetProject]) = [] ↔
      ValidCanonicalTarget p.governance.targetProject := by
    constructor
    · intro h
      by_cases hnb : hasNonWhitespace p.governance.targetProject = true
      · simp only [hnb, ↓reduceIte] at h
        by_cases hc : Arda.Campaign.isCanonicalTarget p.governance.targetProject = true
        · exact (campaign_isCanonicalTarget_iff _).mp hc
        · simp [hc] at h
      · simp [hnb] at h
    · intro hv
      have hnb : hasNonWhitespace p.governance.targetProject = true :=
        (hasNonWhitespace_eq_true_iff _).mpr (hasNonWhitespace_of_validCanonicalTarget hv)
      have hc : Arda.Campaign.isCanonicalTarget p.governance.targetProject = true :=
        (campaign_isCanonicalTarget_iff _).mpr hv
      simp [hnb, hc]
  have htself : (if Arda.Campaign.isArdaTarget p.governance.targetProject = true then [OutcomeGovernanceError.targetSelfImprovement] else []) = [] ↔
      ¬ IsArdaTarget p.governance.targetProject := by
    rw [← campaign_isArdaTarget_iff]; cases Arda.Campaign.isArdaTarget p.governance.targetProject <;> simp
  have hact : (if (p.governance.campaignState == CampaignState.active) = true then [] else [OutcomeGovernanceError.campaignNotActive p.governance.campaignState]) = [] ↔
      p.governance.campaignState = .active := by
    cases p.governance.campaignState <;> simp
  have hint : (if p.governance.integrityViolationDetected = true then [OutcomeGovernanceError.integrityViolationPresent] else []) = [] ↔
      p.governance.integrityViolationDetected = false := by
    cases p.governance.integrityViolationDetected <;> simp
  have hanb : (∀ a ∈ p.governance.actors,
      (if hasNonWhitespace a.actorId = true then none else some OutcomeGovernanceError.blankActorId) = none) ↔
      ∀ a ∈ p.governance.actors, HasNonWhitespace a.actorId := by
    refine forall₂_congr fun a _ => ?_
    rw [← hasNonWhitespace_eq_true_iff]; cases hasNonWhitespace a.actorId <;> simp
  have hauth : (if (p.governance.actors.any fun x => x.role == ActorRole.authOrResolver) = true then []
      else [OutcomeGovernanceError.missingRequiredActorRole .authOrResolver]) = [] ↔
      ∃ a ∈ p.governance.actors, a.role = .authOrResolver := by
    by_cases h : (p.governance.actors.any fun x => x.role == ActorRole.authOrResolver) = true
    · simp only [h, ↓reduceIte, true_iff]
      obtain ⟨a, hm, hr⟩ := List.any_eq_true.mp h
      exact ⟨a, hm, beq_iff_eq.mp hr⟩
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨a, hm, hr⟩
      exact h (List.any_eq_true.mpr ⟨a, hm, beq_iff_eq.mpr hr⟩)
  have hinv : (if (p.governance.actors.any fun x => x.role == ActorRole.investigator) = true then []
      else [OutcomeGovernanceError.missingRequiredActorRole .investigator]) = [] ↔
      ∃ a ∈ p.governance.actors, a.role = .investigator := by
    by_cases h : (p.governance.actors.any fun x => x.role == ActorRole.investigator) = true
    · simp only [h, ↓reduceIte, true_iff]
      obtain ⟨a, hm, hr⟩ := List.any_eq_true.mp h
      exact ⟨a, hm, beq_iff_eq.mp hr⟩
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨a, hm, hr⟩
      exact h (List.any_eq_true.mpr ⟨a, hm, beq_iff_eq.mpr hr⟩)
  have hdisj : (∀ a₁ ∈ p.governance.actors, ∀ a₂ ∈ p.governance.actors,
      (if (a₁.actorId == a₂.actorId && a₁.role != a₂.role) = true then
        some (OutcomeGovernanceError.roleOverlap a₁.actorId) else none) = none) ↔
      ∀ a₁ ∈ p.governance.actors, ∀ a₂ ∈ p.governance.actors, a₁.actorId = a₂.actorId → a₁.role = a₂.role := by
    refine forall₂_congr fun a₁ _ => forall₂_congr fun a₂ _ => ?_
    by_cases hid : a₁.actorId = a₂.actorId
    · by_cases hr : a₁.role = a₂.role
      · simp [hid, hr]
      · simp [hid, hr]
    · simp [hid]
  have hfp : (if hasNonWhitespace p.governance.finalPacketId = true then [] else [OutcomeGovernanceError.blankFinalPacketId]) = [] ↔
      HasNonWhitespace p.governance.finalPacketId := by
    rw [← hasNonWhitespace_eq_true_iff]; cases hasNonWhitespace p.governance.finalPacketId <;> simp
  have hmin : (if (Records.acceptedFinalPacketReviews p).length < Records.requiredMinReferees p.claim.proposedOutcome then
      [OutcomeGovernanceError.insufficientAcceptedReferees
        (Records.requiredMinReferees p.claim.proposedOutcome) (Records.acceptedFinalPacketReviews p).length] else []) = [] ↔
      (Records.acceptedFinalPacketReviews p).length ≥ Records.requiredMinReferees p.claim.proposedOutcome := by
    by_cases h : (Records.acceptedFinalPacketReviews p).length < Records.requiredMinReferees p.claim.proposedOutcome
    · simp [h]
    · simp [h]; omega
  rw [htnb, htself, hact, hint, hanb, hauth, hinv, hdisj, hfp, hmin]
  have hrev : (∀ r ∈ p.governance.reviews,
      (((((if (hasNonWhitespace r.packetId && hasNonWhitespace r.refereeId) = true then [] else [OutcomeGovernanceError.blankReviewField]) = [] ∧
        (if p.governance.actors.contains ⟨r.refereeId, ActorRole.blindReferee⟩ = true then [] else [OutcomeGovernanceError.unassignedReferee r.refereeId]) = []) ∧
        (if (r.verdict == VerdictKind.disqualifyingRejection) = true then [OutcomeGovernanceError.disqualifyingVerdictPresent r.packetId r.refereeId] else []) = []) ∧
        (if (r.verdict == VerdictKind.repairableDefect) = true then
          if (r.openDefectIds.isEmpty || !r.openDefectIds.all hasNonWhitespace) = true then
            [OutcomeGovernanceError.invalidRepairableDefects r.packetId r.refereeId] else []
         else if (!r.openDefectIds.isEmpty) = true then
            [OutcomeGovernanceError.invalidRepairableDefects r.packetId r.refereeId] else []) = []) ∧
        (if (r.packetId == p.governance.finalPacketId && r.verdict == VerdictKind.repairableDefect) = true then
          [OutcomeGovernanceError.unsettledRepairableDefect r.packetId r.refereeId] else []) = []) ∧
        (∀ d ∈ r.openDefectIds, (if p.governance.resolvedDefectIds.contains d = true then none else some (OutcomeGovernanceError.unresolvedPriorDefect d)) = none)) ↔
      (∀ r ∈ p.governance.reviews, HasNonWhitespace r.packetId ∧ HasNonWhitespace r.refereeId) ∧
      (∀ r ∈ p.governance.reviews, ⟨r.refereeId, .blindReferee⟩ ∈ p.governance.actors) ∧
      (∀ r ∈ p.governance.reviews, r.verdict ≠ .disqualifyingRejection) ∧
      (∀ r ∈ p.governance.reviews,
        (r.verdict = .repairableDefect → r.openDefectIds ≠ [] ∧ ∀ d ∈ r.openDefectIds, HasNonWhitespace d) ∧
        (r.verdict ≠ .repairableDefect → r.openDefectIds = [])) ∧
      (∀ r ∈ p.governance.reviews, r.packetId = p.governance.finalPacketId → r.verdict = .accepted) ∧
      (∀ r ∈ p.governance.reviews, ∀ d ∈ r.openDefectIds, d ∈ p.governance.resolvedDefectIds) := by
    have hsingle : ∀ r : BlindReviewRecord,
        (((((if (hasNonWhitespace r.packetId && hasNonWhitespace r.refereeId) = true then [] else [OutcomeGovernanceError.blankReviewField]) = [] ∧
          (if p.governance.actors.contains ⟨r.refereeId, ActorRole.blindReferee⟩ = true then [] else [OutcomeGovernanceError.unassignedReferee r.refereeId]) = []) ∧
          (if (r.verdict == VerdictKind.disqualifyingRejection) = true then [OutcomeGovernanceError.disqualifyingVerdictPresent r.packetId r.refereeId] else []) = []) ∧
          (if (r.verdict == VerdictKind.repairableDefect) = true then
            if (r.openDefectIds.isEmpty || !r.openDefectIds.all hasNonWhitespace) = true then
              [OutcomeGovernanceError.invalidRepairableDefects r.packetId r.refereeId] else []
           else if (!r.openDefectIds.isEmpty) = true then
              [OutcomeGovernanceError.invalidRepairableDefects r.packetId r.refereeId] else []) = []) ∧
          (if (r.packetId == p.governance.finalPacketId && r.verdict == VerdictKind.repairableDefect) = true then
            [OutcomeGovernanceError.unsettledRepairableDefect r.packetId r.refereeId] else []) = []) ∧
          (∀ d ∈ r.openDefectIds, (if p.governance.resolvedDefectIds.contains d = true then none else some (OutcomeGovernanceError.unresolvedPriorDefect d)) = none) ↔
        ((HasNonWhitespace r.packetId ∧ HasNonWhitespace r.refereeId) ∧
          ⟨r.refereeId, .blindReferee⟩ ∈ p.governance.actors ∧
          r.verdict ≠ .disqualifyingRejection ∧
          ((r.verdict = .repairableDefect → r.openDefectIds ≠ [] ∧ ∀ d ∈ r.openDefectIds, HasNonWhitespace d) ∧
            (r.verdict ≠ .repairableDefect → r.openDefectIds = [])) ∧
          (r.packetId = p.governance.finalPacketId → r.verdict = .accepted) ∧
          (∀ d ∈ r.openDefectIds, d ∈ p.governance.resolvedDefectIds)) := by
      intro r
      have hnb' : (if (hasNonWhitespace r.packetId && hasNonWhitespace r.refereeId) = true then [] else [OutcomeGovernanceError.blankReviewField]) = [] ↔
          HasNonWhitespace r.packetId ∧ HasNonWhitespace r.refereeId := by
        rw [← hasNonWhitespace_eq_true_iff, ← hasNonWhitespace_eq_true_iff]
        cases hasNonWhitespace r.packetId <;> cases hasNonWhitespace r.refereeId <;> simp
      have hasgn' : (if p.governance.actors.contains ⟨r.refereeId, ActorRole.blindReferee⟩ = true then [] else [OutcomeGovernanceError.unassignedReferee r.refereeId]) = [] ↔
          ⟨r.refereeId, .blindReferee⟩ ∈ p.governance.actors := by
        by_cases h : ⟨r.refereeId, .blindReferee⟩ ∈ p.governance.actors <;> simp [h]
      have hres' : (∀ d ∈ r.openDefectIds, (if p.governance.resolvedDefectIds.contains d = true then none else some (OutcomeGovernanceError.unresolvedPriorDefect d)) = none) ↔
          ∀ d ∈ r.openDefectIds, d ∈ p.governance.resolvedDefectIds := by
        refine forall₂_congr fun d _ => ?_
        by_cases h : d ∈ p.governance.resolvedDefectIds <;> simp [h]
      rw [hnb', hasgn', hres']
      cases hv : r.verdict with
      | accepted =>
        cases hdefs : r.openDefectIds <;> simp [and_assoc]
      | disqualifyingRejection =>
        simp
      | repairableDefect =>
        cases hds : r.openDefectIds with
        | nil => simp
        | cons d ds =>
          by_cases hfpEq : r.packetId = p.governance.finalPacketId
          · simp [hfpEq]
          · simp [hfpEq, and_assoc]
            simp [hasNonWhitespace_eq_true_iff]
    constructor
    · intro h
      refine ⟨fun r hr => ((hsingle r).mp (h r hr)).1,
        fun r hr => ((hsingle r).mp (h r hr)).2.1,
        fun r hr => ((hsingle r).mp (h r hr)).2.2.1,
        fun r hr => ((hsingle r).mp (h r hr)).2.2.2.1,
        fun r hr => ((hsingle r).mp (h r hr)).2.2.2.2.1,
        fun r hr => ((hsingle r).mp (h r hr)).2.2.2.2.2⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩ r hr
      exact (hsingle r).mpr ⟨h1 r hr, h2 r hr, h3 r hr, h4 r hr, h5 r hr, h6 r hr⟩
  rw [hrev]
  simp only [and_assoc]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, q, r⟩
    exact ⟨a, b, c, d, e, f, g, h, i, k, l, j, m, n, o, q, r⟩
  · rintro ⟨a, b, c, d, e, f, g, h, i, k, l, j, m, n, o, q, r⟩
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, q, r⟩

theorem governanceErrors_sound (p : CampaignOutcomeProposal) {err : OutcomeGovernanceError}
    (herr : err ∈ Arda.Campaign.governanceErrors p) :
    OutcomeRefusal p (.governance err) := by
  unfold Arda.Campaign.governanceErrors at herr
  simp only [List.mem_append] at herr
  rcases herr with ((((((ht | hs) | ha) | hfp) | hdup) | hrev) | hmin)
  · rcases ht with h1 | h2
    · split at h1
      · split at h1
        · cases h1
        · next hnc =>
          rw [List.mem_singleton.mp h1]
          exact .invalidTargetProject (fun h => hnc ((campaign_isCanonicalTarget_iff _).mpr h))
      · next hnf =>
        rw [List.mem_singleton.mp h1]
        exact .blankTargetProject (fun h => hnf ((hasNonWhitespace_eq_true_iff _).mpr h))
    · split at h2
      · next ht' =>
        rw [List.mem_singleton.mp h2]
        exact .targetSelfImprovement ((campaign_isArdaTarget_iff _).mp ht')
      · cases h2
  · rcases hs with h1 | h2
    · split at h1
      · cases h1
      · next hne =>
        rw [List.mem_singleton.mp h1]
        exact .campaignNotActive (fun h => hne (beq_iff_eq.mpr h))
    · split at h2
      · next hi =>
        rw [List.mem_singleton.mp h2]
        exact .integrityViolationPresent hi
      · cases h2
  · rcases ha with ((h1 | h2) | h3) | h4
    · obtain ⟨a, hm, hopt⟩ := List.mem_filterMap.mp h1
      split at hopt
      · cases hopt
      · next hnf =>
        cases hopt
        exact .blankActorId hm (fun h => hnf ((hasNonWhitespace_eq_true_iff _).mpr h))
    · split at h2
      · cases h2
      · next hnf =>
        rw [List.mem_singleton.mp h2]
        refine .missingRequiredActorRole (.inl rfl) fun a hm hr =>
          hnf (List.any_eq_true.mpr ⟨a, hm, beq_iff_eq.mpr hr⟩)
    · split at h3
      · cases h3
      · next hnf =>
        rw [List.mem_singleton.mp h3]
        refine .missingRequiredActorRole (.inr rfl) fun a hm hr =>
          hnf (List.any_eq_true.mpr ⟨a, hm, beq_iff_eq.mpr hr⟩)
    · obtain ⟨a₁, hm1, hsub⟩ := List.mem_flatMap.mp h4
      obtain ⟨a₂, hm2, hopt⟩ := List.mem_filterMap.mp hsub
      split at hopt
      · next hcond =>
        cases hopt
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        exact .roleOverlap hm1 hm2 hcond.1 hcond.2
      · cases hopt
  · split at hfp
    · cases hfp
    · next hnf =>
      rw [List.mem_singleton.mp hfp]
      exact .blankFinalPacketId (fun h => hnf ((hasNonWhitespace_eq_true_iff _).mpr h))
  · obtain ⟨k, _, hopt⟩ := List.mem_filterMap.mp hdup
    split at hopt
    · next hge =>
      cases hopt
      exact .duplicateRefereeOnPacket hge
    · cases hopt
  · obtain ⟨r, hm, hre⟩ := List.mem_flatMap.mp hrev
    simp only [List.mem_append] at hre
    rcases hre with ((((h1 | h2) | h3) | h4) | h5) | h6
    · split at h1
      · cases h1
      · next hnf =>
        rw [List.mem_singleton.mp h1]
        have hnot : ¬ (HasNonWhitespace r.packetId ∧ HasNonWhitespace r.refereeId) := by
          rintro ⟨ha, hb⟩
          exact hnf (by simp [(hasNonWhitespace_eq_true_iff _).mpr ha, (hasNonWhitespace_eq_true_iff _).mpr hb])
        exact .blankReviewField hm (Classical.not_and_iff_not_or_not.mp hnot)
    · split at h2
      · cases h2
      · next hnf =>
        rw [List.mem_singleton.mp h2]
        exact .unassignedReferee hm (fun h => hnf (List.contains_iff_mem.mpr h))
    · split at h3
      · next hd =>
        rw [List.mem_singleton.mp h3]
        exact .disqualifyingVerdictPresent hm (beq_iff_eq.mp hd)
      · cases h3
    · split at h4
      · next hrp =>
        have hvr := beq_iff_eq.mp hrp
        split at h4
        · next hbad =>
          rw [List.mem_singleton.mp h4]
          rcases Bool.or_eq_true_iff.mp hbad with hemp | hall
          · exact .invalidRepairableDefects hm (.inl ⟨hvr, .inl (List.isEmpty_iff.mp hemp)⟩)
          · have hnot : ¬ ∀ d ∈ r.openDefectIds, HasNonWhitespace d := by
              intro h
              have ht : r.openDefectIds.all hasNonWhitespace = true :=
                List.all_eq_true.mpr fun d hd => (hasNonWhitespace_eq_true_iff d).mpr (h d hd)
              rw [ht] at hall; cases hall
            obtain ⟨d, hd⟩ := Classical.not_forall.mp hnot
            obtain ⟨hdm, hnb⟩ := Classical.not_imp.mp hd
            exact .invalidRepairableDefects hm (.inl ⟨hvr, .inr ⟨d, hdm, hnb⟩⟩)
        · cases h4
      · next hnr =>
        have hne : r.verdict ≠ .repairableDefect := fun h => hnr (beq_iff_eq.mpr h)
        split at h4
        · next hneNil =>
          rw [List.mem_singleton.mp h4]
          have hnn : r.openDefectIds ≠ [] := fun he => by simp [he] at hneNil
          exact .invalidRepairableDefects hm (.inr ⟨hne, hnn⟩)
        · cases h4
    · split at h5
      · next hcond =>
        rw [List.mem_singleton.mp h5]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        exact .unsettledRepairableDefect hm hcond.1 hcond.2
      · cases h5
    · obtain ⟨d, hdm, hopt⟩ := List.mem_filterMap.mp h6
      split at hopt
      · cases hopt
      · next hnf =>
        cases hopt
        exact .unresolvedPriorDefect hm hdm (fun h => hnf (List.contains_iff_mem.mpr h))
  · split at hmin
    · next hlt =>
      rw [List.mem_singleton.mp hmin]
      rw [campaign_acceptedFinalPacketReviews_eq, campaign_requiredMinReferees_eq] at hlt ⊢
      exact .insufficientAcceptedReferees hlt
    · cases hmin

theorem claimErrors_eq_nil_iff (p : CampaignOutcomeProposal) :
    Arda.Campaign.claimErrors p = [] ↔
      p.claim.epistemicStatuses ≠ [] ∧
      (∀ s ∈ p.claim.epistemicStatuses, ¬ ForbiddenStatusFor p.claim.proposedOutcome s) ∧
      (∃ s ∈ p.claim.epistemicStatuses, QualifyingStatusFor p.claim.proposedOutcome s) ∧
      (∀ h ∈ p.grounding.siblingDiagnoses,
        (h.status = .falsified ∨ h.status = .unresolved) →
          HasNonWhitespace h.hypothesisId ∧
          h.bundledInHandoff = true ∧
          ∃ diag, h.causalDiagnosis = some diag ∧ HasNonWhitespace diag) ∧
      HasNonWhitespace p.claim.reproductionSpec ∧
      (p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
        p.claim.noveltyClass = .structuralNovelty ∧
        p.claim.hypothesisFrozen = true ∧
        p.grounding.unreadPredatingPriorArtCount = 0 ∧
        (p.confirmation.isComparative = true → p.confirmation.hasFairRivalSteelman = true) ∧
        p.confirmation.holdoutState ≠ .spentFailed ∧
        ValidDiscoveryConfirmation p) ∧
      (p.claim.proposedOutcome = .provedObstructionOrNegativeLesson →
        ∃ diag, p.grounding.primaryCausalDiagnosis = some diag ∧ HasNonWhitespace diag) ∧
      (p.claim.proposedOutcome = .verifiedPriorArtBaseline →
        p.claim.noveltyClass = .priorArtAdaptation ∧ p.grounding.readVerifiedPriorArtCount ≥ 1) := by
  unfold Arda.Campaign.claimErrors
  simp only [List.append_eq_nil_iff, filterMap_eq_nil_iff]
  have hepne : (if p.claim.epistemicStatuses.isEmpty = true then [OutcomeClaimError.emptyEpistemicStatus] else []) = [] ↔
      p.claim.epistemicStatuses ≠ [] := by
    cases p.claim.epistemicStatuses <;> simp
  have hepforb : (∀ s ∈ p.claim.epistemicStatuses,
      (if Arda.Campaign.isForbiddenStatus p.claim.proposedOutcome s = true then
        some (OutcomeClaimError.invalidEpistemicStatus s) else none) = none) ↔
      ∀ s ∈ p.claim.epistemicStatuses, ¬ ForbiddenStatusFor p.claim.proposedOutcome s := by
    refine forall₂_congr fun s _ => ?_
    rw [← campaign_isForbiddenStatus_iff]
    cases Arda.Campaign.isForbiddenStatus p.claim.proposedOutcome s <;> simp
  have hepqual : (if p.claim.epistemicStatuses.any (Arda.Campaign.isQualifyingStatus p.claim.proposedOutcome) = true then []
      else [OutcomeClaimError.missingQualifyingEpistemicStatus]) = [] ↔
      ∃ s ∈ p.claim.epistemicStatuses, QualifyingStatusFor p.claim.proposedOutcome s := by
    by_cases h : p.claim.epistemicStatuses.any (Arda.Campaign.isQualifyingStatus p.claim.proposedOutcome) = true
    · simp only [h, ↓reduceIte, true_iff]
      obtain ⟨s, hm, hq⟩ := List.any_eq_true.mp h
      exact ⟨s, hm, (campaign_isQualifyingStatus_iff _ _).mp hq⟩
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨s, hm, hq⟩
      exact h (List.any_eq_true.mpr ⟨s, hm, (campaign_isQualifyingStatus_iff _ _).mpr hq⟩)
  have hsib : (∀ h ∈ p.grounding.siblingDiagnoses,
      (if ((h.status == EpistemicStatus.falsified || h.status == EpistemicStatus.unresolved) &&
          !(hasNonWhitespace h.hypothesisId && h.bundledInHandoff && optionNonBlank h.causalDiagnosis)) = true then
        some (OutcomeClaimError.missingSiblingCausalDiagnosis h.hypothesisId) else none) = none) ↔
      ∀ h ∈ p.grounding.siblingDiagnoses, (h.status = .falsified ∨ h.status = .unresolved) →
        HasNonWhitespace h.hypothesisId ∧ h.bundledInHandoff = true ∧
        ∃ diag, h.causalDiagnosis = some diag ∧ HasNonWhitespace diag := by
    refine forall₂_congr fun h _ => ?_
    rw [← hasNonWhitespace_eq_true_iff, ← optionNonBlank_eq_true_iff]
    by_cases hst : h.status = .falsified ∨ h.status = .unresolved
    · have hstb : (h.status == EpistemicStatus.falsified || h.status == EpistemicStatus.unresolved) = true := by
        rcases hst with h1 | h1 <;> simp [h1]
      simp only [hstb, Bool.true_and, hst, true_implies]
      cases hasNonWhitespace h.hypothesisId <;> cases h.bundledInHandoff <;>
        cases optionNonBlank h.causalDiagnosis <;> simp
    · have hstb : (h.status == EpistemicStatus.falsified || h.status == EpistemicStatus.unresolved) = false := by
        cases hs' : h.status <;> simp_all
      simp [hstb, hst]
  have hrepro : (if hasNonWhitespace p.claim.reproductionSpec = true then [] else [OutcomeClaimError.missingReproductionSpec]) = [] ↔
      HasNonWhitespace p.claim.reproductionSpec := by
    rw [← hasNonWhitespace_eq_true_iff]; cases hasNonWhitespace p.claim.reproductionSpec <;> simp
  rw [hepne, hepforb, hepqual, hsib, hrepro]
  cases hout : p.claim.proposedOutcome with
  | verifiedDiscoveryCandidate =>
    dsimp only
    simp only [List.append_eq_nil_iff, true_implies, reduceCtorEq, false_implies, and_true]
    have hnov : (if (p.claim.noveltyClass == NoveltyClass.structuralNovelty) = true then []
        else [OutcomeClaimError.invalidNoveltyForOutcome p.claim.noveltyClass .verifiedDiscoveryCandidate]) = [] ↔
        p.claim.noveltyClass = .structuralNovelty := by
      cases p.claim.noveltyClass <;> simp
    have hfr : (if p.claim.hypothesisFrozen = true then [] else [OutcomeClaimError.missingFrozenHypothesis]) = [] ↔
        p.claim.hypothesisFrozen = true := by
      cases p.claim.hypothesisFrozen <;> simp
    have hunr : (if p.grounding.unreadPredatingPriorArtCount > 0 then
        [OutcomeClaimError.unreadPredatingSourcesRemain p.grounding.unreadPredatingPriorArtCount] else []) = [] ↔
        p.grounding.unreadPredatingPriorArtCount = 0 := by
      cases p.grounding.unreadPredatingPriorArtCount <;> simp
    have hriv : (if (p.confirmation.isComparative && !p.confirmation.hasFairRivalSteelman) = true then
        [OutcomeClaimError.missingRivalSteelman] else []) = [] ↔
        (p.confirmation.isComparative = true → p.confirmation.hasFairRivalSteelman = true) := by
      cases p.confirmation.isComparative <;> cases p.confirmation.hasFairRivalSteelman <;> simp
    have hfail : (if (p.confirmation.holdoutState == HoldoutState.spentFailed) = true then
        [OutcomeClaimError.failedHoldoutForDiscovery] else []) = [] ↔
        p.confirmation.holdoutState ≠ .spentFailed := by
      cases p.confirmation.holdoutState <;> simp
    have hconf : (if Arda.Campaign.isValidDiscoveryConfirmation p = true then []
        else [OutcomeClaimError.missingConfirmatoryVerification p.confirmation.confirmationMode]) = [] ↔
        ValidDiscoveryConfirmation p := by
      rw [← campaign_isValidDiscoveryConfirmation_iff]
      cases Arda.Campaign.isValidDiscoveryConfirmation p <;> simp
    rw [hnov, hfr, hunr, hriv, hfail, hconf]
    simp only [and_assoc]
  | provedObstructionOrNegativeLesson =>
    dsimp only
    simp only [reduceCtorEq, false_implies, true_implies, true_and, and_true]
    have hdiag : (if optionNonBlank p.grounding.primaryCausalDiagnosis = true then []
        else [OutcomeClaimError.missingCausalDiagnosis]) = [] ↔
        ∃ diag, p.grounding.primaryCausalDiagnosis = some diag ∧ HasNonWhitespace diag := by
      rw [← optionNonBlank_eq_true_iff]
      cases optionNonBlank p.grounding.primaryCausalDiagnosis <;> simp
    rw [hdiag]
    simp only [and_assoc]
  | verifiedPriorArtBaseline =>
    dsimp only
    simp only [List.append_eq_nil_iff, reduceCtorEq, false_implies, true_implies, true_and]
    have hnov : (if (p.claim.noveltyClass == NoveltyClass.priorArtAdaptation) = true then []
        else [OutcomeClaimError.invalidNoveltyForOutcome p.claim.noveltyClass .verifiedPriorArtBaseline]) = [] ↔
        p.claim.noveltyClass = .priorArtAdaptation := by
      cases p.claim.noveltyClass <;> simp
    have hrv : (if (p.grounding.readVerifiedPriorArtCount == 0) = true then
        [OutcomeClaimError.missingPriorArtGrounding] else []) = [] ↔
        p.grounding.readVerifiedPriorArtCount ≥ 1 := by
      cases p.grounding.readVerifiedPriorArtCount <;> simp
    rw [hnov, hrv]
    simp only [and_assoc]

theorem claimErrors_sound (p : CampaignOutcomeProposal) {err : OutcomeClaimError}
    (herr : err ∈ Arda.Campaign.claimErrors p) :
    OutcomeRefusal p (.claim err) := by
  unfold Arda.Campaign.claimErrors at herr
  simp only [List.mem_append] at herr
  rcases herr with (((hep | hsib) | hrepro) | hout)
  · rcases hep with (h1 | h2) | h3
    · split at h1
      · next hemp =>
        rw [List.mem_singleton.mp h1]
        exact .emptyEpistemicStatus (List.isEmpty_iff.mp hemp)
      · cases h1
    · obtain ⟨s, hm, hopt⟩ := List.mem_filterMap.mp h2
      split at hopt
      · next hf =>
        cases hopt
        exact .invalidEpistemicStatus hm ((campaign_isForbiddenStatus_iff _ _).mp hf)
      · cases hopt
    · split at h3
      · cases h3
      · next hnf =>
        rw [List.mem_singleton.mp h3]
        refine .missingQualifyingEpistemicStatus fun s hm hq =>
          hnf (List.any_eq_true.mpr ⟨s, hm, (campaign_isQualifyingStatus_iff _ _).mpr hq⟩)
  · obtain ⟨h, hm, hopt⟩ := List.mem_filterMap.mp hsib
    split at hopt
    · next hcond =>
      cases hopt
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      obtain ⟨hst, hbad⟩ := hcond
      refine .missingSiblingCausalDiagnosis hm hst ?_
      cases h1 : hasNonWhitespace h.hypothesisId with
      | false =>
        exact .inl (fun hx => by rw [(hasNonWhitespace_eq_true_iff _).mpr hx] at h1; cases h1)
      | true =>
        cases h2 : h.bundledInHandoff with
        | false => exact .inr (.inl rfl)
        | true =>
          simp only [h1, h2, Bool.true_and] at hbad
          exact .inr (.inr fun diag hsome hnb => by
            have ht : optionNonBlank h.causalDiagnosis = true :=
              (optionNonBlank_eq_true_iff _).mpr ⟨diag, hsome, hnb⟩
            rw [hbad] at ht; cases ht)
    · cases hopt
  · split at hrepro
    · cases hrepro
    · next hnf =>
      rw [List.mem_singleton.mp hrepro]
      exact .missingReproductionSpec (fun h => hnf ((hasNonWhitespace_eq_true_iff _).mpr h))
  · cases ho : p.claim.proposedOutcome with
    | verifiedDiscoveryCandidate =>
      simp only [ho, List.mem_append] at hout
      rcases hout with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · split at h1
        · cases h1
        · next hne =>
          rw [List.mem_singleton.mp h1]
          simpa [ho] using OutcomeRefusal.invalidNoveltyForOutcome (p := p)
            (.inl ⟨ho, fun h => hne (beq_iff_eq.mpr h)⟩)
      · split at h2
        · cases h2
        · next hf =>
          rw [List.mem_singleton.mp h2]
          exact .missingFrozenHypothesis ho (Bool.eq_false_iff.mpr hf)
      · split at h3
        · next hpos =>
          rw [List.mem_singleton.mp h3]
          exact .unreadPredatingSourcesRemain ho hpos
        · cases h3
      · split at h4
        · next hcond =>
          rw [List.mem_singleton.mp h4]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          exact .missingRivalSteelman ho hcond.1 hcond.2
        · cases h4
      · split at h5
        · next hf =>
          rw [List.mem_singleton.mp h5]
          exact .failedHoldoutForDiscovery ho (beq_iff_eq.mp hf)
        · cases h5
      · split at h6
        · cases h6
        · next hnc =>
          rw [List.mem_singleton.mp h6]
          exact .missingConfirmatoryVerification ho
            (fun h => hnc ((campaign_isValidDiscoveryConfirmation_iff p).mpr h))
    | provedObstructionOrNegativeLesson =>
      simp only [ho] at hout
      split at hout
      · cases hout
      · next hnf =>
        rw [List.mem_singleton.mp hout]
        exact .missingCausalDiagnosis ho (fun diag hsome hnb =>
          hnf ((optionNonBlank_eq_true_iff _).mpr ⟨diag, hsome, hnb⟩))
    | verifiedPriorArtBaseline =>
      simp only [ho, List.mem_append] at hout
      rcases hout with h1 | h2
      · split at h1
        · cases h1
        · next hne =>
          rw [List.mem_singleton.mp h1]
          simpa [ho] using OutcomeRefusal.invalidNoveltyForOutcome (p := p)
            (.inr ⟨ho, fun h => hne (beq_iff_eq.mpr h)⟩)
      · split at h2
        · next hz =>
          rw [List.mem_singleton.mp h2]
          exact .missingPriorArtGrounding ho (beq_iff_eq.mp hz)
        · cases h2

theorem validateCampaignOutcome_meets :
    validateCampaignOutcomeRecord.Meets Arda.Campaign.validateCampaignOutcome := by
  refine ⟨(fun _ h => nomatch h), fun prop hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro p out
    unfold Arda.Campaign.validateCampaignOutcome ValidCampaignOutcome
    rw [admissionOfErrors_eq_admitted_iff]
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff,
      governanceErrors_eq_nil_iff, claimErrors_eq_nil_iff, and_assoc]
  rcases List.mem_cons.mp hp with rfl | hp
  · intro p primary extras hres
    unfold Arda.Campaign.validateCampaignOutcome at hres
    obtain ⟨hpm, hem⟩ := admissionOfErrors_refused_mem hres
    have hsound : ∀ err, err ∈
        ((Arda.Campaign.governanceErrors p).map OutcomeError.governance ++
         (Arda.Campaign.claimErrors p).map OutcomeError.claim) →
        OutcomeRefusal p err := by
      intro err herr
      rcases List.mem_append.mp herr with hg | hc
      · obtain ⟨g, hgm, rfl⟩ := List.mem_map.mp hg
        exact governanceErrors_sound p hgm
      · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hc
        exact claimErrors_sound p hcm
    exact ⟨hsound primary hpm, fun r hr => hsound r (hem r hr)⟩
  exact nomatch hp

theorem validateCampaignOutcome_fulfilled :
    validateCampaignOutcomeRecord.Fulfilled Arda.Campaign.validateCampaignOutcome :=
  fun _ => validateCampaignOutcome_meets.2

theorem validateCampaignOutcome_refines :
    Refines validateCampaignOutcomeRecord id (fun f => f = Arda.Campaign.validateCampaignOutcome) := by
  intro f hf; subst hf; exact validateCampaignOutcome_fulfilled

end CampaignOutcomeRefinement

section CleanRoomRefinement

theorem hygiene_localPathMarkers_eq :
    Arda.Hygiene.localPathMarkers = Records.localPathMarkers := rfl

theorem hygiene_secretLeakMarkers_eq :
    Arda.Hygiene.secretLeakMarkers = Records.secretLeakMarkers := rfl

theorem hygiene_antiAnchoringMarkers_eq :
    Arda.Hygiene.antiAnchoringMarkers = Records.antiAnchoringMarkers := rfl

theorem hygiene_isPrefixChars_eq (xs ys : List Char) :
    Arda.Hygiene.isPrefixChars xs ys = Adequacy.isPrefixBool xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs => simp [Arda.Hygiene.isPrefixChars, Adequacy.isPrefixBool, ih]

theorem hygiene_isInfixChars_eq (needle haystack : List Char) :
    Arda.Hygiene.isInfixChars needle haystack = Adequacy.isInfixBool needle haystack := by
  induction haystack with
  | nil => rfl
  | cons c cs ih =>
    simp [Arda.Hygiene.isInfixChars, Adequacy.isInfixBool, hygiene_isPrefixChars_eq, ih]

theorem hygiene_containsMarkerCI_iff (mk txt : String) :
    Arda.Hygiene.containsMarkerCI mk txt = true ↔ ContainsMarker mk txt := by
  unfold Arda.Hygiene.containsMarkerCI ContainsMarker
  rw [hygiene_isInfixChars_eq]
  exact isInfixBool_eq_true_iff _ _

theorem hygiene_isSafePathChar_iff (c : Char) :
    Arda.Hygiene.isSafePathChar c = true ↔ IsSafePathChar c := by
  unfold Arda.Hygiene.isSafePathChar IsSafePathChar
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc]

theorem hygiene_isSafePathSegment_iff (seg : List Char) :
    Arda.Hygiene.isSafePathSegment seg = true ↔ SafePathSegment seg := by
  unfold Arda.Hygiene.isSafePathSegment SafePathSegment
  cases seg with
  | nil => simp
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      bne_iff_ne, ne_eq, List.head?_cons, Option.map_some, Option.getD_some,
      Bool.not_eq_true', List.all_eq_true, hygiene_isSafePathChar_iff,
      List.cons_ne_nil, not_false_eq_true, true_and, Option.some.injEq, forall_eq']
    have hrev : ((c :: cs).reverse.head?.map fun x => !x.isWhitespace).getD false = true ↔
        ∀ x, (c :: cs).reverse.head? = some x → x.isWhitespace = false := by
      cases h : (c :: cs).reverse with
      | nil =>
        have hlen : (c :: cs).reverse.length = 0 := by rw [h]; rfl
        simp at hlen
      | cons last rest => simp
    rw [hrev]
    simp only [and_assoc]

theorem hygiene_isSafeRelativePath_iff (p : String) :
    Arda.Hygiene.isSafeRelativePath p = true ↔ SafeRelativePath p := by
  unfold Arda.Hygiene.isSafeRelativePath SafeRelativePath
  dsimp only
  rw [splitSlash_eq]
  cases Records.splitSlash p.toList <;> simp [hygiene_isSafePathSegment_iff]

theorem hygiene_isAllowedArtifactKind_iff (sk : StageKind) (ak : ArtifactKind) :
    Arda.Hygiene.isAllowedArtifactKind sk ak = true ↔ AllowedArtifactKind sk ak := by
  cases sk <;> cases ak <;> simp [Arda.Hygiene.isAllowedArtifactKind, AllowedArtifactKind]

theorem hygiene_countLeadingChar_eq (ch : Char) (cs : List Char) :
    Arda.Hygiene.countLeadingChar ch cs = Records.countLeadingChar ch cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [Arda.Hygiene.countLeadingChar, Records.countLeadingChar, ih]

theorem hygiene_lineHasNoBacktick_eq (cs : List Char) :
    Arda.Hygiene.lineHasNoBacktick cs = Records.lineHasNoBacktick cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases h1 : c = '\n'
    · subst h1; rfl
    · by_cases h2 : c = '`'
      · subst h2; rfl
      · simp [Arda.Hygiene.lineHasNoBacktick, Records.lineHasNoBacktick, ih]

theorem hygiene_dropToNextLine_eq (cs : List Char) :
    Arda.Hygiene.dropToNextLine cs = Records.dropToNextLine cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [Arda.Hygiene.dropToNextLine, Records.dropToNextLine, ih]

theorem hygiene_isBlankLineRest_eq (cs : List Char) :
    Arda.Hygiene.isBlankLineRest cs = Records.isBlankLineRest cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [Arda.Hygiene.isBlankLineRest, Records.isBlankLineRest, ih]

theorem hygiene_startsWithBlankLine_eq (cs : List Char) :
    Arda.Hygiene.startsWithBlankLine cs = Records.startsWithBlankLine cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    by_cases h1 : c = '\n'
    · subst h1; simp [Arda.Hygiene.startsWithBlankLine, Records.startsWithBlankLine, hygiene_isBlankLineRest_eq]
    · by_cases h2 : c = '\r'
      · subst h2
        cases rest with
        | nil => rfl
        | cons c2 rest2 =>
          by_cases h3 : c2 = '\n'
          · subst h3; simp [Arda.Hygiene.startsWithBlankLine, Records.startsWithBlankLine, hygiene_isBlankLineRest_eq]
          · simp [Arda.Hygiene.startsWithBlankLine, Records.startsWithBlankLine, h3]
      · simp [Arda.Hygiene.startsWithBlankLine, Records.startsWithBlankLine, h1, h2]

theorem hygiene_skipIndent_eq (cs : List Char) :
    Arda.Hygiene.skipIndent cs = Records.skipIndent cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [Arda.Hygiene.skipIndent, Records.skipIndent, ih]

theorem hygiene_findClosingBackticks_eq (fuel n : Nat) (cs : List Char) :
    Arda.Hygiene.findClosingBackticks fuel n cs = Records.findClosingBackticks fuel n cs := by
  induction fuel generalizing cs with
  | zero => cases cs <;> rfl
  | succ fuel ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp [Arda.Hygiene.findClosingBackticks, Records.findClosingBackticks,
        hygiene_countLeadingChar_eq, hygiene_startsWithBlankLine_eq, ih]

theorem hygiene_findClosingFence_eq (fuel : Nat) (ch : Char) (minLen : Nat) (cs : List Char) :
    Arda.Hygiene.findClosingFence fuel ch minLen cs = Records.findClosingFence fuel ch minLen cs := by
  induction fuel generalizing cs with
  | zero => cases cs <;> rfl
  | succ fuel ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp only [Arda.Hygiene.findClosingFence, Records.findClosingFence,
        hygiene_skipIndent_eq, hygiene_countLeadingChar_eq,
        hygiene_isBlankLineRest_eq, hygiene_dropToNextLine_eq]
      split
      · cases Records.isBlankLineRest (Records.countLeadingChar ch (Records.skipIndent (c :: rest))).2 with
        | some _ => rfl
        | none =>
          cases Records.dropToNextLine (Records.countLeadingChar ch (Records.skipIndent (c :: rest))).2 with
          | some nextLine => exact ih nextLine
          | none => rfl
      · cases Records.dropToNextLine (c :: rest) with
        | some nextLine => exact ih nextLine
        | none => rfl

theorem hygiene_hasExclamationFramingAux_eq (fuel : Nat) (atLineStart : Bool)
    (prev : Option Char) (cs : List Char) :
    Arda.Hygiene.hasExclamationFramingAux fuel atLineStart prev cs =
      Records.hasExclamationFramingAux fuel atLineStart prev cs := by
  induction fuel generalizing atLineStart prev cs with
  | zero => cases cs <;> rfl
  | succ fuel ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp only [Arda.Hygiene.hasExclamationFramingAux, Records.hasExclamationFramingAux,
        hygiene_countLeadingChar_eq, hygiene_lineHasNoBacktick_eq, hygiene_dropToNextLine_eq,
        hygiene_findClosingFence_eq, hygiene_findClosingBackticks_eq]
      split
      · exact ih _ _ _
      · split
        · exact ih _ _ _
        · split
          · split
            · cases Records.dropToNextLine (Records.countLeadingChar '`' rest).2 with
              | none => exact ih _ _ _
              | some body =>
                dsimp only
                cases Records.findClosingFence body.length '`'
                    ((Records.countLeadingChar '`' rest).1 + 1) body with
                | none => exact ih _ _ _
                | some afterFence => exact ih _ _ _
            · cases Records.findClosingBackticks (Records.countLeadingChar '`' rest).2.length
                  ((Records.countLeadingChar '`' rest).1 + 1) (Records.countLeadingChar '`' rest).2 with
              | none => exact ih _ _ _
              | some afterSpan => exact ih _ _ _
          · split
            · split
              · cases Records.dropToNextLine (Records.countLeadingChar '~' rest).2 with
                | none => exact ih _ _ _
                | some body =>
                  dsimp only
                  cases Records.findClosingFence body.length '~'
                      ((Records.countLeadingChar '~' rest).1 + 1) body with
                  | none => exact ih _ _ _
                  | some afterFence => exact ih _ _ _
              · exact ih _ _ _
            · split
              · rw [ih]
                cases rest with
                | nil => rfl
                | cons d _ =>
                  by_cases h1 : d = '='
                  · subst h1; rfl
                  · by_cases h2 : d = '['
                    · subst h2; rfl
                    · simp [h1, h2]
              · exact ih _ _ _

theorem hygiene_hasExclamationFraming_eq (s : String) :
    Arda.Hygiene.hasExclamationFraming s = Records.HasExclamationFraming s :=
  hygiene_hasExclamationFramingAux_eq s.toList.length true none s.toList

theorem hygiene_itemizedDurationMs_eq (es : List ComputeEntry) :
    Arda.Hygiene.itemizedDurationMs es = Records.itemizedDurationMs es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [Arda.Hygiene.itemizedDurationMs, Records.itemizedDurationMs, ih]

theorem validateCleanRoom_meets : validateCleanRoomRecord.Meets Arda.Hygiene.validateCleanRoom := by
  refine ⟨(fun _ h => nomatch h), fun prop hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro m
    unfold Arda.Hygiene.validateCleanRoom ValidCleanRoomManifest
    rw [verdictOfErrors_eq_admitted_iff]
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, duplicateElems_eq_nil_iff]
    simp only [flatMap_eq_nil_iff, filterMap_eq_nil_iff, List.append_eq_nil_iff,
      hygiene_itemizedDurationMs_eq, hygiene_hasExclamationFraming_eq,
      hygiene_localPathMarkers_eq, hygiene_secretLeakMarkers_eq, hygiene_antiAnchoringMarkers_eq]
    have hemp : (if m.expectedFrozenArtifacts.isEmpty = true then [CleanRoomError.emptyExpectedFrozenArtifacts] else []) = [] ↔
        m.expectedFrozenArtifacts ≠ [] := by
      cases m.expectedFrozenArtifacts <;> simp
    have hexp : (∀ f ∈ m.expectedFrozenArtifacts,
        (((if Arda.Hygiene.isSafeRelativePath f.path = true then [] else [CleanRoomError.hygieneViolation (.unsafeArtifactPath f.path)]) = [] ∧
          (if isSha256Hex f.expectedSha256 = true then [] else [CleanRoomError.invalidArtifactSha256 f.path]) = []) ∧
          (if Arda.Hygiene.isAllowedArtifactKind m.stageKind f.kind = true then [] else [CleanRoomError.hygieneViolation (.forbiddenArtifactKind f.path f.kind)]) = []) ∧
          (if (m.stagedArtifacts.map (·.path)).contains f.path = true then [] else [CleanRoomError.hygieneViolation (.missingFrozenArtifact f.path)]) = []) ↔
        ∀ f ∈ m.expectedFrozenArtifacts,
          SafeRelativePath f.path ∧ IsSha256Hex f.expectedSha256 ∧
          AllowedArtifactKind m.stageKind f.kind ∧ f.path ∈ m.stagedArtifacts.map (·.path) := by
      refine forall₂_congr fun f _ => ?_
      rw [← hygiene_isSafeRelativePath_iff, ← isSha256Hex_eq_true_iff, ← hygiene_isAllowedArtifactKind_iff]
      have hc : (if (m.stagedArtifacts.map (·.path)).contains f.path = true then []
          else [CleanRoomError.hygieneViolation (.missingFrozenArtifact f.path)]) = [] ↔
          f.path ∈ m.stagedArtifacts.map (·.path) := by
        by_cases h : f.path ∈ m.stagedArtifacts.map (·.path) <;> simp [h]
      rw [hc]
      cases Arda.Hygiene.isSafeRelativePath f.path <;> cases isSha256Hex f.expectedSha256 <;>
        cases Arda.Hygiene.isAllowedArtifactKind m.stageKind f.kind <;> simp
    have hstg : (∀ a ∈ m.stagedArtifacts,
        (((((((if Arda.Hygiene.isSafeRelativePath a.path = true then [] else [CleanRoomError.hygieneViolation (.unsafeArtifactPath a.path)]) = [] ∧
          (if isSha256Hex a.contentSha256 = true then [] else [CleanRoomError.invalidArtifactSha256 a.path]) = []) ∧
          (if Arda.Hygiene.isAllowedArtifactKind m.stageKind a.kind = true then [] else [CleanRoomError.hygieneViolation (.forbiddenArtifactKind a.path a.kind)]) = []) ∧
          (if (m.expectedFrozenArtifacts.map (·.path)).contains a.path = true then [] else [CleanRoomError.hygieneViolation (.unmanifestedStagedArtifact a.path)]) = []) ∧
          (∀ mk ∈ Records.localPathMarkers,
            (if Arda.Hygiene.containsMarkerCI mk a.content = true then some (CleanRoomError.hygieneViolation (.localPathLeak a.path mk)) else none) = none)) ∧
          (∀ mk ∈ Records.secretLeakMarkers,
            (if Arda.Hygiene.containsMarkerCI mk a.content = true then some (CleanRoomError.hygieneViolation (.secretLeak a.path mk)) else none) = none)) ∧
          (if (a.kind == ArtifactKind.narrativeDoc && HasExclamationFraming a.content) = true then
            [CleanRoomError.hygieneViolation (.exclamationFraming a.path)] else []) = []) ∧
          (if (a.kind == ArtifactKind.narrativeDoc || a.kind == ArtifactKind.primaryEvidence) = true then
            Records.antiAnchoringMarkers.filterMap fun mk =>
              if Arda.Hygiene.containsMarkerCI mk a.content = true then some (CleanRoomError.hygieneViolation (.embeddedAntiAnchoring a.path mk)) else none
           else []) = []) ↔
        ∀ a ∈ m.stagedArtifacts,
          SafeRelativePath a.path ∧ IsSha256Hex a.contentSha256 ∧
          AllowedArtifactKind m.stageKind a.kind ∧ a.path ∈ m.expectedFrozenArtifacts.map (·.path) ∧
          (∀ mk ∈ Records.localPathMarkers, ¬ ContainsMarker mk a.content) ∧
          (∀ mk ∈ Records.secretLeakMarkers, ¬ ContainsMarker mk a.content) ∧
          (a.kind = .narrativeDoc → HasExclamationFraming a.content = false ∧
            ∀ mk ∈ Records.antiAnchoringMarkers, ¬ ContainsMarker mk a.content) ∧
          (a.kind = .primaryEvidence → ∀ mk ∈ Records.antiAnchoringMarkers, ¬ ContainsMarker mk a.content) := by
      refine forall₂_congr fun a _ => ?_
      have h1 : (if Arda.Hygiene.isSafeRelativePath a.path = true then [] else [CleanRoomError.hygieneViolation (.unsafeArtifactPath a.path)]) = [] ↔
          SafeRelativePath a.path := by
        rw [← hygiene_isSafeRelativePath_iff]; cases Arda.Hygiene.isSafeRelativePath a.path <;> simp
      have h2 : (if isSha256Hex a.contentSha256 = true then [] else [CleanRoomError.invalidArtifactSha256 a.path]) = [] ↔
          IsSha256Hex a.contentSha256 := by
        rw [← isSha256Hex_eq_true_iff]; cases isSha256Hex a.contentSha256 <;> simp
      have h3 : (if Arda.Hygiene.isAllowedArtifactKind m.stageKind a.kind = true then [] else [CleanRoomError.hygieneViolation (.forbiddenArtifactKind a.path a.kind)]) = [] ↔
          AllowedArtifactKind m.stageKind a.kind := by
        rw [← hygiene_isAllowedArtifactKind_iff]; cases Arda.Hygiene.isAllowedArtifactKind m.stageKind a.kind <;> simp
      have h4 : (if (m.expectedFrozenArtifacts.map (·.path)).contains a.path = true then [] else [CleanRoomError.hygieneViolation (.unmanifestedStagedArtifact a.path)]) = [] ↔
          a.path ∈ m.expectedFrozenArtifacts.map (·.path) := by
        by_cases h : a.path ∈ m.expectedFrozenArtifacts.map (·.path) <;> simp [h]
      have h5 : (∀ mk ∈ Records.localPathMarkers,
          (if Arda.Hygiene.containsMarkerCI mk a.content = true then some (CleanRoomError.hygieneViolation (.localPathLeak a.path mk)) else none) = none) ↔
          ∀ mk ∈ Records.localPathMarkers, ¬ ContainsMarker mk a.content := by
        refine forall₂_congr fun mk _ => ?_
        rw [← hygiene_containsMarkerCI_iff]; cases Arda.Hygiene.containsMarkerCI mk a.content <;> simp
      have h6 : (∀ mk ∈ Records.secretLeakMarkers,
          (if Arda.Hygiene.containsMarkerCI mk a.content = true then some (CleanRoomError.hygieneViolation (.secretLeak a.path mk)) else none) = none) ↔
          ∀ mk ∈ Records.secretLeakMarkers, ¬ ContainsMarker mk a.content := by
        refine forall₂_congr fun mk _ => ?_
        rw [← hygiene_containsMarkerCI_iff]; cases Arda.Hygiene.containsMarkerCI mk a.content <;> simp
      have hanch : (Records.antiAnchoringMarkers.filterMap fun mk =>
          if Arda.Hygiene.containsMarkerCI mk a.content = true then some (CleanRoomError.hygieneViolation (.embeddedAntiAnchoring a.path mk)) else none) = [] ↔
          ∀ mk ∈ Records.antiAnchoringMarkers, ¬ ContainsMarker mk a.content := by
        rw [filterMap_eq_nil_iff]
        refine forall₂_congr fun mk _ => ?_
        rw [← hygiene_containsMarkerCI_iff]; cases Arda.Hygiene.containsMarkerCI mk a.content <;> simp
      rw [h1, h2, h3, h4, h5, h6]
      cases a.kind with
      | narrativeDoc =>
        simp only [beq_self_eq_true, Bool.true_and, Bool.true_or, ↓reduceIte, true_implies,
          reduceCtorEq, false_implies, and_true]
        rw [hanch]
        cases HasExclamationFraming a.content <;> simp [and_assoc]
      | primaryEvidence =>
        simp [hanch, and_assoc]
      | sourceCode | manifestFile | priorRefereeVerdict | rawHoldoutPayload | investigatorScratch =>
        simp [and_assoc]
    have hmatch : (∀ f ∈ m.expectedFrozenArtifacts, ∀ a ∈ m.stagedArtifacts,
        (if (f.path == a.path && (a.kind != f.kind || a.contentSha256 != f.expectedSha256)) = true then
          some (CleanRoomError.hygieneViolation (.artifactIntegrityMismatch f.path)) else none) = none) ↔
        ∀ f ∈ m.expectedFrozenArtifacts, ∀ a ∈ m.stagedArtifacts,
          f.path = a.path → a.kind = f.kind ∧ a.contentSha256 = f.expectedSha256 := by
      refine forall₂_congr fun f _ => forall₂_congr fun a _ => ?_
      by_cases hp' : f.path = a.path
      · by_cases hk : a.kind = f.kind <;> by_cases hs : a.contentSha256 = f.expectedSha256 <;> simp [hp', hk, hs]
      · simp [hp']
    have hcap : (if (m.computeLedger.budgetCapMs == 0) = true then [CleanRoomError.zeroBudgetCap] else []) = [] ↔
        m.computeLedger.budgetCapMs > 0 := by
      cases m.computeLedger.budgetCapMs <;> simp
    have hfields : (∀ e ∈ m.computeLedger.entries,
        (if (hasNonWhitespace e.runId && hasNonWhitespace e.evidenceRef) = true then none
          else some (CleanRoomError.blankComputeField e.runId)) = none) ↔
        ∀ e ∈ m.computeLedger.entries, HasNonWhitespace e.runId ∧ HasNonWhitespace e.evidenceRef := by
      refine forall₂_congr fun e _ => ?_
      rw [← hasNonWhitespace_eq_true_iff, ← hasNonWhitespace_eq_true_iff]
      cases hasNonWhitespace e.runId <;> cases hasNonWhitespace e.evidenceRef <;> simp
    have hsum : (if (Records.itemizedDurationMs m.computeLedger.entries == m.computeLedger.rawEvidenceTotalMs) = true then []
        else [CleanRoomError.computeLedgerMismatch (Records.itemizedDurationMs m.computeLedger.entries) m.computeLedger.rawEvidenceTotalMs]) = [] ↔
        Records.itemizedDurationMs m.computeLedger.entries = m.computeLedger.rawEvidenceTotalMs := by
      by_cases h : Records.itemizedDurationMs m.computeLedger.entries = m.computeLedger.rawEvidenceTotalMs <;> simp [h]
    have hbud : (if m.computeLedger.rawEvidenceTotalMs > m.computeLedger.budgetCapMs then
        [CleanRoomError.computeBudgetExceeded m.computeLedger.rawEvidenceTotalMs m.computeLedger.budgetCapMs] else []) = [] ↔
        m.computeLedger.rawEvidenceTotalMs ≤ m.computeLedger.budgetCapMs := by
      by_cases h : m.computeLedger.rawEvidenceTotalMs > m.computeLedger.budgetCapMs
      · simp [h]
      · simp [h]; omega
    rw [hemp, hexp, hstg, hmatch, hcap, hfields, hsum, hbud]
    simp only [and_assoc]
  rcases List.mem_cons.mp hp with rfl | hp
  · intro m primary extras hres
    unfold Arda.Hygiene.validateCleanRoom at hres
    obtain ⟨hpm, hem⟩ := verdictOfErrors_refused_mem hres
    have hsound : ∀ err, err ∈
        ((if m.expectedFrozenArtifacts.isEmpty then [CleanRoomError.emptyExpectedFrozenArtifacts] else []) ++
         ((Arda.duplicateElems (m.expectedFrozenArtifacts.map (·.path))).map CleanRoomError.duplicateArtifactPath) ++
         ((Arda.duplicateElems (m.stagedArtifacts.map (·.path))).map CleanRoomError.duplicateArtifactPath) ++
         (m.expectedFrozenArtifacts.flatMap fun f =>
           (if Arda.Hygiene.isSafeRelativePath f.path then [] else [.hygieneViolation (.unsafeArtifactPath f.path)]) ++
           (if isSha256Hex f.expectedSha256 then [] else [.invalidArtifactSha256 f.path]) ++
           (if Arda.Hygiene.isAllowedArtifactKind m.stageKind f.kind then [] else [.hygieneViolation (.forbiddenArtifactKind f.path f.kind)]) ++
           (if (m.stagedArtifacts.map (·.path)).contains f.path then [] else [.hygieneViolation (.missingFrozenArtifact f.path)])) ++
         (m.stagedArtifacts.flatMap fun a =>
           (if Arda.Hygiene.isSafeRelativePath a.path then [] else [.hygieneViolation (.unsafeArtifactPath a.path)]) ++
           (if isSha256Hex a.contentSha256 then [] else [.invalidArtifactSha256 a.path]) ++
           (if Arda.Hygiene.isAllowedArtifactKind m.stageKind a.kind then [] else [.hygieneViolation (.forbiddenArtifactKind a.path a.kind)]) ++
           (if (m.expectedFrozenArtifacts.map (·.path)).contains a.path then [] else [.hygieneViolation (.unmanifestedStagedArtifact a.path)]) ++
           (Arda.Hygiene.localPathMarkers.filterMap fun mk =>
             if Arda.Hygiene.containsMarkerCI mk a.content then some (.hygieneViolation (.localPathLeak a.path mk)) else none) ++
           (Arda.Hygiene.secretLeakMarkers.filterMap fun mk =>
             if Arda.Hygiene.containsMarkerCI mk a.content then some (.hygieneViolation (.secretLeak a.path mk)) else none) ++
           (if a.kind == .narrativeDoc && Arda.Hygiene.hasExclamationFraming a.content then
             [.hygieneViolation (.exclamationFraming a.path)] else []) ++
           (if a.kind == .narrativeDoc || a.kind == .primaryEvidence then
             Arda.Hygiene.antiAnchoringMarkers.filterMap fun mk =>
               if Arda.Hygiene.containsMarkerCI mk a.content then some (.hygieneViolation (.embeddedAntiAnchoring a.path mk)) else none
            else [])) ++
         (m.expectedFrozenArtifacts.flatMap fun f =>
           m.stagedArtifacts.filterMap fun a =>
             if f.path == a.path && (a.kind != f.kind || a.contentSha256 != f.expectedSha256) then
               some (.hygieneViolation (.artifactIntegrityMismatch f.path)) else none) ++
         (if m.computeLedger.budgetCapMs == 0 then [.zeroBudgetCap] else []) ++
         (m.computeLedger.entries.filterMap fun e =>
           if hasNonWhitespace e.runId && hasNonWhitespace e.evidenceRef then none else some (.blankComputeField e.runId)) ++
         ((Arda.duplicateElems (m.computeLedger.entries.map (·.runId))).map CleanRoomError.duplicateComputeRunId) ++
         (if Arda.Hygiene.itemizedDurationMs m.computeLedger.entries == m.computeLedger.rawEvidenceTotalMs then []
           else [.computeLedgerMismatch (Arda.Hygiene.itemizedDurationMs m.computeLedger.entries) m.computeLedger.rawEvidenceTotalMs]) ++
         (if m.computeLedger.rawEvidenceTotalMs > m.computeLedger.budgetCapMs then
           [.computeBudgetExceeded m.computeLedger.rawEvidenceTotalMs m.computeLedger.budgetCapMs] else [])) →
        CleanRoomRefusal m err := by
      intro err herr
      simp only [List.mem_append] at herr
      rcases herr with ((((((((((he | hde) | hds) | hexp) | hstg) | hmat) | hcap) | hbf) | hdr) | hsum) | hbud)
      · split at he
        · next hemp =>
          rw [List.mem_singleton.mp he]
          exact .emptyExpectedFrozenArtifacts (List.isEmpty_iff.mp hemp)
        · cases he
      · obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hde
        exact .duplicateExpectedArtifactPath ((mem_duplicateElems_iff _ _).mp hpMem)
      · obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hds
        exact .duplicateStagedArtifactPath ((mem_duplicateElems_iff _ _).mp hpMem)
      · obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp hexp
        simp only [List.mem_append] at hfe
        rcases hfe with ((h1 | h2) | h3) | h4
        · split at h1
          · cases h1
          · next hnf =>
            rw [List.mem_singleton.mp h1]
            exact .unsafeExpectedPath hf (fun h => hnf ((hygiene_isSafeRelativePath_iff _).mpr h))
        · split at h2
          · cases h2
          · next hnf =>
            rw [List.mem_singleton.mp h2]
            exact .invalidExpectedSha256 hf (fun h => hnf ((isSha256Hex_eq_true_iff _).mpr h))
        · split at h3
          · cases h3
          · next hnf =>
            rw [List.mem_singleton.mp h3]
            exact .forbiddenExpectedKind hf (fun h => hnf ((hygiene_isAllowedArtifactKind_iff _ _).mpr h))
        · split at h4
          · cases h4
          · next hnf =>
            rw [List.mem_singleton.mp h4]
            exact .missingFrozenArtifact hf (fun h => hnf (List.contains_iff_mem.mpr h))
      · obtain ⟨a, ha, hae⟩ := List.mem_flatMap.mp hstg
        simp only [List.mem_append] at hae
        rcases hae with ((((((h1 | h2) | h3) | h4) | h5) | h5s) | h6) | h7
        · split at h1
          · cases h1
          · next hnf =>
            rw [List.mem_singleton.mp h1]
            exact .unsafeStagedPath ha (fun h => hnf ((hygiene_isSafeRelativePath_iff _).mpr h))
        · split at h2
          · cases h2
          · next hnf =>
            rw [List.mem_singleton.mp h2]
            exact .invalidStagedSha256 ha (fun h => hnf ((isSha256Hex_eq_true_iff _).mpr h))
        · split at h3
          · cases h3
          · next hnf =>
            rw [List.mem_singleton.mp h3]
            exact .forbiddenStagedKind ha (fun h => hnf ((hygiene_isAllowedArtifactKind_iff _ _).mpr h))
        · split at h4
          · cases h4
          · next hnf =>
            rw [List.mem_singleton.mp h4]
            exact .unmanifestedStagedArtifact ha (fun h => hnf (List.contains_iff_mem.mpr h))
        · obtain ⟨mk, hmk, hopt⟩ := List.mem_filterMap.mp h5
          split at hopt
          · next hit =>
            cases hopt
            exact .localPathLeak ha hmk ((hygiene_containsMarkerCI_iff _ _).mp hit)
          · cases hopt
        · obtain ⟨mk, hmk, hopt⟩ := List.mem_filterMap.mp h5s
          split at hopt
          · next hit =>
            cases hopt
            exact .secretLeak ha hmk ((hygiene_containsMarkerCI_iff _ _).mp hit)
          · cases hopt
        · split at h6
          · next hcond =>
            rw [List.mem_singleton.mp h6]
            simp only [Bool.and_eq_true, beq_iff_eq, hygiene_hasExclamationFraming_eq] at hcond
            exact .exclamationFraming ha hcond.1 hcond.2
          · cases h6
        · split at h7
          · next hk =>
            obtain ⟨mk, hmk, hopt⟩ := List.mem_filterMap.mp h7
            split at hopt
            · next hit =>
              cases hopt
              simp only [Bool.or_eq_true, beq_iff_eq] at hk
              exact .embeddedAntiAnchoring ha hk hmk ((hygiene_containsMarkerCI_iff _ _).mp hit)
            · cases hopt
          · cases h7
      · obtain ⟨f, hf, hsub⟩ := List.mem_flatMap.mp hmat
        obtain ⟨a, ha, hopt⟩ := List.mem_filterMap.mp hsub
        split at hopt
        · next hcond =>
          cases hopt
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at hcond
          exact .artifactIntegrityMismatch hf ha hcond.1 hcond.2
        · cases hopt
      · split at hcap
        · next hz =>
          rw [List.mem_singleton.mp hcap]
          exact .zeroBudgetCap (beq_iff_eq.mp hz)
        · cases hcap
      · obtain ⟨e, he', hopt⟩ := List.mem_filterMap.mp hbf
        split at hopt
        · cases hopt
        · next hnf =>
          cases hopt
          have hnot : ¬ (HasNonWhitespace e.runId ∧ HasNonWhitespace e.evidenceRef) := by
            rintro ⟨h1, h2⟩
            exact hnf (by simp [(hasNonWhitespace_eq_true_iff _).mpr h1, (hasNonWhitespace_eq_true_iff _).mpr h2])
          exact .blankComputeField he' (Classical.not_and_iff_not_or_not.mp hnot)
      · obtain ⟨rid, hridMem, rfl⟩ := List.mem_map.mp hdr
        exact .duplicateComputeRunId ((mem_duplicateElems_iff _ _).mp hridMem)
      · split at hsum
        · cases hsum
        · next hne =>
          rw [List.mem_singleton.mp hsum, hygiene_itemizedDurationMs_eq]
          exact .computeLedgerMismatch (fun h => hne (by rw [hygiene_itemizedDurationMs_eq]; exact beq_iff_eq.mpr h))
      · split at hbud
        · next hgt =>
          rw [List.mem_singleton.mp hbud]
          exact .computeBudgetExceeded hgt
        · cases hbud
    exact ⟨hsound primary hpm, fun r hr => hsound r (hem r hr)⟩
  exact nomatch hp

theorem validateCleanRoom_fulfilled : validateCleanRoomRecord.Fulfilled Arda.Hygiene.validateCleanRoom :=
  fun _ => validateCleanRoom_meets.2

theorem validateCleanRoom_refines :
    Refines validateCleanRoomRecord id (fun f => f = Arda.Hygiene.validateCleanRoom) := by
  intro f hf; subst hf; exact validateCleanRoom_fulfilled

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih h.2⟩
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    exact h.1 (hinj b a heq ▸ hb)

theorem validateCleanRoom_dupRunErrs_dedup :
    (∀ xs : List String, ((Arda.duplicateElems xs).map CleanRoomError.duplicateComputeRunId).Nodup) ∧
    (∀ (xs : List String) (rid : String),
      CleanRoomError.duplicateComputeRunId rid ∈
          (Arda.duplicateElems xs).map CleanRoomError.duplicateComputeRunId ↔
        xs.count rid ≥ 2) ∧
    Arda.Hygiene.validateCleanRoom
      { sampleValidCleanRoom with
        computeLedger :=
          { entries := [⟨"run-01", "ev-01", 1200⟩, ⟨"run-01", "ev-02", 800⟩]
            rawEvidenceTotalMs := 2000
            budgetCapMs := 10000 } } =
      .refused (.duplicateComputeRunId "run-01") [] := by
  refine ⟨fun xs => ?_, fun xs rid => ?_, by decide +kernel⟩
  · exact nodup_map_of_inj (fun _ _ h => CleanRoomError.duplicateComputeRunId.inj h)
      (duplicateElems_nodup xs)
  · constructor
    · intro hm
      obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm
      cases CleanRoomError.duplicateComputeRunId.inj heq
      exact (mem_duplicateElems_iff xs rid).mp hr
    · intro hge
      exact List.mem_map.mpr ⟨rid, (mem_duplicateElems_iff xs rid).mpr hge, rfl⟩

end CleanRoomRefinement

end ArdaSpecification.Refinement
