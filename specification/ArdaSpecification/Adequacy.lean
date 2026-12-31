module

public import LeanIntent.Progress
public import LeanIntent.TrivialWitnesses
public import ArdaSpecification.Codes
public import ArdaSpecification.Healthy
public import ArdaSpecification.Records
import all Init.Prelude

@[expose] public section

namespace ArdaSpecification.Adequacy

open LeanIntent
open Arda
open ArdaSpecification.Codes
open ArdaSpecification.Healthy
open ArdaSpecification.Records

section GenericHelpers

theorem declProd_clock_split {n : Lean.Name} {ps a rest : Ty}
    (hne : n ≠ Clock.codeName)
    (k : ArgClock [.decl n ps (.prod a rest)])
    (hk : (∃ xs ys, xs ≠ ys ∧ k.read xs = k.read ys) ∨ k.InClock)
    (x y1 y2 : (Ty.decl n ps (.prod a rest)).denote)
    (h1 : x.1 = y1.1) (h2 : x.2 = y2.2) :
    k.read (x, ()) = k.read (y1, ()) ∨ k.read (x, ()) = k.read (y2, ()) := by
  rcases k with ⟨p, path, reading⟩
  cases path with
  | there q => cases q
  | here q =>
    cases q with
    | self =>
      cases reading with
      | value =>
        rcases hk with ⟨⟨u, ⟨⟩⟩, ⟨v, ⟨⟩⟩, hne', heq⟩ | ⟨_, _, heq⟩
        · exact absurd (Prod.ext heq rfl) hne'
        · cases heq; exact absurd rfl hne
      | count cnt => cases cnt
    | fields _ fp =>
      cases fp with
      | step st fp' =>
        cases st with
        | decl =>
          cases fp' with
          | head _ q' =>
            exact Or.inl (by
              simp [ArgClock.read, Place.ArgPath.read, Place.Path.get, Place.FieldPath.get,
                Place.Step.iso, Iso.refl, h1])
          | tail _ fp'' =>
            exact Or.inr (by
              simp [ArgClock.read, Place.ArgPath.read, Place.Path.get, Place.FieldPath.get,
                Place.Step.iso, Iso.refl, h2])
          | step st' _ => cases st'

theorem list_nodup_iff_count_le_one {α : Type} [DecidableEq α] (xs : List α) :
    xs.Nodup ↔ ∀ x, xs.count x ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons, ih]
    constructor
    · rintro ⟨hna, hrest⟩ x
      by_cases hxa : x = a
      · subst hxa
        have hzero : rest.count x = 0 := List.count_eq_zero.mpr hna
        simp [hzero]
      · rw [List.count_cons_of_ne (Ne.symm hxa)]
        exact hrest x
    · intro h
      refine ⟨?_, fun x => ?_⟩
      · intro hmem
        have hpos : 0 < rest.count a := List.count_pos_iff.mpr hmem
        have hle := h a
        simp at hle
        omega
      · have hle := h x
        by_cases hxa : x = a
        · subst hxa
          simp at hle
          omega
        · rw [List.count_cons_of_ne (Ne.symm hxa)] at hle
          exact hle

theorem exists_count_ge_two_of_not_nodup {α : Type} [DecidableEq α] {xs : List α}
    (h : ¬ xs.Nodup) : ∃ x, xs.count x ≥ 2 := by
  rw [list_nodup_iff_count_le_one] at h
  have ⟨x, hx⟩ := Classical.not_forall.mp h
  exact ⟨x, by omega⟩

theorem not_nodup_of_count_ge_two {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (hc : xs.count x ≥ 2) : ¬ xs.Nodup := by
  intro hn
  have hle := (list_nodup_iff_count_le_one xs).mp hn x
  omega

theorem not_nodup_of_getElem_eq {α : Type} {xs : List α} {i j : Nat}
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j) (heq : xs[i] = xs[j]) :
    ¬ xs.Nodup := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons a rest ih =>
    intro hnodup
    rw [List.nodup_cons] at hnodup
    cases i with
    | zero =>
      cases j with
      | zero => exact hne rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnodup.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact hnodup.1 (heq.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (fun h => hne (congrArg Nat.succ h)) heq hnodup.2

theorem exists_getElem_eq_of_not_nodup {α : Type} {xs : List α} (h : ¬ xs.Nodup) :
    ∃ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j ∧ xs[i] = xs[j] := by
  induction xs with
  | nil => exact absurd List.nodup_nil h
  | cons a rest ih =>
    by_cases hmem : a ∈ rest
    · obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, by omega, by simpa using heq.symm⟩
    · have hrest : ¬ rest.Nodup := fun hr => h (List.nodup_cons.mpr ⟨hmem, hr⟩)
      obtain ⟨i, j, hi, hj, hne, heq⟩ := ih hrest
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj, by omega, by simpa using heq⟩

def isPrefixBool {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefixBool as bs

def isInfixBool {α : Type} [BEq α] (needle : List α) : List α → Bool
  | [] => needle.isEmpty
  | x :: xs => isPrefixBool needle (x :: xs) || isInfixBool needle xs

theorem isPrefixBool_eq_true_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    isPrefixBool xs ys = true ↔ xs <+: ys := by
  induction xs generalizing ys with
  | nil => simp [isPrefixBool]
  | cons a as ih =>
    cases ys with
    | nil => simp [isPrefixBool]
    | cons b bs =>
      simp [isPrefixBool, ih]

theorem isInfixBool_eq_true_iff {α : Type} [DecidableEq α] (needle haystack : List α) :
    isInfixBool needle haystack = true ↔ needle <:+: haystack := by
  induction haystack with
  | nil =>
    cases needle <;> simp [isInfixBool]
  | cons x xs ih =>
    simp only [isInfixBool, Bool.or_eq_true, isPrefixBool_eq_true_iff, ih]
    constructor
    · rintro (⟨t, ht⟩ | ⟨s, t, hst⟩)
      · exact ⟨[], t, by simpa using ht⟩
      · exact ⟨x :: s, t, by simpa [List.cons_append] using congrArg (x :: ·) hst⟩
    · rintro ⟨s, t, hst⟩
      cases s with
      | nil =>
        exact Or.inl ⟨t, by simpa using hst⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at hst
        exact Or.inr ⟨ys, t, hst.2⟩

theorem healthy_nonBlankText_iff (s : String) :
    Healthy.nonBlankText s ↔ Records.HasNonWhitespace s := Iff.rfl

theorem healthy_sha256Digest_iff (s : String) :
    Healthy.sha256Digest s ↔ Records.IsSha256Hex s := Iff.rfl

theorem healthy_splitSlashSegments_eq (cs : List Char) :
    Healthy.splitSlashSegments cs = Records.splitSlash cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [Healthy.splitSlashSegments, Records.splitSlash, ih]
    cases Records.splitSlash rest <;> rfl

theorem healthy_targetSlugChar_iff (c : Char) :
    Healthy.targetSlugChar c ↔ Records.IsTargetSlugChar c := Iff.rfl

theorem healthy_hasDotGitSuffixCI_iff (seg : List Char) :
    Healthy.hasDotGitSuffixCI seg ↔ Records.EndsWithDotGitCI seg := Iff.rfl

theorem healthy_canonicalTargetSegment_iff (seg : List Char) :
    Healthy.canonicalTargetSegment seg ↔ Records.ValidTargetSegment seg := Iff.rfl

theorem healthy_canonicalExternalTarget_iff (s : String) :
    Healthy.canonicalExternalTarget s ↔ Records.ValidCanonicalTarget s := by
  unfold Healthy.canonicalExternalTarget Records.ValidCanonicalTarget
  rw [healthy_splitSlashSegments_eq]
  cases Records.splitSlash s.toList with
  | nil => exact Iff.rfl
  | cons a rest =>
    cases rest with
    | nil => exact healthy_canonicalTargetSegment_iff a
    | cons b rest' =>
      cases rest' with
      | nil =>
        simp only [healthy_canonicalTargetSegment_iff]
      | cons _ _ => exact Iff.rfl

theorem healthy_isSelfTargetArda_iff (s : String) :
    Healthy.isSelfTargetArda s ↔ Records.IsArdaTarget s := Iff.rfl

theorem mem_of_mem_splitSlash {cs seg : List Char} {c : Char}
    (hseg : seg ∈ Records.splitSlash cs) (hc : c ∈ seg) : c ∈ cs := by
  induction cs generalizing seg with
  | nil =>
    simp only [Records.splitSlash, List.mem_singleton] at hseg
    subst hseg
    cases hc
  | cons x rest ih =>
    unfold Records.splitSlash at hseg
    cases hxb : (x == '/') with
    | true =>
      simp only [hxb, ↓reduceIte, List.mem_cons] at hseg
      rcases hseg with rfl | hmem
      · cases hc
      · exact List.mem_cons_of_mem x (ih hmem hc)
    | false =>
      simp only [hxb, Bool.false_eq_true, ↓reduceIte] at hseg
      cases hsp : Records.splitSlash rest with
      | nil =>
        rw [hsp] at hseg
        simp only [List.mem_singleton] at hseg
        subst hseg
        simp only [List.mem_singleton] at hc
        subst hc
        exact List.mem_cons_self
      | cons s ss =>
        rw [hsp] at hseg
        simp only [List.mem_cons] at hseg
        rcases hseg with rfl | hmem
        · rcases List.mem_cons.mp hc with rfl | hcs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (ih (hsp ▸ List.mem_cons_self) hcs)
        · exact List.mem_cons_of_mem x (ih (hsp ▸ List.mem_cons_of_mem s hmem) hc)

theorem hasNonWhitespace_of_targetSlugChar {c : Char} (hc : IsTargetSlugChar c) :
    c.isWhitespace = false ∧ 32 ≤ c.toNat ∧ c.toNat ≠ 127 := by
  have hbounds : 45 ≤ c.toNat ∧ c.toNat ≤ 122 := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl | rfl | rfl
    · exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans h2 (by decide)⟩
    · exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans h2 (by decide)⟩
    · exact ⟨Nat.le_trans (by decide) h1, Nat.le_trans h2 (by decide)⟩
    · decide
    · decide
    · decide
  refine ⟨?_, by omega, by omega⟩
  have hws : ∀ ch : Char, ch.isWhitespace = true → ch.toNat < 45 := by
    intro ch h
    unfold Char.isWhitespace at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> decide
  cases hb : c.isWhitespace with
  | false => rfl
  | true =>
    have hlt := hws c hb
    omega

theorem hasNonWhitespace_of_validCanonicalTarget {s : String}
    (h : ValidCanonicalTarget s) : HasNonWhitespace s := by
  unfold ValidCanonicalTarget at h
  cases hsp : Records.splitSlash s.toList with
  | nil => rw [hsp] at h; exact False.elim h
  | cons a rest =>
    cases rest with
    | nil =>
      rw [hsp] at h
      cases ha : a with
      | nil => exact absurd ha h.1
      | cons c cs =>
        have hcmem : c ∈ s.toList :=
          mem_of_mem_splitSlash (hsp ▸ List.mem_cons_self) (ha ▸ List.mem_cons_self)
        have hcslug : IsTargetSlugChar c := h.2.2.2.2 c (ha ▸ List.mem_cons_self)
        exact ⟨c, hcmem, hasNonWhitespace_of_targetSlugChar hcslug⟩
    | cons b rest' =>
      cases rest' with
      | nil =>
        rw [hsp] at h
        cases ha : a with
        | nil => exact absurd ha h.1.1
        | cons c cs =>
          have hcmem : c ∈ s.toList :=
            mem_of_mem_splitSlash (hsp ▸ List.mem_cons_self) (ha ▸ List.mem_cons_self)
          have hcslug : IsTargetSlugChar c := h.1.2.2.2.2 c (ha ▸ List.mem_cons_self)
          exact ⟨c, hcmem, hasNonWhitespace_of_targetSlugChar hcslug⟩
      | cons _ _ => rw [hsp] at h; exact False.elim h

def isTargetSlugCharBool (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') ||
  ('A' ≤ c && c ≤ 'Z') ||
  ('0' ≤ c && c ≤ '9') ||
  c == '.' || c == '_' || c == '-'

def endsWithDotGitCIBool (seg : List Char) : Bool :=
  match (seg.map Char.toLower).reverse with
  | c1 :: c2 :: c3 :: c4 :: _ => c1 == 't' && c2 == 'i' && c3 == 'g' && c4 == '.'
  | _ => false

def isTargetSlugSegmentBool (seg : List Char) : Bool :=
  !seg.isEmpty &&
  seg != ['.'] &&
  seg != ['.', '.'] &&
  !endsWithDotGitCIBool seg &&
  seg.all isTargetSlugCharBool

def isCanonicalTargetBool (s : String) : Bool :=
  match Records.splitSlash s.toList with
  | [slug] => isTargetSlugSegmentBool slug
  | [owner, repo] => isTargetSlugSegmentBool owner && isTargetSlugSegmentBool repo
  | _ => false

theorem isTargetSlugCharBool_eq_true_iff (c : Char) :
    isTargetSlugCharBool c = true ↔ IsTargetSlugChar c := by
  unfold isTargetSlugCharBool IsTargetSlugChar
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc]

theorem endsWithDotGitCIBool_eq_true_iff (seg : List Char) :
    endsWithDotGitCIBool seg = true ↔ EndsWithDotGitCI seg := by
  unfold endsWithDotGitCIBool EndsWithDotGitCI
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

theorem isTargetSlugSegmentBool_eq_true_iff (seg : List Char) :
    isTargetSlugSegmentBool seg = true ↔ ValidTargetSegment seg := by
  unfold isTargetSlugSegmentBool ValidTargetSegment
  cases seg with
  | nil => simp
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      bne_iff_ne, ne_eq, Bool.not_eq_true', List.all_eq_true, isTargetSlugCharBool_eq_true_iff,
      List.cons_ne_nil, not_false_eq_true, true_and]
    have hgit : endsWithDotGitCIBool (c :: cs) = false ↔ ¬ EndsWithDotGitCI (c :: cs) := by
      rw [← endsWithDotGitCIBool_eq_true_iff]
      cases endsWithDotGitCIBool (c :: cs) <;> simp
    rw [hgit]
    simp only [and_assoc]

theorem isCanonicalTargetBool_eq_true_iff (s : String) :
    isCanonicalTargetBool s = true ↔ ValidCanonicalTarget s := by
  unfold isCanonicalTargetBool ValidCanonicalTarget
  cases Records.splitSlash s.toList with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => exact isTargetSlugSegmentBool_eq_true_iff a
    | cons b rest' =>
      cases rest' with
      | nil => simp [Bool.and_eq_true, isTargetSlugSegmentBool_eq_true_iff]
      | cons _ _ => simp

theorem validCanonicalTarget_of_bool {s : String} (h : isCanonicalTargetBool s = true) :
    ValidCanonicalTarget s :=
  (isCanonicalTargetBool_eq_true_iff s).mp h

theorem not_validCanonicalTarget_of_bool {s : String} (h : isCanonicalTargetBool s = false) :
    ¬ ValidCanonicalTarget s := by
  intro hv
  have ht := (isCanonicalTargetBool_eq_true_iff s).mpr hv
  rw [h] at ht
  cases ht

theorem healthy_readingRank_eq (st : PriorArtState) :
    Healthy.readingRank st = Records.priorArtRank st := by
  cases st <;> rfl

theorem healthy_containsTokenCI_iff (m t : String) :
    Healthy.containsTokenCI m t ↔ Records.ContainsMarker m t := Iff.rfl

theorem healthy_sumDurationsMs_eq (es : List ComputeEntry) :
    Healthy.sumDurationsMs es = Records.itemizedDurationMs es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [Healthy.sumDurationsMs, Records.itemizedDurationMs, ih]

theorem healthy_minRefereesFor_eq (o : OutcomeKind) :
    Healthy.minRefereesFor o = Records.requiredMinReferees o := by
  cases o <;> rfl

theorem healthy_disallowedStatusFor_iff (o : OutcomeKind) (s : EpistemicStatus) :
    Healthy.disallowedStatusFor o s ↔ Records.ForbiddenStatusFor o s := by
  cases o <;> exact Iff.rfl

theorem healthy_safePathChar_iff (c : Char) :
    Healthy.safePathChar c ↔ Records.IsSafePathChar c := Iff.rfl

theorem healthy_safePathSegment_iff (seg : List Char) :
    Healthy.safePathSegment seg ↔ Records.SafePathSegment seg := Iff.rfl

theorem healthy_safeRelativePath_iff (p : String) :
    Healthy.safeRelativePath p ↔ Records.SafeRelativePath p := by
  unfold Healthy.safeRelativePath Records.SafeRelativePath
  dsimp only
  rw [healthy_splitSlashSegments_eq]
  simp only [healthy_safePathSegment_iff]

def isSafePathCharBool (c : Char) : Bool :=
  32 ≤ c.toNat && c.toNat ≤ 126 && c != '/' && c != ':' && c != '\\'

def isSafePathSegmentBool (seg : List Char) : Bool :=
  !seg.isEmpty &&
  seg != ['.'] &&
  seg != ['.', '.'] &&
  (seg.head?.map (!·.isWhitespace)).getD false &&
  (seg.reverse.head?.map (!·.isWhitespace)).getD false &&
  seg.all isSafePathCharBool

def isSafeRelativePathBool (p : String) : Bool :=
  let segs := Records.splitSlash p.toList
  !segs.isEmpty && segs.all isSafePathSegmentBool

theorem isSafePathCharBool_eq_true_iff (c : Char) :
    isSafePathCharBool c = true ↔ IsSafePathChar c := by
  unfold isSafePathCharBool IsSafePathChar
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, and_assoc]

theorem isSafePathSegmentBool_eq_true_iff (seg : List Char) :
    isSafePathSegmentBool seg = true ↔ SafePathSegment seg := by
  unfold isSafePathSegmentBool SafePathSegment
  cases seg with
  | nil => simp
  | cons c cs =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      bne_iff_ne, ne_eq, List.head?_cons, Option.map_some, Option.getD_some,
      Bool.not_eq_true', List.all_eq_true, isSafePathCharBool_eq_true_iff,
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

theorem isSafeRelativePathBool_eq_true_iff (p : String) :
    isSafeRelativePathBool p = true ↔ SafeRelativePath p := by
  unfold isSafeRelativePathBool SafeRelativePath
  dsimp only
  cases Records.splitSlash p.toList <;> simp [isSafePathSegmentBool_eq_true_iff]

theorem safeRelativePath_of_bool {p : String} (h : isSafeRelativePathBool p = true) :
    SafeRelativePath p :=
  (isSafeRelativePathBool_eq_true_iff p).mp h

theorem not_safeRelativePath_of_bool {p : String} (h : isSafeRelativePathBool p = false) :
    ¬ SafeRelativePath p := by
  intro hv
  have ht := (isSafeRelativePathBool_eq_true_iff p).mpr hv
  rw [h] at ht
  cases ht

theorem healthy_allowedArtifactKind_iff (sk : StageKind) (ak : ArtifactKind) :
    Healthy.allowedArtifactKind sk ak ↔ Records.AllowedArtifactKind sk ak := by
  cases sk <;> cases ak <;> exact Iff.rfl

theorem healthy_countRunChar_eq (ch : Char) (cs : List Char) :
    Healthy.countRunChar ch cs = Records.countLeadingChar ch cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [Healthy.countRunChar, Records.countLeadingChar, ih]

theorem healthy_lineNoBacktick_eq (cs : List Char) :
    Healthy.lineNoBacktick cs = Records.lineHasNoBacktick cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases h1 : c = '\n'
    · subst h1; rfl
    · by_cases h2 : c = '`'
      · subst h2; rfl
      · simp [Healthy.lineNoBacktick, Records.lineHasNoBacktick, ih]

theorem healthy_skipToNextLine_eq (cs : List Char) :
    Healthy.skipToNextLine cs = Records.dropToNextLine cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [Healthy.skipToNextLine, Records.dropToNextLine, ih]

theorem healthy_blankLineRest_eq (cs : List Char) :
    Healthy.blankLineRest cs = Records.isBlankLineRest cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [Healthy.blankLineRest, Records.isBlankLineRest, ih]

theorem healthy_atBlankLine_eq (cs : List Char) :
    Healthy.atBlankLine cs = Records.startsWithBlankLine cs := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    by_cases h1 : c = '\n'
    · subst h1; simp [Healthy.atBlankLine, Records.startsWithBlankLine, healthy_blankLineRest_eq]
    · by_cases h2 : c = '\r'
      · subst h2
        cases rest with
        | nil => rfl
        | cons c2 rest2 =>
          by_cases h3 : c2 = '\n'
          · subst h3; simp [Healthy.atBlankLine, Records.startsWithBlankLine, healthy_blankLineRest_eq]
          · simp [Healthy.atBlankLine, Records.startsWithBlankLine, h3]
      · simp [Healthy.atBlankLine, Records.startsWithBlankLine, h1, h2]

theorem healthy_stripLineIndent_eq (cs : List Char) :
    Healthy.stripLineIndent cs = Records.skipIndent cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih => simp [Healthy.stripLineIndent, Records.skipIndent, ih]

theorem healthy_closeBackticks_eq (fuel n : Nat) (cs : List Char) :
    Healthy.closeBackticks fuel n cs = Records.findClosingBackticks fuel n cs := by
  induction fuel generalizing cs with
  | zero => cases cs <;> rfl
  | succ fuel ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp [Healthy.closeBackticks, Records.findClosingBackticks,
        healthy_countRunChar_eq, healthy_atBlankLine_eq, ih]

theorem healthy_closeFence_eq (fuel : Nat) (ch : Char) (minLen : Nat) (cs : List Char) :
    Healthy.closeFence fuel ch minLen cs = Records.findClosingFence fuel ch minLen cs := by
  induction fuel generalizing cs with
  | zero => cases cs <;> rfl
  | succ fuel ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp only [Healthy.closeFence, Records.findClosingFence,
        healthy_stripLineIndent_eq, healthy_countRunChar_eq,
        healthy_blankLineRest_eq, healthy_skipToNextLine_eq]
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

theorem healthy_hasBangFramingAux_eq (fuel : Nat) (atLineStart : Bool)
    (prev : Option Char) (cs : List Char) :
    Healthy.hasBangFramingAux fuel atLineStart prev cs =
      Records.hasExclamationFramingAux fuel atLineStart prev cs := by
  induction fuel generalizing atLineStart prev cs with
  | zero => cases cs <;> rfl
  | succ fuel ih =>
    cases cs with
    | nil => rfl
    | cons c rest =>
      simp only [Healthy.hasBangFramingAux, Records.hasExclamationFramingAux,
        healthy_countRunChar_eq, healthy_lineNoBacktick_eq, healthy_skipToNextLine_eq,
        healthy_closeFence_eq, healthy_closeBackticks_eq]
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

theorem healthy_hasBangFraming_eq (s : String) :
    Healthy.hasBangFraming s = Records.HasExclamationFraming s :=
  healthy_hasBangFramingAux_eq s.toList.length true none s.toList

theorem healthy_supportingStatusFor_iff (o : OutcomeKind) (s : EpistemicStatus) :
    Healthy.supportingStatusFor o s ↔ Records.QualifyingStatusFor o s := by
  cases o <;> exact Iff.rfl

theorem verdicts_all_false_fn {A B : Type} [HasCode A] [HasCode B]
    (hconst : ∀ v, ∃ b : B, Degenerate.constantSubject (W := A → B) v = fun _ => b)
    (hnoProj : ArgProj.all (Covered.sig (W := A → B)).out (Covered.sig (W := A → B)).args = [])
    (r : IntentRecord (A → B))
    (hnoConst : ∀ b : B, ¬ r.Meets (fun _ => b)) :
    Verdicts r (List.replicate (degenerate (A → B)).length false) := by
  rw [verdicts_correct]
  refine ⟨by simp, fun i hbi hd => ?_⟩
  simp only [List.getElem_replicate, Bool.false_eq_true, false_iff, not_exists, not_and]
  intro w hIs hDom hProps
  have hMeets : r.Meets w := ⟨hDom, hProps⟩
  cases hdeg : (degenerate (A → B))[i] with
  | const v =>
    rw [hdeg] at hIs
    subst hIs
    obtain ⟨b, hbEq⟩ := hconst v
    rw [hbEq] at hMeets
    exact hnoConst b hMeets
  | others =>
    rw [hdeg] at hIs
    obtain ⟨v, _, _, rfl⟩ := hIs
    obtain ⟨b, hbEq⟩ := hconst v
    rw [hbEq] at hMeets
    exact hnoConst b hMeets
  | proj p =>
    have hp : p ∈ ArgProj.all (Covered.sig (W := A → B)).out (Covered.sig (W := A → B)).args :=
      ArgProj.mem_all p
    rw [hnoProj] at hp
    exact nomatch hp

theorem witnessVerdicts_whole_all_false_fn {A B : Type} [HasCode A] [HasCode B]
    (hstray : (Covered.sig (W := A → B)).strayClock = false)
    (hargsLen : (Covered.sig (W := A → B)).args.length = 1)
    (hconst : ∀ v, ∃ b : B, Degenerate.constantSubject (W := A → B) v = fun _ => b)
    (hnoProj : ArgProj.all (Covered.sig (W := A → B)).out (Covered.sig (W := A → B)).args = [])
    (r : IntentRecord (A → B)) (hdom : r.dom = []) (c : Clause (A → B))
    (hnoConst : ∀ b : B, ¬ c.holds (fun _ => b))
    (hnoClock : ∀ k ∈ (Covered.sig (W := A → B)).clocks,
      ∃ xs ys : Sig.Args (Covered.sig (W := A → B)).args,
        k.read xs = k.read ys ∧
        ∀ f : A → B, c.holds f →
          ((Covered.iso (W := A → B)).to f).apply xs ≠ ((Covered.iso (W := A → B)).to f).apply ys) :
    WitnessVerdicts (Pair.whole r c) (List.replicate (witnesses (A → B)).length false) := by
  have hConstFail : ∀ w : A → B, Witness.Constant w → ¬ c.holds w := by
    rintro w ⟨v, rfl⟩ hc
    obtain ⟨b, hbEq⟩ := hconst v
    rw [hbEq] at hc
    exact hnoConst b hc
  have hTableFail : ¬ (Witness.table : Witness (Covered.sig (W := A → B))).Meets (Pair.whole r c) := by
    intro ht
    obtain ⟨w, hcw, hpost⟩ := ht PUnit.unit trivial
    exact hConstFail w hcw (hpost (IntentRecord.dom_of_nil hdom w))
  rw [witnessVerdicts_correct]
  refine ⟨hstray, by simp, fun i _ hd => ?_⟩
  simp only [List.getElem_replicate, Bool.false_eq_true, false_iff]
  have hmem : (witnesses (A → B))[i] ∈ witnesses (A → B) := List.getElem_mem hd
  cases hw : (witnesses (A → B))[i] with
  | vacuous =>
    intro hv
    exact hTableFail (Witness.table_meets_of_vacuous hv)
  | table =>
    exact hTableFail
  | blind j =>
    have hmem' : Witness.blind j ∈ (Covered.sig (W := A → B)).witnesses := by
      rw [← hw]
      exact hmem
    rcases (Sig.mem_witnesses_iff _).mp hmem' with h | h | ⟨hlen, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · cases h
    · cases h
    · omega
    · cases h
    · cases h
  | fixed d =>
    intro ⟨w, hIs, hMet⟩
    have hc := hMet PUnit.unit trivial (IntentRecord.dom_of_nil hdom w)
    cases d with
    | const v =>
      exact hConstFail w ⟨v, hIs⟩ hc
    | others =>
      obtain ⟨v, _, _, rfl⟩ := hIs
      exact hConstFail _ ⟨v, rfl⟩ hc
    | proj p =>
      have hp : p ∈ ArgProj.all (Covered.sig (W := A → B)).out (Covered.sig (W := A → B)).args :=
        ArgProj.mem_all p
      rw [hnoProj] at hp
      exact nomatch hp
  | timed k =>
    have hmem' : Witness.timed k ∈ (Covered.sig (W := A → B)).witnesses := by
      rw [← hw]
      exact hmem
    have hk : k ∈ (Covered.sig (W := A → B)).clocks := by
      rcases (Sig.mem_witnesses_iff _).mp hmem' with h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨k', hk', heq⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases heq
        exact (Sig.mem_clocks_iff k).mpr hk'
    intro ht
    obtain ⟨w, htb, hpost⟩ := ht PUnit.unit trivial
    have hcw := hpost (IntentRecord.dom_of_nil hdom w)
    obtain ⟨xs, ys, hread, hneq⟩ := hnoClock k hk
    exact hneq w hcw (htb xs ys hread)

end GenericHelpers

section SeedsAdequacy

theorem validSeedLedger_iff_healthy (ledger : SeedLedger) :
    ValidSeedLedger ledger ↔ HealthySeedLedger ledger := Iff.rfl

theorem seedRefusal_classified (ledger : SeedLedger) (err : SeedError)
    (h : SeedRefusal ledger err) : ¬ HealthySeedLedger ledger := by
  intro ⟨hne, horig, hnodup, hret, hmono⟩
  cases h with
  | emptySeedLedger he hr =>
    rcases hne with h1 | h2
    · exact h1 he
    · exact h2 hr
  | blankSeedOrigin hmem hnb => exact hnb (horig _ hmem)
  | @duplicateSeed i j hi hj hneIdx hseed _ =>
    have hi' : i < (ledger.entries.map (·.seed)).length := by simp [hi]
    have hj' : j < (ledger.entries.map (·.seed)).length := by simp [hj]
    exact not_nodup_of_getElem_eq hi' hj' hneIdx (by simp [hseed]) hnodup
  | @crossNamespaceCollision i j hi hj hneIdx hseed _ =>
    have hi' : i < (ledger.entries.map (·.seed)).length := by simp [hi]
    have hj' : j < (ledger.entries.map (·.seed)).length := by simp [hj]
    exact not_nodup_of_getElem_eq hi' hj' hneIdx (by simp [hseed]) hnodup
  | retiredHoldoutReuse hmem hre => exact hret _ hmem hre
  | retiredHoldoutDropped hprev hnot => exact hnot (hmono _ hprev)

theorem validSeedLedger_and_refusal_disjoint {ledger : SeedLedger} {err : SeedError}
    (hv : ValidSeedLedger ledger) (hr : SeedRefusal ledger err) : False :=
  seedRefusal_classified ledger err hr hv

theorem validSeedLedger_total (ledger : SeedLedger) :
    ValidSeedLedger ledger ∨ ∃ err, SeedRefusal ledger err := by
  by_cases hne : ledger.entries = [] ∧ ledger.retiredHoldoutSeeds = []
  · exact .inr ⟨.emptySeedLedger, .emptySeedLedger hne.1 hne.2⟩
  have hnonempty : ledger.entries ≠ [] ∨ ledger.retiredHoldoutSeeds ≠ [] :=
    Classical.not_and_iff_not_or_not.mp hne
  by_cases horig : ∀ e ∈ ledger.entries, HasNonWhitespace e.origin
  · by_cases hnodup : (ledger.entries.map (·.seed)).Nodup
    · by_cases hret : ∀ e ∈ ledger.entries, e.seed ∉ ledger.retiredHoldoutSeeds
      · by_cases hmono : ∀ s ∈ ledger.previousRetiredHoldoutSeeds, s ∈ ledger.retiredHoldoutSeeds
        · exact .inl ⟨hnonempty, horig, hnodup, hret, hmono⟩
        · obtain ⟨s, hs⟩ := Classical.not_forall.mp hmono
          obtain ⟨hprev, hnot⟩ := Classical.not_imp.mp hs
          exact .inr ⟨.retiredHoldoutDropped s, .retiredHoldoutDropped hprev hnot⟩
      · have ⟨e, he⟩ := Classical.not_forall.mp hret
        have ⟨hmem, hre⟩ := Classical.not_imp.mp he
        exact .inr ⟨.retiredHoldoutReuse e.seed, .retiredHoldoutReuse hmem (Classical.not_not.mp hre)⟩
    · obtain ⟨i, j, hi', hj', hneIdx, hseed'⟩ := exists_getElem_eq_of_not_nodup hnodup
      have hi : i < ledger.entries.length := by simpa using hi'
      have hj : j < ledger.entries.length := by simpa using hj'
      have hseed : ledger.entries[i].seed = ledger.entries[j].seed := by simpa using hseed'
      by_cases hns : ledger.entries[i].seedNamespace = ledger.entries[j].seedNamespace
      · exact .inr ⟨_, .duplicateSeed hi hj hneIdx hseed hns⟩
      · exact .inr ⟨_, .crossNamespaceCollision hi hj hneIdx hseed hns⟩
  · have ⟨e, he⟩ := Classical.not_forall.mp horig
    have ⟨hmem, hnb⟩ := Classical.not_imp.mp he
    exact .inr ⟨.blankSeedOrigin e.seed, .blankSeedOrigin hmem hnb⟩

def sampleValidSeeds : SeedLedger where
  entries :=
    [ ⟨101, .exploratory, "exp-01"⟩
    , ⟨202, .blindHoldout, "hold-01"⟩ ]
  retiredHoldoutSeeds := [999]
  previousRetiredHoldoutSeeds := [999]

def sampleBadSeedsOrigin : SeedLedger where
  entries :=
    [ ⟨101, .exploratory, ""⟩
    , ⟨202, .blindHoldout, "hold-01"⟩ ]
  retiredHoldoutSeeds := [999]
  previousRetiredHoldoutSeeds := [999]

def sampleBadSeedsRetired : SeedLedger where
  entries :=
    [ ⟨101, .exploratory, "exp-01"⟩
    , ⟨202, .blindHoldout, "hold-01"⟩ ]
  retiredHoldoutSeeds := [101, 999]
  previousRetiredHoldoutSeeds := [999]

def sampleBadSeedsTwoDefects : SeedLedger where
  entries :=
    [ ⟨101, .exploratory, ""⟩
    , ⟨101, .blindHoldout, "hold-01"⟩ ]
  retiredHoldoutSeeds := [101]
  previousRetiredHoldoutSeeds := [999]

theorem sampleValidSeeds_valid : ValidSeedLedger sampleValidSeeds := by
  refine ⟨.inl (by decide), ?_, by decide, ?_, fun _ hs => hs⟩
  · intro e he
    simp only [sampleValidSeeds, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨'e', by decide, by decide⟩
    · exact ⟨'h', by decide, by decide⟩
  · intro e he
    simp only [sampleValidSeeds, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide

theorem sampleBadSeedsOrigin_refusal :
    SeedRefusal sampleBadSeedsOrigin (.blankSeedOrigin 101) :=
  .blankSeedOrigin (e := ⟨101, .exploratory, ""⟩) (by decide) (by rintro ⟨c, hc, _⟩; simp at hc)

theorem sampleBadSeedsRetired_refusal :
    SeedRefusal sampleBadSeedsRetired (.retiredHoldoutReuse 101) :=
  .retiredHoldoutReuse (e := ⟨101, .exploratory, "exp-01"⟩) (by decide) (by decide)

theorem sampleBadSeedsTwoDefects_collision :
    SeedRefusal sampleBadSeedsTwoDefects (.crossNamespaceCollision 101) :=
  .crossNamespaceCollision (i := 0) (j := 1) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem sampleBadSeedsTwoDefects_retired :
    SeedRefusal sampleBadSeedsTwoDefects (.retiredHoldoutReuse 101) :=
  .retiredHoldoutReuse (e := ⟨101, .exploratory, ""⟩) (by decide) (by decide)

theorem exists_seedRefusal_of_not_valid (ledger : SeedLedger) (h : ¬ ValidSeedLedger ledger) :
    ∃ err, SeedRefusal ledger err :=
  (validSeedLedger_total ledger).resolve_left h

noncomputable def validateSeedsModelWith (err : SeedError)
    (_herr : SeedRefusal sampleBadSeedsTwoDefects err) : ValidateSeedsFn :=
  open Classical in
  fun ledger =>
    if ledger = sampleBadSeedsTwoDefects then
      .refused err []
    else if h : ValidSeedLedger ledger then
      .admitted
    else
      .refused (Classical.choose (exists_seedRefusal_of_not_valid ledger h)) []

noncomputable def validateSeedsModel : ValidateSeedsFn :=
  validateSeedsModelWith (.crossNamespaceCollision 101) sampleBadSeedsTwoDefects_collision

theorem validateSeedsModelWith_meets (err : SeedError)
    (herr : SeedRefusal sampleBadSeedsTwoDefects err) :
    validateSeedsRecord.Meets (validateSeedsModelWith err herr) := by
  refine ⟨(fun _ h => nomatch h), fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro ledger
    dsimp [validateSeedsModelWith]
    split
    · next heq =>
      subst heq
      exact ⟨(fun h => by cases h), (fun hv => absurd hv (fun h => validSeedLedger_and_refusal_disjoint h herr))⟩
    · split
      · next hv => exact ⟨fun _ => hv, fun _ => rfl⟩
      · next hnv => exact ⟨(fun h => by cases h), (fun hv => absurd hv hnv)⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro ledger primary extras hres
    dsimp [validateSeedsModelWith] at hres
    split at hres
    · next heq =>
      cases hres
      subst heq
      exact ⟨herr, fun _ h => nomatch h⟩
    · split at hres
      · cases hres
      · next hnv =>
        cases hres
        exact ⟨Classical.choose_spec (exists_seedRefusal_of_not_valid ledger hnv), fun _ h => nomatch h⟩
  exact nomatch hp

theorem validateSeedsModel_meets : validateSeedsRecord.Meets validateSeedsModel :=
  validateSeedsModelWith_meets (.crossNamespaceCollision 101) sampleBadSeedsTwoDefects_collision

theorem validateSeeds_o2 : O2 validateSeedsRecord := by
  refine (o2_correct _).mpr ⟨⟨validateSeedsModel, (fun _ h => nomatch h)⟩, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨sampleValidSeeds, sampleValidSeeds_valid⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨(sampleBadSeedsOrigin, .blankSeedOrigin 101), sampleBadSeedsOrigin_refusal⟩
  exact nomatch hp

theorem validateSeeds_o2Run : O2Run validateSeedsRecord :=
  o2Run_of_meets validateSeedsModel_meets

theorem validateSeeds_o3 : O3 validateSeedsRecord := by
  refine (o3_correct _).mpr fun c hc => ?_
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .admitted, fun h => ?_⟩
    exact validSeedLedger_and_refusal_disjoint ((h sampleBadSeedsOrigin).mp rfl) sampleBadSeedsOrigin_refusal
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .refused .emptySeedLedger [], fun h => ?_⟩
    exact validSeedLedger_and_refusal_disjoint sampleValidSeeds_valid
      (h sampleValidSeeds .emptySeedLedger [] rfl).1
  exact nomatch hc

theorem validateSeeds_o4 : O4 validateSeedsRecord := o4_function _ rfl

def ValidateSeedsFreedom : Freedom ValidateSeedsFn :=
  .rel fun f g => ∀ ledger, f ledger = .admitted ↔ g ledger = .admitted

theorem validateSeeds_o5 : O5 validateSeedsRecord ValidateSeedsFreedom := by
  refine ⟨fun f g hf hg ledger => ?_, trivial⟩
  exact (hf.2 _ List.mem_cons_self ledger).trans (hg.2 _ List.mem_cons_self ledger).symm

theorem validateSeeds_not_o5_eq : ¬ O5 validateSeedsRecord .eq := by
  refine not_o5_eq validateSeedsModel_meets
    (validateSeedsModelWith_meets (.retiredHoldoutReuse 101) sampleBadSeedsTwoDefects_retired)
    fun heq => ?_
  have hdiff := congrFun heq sampleBadSeedsTwoDefects
  simp [validateSeedsModel, validateSeedsModelWith] at hdiff

theorem validateSeeds_const_fails (c : CheckVerdict SeedError) :
    ¬ validateSeedsRecord.Meets (fun _ => c) := by
  intro hm
  cases c with
  | admitted =>
    exact validSeedLedger_and_refusal_disjoint
      ((hm.2 _ List.mem_cons_self sampleBadSeedsOrigin).mp rfl)
      sampleBadSeedsOrigin_refusal
  | refused _ _ =>
    cases ((hm.2 _ List.mem_cons_self sampleValidSeeds).mpr sampleValidSeeds_valid)

theorem validateSeeds_verdicts :
    Verdicts validateSeedsRecord (List.replicate (degenerate ValidateSeedsFn).length false) := by
  exact verdicts_all_false_fn (fun v => ⟨(HasCode.iso (α := CheckVerdict SeedError)).inv v, rfl⟩)
    rfl validateSeedsRecord validateSeeds_const_fails

def validateSeedsDecidesClause : Clause ValidateSeedsFn :=
  ⟨"decides_valid_seeds", fun f => ∀ ledger, f ledger = .admitted ↔ ValidSeedLedger ledger⟩

theorem validateSeeds_oPair_whole :
    ∀ c ∈ validateSeedsRecord.props,
      OPair (Pair.whole validateSeedsRecord c) validateSeedsRecord.Meets :=
  fun c hc => (oPair_whole_iff _ _ _).mpr
    ⟨validateSeedsModel, validateSeedsModel_meets, fun _ => validateSeedsModel_meets.2 c hc⟩

def validateSeedsPerInputPair : Pair ValidateSeedsFn where
  Input := SeedLedger
  pre := fun _ => True
  post := fun ledger f => f ledger = .admitted ↔ ValidSeedLedger ledger

theorem validateSeeds_perInput_pairOf :
    validateSeedsRecord.PairOf validateSeedsDecidesClause validateSeedsPerInputPair :=
  ⟨List.mem_cons_self, fun f => by
    simp [IntentRecord.Dom, validateSeedsRecord, Pair.Met, validateSeedsPerInputPair,
      validateSeedsDecidesClause]⟩

theorem validateSeeds_perInput_oPair :
    OPair validateSeedsPerInputPair validateSeedsRecord.Meets :=
  (oPair_correct _ _).mpr ⟨⟨sampleValidSeeds, trivial⟩, fun ledger _ =>
    ⟨validateSeedsModel, validateSeedsModel_meets,
      validateSeedsModel_meets.2 _ List.mem_cons_self ledger⟩⟩

theorem seeds_eq_of_apply_eq (f : ValidateSeedsFn) (x y : SeedLedger)
    (h : ((Covered.iso (W := ValidateSeedsFn)).to f).apply ((HasCode.iso (α := SeedLedger)).to x, ()) =
         ((Covered.iso (W := ValidateSeedsFn)).to f).apply ((HasCode.iso (α := SeedLedger)).to y, ())) :
    f x = f y := by
  change (HasCode.iso (α := CheckVerdict SeedError)).to
      (f ((HasCode.iso (α := SeedLedger)).inv ((HasCode.iso (α := SeedLedger)).to x))) =
    (HasCode.iso (α := CheckVerdict SeedError)).to
      (f ((HasCode.iso (α := SeedLedger)).inv ((HasCode.iso (α := SeedLedger)).to y))) at h
  rw [Iso.inv_to, Iso.inv_to] at h
  have hinv := congrArg (HasCode.iso (α := CheckVerdict SeedError)).inv h
  rwa [Iso.inv_to, Iso.inv_to] at hinv

theorem validateSeeds_whole_witnessVerdicts :
    WitnessVerdicts (Pair.whole validateSeedsRecord validateSeedsDecidesClause)
      (List.replicate (witnesses ValidateSeedsFn).length false) := by
  refine witnessVerdicts_whole_all_false_fn rfl rfl
    (fun v => ⟨(HasCode.iso (α := CheckVerdict SeedError)).inv v, rfl⟩) rfl
    validateSeedsRecord rfl validateSeedsDecidesClause ?_ ?_
  · intro b hb
    cases b with
    | admitted =>
      exact validSeedLedger_and_refusal_disjoint ((hb sampleBadSeedsOrigin).mp rfl) sampleBadSeedsOrigin_refusal
    | refused _ _ =>
      cases ((hb sampleValidSeeds).mpr sampleValidSeeds_valid)
  · intro k hk
    have hsplit := declProd_clock_split (by decide) k ((Sig.mem_clocks_iff k).mp hk)
      ((HasCode.iso (α := SeedLedger)).to sampleValidSeeds)
      ((HasCode.iso (α := SeedLedger)).to sampleBadSeedsRetired)
      ((HasCode.iso (α := SeedLedger)).to sampleBadSeedsOrigin) rfl rfl
    rcases hsplit with hEq | hEq
    · refine ⟨((HasCode.iso (α := SeedLedger)).to sampleValidSeeds, ()),
        ((HasCode.iso (α := SeedLedger)).to sampleBadSeedsRetired, ()), hEq, fun f hf hsame => ?_⟩
      have hfeq := seeds_eq_of_apply_eq f sampleValidSeeds sampleBadSeedsRetired hsame
      have h1 : f sampleValidSeeds = .admitted := (hf sampleValidSeeds).mpr sampleValidSeeds_valid
      rw [hfeq] at h1
      exact validSeedLedger_and_refusal_disjoint ((hf sampleBadSeedsRetired).mp h1) sampleBadSeedsRetired_refusal
    · refine ⟨((HasCode.iso (α := SeedLedger)).to sampleValidSeeds, ()),
        ((HasCode.iso (α := SeedLedger)).to sampleBadSeedsOrigin, ()), hEq, fun f hf hsame => ?_⟩
      have hfeq := seeds_eq_of_apply_eq f sampleValidSeeds sampleBadSeedsOrigin hsame
      have h1 : f sampleValidSeeds = .admitted := (hf sampleValidSeeds).mpr sampleValidSeeds_valid
      rw [hfeq] at h1
      exact validSeedLedger_and_refusal_disjoint ((hf sampleBadSeedsOrigin).mp h1) sampleBadSeedsOrigin_refusal

noncomputable def validateSeedsExtraTestAttack : ValidateSeedsFn :=
  fun ledger =>
    if ledger == sampleValidSeeds then .refused .emptySeedLedger []
    else validateSeedsModel ledger

theorem validateSeeds_extraTest_attack_fails :
    ¬ validateSeedsRecord.Meets validateSeedsExtraTestAttack := by
  intro hm
  have hok := (hm.2 _ List.mem_cons_self sampleValidSeeds).mpr sampleValidSeeds_valid
  simp [validateSeedsExtraTestAttack] at hok

noncomputable def validateSeedsRefuseGoodAttack : ValidateSeedsFn :=
  fun ledger =>
    match validateSeedsModel ledger with
    | .admitted => .refused .emptySeedLedger []
    | .refused p es => .refused p es

theorem validateSeeds_refuseGood_attack_fails :
    ¬ validateSeedsRecord.Meets validateSeedsRefuseGoodAttack := by
  intro hm
  have hok : validateSeedsModel sampleValidSeeds = .admitted :=
    (validateSeedsModel_meets.2 _ List.mem_cons_self sampleValidSeeds).mpr sampleValidSeeds_valid
  have hbad := (hm.2 _ List.mem_cons_self sampleValidSeeds).mpr sampleValidSeeds_valid
  simp [validateSeedsRefuseGoodAttack, hok] at hbad

theorem validateSeeds_healthy_owed :
    ∀ f ledger, validateSeedsRecord.Meets f → HealthySeedLedger ledger → f ledger = .admitted :=
  fun _ ledger hf hh => (hf.2 _ List.mem_cons_self ledger).mpr ((validSeedLedger_iff_healthy ledger).mpr hh)

theorem validateSeeds_positive_model :
    ∃ f ledger, validateSeedsRecord.Meets f ∧ HealthySeedLedger ledger ∧ f ledger = .admitted :=
  ⟨validateSeedsModel, sampleValidSeeds, validateSeedsModel_meets,
    (validSeedLedger_iff_healthy _).mp sampleValidSeeds_valid,
    validateSeeds_healthy_owed validateSeedsModel sampleValidSeeds validateSeedsModel_meets
      ((validSeedLedger_iff_healthy _).mp sampleValidSeeds_valid)⟩

theorem validateSeeds_negative_model :
    ∃ (f : ValidateSeedsFn) (ledger : SeedLedger),
      (∀ x, f x = .admitted → ValidSeedLedger x) ∧ HealthySeedLedger ledger ∧ f ledger ≠ .admitted :=
  ⟨fun _ => .refused .emptySeedLedger [], sampleValidSeeds, (fun _ h => by cases h),
    (validSeedLedger_iff_healthy _).mp sampleValidSeeds_valid, by decide⟩

theorem validateSeeds_outside_healthy : ∃ ledger, ¬ HealthySeedLedger ledger :=
  ⟨sampleBadSeedsOrigin, seedRefusal_classified _ _ sampleBadSeedsOrigin_refusal⟩

theorem validateSeeds_reason_classified :
    ∀ f ledger primary extras, validateSeedsRecord.Meets f →
      f ledger = .refused primary extras →
        SeedRefusal ledger primary ∧ ¬ HealthySeedLedger ledger := by
  intro f ledger primary extras hf hres
  have hpr := (hf.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) ledger primary extras hres).1
  exact ⟨hpr, seedRefusal_classified ledger primary hpr⟩

theorem validateSeeds_refuses_cross_namespace_collision :
    ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
      ∀ ledger i j (hi : i < ledger.entries.length) (hj : j < ledger.entries.length),
        i ≠ j →
        ledger.entries[i].seed = ledger.entries[j].seed →
        ledger.entries[i].seedNamespace ≠ ledger.entries[j].seedNamespace →
        f ledger ≠ .admitted := by
  intro f hf ledger i j hi hj hne hseed hns hok
  exact validSeedLedger_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self ledger).mp hok)
    (.crossNamespaceCollision hi hj hne hseed hns)

theorem validateSeeds_refuses_retired_holdout_reuse :
    ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
      ∀ ledger e, e ∈ ledger.entries → e.seed ∈ ledger.retiredHoldoutSeeds →
        f ledger ≠ .admitted := by
  intro f hf ledger e hmem hret hok
  exact validSeedLedger_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self ledger).mp hok)
    (.retiredHoldoutReuse hmem hret)

theorem validateSeeds_refuses_retired_holdout_dropped :
    ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
      ∀ ledger s, s ∈ ledger.previousRetiredHoldoutSeeds →
        s ∉ ledger.retiredHoldoutSeeds →
        f ledger ≠ .admitted := by
  intro f hf ledger s hprev hnot hok
  exact validSeedLedger_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self ledger).mp hok)
    (.retiredHoldoutDropped hprev hnot)

theorem validateSeeds_admits_retired_only_ledger :
    ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
      ∀ retired prev, retired ≠ [] → (∀ s ∈ prev, s ∈ retired) →
        f { entries := [], retiredHoldoutSeeds := retired, previousRetiredHoldoutSeeds := prev } = .admitted := by
  intro f hf retired prev hne hsub
  exact (hf.2 _ List.mem_cons_self _).mpr
    ⟨.inr hne, (fun _ h => nomatch h), List.nodup_nil, (fun _ h => nomatch h), hsub⟩

theorem validateSeeds_refuses_completely_empty_ledger :
    ∀ f : ValidateSeedsFn, validateSeedsRecord.Meets f →
      ∀ prev, f { entries := [], retiredHoldoutSeeds := [], previousRetiredHoldoutSeeds := prev } ≠ .admitted := by
  intro f hf prev hok
  exact validSeedLedger_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self _).mp hok)
    (.emptySeedLedger rfl rfl)

end SeedsAdequacy

section SeedRetirementAdequacy

theorem validSeedRetirement_iff_healthy (req : SeedRetirementRequest) :
    ValidSeedRetirement req ↔ HealthySeedRetirement req := Iff.rfl

theorem seedRetireRefusal_classified (req : SeedRetirementRequest) (err : SeedRetireError)
    (h : SeedRetireRefusal req err) : ¬ HealthySeedRetirement req := by
  intro ⟨hne, hnodup, hpre, hpost, hmem⟩
  cases h with
  | emptyRetirementRequest he => exact hne he
  | duplicateRetirementRequest hcnt => exact not_nodup_of_count_ge_two hcnt hnodup
  | alreadyRetired hs hret => exact (hmem _ hs).1 hret
  | seedNotFound hs hmiss =>
    obtain ⟨e, he, hseed⟩ := (hmem _ hs).2.1
    exact hmiss e he hseed
  | nonHoldoutSeed hs he hseed hns => exact hns ((hmem _ hs).2.2 _ he hseed)
  | invalidPreSeedLedger href => exact seedRefusal_classified _ _ href hpre
  | invalidPostSeedLedger href => exact seedRefusal_classified _ _ href hpost

theorem validSeedRetirement_and_refusal_disjoint {req : SeedRetirementRequest}
    {err : SeedRetireError} (hv : ValidSeedRetirement req) (hr : SeedRetireRefusal req err) :
    False :=
  seedRetireRefusal_classified req err hr hv

theorem validSeedRetirement_total (req : SeedRetirementRequest) :
    ValidSeedRetirement req ∨ ∃ err, SeedRetireRefusal req err := by
  by_cases hne : req.toRetire = []
  · exact .inr ⟨.emptyRetirementRequest, .emptyRetirementRequest hne⟩
  by_cases hnodup : req.toRetire.Nodup
  · by_cases hpre : ValidSeedLedger (preRetirementLedger req)
    · by_cases hpost : ValidSeedLedger (postRetirementLedger req)
      · by_cases hmem : ∀ s ∈ req.toRetire,
            s ∉ req.retired ∧
            (∃ e ∈ req.active, e.seed = s) ∧
            (∀ e ∈ req.active, e.seed = s → e.seedNamespace = .blindHoldout)
        · exact .inl ⟨hne, hnodup, hpre, hpost, hmem⟩
        · obtain ⟨s, hs⟩ := Classical.not_forall.mp hmem
          obtain ⟨hsMem, hbad⟩ := Classical.not_imp.mp hs
          rcases Classical.not_and_iff_not_or_not.mp hbad with hret | hrest
          · exact .inr ⟨_, .alreadyRetired hsMem (Classical.not_not.mp hret)⟩
          · rcases Classical.not_and_iff_not_or_not.mp hrest with hmiss | hns
            · exact .inr ⟨_, .seedNotFound hsMem fun e he hseed => hmiss ⟨e, he, hseed⟩⟩
            · obtain ⟨e, he⟩ := Classical.not_forall.mp hns
              obtain ⟨heMem, he2⟩ := Classical.not_imp.mp he
              obtain ⟨hseed, hnsNe⟩ := Classical.not_imp.mp he2
              exact .inr ⟨_, .nonHoldoutSeed hsMem heMem hseed hnsNe⟩
      · obtain ⟨err, href⟩ := exists_seedRefusal_of_not_valid _ hpost
        exact .inr ⟨_, .invalidPostSeedLedger href⟩
    · obtain ⟨err, href⟩ := exists_seedRefusal_of_not_valid _ hpre
      exact .inr ⟨_, .invalidPreSeedLedger href⟩
  · obtain ⟨s, hcnt⟩ := exists_count_ge_two_of_not_nodup hnodup
    exact .inr ⟨_, .duplicateRetirementRequest hcnt⟩

def sampleValidRetirement : SeedRetirementRequest where
  active :=
    [ ⟨101, .exploratory, "exp-01"⟩
    , ⟨202, .blindHoldout, "hold-01"⟩ ]
  retired := [999]
  toRetire := [202]

def sampleValidRetirementAllHoldout : SeedRetirementRequest where
  active := [⟨202, .blindHoldout, "hold-01"⟩]
  retired := []
  toRetire := [202]

def sampleBadRetirementAlreadyRetired : SeedRetirementRequest where
  active := sampleValidRetirement.active
  retired := [999]
  toRetire := [999]

def sampleBadRetirementBlankOrigin : SeedRetirementRequest where
  active :=
    [ ⟨101, .exploratory, ""⟩
    , ⟨202, .blindHoldout, "hold-01"⟩ ]
  retired := [999]
  toRetire := [202]

def sampleBadRetirementTwoDefects : SeedRetirementRequest where
  active := [⟨101, .exploratory, ""⟩]
  retired := [999]
  toRetire := [999, 101]

theorem sampleValidRetirement_valid : ValidSeedRetirement sampleValidRetirement := by
  refine ⟨by decide, by decide, sampleValidSeeds_valid, ?_, ?_⟩
  · refine ⟨.inl (by decide), ?_, by decide, ?_, ?_⟩
    · intro e he
      simp only [postRetirementLedger, sampleValidRetirement] at he
      have he' : e = ⟨101, .exploratory, "exp-01"⟩ := by
        simpa using he
      subst he'; exact ⟨'e', by decide, by decide⟩
    · intro e he
      simp only [postRetirementLedger, sampleValidRetirement] at he
      have he' : e = ⟨101, .exploratory, "exp-01"⟩ := by
        simpa using he
      subst he'; decide
    · intro s hs
      simp only [postRetirementLedger, sampleValidRetirement, List.mem_singleton] at hs
      subst hs; decide
  · intro s hs
    simp only [sampleValidRetirement, List.mem_singleton] at hs
    subst hs
    refine ⟨by decide, ⟨⟨202, .blindHoldout, "hold-01"⟩, by decide, rfl⟩, ?_⟩
    intro e he hseed
    simp only [sampleValidRetirement, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · cases hseed
    · rfl

theorem sampleValidRetirementAllHoldout_valid :
    ValidSeedRetirement sampleValidRetirementAllHoldout := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · refine ⟨.inl (by decide), ?_, by decide, ?_, fun _ h => nomatch h⟩
    · intro e he
      simp only [preRetirementLedger, sampleValidRetirementAllHoldout, List.mem_singleton] at he
      subst he; exact ⟨'h', by decide, by decide⟩
    · intro e he
      simp only [preRetirementLedger, sampleValidRetirementAllHoldout, List.mem_singleton] at he
      subst he; decide
  · refine ⟨.inr (by decide), ?_, ?_, ?_, fun _ h => nomatch h⟩
    · intro e he; simp [postRetirementLedger, sampleValidRetirementAllHoldout] at he
    · simp [postRetirementLedger, sampleValidRetirementAllHoldout]
    · intro e he; simp [postRetirementLedger, sampleValidRetirementAllHoldout] at he
  · intro s hs
    simp only [sampleValidRetirementAllHoldout, List.mem_singleton] at hs
    subst hs
    refine ⟨by decide, ⟨⟨202, .blindHoldout, "hold-01"⟩, by decide, rfl⟩, ?_⟩
    intro e he _
    simp only [sampleValidRetirementAllHoldout, List.mem_singleton] at he
    subst he; rfl

theorem sampleBadRetirementAlreadyRetired_refusal :
    SeedRetireRefusal sampleBadRetirementAlreadyRetired (.alreadyRetired 999) :=
  .alreadyRetired (by decide) (by decide)

theorem sampleBadRetirementBlankOrigin_refusal :
    SeedRetireRefusal sampleBadRetirementBlankOrigin (.invalidSeedLedger (.blankSeedOrigin 101)) :=
  .invalidPreSeedLedger sampleBadSeedsOrigin_refusal

theorem sampleBadRetirementTwoDefects_already :
    SeedRetireRefusal sampleBadRetirementTwoDefects (.alreadyRetired 999) :=
  .alreadyRetired (by decide) (by decide)

theorem sampleBadRetirementTwoDefects_nonHoldout :
    SeedRetireRefusal sampleBadRetirementTwoDefects (.nonHoldoutSeed 101 .exploratory) :=
  .nonHoldoutSeed (e := ⟨101, .exploratory, ""⟩) (by decide) (by decide) rfl (by decide)

theorem exists_seedRetireRefusal_of_not_valid (req : SeedRetirementRequest)
    (h : ¬ ValidSeedRetirement req) : ∃ err, SeedRetireRefusal req err :=
  (validSeedRetirement_total req).resolve_left h

noncomputable def retireHoldoutSeedsModelWith (err : SeedRetireError)
    (_herr : SeedRetireRefusal sampleBadRetirementTwoDefects err) : RetireHoldoutSeedsFn :=
  open Classical in
  fun req =>
    if req = sampleBadRetirementTwoDefects then
      .refused err []
    else if h : ValidSeedRetirement req then
      .admitted (postRetirementLedger req)
    else
      .refused (Classical.choose (exists_seedRetireRefusal_of_not_valid req h)) []

noncomputable def retireHoldoutSeedsModel : RetireHoldoutSeedsFn :=
  retireHoldoutSeedsModelWith (.alreadyRetired 999) sampleBadRetirementTwoDefects_already

theorem retireHoldoutSeedsModelWith_meets (err : SeedRetireError)
    (herr : SeedRetireRefusal sampleBadRetirementTwoDefects err) :
    retireHoldoutSeedsRecord.Meets (retireHoldoutSeedsModelWith err herr) := by
  refine ⟨(fun _ h => nomatch h), fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro req post
    dsimp [retireHoldoutSeedsModelWith]
    split
    · next heq =>
      subst heq
      exact ⟨(fun h => by cases h),
        (fun hv => absurd hv.1 (fun h => validSeedRetirement_and_refusal_disjoint h herr))⟩
    · split
      · next hv => exact ⟨fun h => by cases h; exact ⟨hv, rfl⟩, fun h => by rw [h.2]⟩
      · next hnv => exact ⟨(fun h => by cases h), (fun hv => absurd hv.1 hnv)⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro req primary extras hres
    dsimp [retireHoldoutSeedsModelWith] at hres
    split at hres
    · next heq =>
      cases hres
      subst heq
      exact ⟨herr, fun _ h => nomatch h⟩
    · split at hres
      · cases hres
      · next hnv =>
        cases hres
        exact ⟨Classical.choose_spec (exists_seedRetireRefusal_of_not_valid req hnv), fun _ h => nomatch h⟩
  exact nomatch hp

theorem retireHoldoutSeedsModel_meets : retireHoldoutSeedsRecord.Meets retireHoldoutSeedsModel :=
  retireHoldoutSeedsModelWith_meets (.alreadyRetired 999) sampleBadRetirementTwoDefects_already

theorem retireHoldoutSeeds_o2 : O2 retireHoldoutSeedsRecord := by
  refine (o2_correct _).mpr ⟨⟨retireHoldoutSeedsModel, (fun _ h => nomatch h)⟩, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨sampleValidRetirement, sampleValidRetirement_valid⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨(sampleBadRetirementAlreadyRetired, .alreadyRetired 999),
      sampleBadRetirementAlreadyRetired_refusal⟩
  exact nomatch hp

theorem retireHoldoutSeeds_o2Run : O2Run retireHoldoutSeedsRecord :=
  o2Run_of_meets retireHoldoutSeedsModel_meets

theorem retireHoldoutSeeds_o3 : O3 retireHoldoutSeedsRecord := by
  refine (o3_correct _).mpr fun c hc => ?_
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .admitted (postRetirementLedger sampleValidRetirement), fun h => ?_⟩
    exact validSeedRetirement_and_refusal_disjoint
      ((h sampleBadRetirementAlreadyRetired (postRetirementLedger sampleValidRetirement)).mp rfl).1
      sampleBadRetirementAlreadyRetired_refusal
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .refused .emptyRetirementRequest [], fun h => ?_⟩
    exact validSeedRetirement_and_refusal_disjoint sampleValidRetirement_valid
      (h sampleValidRetirement .emptyRetirementRequest [] rfl).1
  exact nomatch hc

theorem retireHoldoutSeeds_o4 : O4 retireHoldoutSeedsRecord := o4_function _ rfl

def RetireHoldoutSeedsFreedom : Freedom RetireHoldoutSeedsFn :=
  .rel fun f g => ∀ req post, f req = .admitted post ↔ g req = .admitted post

theorem retireHoldoutSeeds_o5 : O5 retireHoldoutSeedsRecord RetireHoldoutSeedsFreedom := by
  refine ⟨fun f g hf hg req post => ?_, trivial⟩
  exact (hf.2 _ List.mem_cons_self req post).trans (hg.2 _ List.mem_cons_self req post).symm

theorem retireHoldoutSeeds_not_o5_eq : ¬ O5 retireHoldoutSeedsRecord .eq := by
  refine not_o5_eq retireHoldoutSeedsModel_meets
    (retireHoldoutSeedsModelWith_meets (.nonHoldoutSeed 101 .exploratory)
      sampleBadRetirementTwoDefects_nonHoldout)
    fun heq => ?_
  have hdiff := congrFun heq sampleBadRetirementTwoDefects
  simp [retireHoldoutSeedsModel, retireHoldoutSeedsModelWith] at hdiff

theorem retireHoldoutSeeds_const_fails (c : AdmissionResult SeedRetireError SeedLedger) :
    ¬ retireHoldoutSeedsRecord.Meets (fun _ => c) := by
  intro hm
  cases c with
  | admitted post =>
    exact validSeedRetirement_and_refusal_disjoint
      ((hm.2 _ List.mem_cons_self sampleBadRetirementAlreadyRetired post).mp rfl).1
      sampleBadRetirementAlreadyRetired_refusal
  | refused _ _ =>
    cases ((hm.2 _ List.mem_cons_self sampleValidRetirement
      (postRetirementLedger sampleValidRetirement)).mpr ⟨sampleValidRetirement_valid, rfl⟩)

theorem retireHoldoutSeeds_verdicts :
    Verdicts retireHoldoutSeedsRecord
      (List.replicate (degenerate RetireHoldoutSeedsFn).length false) := by
  exact verdicts_all_false_fn
    (fun v => ⟨(HasCode.iso (α := AdmissionResult SeedRetireError SeedLedger)).inv v, rfl⟩)
    rfl retireHoldoutSeedsRecord retireHoldoutSeeds_const_fails

def retireHoldoutSeedsDecidesClause : Clause RetireHoldoutSeedsFn :=
  ⟨"decides_valid_seed_retirement", fun f => ∀ req post,
    f req = .admitted post ↔ ValidSeedRetirement req ∧ post = postRetirementLedger req⟩

theorem retireHoldoutSeeds_oPair_whole :
    ∀ c ∈ retireHoldoutSeedsRecord.props,
      OPair (Pair.whole retireHoldoutSeedsRecord c) retireHoldoutSeedsRecord.Meets :=
  fun c hc => (oPair_whole_iff _ _ _).mpr
    ⟨retireHoldoutSeedsModel, retireHoldoutSeedsModel_meets,
      fun _ => retireHoldoutSeedsModel_meets.2 c hc⟩

def retireHoldoutSeedsPerInputPair : Pair RetireHoldoutSeedsFn where
  Input := SeedRetirementRequest × SeedLedger
  pre := fun _ => True
  post := fun x f => f x.1 = .admitted x.2 ↔ ValidSeedRetirement x.1 ∧ x.2 = postRetirementLedger x.1

theorem retireHoldoutSeeds_perInput_pairOf :
    retireHoldoutSeedsRecord.PairOf retireHoldoutSeedsDecidesClause retireHoldoutSeedsPerInputPair :=
  ⟨List.mem_cons_self, fun f => by
    simp [IntentRecord.Dom, retireHoldoutSeedsRecord, Pair.Met, retireHoldoutSeedsPerInputPair,
      retireHoldoutSeedsDecidesClause, Prod.forall]⟩

theorem retireHoldoutSeeds_perInput_oPair :
    OPair retireHoldoutSeedsPerInputPair retireHoldoutSeedsRecord.Meets :=
  (oPair_correct _ _).mpr ⟨⟨(sampleValidRetirement, postRetirementLedger sampleValidRetirement), trivial⟩,
    fun x _ =>
      ⟨retireHoldoutSeedsModel, retireHoldoutSeedsModel_meets,
        retireHoldoutSeedsModel_meets.2 _ List.mem_cons_self x.1 x.2⟩⟩

theorem retire_eq_of_apply_eq (f : RetireHoldoutSeedsFn) (x y : SeedRetirementRequest)
    (h : ((Covered.iso (W := RetireHoldoutSeedsFn)).to f).apply ((HasCode.iso (α := SeedRetirementRequest)).to x, ()) =
         ((Covered.iso (W := RetireHoldoutSeedsFn)).to f).apply ((HasCode.iso (α := SeedRetirementRequest)).to y, ())) :
    f x = f y := by
  change (HasCode.iso (α := AdmissionResult SeedRetireError SeedLedger)).to
      (f ((HasCode.iso (α := SeedRetirementRequest)).inv ((HasCode.iso (α := SeedRetirementRequest)).to x))) =
    (HasCode.iso (α := AdmissionResult SeedRetireError SeedLedger)).to
      (f ((HasCode.iso (α := SeedRetirementRequest)).inv ((HasCode.iso (α := SeedRetirementRequest)).to y))) at h
  rw [Iso.inv_to, Iso.inv_to] at h
  have hinv := congrArg (HasCode.iso (α := AdmissionResult SeedRetireError SeedLedger)).inv h
  rwa [Iso.inv_to, Iso.inv_to] at hinv

theorem retireHoldoutSeeds_whole_witnessVerdicts :
    WitnessVerdicts (Pair.whole retireHoldoutSeedsRecord retireHoldoutSeedsDecidesClause)
      (List.replicate (witnesses RetireHoldoutSeedsFn).length false) := by
  refine witnessVerdicts_whole_all_false_fn rfl rfl
    (fun v => ⟨(HasCode.iso (α := AdmissionResult SeedRetireError SeedLedger)).inv v, rfl⟩) rfl
    retireHoldoutSeedsRecord rfl retireHoldoutSeedsDecidesClause ?_ ?_
  · intro b hb
    cases b with
    | admitted post =>
      exact validSeedRetirement_and_refusal_disjoint
        ((hb sampleBadRetirementAlreadyRetired post).mp rfl).1
        sampleBadRetirementAlreadyRetired_refusal
    | refused _ _ =>
      cases ((hb sampleValidRetirement (postRetirementLedger sampleValidRetirement)).mpr
        ⟨sampleValidRetirement_valid, rfl⟩)
  · intro k hk
    have hsplit := declProd_clock_split (by decide) k ((Sig.mem_clocks_iff k).mp hk)
      ((HasCode.iso (α := SeedRetirementRequest)).to sampleValidRetirement)
      ((HasCode.iso (α := SeedRetirementRequest)).to sampleBadRetirementAlreadyRetired)
      ((HasCode.iso (α := SeedRetirementRequest)).to sampleBadRetirementBlankOrigin) rfl rfl
    rcases hsplit with hEq | hEq
    · refine ⟨((HasCode.iso (α := SeedRetirementRequest)).to sampleValidRetirement, ()),
        ((HasCode.iso (α := SeedRetirementRequest)).to sampleBadRetirementAlreadyRetired, ()),
        hEq, fun f hf hsame => ?_⟩
      have hfeq := retire_eq_of_apply_eq f sampleValidRetirement sampleBadRetirementAlreadyRetired hsame
      have h1 : f sampleValidRetirement = .admitted (postRetirementLedger sampleValidRetirement) :=
        (hf sampleValidRetirement (postRetirementLedger sampleValidRetirement)).mpr
          ⟨sampleValidRetirement_valid, rfl⟩
      rw [hfeq] at h1
      exact validSeedRetirement_and_refusal_disjoint
        ((hf sampleBadRetirementAlreadyRetired (postRetirementLedger sampleValidRetirement)).mp h1).1
        sampleBadRetirementAlreadyRetired_refusal
    · refine ⟨((HasCode.iso (α := SeedRetirementRequest)).to sampleValidRetirement, ()),
        ((HasCode.iso (α := SeedRetirementRequest)).to sampleBadRetirementBlankOrigin, ()),
        hEq, fun f hf hsame => ?_⟩
      have hfeq := retire_eq_of_apply_eq f sampleValidRetirement sampleBadRetirementBlankOrigin hsame
      have h1 : f sampleValidRetirement = .admitted (postRetirementLedger sampleValidRetirement) :=
        (hf sampleValidRetirement (postRetirementLedger sampleValidRetirement)).mpr
          ⟨sampleValidRetirement_valid, rfl⟩
      rw [hfeq] at h1
      exact validSeedRetirement_and_refusal_disjoint
        ((hf sampleBadRetirementBlankOrigin (postRetirementLedger sampleValidRetirement)).mp h1).1
        sampleBadRetirementBlankOrigin_refusal

noncomputable def retireHoldoutSeedsExtraTestAttack : RetireHoldoutSeedsFn :=
  fun req =>
    if req == sampleValidRetirement then .refused .emptyRetirementRequest []
    else retireHoldoutSeedsModel req

theorem retireHoldoutSeeds_extraTest_attack_fails :
    ¬ retireHoldoutSeedsRecord.Meets retireHoldoutSeedsExtraTestAttack := by
  intro hm
  have hok := (hm.2 _ List.mem_cons_self sampleValidRetirement
    (postRetirementLedger sampleValidRetirement)).mpr ⟨sampleValidRetirement_valid, rfl⟩
  simp [retireHoldoutSeedsExtraTestAttack] at hok

noncomputable def retireHoldoutSeedsRefuseGoodAttack : RetireHoldoutSeedsFn :=
  fun req =>
    match retireHoldoutSeedsModel req with
    | .admitted _ => .refused .emptyRetirementRequest []
    | .refused p es => .refused p es

theorem retireHoldoutSeeds_refuseGood_attack_fails :
    ¬ retireHoldoutSeedsRecord.Meets retireHoldoutSeedsRefuseGoodAttack := by
  intro hm
  have hok : retireHoldoutSeedsModel sampleValidRetirement =
      .admitted (postRetirementLedger sampleValidRetirement) :=
    (retireHoldoutSeedsModel_meets.2 _ List.mem_cons_self sampleValidRetirement
      (postRetirementLedger sampleValidRetirement)).mpr ⟨sampleValidRetirement_valid, rfl⟩
  have hbad := (hm.2 _ List.mem_cons_self sampleValidRetirement
    (postRetirementLedger sampleValidRetirement)).mpr ⟨sampleValidRetirement_valid, rfl⟩
  simp [retireHoldoutSeedsRefuseGoodAttack, hok] at hbad

theorem retireHoldoutSeeds_healthy_owed :
    ∀ f req, retireHoldoutSeedsRecord.Meets f → HealthySeedRetirement req →
      f req = .admitted (postRetirementLedger req) :=
  fun _ req hf hh =>
    (hf.2 _ List.mem_cons_self req (postRetirementLedger req)).mpr
      ⟨(validSeedRetirement_iff_healthy req).mpr hh, rfl⟩

theorem retireHoldoutSeeds_positive_model :
    ∃ f req, retireHoldoutSeedsRecord.Meets f ∧ HealthySeedRetirement req ∧
      f req = .admitted (postRetirementLedger req) :=
  ⟨retireHoldoutSeedsModel, sampleValidRetirement, retireHoldoutSeedsModel_meets,
    (validSeedRetirement_iff_healthy _).mp sampleValidRetirement_valid,
    retireHoldoutSeeds_healthy_owed retireHoldoutSeedsModel sampleValidRetirement
      retireHoldoutSeedsModel_meets ((validSeedRetirement_iff_healthy _).mp sampleValidRetirement_valid)⟩

theorem retireHoldoutSeeds_negative_model :
    ∃ (f : RetireHoldoutSeedsFn) (req : SeedRetirementRequest),
      (∀ x post, f x = .admitted post → ValidSeedRetirement x ∧ post = postRetirementLedger x) ∧
      HealthySeedRetirement req ∧ f req ≠ .admitted (postRetirementLedger req) :=
  ⟨fun _ => .refused .emptyRetirementRequest [], sampleValidRetirement,
    (fun _ _ h => by cases h),
    (validSeedRetirement_iff_healthy _).mp sampleValidRetirement_valid, by decide⟩

theorem retireHoldoutSeeds_outside_healthy : ∃ req, ¬ HealthySeedRetirement req :=
  ⟨sampleBadRetirementAlreadyRetired,
    seedRetireRefusal_classified _ _ sampleBadRetirementAlreadyRetired_refusal⟩

theorem retireHoldoutSeeds_reason_classified :
    ∀ f req primary extras, retireHoldoutSeedsRecord.Meets f →
      f req = .refused primary extras →
        SeedRetireRefusal req primary ∧ ¬ HealthySeedRetirement req := by
  intro f req primary extras hf hres
  have hpr := (hf.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) req primary extras hres).1
  exact ⟨hpr, seedRetireRefusal_classified req primary hpr⟩

theorem retireHoldoutSeeds_admitted_monotone_and_valid :
    ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
      ∀ req post, f req = .admitted post →
        ValidSeedLedger (preRetirementLedger req) ∧
        ValidSeedLedger post ∧
        req.toRetire ≠ [] ∧
        req.toRetire.Nodup ∧
        (∀ s ∈ req.retired, s ∈ post.retiredHoldoutSeeds) ∧
        (∀ s ∈ req.toRetire, s ∈ post.retiredHoldoutSeeds) ∧
        (∀ e ∈ post.entries, e.seed ∉ req.toRetire) ∧
        (∀ e ∈ req.active, e.seed ∉ req.toRetire → e ∈ post.entries) := by
  intro f hf req post hadm
  obtain ⟨⟨hne, hnodup, hpre, hpostValid, _⟩, rfl⟩ :=
    (hf.2 _ List.mem_cons_self req post).mp hadm
  refine ⟨hpre, hpostValid, hne, hnodup, ?_, ?_, ?_, ?_⟩
  · intro s hs; exact List.mem_append_left _ hs
  · intro s hs; exact List.mem_append_right _ hs
  · intro e he hmem
    obtain ⟨_, hnot⟩ := List.mem_filter.mp he
    rw [List.contains_iff_mem.mpr hmem] at hnot
    cases hnot
  · intro e he hnot
    have hcf : req.toRetire.contains e.seed = false :=
      Bool.eq_false_iff.mpr fun hc => hnot (List.contains_iff_mem.mp hc)
    exact List.mem_filter.mpr ⟨he, by rw [hcf]; rfl⟩

theorem retireHoldoutSeeds_refuses_empty :
    ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
      ∀ req post, req.toRetire = [] → f req ≠ .admitted post := by
  intro f hf req post hemp hadm
  exact validSeedRetirement_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self req post).mp hadm).1
    (.emptyRetirementRequest hemp)

theorem retireHoldoutSeeds_refuses_duplicate_request :
    ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
      ∀ req post, ¬ req.toRetire.Nodup → f req ≠ .admitted post := by
  intro f hf req post hdup hadm
  obtain ⟨s, hcnt⟩ := exists_count_ge_two_of_not_nodup hdup
  exact validSeedRetirement_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self req post).mp hadm).1
    (.duplicateRetirementRequest hcnt)

theorem retireHoldoutSeeds_refuses_missing :
    ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
      ∀ req s post, s ∈ req.toRetire → (∀ e ∈ req.active, e.seed ≠ s) →
        f req ≠ .admitted post := by
  intro f hf req s post hs hmiss hadm
  exact validSeedRetirement_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self req post).mp hadm).1
    (.seedNotFound hs hmiss)

theorem retireHoldoutSeeds_refuses_non_holdout :
    ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
      ∀ req s e post, s ∈ req.toRetire → e ∈ req.active → e.seed = s →
        e.seedNamespace ≠ .blindHoldout → f req ≠ .admitted post := by
  intro f hf req s e post hs he hseed hns hadm
  exact validSeedRetirement_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self req post).mp hadm).1
    (.nonHoldoutSeed hs he hseed hns)

theorem retireHoldoutSeeds_refuses_already_retired :
    ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
      ∀ req s post, s ∈ req.toRetire → s ∈ req.retired → f req ≠ .admitted post := by
  intro f hf req s post hs hret hadm
  exact validSeedRetirement_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self req post).mp hadm).1
    (.alreadyRetired hs hret)

theorem retireHoldoutSeeds_refuses_invalid_pre_ledger :
    ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
      ∀ req err post, SeedRefusal (preRetirementLedger req) err →
        f req ≠ .admitted post := by
  intro f hf req err post href hadm
  exact validSeedRetirement_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self req post).mp hadm).1
    (.invalidPreSeedLedger href)

theorem retireHoldoutSeeds_admits_valid_single_and_all_holdout :
    ∀ f : RetireHoldoutSeedsFn, retireHoldoutSeedsRecord.Meets f →
      f sampleValidRetirement = .admitted (postRetirementLedger sampleValidRetirement) ∧
      f sampleValidRetirementAllHoldout = .admitted (postRetirementLedger sampleValidRetirementAllHoldout) := by
  intro f hf
  exact ⟨(hf.2 _ List.mem_cons_self _ _).mpr ⟨sampleValidRetirement_valid, rfl⟩,
    (hf.2 _ List.mem_cons_self _ _).mpr ⟨sampleValidRetirementAllHoldout_valid, rfl⟩⟩

end SeedRetirementAdequacy

section PriorArtAdequacy

theorem validPriorArtAudit_iff_healthy (audit : PriorArtAudit) :
    ValidPriorArtAudit audit ↔ HealthyPriorArtAudit audit := by
  simp [ValidPriorArtAudit, HealthyPriorArtAudit, healthy_nonBlankText_iff,
    healthy_sha256Digest_iff, healthy_readingRank_eq]

theorem priorArt_unique_by_id {records : List PriorArtRecord}
    (hnodup : (records.map (·.sourceId)).Nodup)
    {r₁ r₂ : PriorArtRecord} (h₁ : r₁ ∈ records) (h₂ : r₂ ∈ records)
    (hid : r₁.sourceId = r₂.sourceId) : r₁ = r₂ := by
  induction records with
  | nil => cases h₁
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · exfalso
      exact hnodup.1 (List.mem_map.mpr ⟨r₂, h₂', hid.symm⟩)
    · exfalso
      exact hnodup.1 (List.mem_map.mpr ⟨r₁, h₁', hid⟩)
    · exact ih hnodup.2 h₁' h₂'

theorem priorArtRefusal_classified (audit : PriorArtAudit) (err : PriorArtError)
    (h : PriorArtRefusal audit err) : ¬ HealthyPriorArtAudit audit := by
  intro hh
  have hv := (validPriorArtAudit_iff_healthy audit).mpr hh
  obtain ⟨hscope, hsid, hnodup, hpin, hrv, hnonrv, hmono, hcits, hzero⟩ := hv
  cases h with
  | blankSearchScope hnb => exact hnb hscope
  | blankSourceId hmem hnb => exact hnb (hsid _ hmem)
  | duplicateSourceId hcnt => exact not_nodup_of_count_ge_two hcnt hnodup
  | blankRevisionPin hmem hnb => exact hnb (hpin _ hmem)
  | missingProvenance hmem hst hmiss =>
    obtain ⟨⟨_, hsome, _⟩, ⟨_, hsp, _⟩⟩ := hrv _ hmem hst
    rcases hmiss with h1 | h2
    · rw [hsome] at h1; cases h1
    · rw [hsp] at h2; cases h2
  | invalidSha256 hmem hst hsome hbad =>
    obtain ⟨⟨_, hsome', hok⟩, _⟩ := hrv _ hmem hst
    rw [hsome] at hsome'
    cases hsome'
    exact hbad hok
  | blankInspectedSpan hmem hst hsome hbad =>
    obtain ⟨_, ⟨_, hsome', hok⟩⟩ := hrv _ hmem hst
    rw [hsome] at hsome'
    cases hsome'
    exact hbad hok
  | unexpectedProvenance hmem hst hun =>
    obtain ⟨h1, h2⟩ := hnonrv _ hmem hst
    rcases hun with h1' | h2'
    · exact h1' h1
    · exact h2' h2
  | missingPreviousSource hprev hnotmem =>
    obtain ⟨curr, hcurr, heq, _⟩ := hmono _ hprev
    exact hnotmem (List.mem_map.mpr ⟨curr, hcurr, heq⟩)
  | revisionPinChanged hprev hcurr heq hne =>
    obtain ⟨curr', hcurr', heq', hpin', _⟩ := hmono _ hprev
    have hsame := priorArt_unique_by_id hnodup hcurr hcurr' (heq.trans heq'.symm)
    subst hsame
    exact hne hpin'
  | priorArtDowngrade hprev hcurr heq hlt =>
    obtain ⟨curr', hcurr', heq', _, hrank, _⟩ := hmono _ hprev
    have hsame := priorArt_unique_by_id hnodup hcurr hcurr' (heq.trans heq'.symm)
    subst hsame
    omega
  | provenanceChanged hprev hcurr heq hst hchg =>
    obtain ⟨curr', hcurr', heq', _, _, hprov⟩ := hmono _ hprev
    have hsame := priorArt_unique_by_id hnodup hcurr hcurr' (heq.trans heq'.symm)
    subst hsame
    obtain ⟨hp1, hp2⟩ := hprov hst
    rcases hchg with h1 | h2
    · exact h1 hp1
    · exact h2 hp2
  | unknownPriorArtReference hmem hnotmem =>
    exact hnotmem (hcits _ hmem).1
  | citationRevisionMismatch hcit hr heq hpin' hne =>
    exact hne (((hcits _ hcit).2 _ hr heq).1 _ hpin')
  | citationSha256Mismatch hcit hr heq hsha hbad =>
    obtain ⟨hhex, hmatch⟩ := ((hcits _ hcit).2 _ hr heq).2.1 _ hsha
    rcases hbad with h1 | h2
    · exact h1 hhex
    · exact h2 hmatch
  | citationRequiresReadVerified hcit hr heq hreq hne =>
    exact hne (((hcits _ hcit).2 _ hr heq).2.2 hreq)
  | unreadPredatingSource hreq hmem hpred hne =>
    exact hne (hzero hreq _ hmem hpred)

theorem validPriorArtAudit_and_refusal_disjoint {audit : PriorArtAudit} {err : PriorArtError}
    (hv : ValidPriorArtAudit audit) (hr : PriorArtRefusal audit err) : False :=
  priorArtRefusal_classified audit err hr ((validPriorArtAudit_iff_healthy audit).mp hv)

theorem validPriorArtAudit_total (audit : PriorArtAudit) :
    ValidPriorArtAudit audit ∨ ∃ err, PriorArtRefusal audit err := by
  by_cases hscope : HasNonWhitespace audit.searchScope
  · by_cases hsid : ∀ r ∈ audit.records, HasNonWhitespace r.sourceId
    · by_cases hnodup : (audit.records.map (·.sourceId)).Nodup
      · by_cases hpin : ∀ r ∈ audit.records, HasNonWhitespace r.revisionPin
        · by_cases hrv : ∀ r ∈ audit.records, r.state = .readVerified →
              (∃ h, r.provenanceSha256 = some h ∧ IsSha256Hex h) ∧
              (∃ span, r.inspectedSpan = some span ∧ HasNonWhitespace span)
          · by_cases hnonrv : ∀ r ∈ audit.records, r.state ≠ .readVerified →
                r.provenanceSha256 = none ∧ r.inspectedSpan = none
            · by_cases hmono : ∀ prev ∈ audit.previousRecords,
                  ∃ curr ∈ audit.records,
                    curr.sourceId = prev.sourceId ∧
                    curr.revisionPin = prev.revisionPin ∧
                    priorArtRank prev.state ≤ priorArtRank curr.state ∧
                    (prev.state = .readVerified →
                      curr.provenanceSha256 = prev.provenanceSha256 ∧
                      curr.inspectedSpan = prev.inspectedSpan)
              · by_cases hcits : ∀ cit ∈ audit.citations,
                    cit.sourceId ∈ audit.records.map (·.sourceId) ∧
                    ∀ r ∈ audit.records, r.sourceId = cit.sourceId →
                      (∀ pin, cit.pinnedRevisionPin = some pin → r.revisionPin = pin) ∧
                      (∀ h, cit.pinnedSha256 = some h → IsSha256Hex h ∧ r.provenanceSha256 = some h) ∧
                      (cit.requiresReadVerified = true → r.state = .readVerified)
                · by_cases hzero : audit.requiresZeroUnreadPredating = true →
                      ∀ r ∈ audit.records, r.predatesClaim = true → r.state = .readVerified
                  · exact .inl ⟨hscope, hsid, hnodup, hpin, hrv, hnonrv, hmono, hcits, hzero⟩
                  · obtain ⟨hreq, hrest⟩ := Classical.not_imp.mp hzero
                    obtain ⟨r, hr⟩ := Classical.not_forall.mp hrest
                    obtain ⟨hmem, hr2⟩ := Classical.not_imp.mp hr
                    obtain ⟨hpred, hne⟩ := Classical.not_imp.mp hr2
                    exact .inr ⟨_, .unreadPredatingSource hreq hmem hpred hne⟩
                · obtain ⟨cit, hc⟩ := Classical.not_forall.mp hcits
                  obtain ⟨hcit, hbad⟩ := Classical.not_imp.mp hc
                  rcases Classical.not_and_iff_not_or_not.mp hbad with hnot | hrec
                  · exact .inr ⟨_, .unknownPriorArtReference hcit hnot⟩
                  · obtain ⟨r, hr⟩ := Classical.not_forall.mp hrec
                    obtain ⟨hrmem, hr2⟩ := Classical.not_imp.mp hr
                    obtain ⟨heq, hr3⟩ := Classical.not_imp.mp hr2
                    rcases Classical.not_and_iff_not_or_not.mp hr3 with hpinBad | hr4
                    · obtain ⟨pin, hp⟩ := Classical.not_forall.mp hpinBad
                      obtain ⟨hsome, hne⟩ := Classical.not_imp.mp hp
                      exact .inr ⟨_, .citationRevisionMismatch hcit hrmem heq hsome hne⟩
                    · rcases Classical.not_and_iff_not_or_not.mp hr4 with hshaBad | hrvBad
                      · obtain ⟨h, hh⟩ := Classical.not_forall.mp hshaBad
                        obtain ⟨hsome, hbadSha⟩ := Classical.not_imp.mp hh
                        exact .inr ⟨_, .citationSha256Mismatch hcit hrmem heq hsome
                          (Classical.not_and_iff_not_or_not.mp hbadSha)⟩
                      · obtain ⟨hreq, hne⟩ := Classical.not_imp.mp hrvBad
                        exact .inr ⟨_, .citationRequiresReadVerified hcit hrmem heq hreq hne⟩
              · obtain ⟨prev, hp⟩ := Classical.not_forall.mp hmono
                obtain ⟨hprev, hno⟩ := Classical.not_imp.mp hp
                by_cases hex : prev.sourceId ∈ audit.records.map (·.sourceId)
                · obtain ⟨curr, hcurr, heq⟩ := List.mem_map.mp hex
                  by_cases hpinEq : curr.revisionPin = prev.revisionPin
                  · by_cases hrank : priorArtRank prev.state ≤ priorArtRank curr.state
                    · by_cases hprov : prev.state = .readVerified →
                          curr.provenanceSha256 = prev.provenanceSha256 ∧
                          curr.inspectedSpan = prev.inspectedSpan
                      · exact absurd ⟨curr, hcurr, heq, hpinEq, hrank, hprov⟩ hno
                      · obtain ⟨hst, hchg⟩ := Classical.not_imp.mp hprov
                        exact .inr ⟨_, .provenanceChanged hprev hcurr heq hst
                          (Classical.not_and_iff_not_or_not.mp hchg)⟩
                    · exact .inr ⟨_, .priorArtDowngrade hprev hcurr heq (by omega)⟩
                  · exact .inr ⟨_, .revisionPinChanged hprev hcurr heq hpinEq⟩
                · exact .inr ⟨_, .missingPreviousSource hprev hex⟩
            · obtain ⟨r, hr⟩ := Classical.not_forall.mp hnonrv
              obtain ⟨hmem, hr2⟩ := Classical.not_imp.mp hr
              obtain ⟨hst, hbad⟩ := Classical.not_imp.mp hr2
              exact .inr ⟨_, .unexpectedProvenance hmem hst
                (Classical.not_and_iff_not_or_not.mp hbad)⟩
          · obtain ⟨r, hr⟩ := Classical.not_forall.mp hrv
            obtain ⟨hmem, hr2⟩ := Classical.not_imp.mp hr
            obtain ⟨hst, hbad⟩ := Classical.not_imp.mp hr2
            cases hsha : r.provenanceSha256 with
            | none => exact .inr ⟨_, .missingProvenance hmem hst (.inl hsha)⟩
            | some h =>
              cases hsp : r.inspectedSpan with
              | none => exact .inr ⟨_, .missingProvenance hmem hst (.inr hsp)⟩
              | some sp =>
                by_cases hhex : IsSha256Hex h
                · by_cases hnb : HasNonWhitespace sp
                  · exact absurd ⟨⟨h, hsha, hhex⟩, ⟨sp, hsp, hnb⟩⟩ hbad
                  · exact .inr ⟨_, .blankInspectedSpan hmem hst hsp hnb⟩
                · exact .inr ⟨_, .invalidSha256 hmem hst hsha hhex⟩
        · obtain ⟨r, hr⟩ := Classical.not_forall.mp hpin
          obtain ⟨hmem, hnb⟩ := Classical.not_imp.mp hr
          exact .inr ⟨_, .blankRevisionPin hmem hnb⟩
      · obtain ⟨sid, hcnt⟩ := exists_count_ge_two_of_not_nodup hnodup
        exact .inr ⟨_, .duplicateSourceId hcnt⟩
    · obtain ⟨r, hr⟩ := Classical.not_forall.mp hsid
      obtain ⟨hmem, hnb⟩ := Classical.not_imp.mp hr
      exact .inr ⟨_, .blankSourceId hmem hnb⟩
  · exact .inr ⟨_, .blankSearchScope hscope⟩

def sampleSha256 : String :=
  "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

def sampleSha256Alt : String :=
  "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210"

theorem sampleSha256_valid : IsSha256Hex sampleSha256 := by
  refine ⟨by decide, fun c hc => ?_⟩
  unfold sampleSha256 at hc
  have hdec : (sampleSha256.toList.all fun ch =>
      (('0' ≤ ch && ch ≤ '9') || ('a' ≤ ch && ch ≤ 'f'))) = true := by decide
  have hall := List.all_eq_true.mp hdec c hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall

theorem sampleSha256Alt_valid : IsSha256Hex sampleSha256Alt := by
  refine ⟨by decide, fun c hc => ?_⟩
  unfold sampleSha256Alt at hc
  have hdec : (sampleSha256Alt.toList.all fun ch =>
      (('0' ≤ ch && ch ≤ '9') || ('a' ≤ ch && ch ≤ 'f'))) = true := by decide
  have hall := List.all_eq_true.mp hdec c hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall

def sampleReadVerifiedRecord : PriorArtRecord where
  sourceId := "PC-02"
  revisionPin := "arXiv:2401.00001v1"
  state := .readVerified
  provenanceSha256 := some sampleSha256
  inspectedSpan := some "Section 3"
  predatesClaim := true

def samplePreviousAbstractRecord : PriorArtRecord where
  sourceId := "PC-02"
  revisionPin := "arXiv:2401.00001v1"
  state := .abstractOnly
  provenanceSha256 := none
  inspectedSpan := none
  predatesClaim := true

def sampleValidPriorArt : PriorArtAudit where
  searchScope := "arXiv cs.LO 1990-2026"
  records := [sampleReadVerifiedRecord]
  previousRecords := [samplePreviousAbstractRecord]
  citations := [⟨"PC-02", some "arXiv:2401.00001v1", some sampleSha256, true⟩]
  requiresZeroUnreadPredating := true

def sampleBadPriorArtRef : PriorArtAudit where
  searchScope := "arXiv cs.LO 1990-2026"
  records := [sampleReadVerifiedRecord]
  previousRecords := [samplePreviousAbstractRecord]
  citations := [⟨"PC-06", none, none, false⟩]
  requiresZeroUnreadPredating := true

def sampleBadPriorArtScope : PriorArtAudit :=
  { sampleValidPriorArt with searchScope := "" }

def sampleBadPriorArtShaRecord : PriorArtRecord :=
  { sampleReadVerifiedRecord with provenanceSha256 := some "short" }

def sampleBadPriorArtTwoDefects : PriorArtAudit where
  searchScope := "arXiv cs.LO 1990-2026"
  records := [sampleBadPriorArtShaRecord]
  previousRecords := [samplePreviousAbstractRecord]
  citations := [⟨"PC-06", none, none, false⟩]
  requiresZeroUnreadPredating := true

theorem sampleValidPriorArt_valid : ValidPriorArtAudit sampleValidPriorArt := by
  refine ⟨⟨'a', by decide, by decide⟩, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [sampleValidPriorArt, List.mem_singleton] at hr
    subst hr
    exact ⟨'P', by decide, by decide⟩
  · intro r hr
    simp only [sampleValidPriorArt, List.mem_singleton] at hr
    subst hr
    exact ⟨'a', by decide, by decide⟩
  · intro r hr _
    simp only [sampleValidPriorArt, List.mem_singleton] at hr
    subst hr
    exact ⟨⟨sampleSha256, rfl, sampleSha256_valid⟩, ⟨"Section 3", rfl, ⟨'S', by decide, by decide⟩⟩⟩
  · intro r hr hne
    simp only [sampleValidPriorArt, List.mem_singleton] at hr
    subst hr
    exact absurd rfl hne
  · intro prev hprev
    simp only [sampleValidPriorArt, List.mem_singleton] at hprev
    subst hprev
    refine ⟨sampleReadVerifiedRecord, by decide, rfl, rfl, by decide, fun h => by cases h⟩
  · intro cit hcit
    simp only [sampleValidPriorArt, List.mem_singleton] at hcit
    subst hcit
    refine ⟨by decide, fun r hr _ => ?_⟩
    simp only [sampleValidPriorArt, List.mem_singleton] at hr
    subst hr
    refine ⟨fun pin hp => by cases hp; rfl, fun h hh => by cases hh; exact ⟨sampleSha256_valid, rfl⟩,
      fun _ => rfl⟩
  · intro _ r hr _
    simp only [sampleValidPriorArt, List.mem_singleton] at hr
    subst hr
    rfl

theorem sampleBadPriorArtRef_refusal :
    PriorArtRefusal sampleBadPriorArtRef (.unknownPriorArtReference "PC-06") :=
  .unknownPriorArtReference (cit := ⟨"PC-06", none, none, false⟩) (by decide) (by decide)

theorem sampleBadPriorArtScope_refusal :
    PriorArtRefusal sampleBadPriorArtScope .blankSearchScope :=
  .blankSearchScope (by rintro ⟨c, hc, _⟩; simp [sampleBadPriorArtScope] at hc)

theorem sampleBadPriorArtTwoDefects_ref :
    PriorArtRefusal sampleBadPriorArtTwoDefects (.unknownPriorArtReference "PC-06") :=
  .unknownPriorArtReference (cit := ⟨"PC-06", none, none, false⟩) (by decide) (by decide)

theorem sampleBadPriorArtTwoDefects_sha :
    PriorArtRefusal sampleBadPriorArtTwoDefects (.invalidSha256 "PC-02") :=
  .invalidSha256 (r := sampleBadPriorArtShaRecord) (h := "short")
    (by decide) rfl rfl (fun h => by have hl := h.1; revert hl; decide)

theorem exists_priorArtRefusal_of_not_valid (audit : PriorArtAudit) (h : ¬ ValidPriorArtAudit audit) :
    ∃ err, PriorArtRefusal audit err :=
  (validPriorArtAudit_total audit).resolve_left h

noncomputable def validatePriorArtModelWith (err : PriorArtError)
    (_herr : PriorArtRefusal sampleBadPriorArtTwoDefects err) : ValidatePriorArtFn :=
  open Classical in
  fun audit =>
    if audit = sampleBadPriorArtTwoDefects then
      .refused err []
    else if h : ValidPriorArtAudit audit then
      .admitted
    else
      .refused (Classical.choose (exists_priorArtRefusal_of_not_valid audit h)) []

noncomputable def validatePriorArtModel : ValidatePriorArtFn :=
  validatePriorArtModelWith (.unknownPriorArtReference "PC-06") sampleBadPriorArtTwoDefects_ref

theorem validatePriorArtModelWith_meets (err : PriorArtError)
    (herr : PriorArtRefusal sampleBadPriorArtTwoDefects err) :
    validatePriorArtRecord.Meets (validatePriorArtModelWith err herr) := by
  refine ⟨(fun _ h => nomatch h), fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro audit
    dsimp [validatePriorArtModelWith]
    split
    · next heq =>
      subst heq
      exact ⟨(fun h => by cases h), (fun hv => absurd hv (fun h => validPriorArtAudit_and_refusal_disjoint h herr))⟩
    · split
      · next hv => exact ⟨fun _ => hv, fun _ => rfl⟩
      · next hnv => exact ⟨(fun h => by cases h), (fun hv => absurd hv hnv)⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro audit primary extras hres
    dsimp [validatePriorArtModelWith] at hres
    split at hres
    · next heq =>
      cases hres
      subst heq
      exact ⟨herr, fun _ h => nomatch h⟩
    · split at hres
      · cases hres
      · next hnv =>
        cases hres
        exact ⟨Classical.choose_spec (exists_priorArtRefusal_of_not_valid audit hnv), fun _ h => nomatch h⟩
  exact nomatch hp

theorem validatePriorArtModel_meets : validatePriorArtRecord.Meets validatePriorArtModel :=
  validatePriorArtModelWith_meets (.unknownPriorArtReference "PC-06") sampleBadPriorArtTwoDefects_ref

theorem validatePriorArt_o2 : O2 validatePriorArtRecord := by
  refine (o2_correct _).mpr ⟨⟨validatePriorArtModel, (fun _ h => nomatch h)⟩, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨sampleValidPriorArt, sampleValidPriorArt_valid⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨(sampleBadPriorArtRef, .unknownPriorArtReference "PC-06"), sampleBadPriorArtRef_refusal⟩
  exact nomatch hp

theorem validatePriorArt_o2Run : O2Run validatePriorArtRecord :=
  o2Run_of_meets validatePriorArtModel_meets

theorem validatePriorArt_o3 : O3 validatePriorArtRecord := by
  refine (o3_correct _).mpr fun c hc => ?_
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .admitted, fun h => ?_⟩
    exact validPriorArtAudit_and_refusal_disjoint
      ((h sampleBadPriorArtRef).mp rfl) sampleBadPriorArtRef_refusal
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .refused .blankSourceId [], fun h => ?_⟩
    exact validPriorArtAudit_and_refusal_disjoint sampleValidPriorArt_valid
      (h sampleValidPriorArt .blankSourceId [] rfl).1
  exact nomatch hc

theorem validatePriorArt_o4 : O4 validatePriorArtRecord := o4_function _ rfl

def ValidatePriorArtFreedom : Freedom ValidatePriorArtFn :=
  .rel fun f g => ∀ audit, f audit = .admitted ↔ g audit = .admitted

theorem validatePriorArt_o5 : O5 validatePriorArtRecord ValidatePriorArtFreedom := by
  refine ⟨fun f g hf hg audit => ?_, trivial⟩
  exact (hf.2 _ List.mem_cons_self audit).trans (hg.2 _ List.mem_cons_self audit).symm

theorem validatePriorArt_not_o5_eq : ¬ O5 validatePriorArtRecord .eq := by
  refine not_o5_eq validatePriorArtModel_meets
    (validatePriorArtModelWith_meets (.invalidSha256 "PC-02") sampleBadPriorArtTwoDefects_sha)
    fun heq => ?_
  have hdiff := congrFun heq sampleBadPriorArtTwoDefects
  simp [validatePriorArtModel, validatePriorArtModelWith] at hdiff

theorem validatePriorArt_const_fails (c : CheckVerdict PriorArtError) :
    ¬ validatePriorArtRecord.Meets (fun _ => c) := by
  intro hm
  cases c with
  | admitted =>
    exact validPriorArtAudit_and_refusal_disjoint
      ((hm.2 _ List.mem_cons_self sampleBadPriorArtRef).mp rfl) sampleBadPriorArtRef_refusal
  | refused _ _ =>
    cases ((hm.2 _ List.mem_cons_self sampleValidPriorArt).mpr sampleValidPriorArt_valid)

theorem validatePriorArt_verdicts :
    Verdicts validatePriorArtRecord (List.replicate (degenerate ValidatePriorArtFn).length false) := by
  exact verdicts_all_false_fn (fun v => ⟨(HasCode.iso (α := CheckVerdict PriorArtError)).inv v, rfl⟩)
    rfl validatePriorArtRecord validatePriorArt_const_fails

def validatePriorArtDecidesClause : Clause ValidatePriorArtFn :=
  ⟨"decides_valid_prior_art", fun f => ∀ audit, f audit = .admitted ↔ ValidPriorArtAudit audit⟩

theorem validatePriorArt_oPair_whole :
    ∀ c ∈ validatePriorArtRecord.props,
      OPair (Pair.whole validatePriorArtRecord c) validatePriorArtRecord.Meets :=
  fun c hc => (oPair_whole_iff _ _ _).mpr
    ⟨validatePriorArtModel, validatePriorArtModel_meets, fun _ => validatePriorArtModel_meets.2 c hc⟩

def validatePriorArtPerInputPair : Pair ValidatePriorArtFn where
  Input := PriorArtAudit
  pre := fun _ => True
  post := fun audit f => f audit = .admitted ↔ ValidPriorArtAudit audit

theorem validatePriorArt_perInput_pairOf :
    validatePriorArtRecord.PairOf validatePriorArtDecidesClause validatePriorArtPerInputPair :=
  ⟨List.mem_cons_self, fun f => by
    simp [IntentRecord.Dom, validatePriorArtRecord, Pair.Met, validatePriorArtPerInputPair,
      validatePriorArtDecidesClause]⟩

theorem validatePriorArt_perInput_oPair :
    OPair validatePriorArtPerInputPair validatePriorArtRecord.Meets :=
  (oPair_correct _ _).mpr ⟨⟨sampleValidPriorArt, trivial⟩, fun audit _ =>
    ⟨validatePriorArtModel, validatePriorArtModel_meets,
      validatePriorArtModel_meets.2 _ List.mem_cons_self audit⟩⟩

theorem priorArt_eq_of_apply_eq (f : ValidatePriorArtFn) (x y : PriorArtAudit)
    (h : ((Covered.iso (W := ValidatePriorArtFn)).to f).apply ((HasCode.iso (α := PriorArtAudit)).to x, ()) =
         ((Covered.iso (W := ValidatePriorArtFn)).to f).apply ((HasCode.iso (α := PriorArtAudit)).to y, ())) :
    f x = f y := by
  change (HasCode.iso (α := CheckVerdict PriorArtError)).to
      (f ((HasCode.iso (α := PriorArtAudit)).inv ((HasCode.iso (α := PriorArtAudit)).to x))) =
    (HasCode.iso (α := CheckVerdict PriorArtError)).to
      (f ((HasCode.iso (α := PriorArtAudit)).inv ((HasCode.iso (α := PriorArtAudit)).to y))) at h
  rw [Iso.inv_to, Iso.inv_to] at h
  have hinv := congrArg (HasCode.iso (α := CheckVerdict PriorArtError)).inv h
  rwa [Iso.inv_to, Iso.inv_to] at hinv

theorem validatePriorArt_whole_witnessVerdicts :
    WitnessVerdicts (Pair.whole validatePriorArtRecord validatePriorArtDecidesClause)
      (List.replicate (witnesses ValidatePriorArtFn).length false) := by
  refine witnessVerdicts_whole_all_false_fn rfl rfl
    (fun v => ⟨(HasCode.iso (α := CheckVerdict PriorArtError)).inv v, rfl⟩) rfl
    validatePriorArtRecord rfl validatePriorArtDecidesClause ?_ ?_
  · intro b hb
    cases b with
    | admitted =>
      exact validPriorArtAudit_and_refusal_disjoint ((hb sampleBadPriorArtRef).mp rfl) sampleBadPriorArtRef_refusal
    | refused _ _ =>
      cases ((hb sampleValidPriorArt).mpr sampleValidPriorArt_valid)
  · intro k hk
    have hsplit := declProd_clock_split (by decide) k ((Sig.mem_clocks_iff k).mp hk)
      ((HasCode.iso (α := PriorArtAudit)).to sampleValidPriorArt)
      ((HasCode.iso (α := PriorArtAudit)).to sampleBadPriorArtRef)
      ((HasCode.iso (α := PriorArtAudit)).to sampleBadPriorArtScope) rfl rfl
    rcases hsplit with hEq | hEq
    · refine ⟨((HasCode.iso (α := PriorArtAudit)).to sampleValidPriorArt, ()),
        ((HasCode.iso (α := PriorArtAudit)).to sampleBadPriorArtRef, ()), hEq, fun f hf hsame => ?_⟩
      have hfeq := priorArt_eq_of_apply_eq f sampleValidPriorArt sampleBadPriorArtRef hsame
      have h1 : f sampleValidPriorArt = .admitted := (hf sampleValidPriorArt).mpr sampleValidPriorArt_valid
      rw [hfeq] at h1
      exact validPriorArtAudit_and_refusal_disjoint ((hf sampleBadPriorArtRef).mp h1) sampleBadPriorArtRef_refusal
    · refine ⟨((HasCode.iso (α := PriorArtAudit)).to sampleValidPriorArt, ()),
        ((HasCode.iso (α := PriorArtAudit)).to sampleBadPriorArtScope, ()), hEq, fun f hf hsame => ?_⟩
      have hfeq := priorArt_eq_of_apply_eq f sampleValidPriorArt sampleBadPriorArtScope hsame
      have h1 : f sampleValidPriorArt = .admitted := (hf sampleValidPriorArt).mpr sampleValidPriorArt_valid
      rw [hfeq] at h1
      exact validPriorArtAudit_and_refusal_disjoint ((hf sampleBadPriorArtScope).mp h1) sampleBadPriorArtScope_refusal

noncomputable def validatePriorArtExtraTestAttack : ValidatePriorArtFn :=
  fun audit =>
    if audit == sampleValidPriorArt then .refused .blankSourceId []
    else validatePriorArtModel audit

theorem validatePriorArt_extraTest_attack_fails :
    ¬ validatePriorArtRecord.Meets validatePriorArtExtraTestAttack := by
  intro hm
  have hok := (hm.2 _ List.mem_cons_self sampleValidPriorArt).mpr sampleValidPriorArt_valid
  simp [validatePriorArtExtraTestAttack] at hok

noncomputable def validatePriorArtRefuseGoodAttack : ValidatePriorArtFn :=
  fun audit =>
    match validatePriorArtModel audit with
    | .admitted => .refused .blankSourceId []
    | .refused p es => .refused p es

theorem validatePriorArt_refuseGood_attack_fails :
    ¬ validatePriorArtRecord.Meets validatePriorArtRefuseGoodAttack := by
  intro hm
  have hok : validatePriorArtModel sampleValidPriorArt = .admitted :=
    (validatePriorArtModel_meets.2 _ List.mem_cons_self sampleValidPriorArt).mpr sampleValidPriorArt_valid
  have hbad := (hm.2 _ List.mem_cons_self sampleValidPriorArt).mpr sampleValidPriorArt_valid
  simp [validatePriorArtRefuseGoodAttack, hok] at hbad

theorem validatePriorArt_healthy_owed :
    ∀ f audit, validatePriorArtRecord.Meets f → HealthyPriorArtAudit audit → f audit = .admitted :=
  fun _ audit hf hh => (hf.2 _ List.mem_cons_self audit).mpr ((validPriorArtAudit_iff_healthy audit).mpr hh)

theorem validatePriorArt_positive_model :
    ∃ f audit, validatePriorArtRecord.Meets f ∧ HealthyPriorArtAudit audit ∧ f audit = .admitted :=
  ⟨validatePriorArtModel, sampleValidPriorArt, validatePriorArtModel_meets,
    (validPriorArtAudit_iff_healthy _).mp sampleValidPriorArt_valid,
    validatePriorArt_healthy_owed validatePriorArtModel sampleValidPriorArt validatePriorArtModel_meets
      ((validPriorArtAudit_iff_healthy _).mp sampleValidPriorArt_valid)⟩

theorem validatePriorArt_negative_model :
    ∃ (f : ValidatePriorArtFn) (audit : PriorArtAudit),
      (∀ x, f x = .admitted → ValidPriorArtAudit x) ∧ HealthyPriorArtAudit audit ∧ f audit ≠ .admitted :=
  ⟨fun _ => .refused .blankSourceId [], sampleValidPriorArt, (fun _ h => by cases h),
    (validPriorArtAudit_iff_healthy _).mp sampleValidPriorArt_valid, by decide⟩

theorem validatePriorArt_outside_healthy : ∃ audit, ¬ HealthyPriorArtAudit audit :=
  ⟨sampleBadPriorArtRef, priorArtRefusal_classified _ _ sampleBadPriorArtRef_refusal⟩

theorem validatePriorArt_reason_classified :
    ∀ f audit primary extras, validatePriorArtRecord.Meets f →
      f audit = .refused primary extras →
        PriorArtRefusal audit primary ∧ ¬ HealthyPriorArtAudit audit := by
  intro f audit primary extras hf hres
  have hpr := (hf.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) audit primary extras hres).1
  exact ⟨hpr, priorArtRefusal_classified audit primary hpr⟩

theorem validatePriorArt_refuses_downgrade :
    ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
      ∀ audit prev curr,
        prev ∈ audit.previousRecords → curr ∈ audit.records →
        curr.sourceId = prev.sourceId →
        priorArtRank curr.state < priorArtRank prev.state →
        f audit ≠ .admitted := by
  intro f hf audit prev curr hprev hcurr heq hlt hok
  exact validPriorArtAudit_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self audit).mp hok)
    (.priorArtDowngrade hprev hcurr heq hlt)

theorem validatePriorArt_refuses_unknown_reference :
    ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
      ∀ audit cit,
        cit ∈ audit.citations →
        cit.sourceId ∉ audit.records.map (·.sourceId) →
        f audit ≠ .admitted := by
  intro f hf audit cit hmem hnot hok
  exact validPriorArtAudit_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self audit).mp hok)
    (.unknownPriorArtReference hmem hnot)

theorem validatePriorArt_refuses_citation_sha256_mismatch :
    ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
      ∀ audit cit r h,
        cit ∈ audit.citations →
        r ∈ audit.records →
        r.sourceId = cit.sourceId →
        cit.pinnedSha256 = some h →
        r.provenanceSha256 ≠ some h →
        f audit ≠ .admitted := by
  intro f hf audit cit r h hcit hr heq hsha hne hok
  exact validPriorArtAudit_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self audit).mp hok)
    (.citationSha256Mismatch hcit hr heq hsha (.inr hne))

theorem validatePriorArt_refuses_unread_predating :
    ∀ f : ValidatePriorArtFn, validatePriorArtRecord.Meets f →
      ∀ audit r,
        audit.requiresZeroUnreadPredating = true →
        r ∈ audit.records → r.predatesClaim = true → r.state ≠ .readVerified →
        f audit ≠ .admitted := by
  intro f hf audit r hreq hmem hpred hne hok
  exact validPriorArtAudit_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self audit).mp hok)
    (.unreadPredatingSource hreq hmem hpred hne)

end PriorArtAdequacy

section CampaignOutcomeAdequacy

theorem validCampaignOutcome_iff_healthy (p : CampaignOutcomeProposal) :
    ValidCampaignOutcome p ↔ HealthyCampaignOutcome p := by
  simp only [ValidCampaignOutcome, HealthyCampaignOutcome, ValidDiscoveryConfirmation,
    acceptedFinalPacketReviews, healthy_nonBlankText_iff, healthy_canonicalExternalTarget_iff,
    healthy_isSelfTargetArda_iff, healthy_minRefereesFor_eq, healthy_disallowedStatusFor_iff,
    healthy_supportingStatusFor_iff]
  exact Iff.rfl

theorem outcomeRefusal_classified (p : CampaignOutcomeProposal) (err : OutcomeError)
    (h : OutcomeRefusal p err) : ¬ HealthyCampaignOutcome p := by
  intro hh
  have hv := (validCampaignOutcome_iff_healthy p).mpr hh
  obtain ⟨htcan, htself, hact, hinteg, hanb, haauth, hainv, hadisj, hfpnb, hrnb, hrasgn, hrnodup,
    hrnoDisq, hrdefs, hracc, hrres, hrmin, hepne, hepforb, hepqual, hsib, hrepro, hdisc, hobs, hbase⟩ := hv
  cases h with
  | blankTargetProject hnb => exact hnb (hasNonWhitespace_of_validCanonicalTarget htcan)
  | invalidTargetProject hinv => exact hinv htcan
  | targetSelfImprovement hs => exact htself hs
  | campaignNotActive hne => exact hne hact
  | integrityViolationPresent hi => rw [hi] at hinteg; cases hinteg
  | blankActorId hmem hnb => exact hnb (hanb _ hmem)
  | missingRequiredActorRole hrole hall =>
    rcases hrole with rfl | rfl
    · obtain ⟨a, ha, hra⟩ := haauth; exact hall a ha hra
    · obtain ⟨a, ha, hri⟩ := hainv; exact hall a ha hri
  | roleOverlap h1 h2 heq hne => exact hne (hadisj _ h1 _ h2 heq)
  | blankFinalPacketId hnb => exact hnb hfpnb
  | blankReviewField hmem hnb =>
    obtain ⟨h1, h2⟩ := hrnb _ hmem
    rcases hnb with h1' | h2'
    · exact h1' h1
    · exact h2' h2
  | unassignedReferee hmem hnot => exact hnot (hrasgn _ hmem)
  | duplicateRefereeOnPacket hcnt => exact not_nodup_of_count_ge_two hcnt hrnodup
  | disqualifyingVerdictPresent hmem hdisq => exact hrnoDisq _ hmem hdisq
  | invalidRepairableDefects hmem hinv =>
    obtain ⟨hrep, hnonrep⟩ := hrdefs _ hmem
    rcases hinv with ⟨hv', hbad⟩ | ⟨hne', hneNil⟩
    · obtain ⟨hneNil, hall⟩ := hrep hv'
      rcases hbad with he | ⟨d, hd, hnb⟩
      · exact hneNil he
      · exact hnb (hall d hd)
    · exact hneNil (hnonrep hne')
  | unsettledRepairableDefect hmem hfp hrep =>
    have hacc := hracc _ hmem hfp
    rw [hrep] at hacc
    cases hacc
  | unresolvedPriorDefect hmem hd hnot =>
    exact hnot (hrres _ hmem _ hd)
  | insufficientAcceptedReferees hlt => omega
  | emptyEpistemicStatus he => exact hepne he
  | invalidEpistemicStatus hmem hforb => exact hepforb _ hmem hforb
  | missingQualifyingEpistemicStatus hall =>
    obtain ⟨s, hs, hq⟩ := hepqual
    exact hall s hs hq
  | invalidNoveltyForOutcome hinv =>
    rcases hinv with ⟨hd, hne⟩ | ⟨hb, hne⟩
    · exact hne (hdisc hd).1
    · exact hne (hbase hb).1
  | missingFrozenHypothesis hd hf =>
    have hfr := (hdisc hd).2.1
    rw [hf] at hfr; cases hfr
  | failedHoldoutForDiscovery hd hfail =>
    exact (hdisc hd).2.2.2.2.1 hfail
  | missingConfirmatoryVerification hd hnc =>
    exact hnc (hdisc hd).2.2.2.2.2
  | missingRivalSteelman hd hcomp hno =>
    have hriv := (hdisc hd).2.2.2.1 hcomp
    rw [hno] at hriv; cases hriv
  | unreadPredatingSourcesRemain hd hpos =>
    have hz := (hdisc hd).2.2.1
    omega
  | missingPriorArtGrounding hb hz =>
    have hge := (hbase hb).2
    omega
  | missingCausalDiagnosis ho hno =>
    obtain ⟨diag, hsome, hnb⟩ := hobs ho
    exact hno diag hsome hnb
  | missingSiblingCausalDiagnosis hmem hst hbad =>
    obtain ⟨hid, hbun, diag, hsome, hnb⟩ := hsib _ hmem hst
    rcases hbad with h1 | h2 | h3
    · exact h1 hid
    · rw [h2] at hbun; cases hbun
    · exact h3 diag hsome hnb
  | missingReproductionSpec hnb => exact hnb hrepro

theorem validCampaignOutcome_and_refusal_disjoint {p : CampaignOutcomeProposal} {err : OutcomeError}
    (hv : ValidCampaignOutcome p) (hr : OutcomeRefusal p err) : False :=
  outcomeRefusal_classified p err hr ((validCampaignOutcome_iff_healthy p).mp hv)

theorem validCampaignOutcome_total (p : CampaignOutcomeProposal) :
    ValidCampaignOutcome p ∨ ∃ err, OutcomeRefusal p err := by
  by_cases htnb : ¬ HasNonWhitespace p.governance.targetProject
  · exact .inr ⟨_, .blankTargetProject htnb⟩
  by_cases htcan : ValidCanonicalTarget p.governance.targetProject
  · by_cases htself : IsArdaTarget p.governance.targetProject
    · exact .inr ⟨_, .targetSelfImprovement htself⟩
    by_cases hact : p.governance.campaignState = .active
    · by_cases hinteg : p.governance.integrityViolationDetected = false
      · by_cases hanb : ∀ a ∈ p.governance.actors, HasNonWhitespace a.actorId
        · by_cases haauth : ∃ a ∈ p.governance.actors, a.role = .authOrResolver
          · by_cases hainv : ∃ a ∈ p.governance.actors, a.role = .investigator
            · by_cases hadisj : ∀ a₁ ∈ p.governance.actors, ∀ a₂ ∈ p.governance.actors,
                  a₁.actorId = a₂.actorId → a₁.role = a₂.role
              · by_cases hfpnb : HasNonWhitespace p.governance.finalPacketId
                · by_cases hrnb : ∀ r ∈ p.governance.reviews,
                      HasNonWhitespace r.packetId ∧ HasNonWhitespace r.refereeId
                  · by_cases hrasgn : ∀ r ∈ p.governance.reviews,
                        ⟨r.refereeId, .blindReferee⟩ ∈ p.governance.actors
                    · by_cases hrnodup : (p.governance.reviews.map fun r => (r.packetId, r.refereeId)).Nodup
                      · by_cases hrnoDisq : ∀ r ∈ p.governance.reviews,
                            r.verdict ≠ .disqualifyingRejection
                        · by_cases hrdefs : ∀ r ∈ p.governance.reviews,
                              (r.verdict = .repairableDefect →
                                r.openDefectIds ≠ [] ∧ ∀ d ∈ r.openDefectIds, HasNonWhitespace d) ∧
                              (r.verdict ≠ .repairableDefect → r.openDefectIds = [])
                          · by_cases hracc : ∀ r ∈ p.governance.reviews,
                                r.packetId = p.governance.finalPacketId → r.verdict = .accepted
                            · by_cases hrres : ∀ r ∈ p.governance.reviews,
                                  ∀ d ∈ r.openDefectIds, d ∈ p.governance.resolvedDefectIds
                              · by_cases hrmin : (acceptedFinalPacketReviews p).length ≥
                                    requiredMinReferees p.claim.proposedOutcome
                                · by_cases hepne : p.claim.epistemicStatuses ≠ []
                                  · by_cases hepforb : ∀ s ∈ p.claim.epistemicStatuses,
                                        ¬ ForbiddenStatusFor p.claim.proposedOutcome s
                                    · by_cases hepqual : ∃ s ∈ p.claim.epistemicStatuses,
                                          QualifyingStatusFor p.claim.proposedOutcome s
                                      · by_cases hsib : ∀ h ∈ p.grounding.siblingDiagnoses,
                                            (h.status = .falsified ∨ h.status = .unresolved) →
                                              HasNonWhitespace h.hypothesisId ∧
                                              h.bundledInHandoff = true ∧
                                              ∃ diag, h.causalDiagnosis = some diag ∧ HasNonWhitespace diag
                                        · by_cases hrepro : HasNonWhitespace p.claim.reproductionSpec
                                          · cases hout : p.claim.proposedOutcome with
                                            | verifiedDiscoveryCandidate =>
                                              by_cases hnov : p.claim.noveltyClass = .structuralNovelty
                                              · by_cases hfr : p.claim.hypothesisFrozen = true
                                                · by_cases hunr : p.grounding.unreadPredatingPriorArtCount = 0
                                                  · by_cases hriv : p.confirmation.isComparative = true →
                                                        p.confirmation.hasFairRivalSteelman = true
                                                    · by_cases hfail : p.confirmation.holdoutState ≠ .spentFailed
                                                      · by_cases hconf : ValidDiscoveryConfirmation p
                                                        · exact .inl ⟨htcan, htself, hact, hinteg, hanb, haauth, hainv, hadisj,
                                                            hfpnb, hrnb, hrasgn, hrnodup, hrnoDisq, hrdefs, hracc, hrres, hrmin,
                                                            hepne, hepforb, hepqual, hsib, hrepro,
                                                            (fun _ => ⟨hnov, hfr, hunr, hriv, hfail, hconf⟩),
                                                            (fun h => by rw [hout] at h; cases h),
                                                            (fun h => by rw [hout] at h; cases h)⟩
                                                        · exact .inr ⟨_, .missingConfirmatoryVerification hout hconf⟩
                                                      · exact .inr ⟨_, .failedHoldoutForDiscovery hout (Classical.not_not.mp hfail)⟩
                                                    · obtain ⟨hcomp, hnf⟩ := Classical.not_imp.mp hriv
                                                      exact .inr ⟨_, .missingRivalSteelman hout hcomp (Bool.eq_false_iff.mpr hnf)⟩
                                                  · exact .inr ⟨_, .unreadPredatingSourcesRemain hout (by omega)⟩
                                                · exact .inr ⟨_, .missingFrozenHypothesis hout (Bool.eq_false_iff.mpr hfr)⟩
                                              · exact .inr ⟨_, .invalidNoveltyForOutcome (.inl ⟨hout, hnov⟩)⟩
                                            | provedObstructionOrNegativeLesson =>
                                              by_cases hdiag : ∃ diag, p.grounding.primaryCausalDiagnosis = some diag ∧
                                                    HasNonWhitespace diag
                                              · exact .inl ⟨htcan, htself, hact, hinteg, hanb, haauth, hainv, hadisj,
                                                  hfpnb, hrnb, hrasgn, hrnodup, hrnoDisq, hrdefs, hracc, hrres, hrmin,
                                                  hepne, hepforb, hepqual, hsib, hrepro,
                                                  (fun h => by rw [hout] at h; cases h),
                                                  (fun _ => hdiag),
                                                  (fun h => by rw [hout] at h; cases h)⟩
                                              · exact .inr ⟨_, .missingCausalDiagnosis hout
                                                  (fun diag hsome hnb => hdiag ⟨diag, hsome, hnb⟩)⟩
                                            | verifiedPriorArtBaseline =>
                                              by_cases hnov : p.claim.noveltyClass = .priorArtAdaptation
                                              · by_cases hrv : p.grounding.readVerifiedPriorArtCount ≥ 1
                                                · exact .inl ⟨htcan, htself, hact, hinteg, hanb, haauth, hainv, hadisj,
                                                    hfpnb, hrnb, hrasgn, hrnodup, hrnoDisq, hrdefs, hracc, hrres, hrmin,
                                                    hepne, hepforb, hepqual, hsib, hrepro,
                                                    (fun h => by rw [hout] at h; cases h),
                                                    (fun h => by rw [hout] at h; cases h),
                                                    (fun _ => ⟨hnov, hrv⟩)⟩
                                                · exact .inr ⟨_, .missingPriorArtGrounding hout (by omega)⟩
                                              · exact .inr ⟨_, .invalidNoveltyForOutcome (.inr ⟨hout, hnov⟩)⟩
                                          · exact .inr ⟨_, .missingReproductionSpec hrepro⟩
                                        · obtain ⟨h, hh⟩ := Classical.not_forall.mp hsib
                                          obtain ⟨hmem, h2⟩ := Classical.not_imp.mp hh
                                          obtain ⟨hst, hbad⟩ := Classical.not_imp.mp h2
                                          rcases Classical.not_and_iff_not_or_not.mp hbad with h1 | h3
                                          · exact .inr ⟨_, .missingSiblingCausalDiagnosis hmem hst (.inl h1)⟩
                                          · rcases Classical.not_and_iff_not_or_not.mp h3 with h4 | h5
                                            · exact .inr ⟨_, .missingSiblingCausalDiagnosis hmem hst
                                                (.inr (.inl (Bool.eq_false_iff.mpr h4)))⟩
                                            · exact .inr ⟨_, .missingSiblingCausalDiagnosis hmem hst
                                                (.inr (.inr (fun diag hsome hnb => h5 ⟨diag, hsome, hnb⟩)))⟩
                                      · exact .inr ⟨_, .missingQualifyingEpistemicStatus (fun s hs hq => hepqual ⟨s, hs, hq⟩)⟩
                                    · obtain ⟨s, hs⟩ := Classical.not_forall.mp hepforb
                                      obtain ⟨hmem, hf⟩ := Classical.not_imp.mp hs
                                      exact .inr ⟨_, .invalidEpistemicStatus hmem (Classical.not_not.mp hf)⟩
                                  · exact .inr ⟨_, .emptyEpistemicStatus (Classical.not_not.mp hepne)⟩
                                · exact .inr ⟨_, .insufficientAcceptedReferees (by omega)⟩
                              · obtain ⟨r, hr⟩ := Classical.not_forall.mp hrres
                                obtain ⟨hmem, hr2⟩ := Classical.not_imp.mp hr
                                obtain ⟨d, hd⟩ := Classical.not_forall.mp hr2
                                obtain ⟨hdmem, hnot⟩ := Classical.not_imp.mp hd
                                exact .inr ⟨_, .unresolvedPriorDefect hmem hdmem hnot⟩
                            · obtain ⟨r, hr⟩ := Classical.not_forall.mp hracc
                              obtain ⟨hmem, hr2⟩ := Classical.not_imp.mp hr
                              obtain ⟨hfp, hne⟩ := Classical.not_imp.mp hr2
                              cases hv : r.verdict with
                              | accepted => exact absurd hv hne
                              | repairableDefect => exact .inr ⟨_, .unsettledRepairableDefect hmem hfp hv⟩
                              | disqualifyingRejection => exact .inr ⟨_, .disqualifyingVerdictPresent hmem hv⟩
                          · obtain ⟨r, hr⟩ := Classical.not_forall.mp hrdefs
                            obtain ⟨hmem, hbad⟩ := Classical.not_imp.mp hr
                            rcases Classical.not_and_iff_not_or_not.mp hbad with h1 | h2
                            · obtain ⟨hv', hbad2⟩ := Classical.not_imp.mp h1
                              rcases Classical.not_and_iff_not_or_not.mp hbad2 with he | hall
                              · exact .inr ⟨_, .invalidRepairableDefects hmem (.inl ⟨hv', .inl (Classical.not_not.mp he)⟩)⟩
                              · obtain ⟨d, hd⟩ := Classical.not_forall.mp hall
                                obtain ⟨hdmem, hnb⟩ := Classical.not_imp.mp hd
                                exact .inr ⟨_, .invalidRepairableDefects hmem (.inl ⟨hv', .inr ⟨d, hdmem, hnb⟩⟩)⟩
                            · obtain ⟨hne', hneNil⟩ := Classical.not_imp.mp h2
                              exact .inr ⟨_, .invalidRepairableDefects hmem (.inr ⟨hne', hneNil⟩)⟩
                        · obtain ⟨r, hr⟩ := Classical.not_forall.mp hrnoDisq
                          obtain ⟨hmem, hd⟩ := Classical.not_imp.mp hr
                          exact .inr ⟨_, .disqualifyingVerdictPresent hmem (Classical.not_not.mp hd)⟩
                      · obtain ⟨⟨pkt, refId⟩, hcnt⟩ := exists_count_ge_two_of_not_nodup hrnodup
                        exact .inr ⟨_, .duplicateRefereeOnPacket hcnt⟩
                    · obtain ⟨r, hr⟩ := Classical.not_forall.mp hrasgn
                      obtain ⟨hmem, hnot⟩ := Classical.not_imp.mp hr
                      exact .inr ⟨_, .unassignedReferee hmem hnot⟩
                  · obtain ⟨r, hr⟩ := Classical.not_forall.mp hrnb
                    obtain ⟨hmem, hnb⟩ := Classical.not_imp.mp hr
                    exact .inr ⟨_, .blankReviewField hmem (Classical.not_and_iff_not_or_not.mp hnb)⟩
                · exact .inr ⟨_, .blankFinalPacketId hfpnb⟩
              · obtain ⟨a₁, h1⟩ := Classical.not_forall.mp hadisj
                obtain ⟨hm1, h2⟩ := Classical.not_imp.mp h1
                obtain ⟨a₂, h3⟩ := Classical.not_forall.mp h2
                obtain ⟨hm2, h4⟩ := Classical.not_imp.mp h3
                obtain ⟨heq, hne⟩ := Classical.not_imp.mp h4
                exact .inr ⟨_, .roleOverlap hm1 hm2 heq hne⟩
            · exact .inr ⟨_, .missingRequiredActorRole (.inr rfl) (fun a ha hri => hainv ⟨a, ha, hri⟩)⟩
          · exact .inr ⟨_, .missingRequiredActorRole (.inl rfl) (fun a ha hra => haauth ⟨a, ha, hra⟩)⟩
        · obtain ⟨a, ha⟩ := Classical.not_forall.mp hanb
          obtain ⟨hmem, hnb⟩ := Classical.not_imp.mp ha
          exact .inr ⟨_, .blankActorId hmem hnb⟩
      · exact .inr ⟨_, .integrityViolationPresent (by
          cases hb : p.governance.integrityViolationDetected
          · exact absurd hb hinteg
          · rfl)⟩
    · exact .inr ⟨_, .campaignNotActive hact⟩
  · exact .inr ⟨_, .invalidTargetProject htcan⟩

def sampleValidDiscovery : CampaignOutcomeProposal where
  governance :=
    { targetProject := "rbeauchamp/acorn"
      campaignState := .active
      integrityViolationDetected := false
      actors :=
        [ ⟨"owner-1", .authOrResolver⟩
        , ⟨"inv-1", .investigator⟩
        , ⟨"ref-1", .blindReferee⟩
        , ⟨"ref-2", .blindReferee⟩ ]
      finalPacketId := "pkt-02"
      reviews :=
        [ ⟨"pkt-01", "ref-1", .repairableDefect, ["DEF-01"]⟩
        , ⟨"pkt-02", "ref-1", .accepted, []⟩
        , ⟨"pkt-02", "ref-2", .accepted, []⟩ ]
      resolvedDefectIds := ["DEF-01"] }
  claim :=
    { proposedOutcome := .verifiedDiscoveryCandidate
      noveltyClass := .structuralNovelty
      hypothesisFrozen := true
      epistemicStatuses := [.constructed, .machineChecked]
      reproductionSpec := "lake build && lake exe check" }
  confirmation :=
    { confirmationMode := .deductiveProof
      holdoutState := .untouched
      hasIndependentMachineCheckedProof := true
      isComparative := true
      hasFairRivalSteelman := true }
  grounding :=
    { unreadPredatingPriorArtCount := 0
      readVerifiedPriorArtCount := 2
      primaryCausalDiagnosis := none
      siblingDiagnoses := [] }

def sampleValidObstruction : CampaignOutcomeProposal where
  governance :=
    { targetProject := "rbeauchamp/acorn"
      campaignState := .active
      integrityViolationDetected := false
      actors :=
        [ ⟨"owner-1", .authOrResolver⟩
        , ⟨"inv-1", .investigator⟩
        , ⟨"ref-1", .blindReferee⟩ ]
      finalPacketId := "pkt-01"
      reviews := [⟨"pkt-01", "ref-1", .accepted, []⟩]
      resolvedDefectIds := [] }
  claim :=
    { proposedOutcome := .provedObstructionOrNegativeLesson
      noveltyClass := .structuralNovelty
      hypothesisFrozen := false
      epistemicStatuses := [.assumed, .machineChecked]
      reproductionSpec := "lake build && check-obstruction" }
  confirmation :=
    { confirmationMode := .deductiveProof
      holdoutState := .untouched
      hasIndependentMachineCheckedProof := true
      isComparative := false
      hasFairRivalSteelman := false }
  grounding :=
    { unreadPredatingPriorArtCount := 0
      readVerifiedPriorArtCount := 1
      primaryCausalDiagnosis := some "Counterexample k=7 falsifies bound."
      siblingDiagnoses := [⟨"hyp-01", .falsified, some "Counterexample k=7 falsifies bound.", true⟩] }

def sampleValidBaseline : CampaignOutcomeProposal where
  governance :=
    { targetProject := "ext-compiler-opt"
      campaignState := .active
      integrityViolationDetected := false
      actors :=
        [ ⟨"owner-2", .authOrResolver⟩
        , ⟨"inv-2", .investigator⟩
        , ⟨"ref-3", .blindReferee⟩ ]
      finalPacketId := "pkt-01"
      reviews := [⟨"pkt-01", "ref-3", .accepted, []⟩]
      resolvedDefectIds := [] }
  claim :=
    { proposedOutcome := .verifiedPriorArtBaseline
      noveltyClass := .priorArtAdaptation
      hypothesisFrozen := false
      epistemicStatuses := [.constructed, .observed]
      reproductionSpec := "run-baseline --ref PC-02" }
  confirmation :=
    { confirmationMode := .empiricalHoldout
      holdoutState := .untouched
      hasIndependentMachineCheckedProof := false
      isComparative := false
      hasFairRivalSteelman := false }
  grounding :=
    { unreadPredatingPriorArtCount := 0
      readVerifiedPriorArtCount := 1
      primaryCausalDiagnosis := none
      siblingDiagnoses := [] }

def sampleBadOutcomeSelfTarget : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    governance := { sampleValidDiscovery.governance with targetProject := "arda" } }

def sampleBadOutcomeNoRepro : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    claim := { sampleValidDiscovery.claim with reproductionSpec := "" } }

def sampleBadOutcomeTwoDefects : CampaignOutcomeProposal :=
  { sampleValidDiscovery with
    governance := { sampleValidDiscovery.governance with targetProject := "arda" }
    claim := { sampleValidDiscovery.claim with reproductionSpec := "" } }

theorem sampleValidDiscovery_valid : ValidCampaignOutcome sampleValidDiscovery := by
  refine ⟨validCanonicalTarget_of_bool (by decide), by unfold IsArdaTarget; decide, rfl, rfl, ?_, ?_, ?_, ?_,
    ⟨'p', by decide, by decide⟩, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, by decide, ?_, ?_,
    ?_, ⟨'l', by decide, by decide⟩, ?_, (fun h => by cases h), (fun h => by cases h)⟩
  · intro a ha
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> first
      | exact ⟨'o', by decide, by decide⟩
      | exact ⟨'i', by decide, by decide⟩
      | exact ⟨'r', by decide, by decide⟩
  · exact ⟨⟨"owner-1", .authOrResolver⟩, by decide, rfl⟩
  · exact ⟨⟨"inv-1", .investigator⟩, by decide, rfl⟩
  · intro a₁ h1 a₂ h2 heq
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp at heq)
  · intro r hr
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      exact ⟨⟨'p', by decide, by decide⟩, ⟨'r', by decide, by decide⟩⟩
  · intro r hr
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · intro r hr
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide
  · intro r hr
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine ⟨fun _ => ⟨by decide, fun d hd => ?_⟩, fun h => absurd rfl h⟩
      simp only [List.mem_singleton] at hd
      subst hd
      exact ⟨'D', by decide, by decide⟩
    · exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
    · exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
  · intro r hr hfp
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simp [sampleValidDiscovery] at hfp
    · rfl
    · rfl
  · intro r hr d hd
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simp only [List.mem_singleton] at hd
      subst hd; decide
    · cases hd
    · cases hd
  · intro s hs
    simp only [sampleValidDiscovery, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [ForbiddenStatusFor, sampleValidDiscovery]
  · exact ⟨.machineChecked, by decide, by simp [QualifyingStatusFor, sampleValidDiscovery]⟩
  · intro h hm; cases hm
  · intro _
    exact ⟨rfl, rfl, rfl, (fun _ => rfl), by decide, ⟨rfl, by decide⟩⟩

theorem sampleValidObstruction_valid : ValidCampaignOutcome sampleValidObstruction := by
  refine ⟨validCanonicalTarget_of_bool (by decide), by unfold IsArdaTarget; decide, rfl, rfl, ?_, ?_, ?_, ?_,
    ⟨'p', by decide, by decide⟩, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, by decide, ?_, ?_,
    ?_, ⟨'l', by decide, by decide⟩, (fun h => by cases h),
    (fun _ => ⟨"Counterexample k=7 falsifies bound.", rfl, ⟨'C', by decide, by decide⟩⟩),
    (fun h => by cases h)⟩
  · intro a ha
    simp only [sampleValidObstruction, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first
      | exact ⟨'o', by decide, by decide⟩
      | exact ⟨'i', by decide, by decide⟩
      | exact ⟨'r', by decide, by decide⟩
  · exact ⟨⟨"owner-1", .authOrResolver⟩, by decide, rfl⟩
  · exact ⟨⟨"inv-1", .investigator⟩, by decide, rfl⟩
  · intro a₁ h1 a₂ h2 heq
    simp only [sampleValidObstruction, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      first | rfl | (simp at heq)
  · intro r hr
    simp only [sampleValidObstruction, List.mem_singleton] at hr
    subst hr
    exact ⟨⟨'p', by decide, by decide⟩, ⟨'r', by decide, by decide⟩⟩
  · intro r hr
    simp only [sampleValidObstruction, List.mem_singleton] at hr
    subst hr; decide
  · intro r hr
    simp only [sampleValidObstruction, List.mem_singleton] at hr
    subst hr; decide
  · intro r hr
    simp only [sampleValidObstruction, List.mem_singleton] at hr
    subst hr
    exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
  · intro r hr _
    simp only [sampleValidObstruction, List.mem_singleton] at hr
    subst hr; rfl
  · intro r hr d hd
    simp only [sampleValidObstruction, List.mem_singleton] at hr
    subst hr; cases hd
  · intro s hs
    simp only [sampleValidObstruction, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [ForbiddenStatusFor, sampleValidObstruction]
  · exact ⟨.machineChecked, by decide, by simp [QualifyingStatusFor, sampleValidObstruction]⟩
  · intro h hm _
    simp only [sampleValidObstruction, List.mem_singleton] at hm
    subst hm
    exact ⟨⟨'h', by decide, by decide⟩, rfl,
      "Counterexample k=7 falsifies bound.", rfl, ⟨'C', by decide, by decide⟩⟩

theorem sampleValidBaseline_valid : ValidCampaignOutcome sampleValidBaseline := by
  refine ⟨validCanonicalTarget_of_bool (by decide), by unfold IsArdaTarget; decide, rfl, rfl, ?_, ?_, ?_, ?_,
    ⟨'p', by decide, by decide⟩, ?_, ?_, by decide, ?_, ?_, ?_, ?_, by decide, by decide, ?_, ?_,
    ?_, ⟨'r', by decide, by decide⟩, (fun h => by cases h), (fun h => by cases h),
    (fun _ => ⟨rfl, by decide⟩)⟩
  · intro a ha
    simp only [sampleValidBaseline, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> first
      | exact ⟨'o', by decide, by decide⟩
      | exact ⟨'i', by decide, by decide⟩
      | exact ⟨'r', by decide, by decide⟩
  · exact ⟨⟨"owner-2", .authOrResolver⟩, by decide, rfl⟩
  · exact ⟨⟨"inv-2", .investigator⟩, by decide, rfl⟩
  · intro a₁ h1 a₂ h2 heq
    simp only [sampleValidBaseline, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      first | rfl | (simp at heq)
  · intro r hr
    simp only [sampleValidBaseline, List.mem_singleton] at hr
    subst hr
    exact ⟨⟨'p', by decide, by decide⟩, ⟨'r', by decide, by decide⟩⟩
  · intro r hr
    simp only [sampleValidBaseline, List.mem_singleton] at hr
    subst hr; decide
  · intro r hr
    simp only [sampleValidBaseline, List.mem_singleton] at hr
    subst hr; decide
  · intro r hr
    simp only [sampleValidBaseline, List.mem_singleton] at hr
    subst hr
    exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
  · intro r hr _
    simp only [sampleValidBaseline, List.mem_singleton] at hr
    subst hr; rfl
  · intro r hr d hd
    simp only [sampleValidBaseline, List.mem_singleton] at hr
    subst hr; cases hd
  · intro s hs
    simp only [sampleValidBaseline, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [ForbiddenStatusFor, sampleValidBaseline]
  · exact ⟨.observed, by decide, by simp [QualifyingStatusFor, sampleValidBaseline]⟩
  · intro h hm; cases hm

theorem sampleBadOutcomeSelfTarget_refusal :
    OutcomeRefusal sampleBadOutcomeSelfTarget (.governance .targetSelfImprovement) :=
  .targetSelfImprovement (by unfold IsArdaTarget; decide)

theorem sampleBadOutcomeNoRepro_refusal :
    OutcomeRefusal sampleBadOutcomeNoRepro (.claim .missingReproductionSpec) :=
  .missingReproductionSpec (by rintro ⟨c, hc, _⟩; simp [sampleBadOutcomeNoRepro] at hc)

theorem sampleBadOutcomeTwoDefects_self :
    OutcomeRefusal sampleBadOutcomeTwoDefects (.governance .targetSelfImprovement) :=
  .targetSelfImprovement (by unfold IsArdaTarget; decide)

theorem sampleBadOutcomeTwoDefects_repro :
    OutcomeRefusal sampleBadOutcomeTwoDefects (.claim .missingReproductionSpec) :=
  .missingReproductionSpec (by rintro ⟨c, hc, _⟩; simp [sampleBadOutcomeTwoDefects] at hc)

theorem exists_outcomeRefusal_of_not_valid (p : CampaignOutcomeProposal)
    (h : ¬ ValidCampaignOutcome p) : ∃ err, OutcomeRefusal p err :=
  (validCampaignOutcome_total p).resolve_left h

noncomputable def validateCampaignOutcomeModelWith (err : OutcomeError)
    (_herr : OutcomeRefusal sampleBadOutcomeTwoDefects err) : ValidateCampaignOutcomeFn :=
  open Classical in
  fun p =>
    if p = sampleBadOutcomeTwoDefects then
      .refused err []
    else if h : ValidCampaignOutcome p then
      .admitted p.claim.proposedOutcome
    else
      .refused (Classical.choose (exists_outcomeRefusal_of_not_valid p h)) []

noncomputable def validateCampaignOutcomeModel : ValidateCampaignOutcomeFn :=
  validateCampaignOutcomeModelWith (.governance .targetSelfImprovement) sampleBadOutcomeTwoDefects_self

theorem validateCampaignOutcomeModelWith_meets (err : OutcomeError)
    (herr : OutcomeRefusal sampleBadOutcomeTwoDefects err) :
    validateCampaignOutcomeRecord.Meets (validateCampaignOutcomeModelWith err herr) := by
  refine ⟨(fun _ h => nomatch h), fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro prop out
    dsimp [validateCampaignOutcomeModelWith]
    split
    · next heq =>
      subst heq
      exact ⟨(fun h => by cases h), (fun ⟨hv, _⟩ => absurd hv (fun h => validCampaignOutcome_and_refusal_disjoint h herr))⟩
    · split
      · next hv =>
        constructor
        · intro h; cases h; exact ⟨hv, rfl⟩
        · rintro ⟨_, rfl⟩; rfl
      · next hnv => exact ⟨(fun h => by cases h), (fun ⟨hv, _⟩ => absurd hv hnv)⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro prop primary extras hres
    dsimp [validateCampaignOutcomeModelWith] at hres
    split at hres
    · next heq =>
      cases hres
      subst heq
      exact ⟨herr, fun _ h => nomatch h⟩
    · split at hres
      · cases hres
      · next hnv =>
        cases hres
        exact ⟨Classical.choose_spec (exists_outcomeRefusal_of_not_valid prop hnv), fun _ h => nomatch h⟩
  exact nomatch hp

theorem validateCampaignOutcomeModel_meets :
    validateCampaignOutcomeRecord.Meets validateCampaignOutcomeModel :=
  validateCampaignOutcomeModelWith_meets (.governance .targetSelfImprovement) sampleBadOutcomeTwoDefects_self

theorem validateCampaignOutcome_o2 : O2 validateCampaignOutcomeRecord := by
  refine (o2_correct _).mpr ⟨⟨validateCampaignOutcomeModel, (fun _ h => nomatch h)⟩, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨sampleValidDiscovery, sampleValidDiscovery_valid⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨(sampleBadOutcomeSelfTarget, .governance .targetSelfImprovement), sampleBadOutcomeSelfTarget_refusal⟩
  exact nomatch hp

theorem validateCampaignOutcome_o2Run : O2Run validateCampaignOutcomeRecord :=
  o2Run_of_meets validateCampaignOutcomeModel_meets

theorem validateCampaignOutcome_o3 : O3 validateCampaignOutcomeRecord := by
  refine (o3_correct _).mpr fun c hc => ?_
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .admitted .verifiedDiscoveryCandidate, fun h => ?_⟩
    exact validCampaignOutcome_and_refusal_disjoint
      ((h sampleBadOutcomeSelfTarget .verifiedDiscoveryCandidate).mp rfl).1
      sampleBadOutcomeSelfTarget_refusal
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .refused (.governance .targetSelfImprovement) [], fun h => ?_⟩
    exact validCampaignOutcome_and_refusal_disjoint sampleValidDiscovery_valid
      (h sampleValidDiscovery (.governance .targetSelfImprovement) [] rfl).1
  exact nomatch hc

theorem validateCampaignOutcome_o4 : O4 validateCampaignOutcomeRecord := o4_function _ rfl

def ValidateCampaignOutcomeFreedom : Freedom ValidateCampaignOutcomeFn :=
  .rel fun f g => ∀ p out, f p = .admitted out ↔ g p = .admitted out

theorem validateCampaignOutcome_o5 :
    O5 validateCampaignOutcomeRecord ValidateCampaignOutcomeFreedom := by
  refine ⟨fun f g hf hg p out => ?_, trivial⟩
  exact (hf.2 _ List.mem_cons_self p out).trans (hg.2 _ List.mem_cons_self p out).symm

theorem validateCampaignOutcome_not_o5_eq : ¬ O5 validateCampaignOutcomeRecord .eq := by
  refine not_o5_eq validateCampaignOutcomeModel_meets
    (validateCampaignOutcomeModelWith_meets (.claim .missingReproductionSpec) sampleBadOutcomeTwoDefects_repro)
    fun heq => ?_
  have hdiff := congrFun heq sampleBadOutcomeTwoDefects
  simp [validateCampaignOutcomeModel, validateCampaignOutcomeModelWith] at hdiff

theorem validateCampaignOutcome_const_fails (c : AdmissionResult OutcomeError OutcomeKind) :
    ¬ validateCampaignOutcomeRecord.Meets (fun _ => c) := by
  intro hm
  cases c with
  | admitted out =>
    exact validCampaignOutcome_and_refusal_disjoint
      ((hm.2 _ List.mem_cons_self sampleBadOutcomeSelfTarget out).mp rfl).1
      sampleBadOutcomeSelfTarget_refusal
  | refused _ _ =>
    cases ((hm.2 _ List.mem_cons_self sampleValidDiscovery .verifiedDiscoveryCandidate).mpr
      ⟨sampleValidDiscovery_valid, rfl⟩)

theorem validateCampaignOutcome_verdicts :
    Verdicts validateCampaignOutcomeRecord
      (List.replicate (degenerate ValidateCampaignOutcomeFn).length false) := by
  exact verdicts_all_false_fn
    (fun v => ⟨(HasCode.iso (α := AdmissionResult OutcomeError OutcomeKind)).inv v, rfl⟩)
    rfl validateCampaignOutcomeRecord validateCampaignOutcome_const_fails

def validateCampaignOutcomeDecidesClause : Clause ValidateCampaignOutcomeFn :=
  ⟨"decides_valid_outcome", fun f => ∀ p out,
    f p = .admitted out ↔ ValidCampaignOutcome p ∧ out = p.claim.proposedOutcome⟩

theorem validateCampaignOutcome_oPair_whole :
    ∀ c ∈ validateCampaignOutcomeRecord.props,
      OPair (Pair.whole validateCampaignOutcomeRecord c) validateCampaignOutcomeRecord.Meets :=
  fun c hc => (oPair_whole_iff _ _ _).mpr
    ⟨validateCampaignOutcomeModel, validateCampaignOutcomeModel_meets,
      fun _ => validateCampaignOutcomeModel_meets.2 c hc⟩

def validateCampaignOutcomePerInputPair : Pair ValidateCampaignOutcomeFn where
  Input := CampaignOutcomeProposal
  pre := fun _ => True
  post := fun p f => ∀ out, f p = .admitted out ↔ ValidCampaignOutcome p ∧ out = p.claim.proposedOutcome

theorem validateCampaignOutcome_perInput_pairOf :
    validateCampaignOutcomeRecord.PairOf validateCampaignOutcomeDecidesClause
      validateCampaignOutcomePerInputPair :=
  ⟨List.mem_cons_self, fun f => by
    simp [IntentRecord.Dom, validateCampaignOutcomeRecord, Pair.Met,
      validateCampaignOutcomePerInputPair, validateCampaignOutcomeDecidesClause]⟩

theorem validateCampaignOutcome_perInput_oPair :
    OPair validateCampaignOutcomePerInputPair validateCampaignOutcomeRecord.Meets :=
  (oPair_correct _ _).mpr ⟨⟨sampleValidDiscovery, trivial⟩, fun p _ =>
    ⟨validateCampaignOutcomeModel, validateCampaignOutcomeModel_meets,
      validateCampaignOutcomeModel_meets.2 _ List.mem_cons_self p⟩⟩

theorem outcome_eq_of_apply_eq (f : ValidateCampaignOutcomeFn) (x y : CampaignOutcomeProposal)
    (h : ((Covered.iso (W := ValidateCampaignOutcomeFn)).to f).apply ((HasCode.iso (α := CampaignOutcomeProposal)).to x, ()) =
         ((Covered.iso (W := ValidateCampaignOutcomeFn)).to f).apply ((HasCode.iso (α := CampaignOutcomeProposal)).to y, ())) :
    f x = f y := by
  change (HasCode.iso (α := AdmissionResult OutcomeError OutcomeKind)).to
      (f ((HasCode.iso (α := CampaignOutcomeProposal)).inv ((HasCode.iso (α := CampaignOutcomeProposal)).to x))) =
    (HasCode.iso (α := AdmissionResult OutcomeError OutcomeKind)).to
      (f ((HasCode.iso (α := CampaignOutcomeProposal)).inv ((HasCode.iso (α := CampaignOutcomeProposal)).to y))) at h
  rw [Iso.inv_to, Iso.inv_to] at h
  have hinv := congrArg (HasCode.iso (α := AdmissionResult OutcomeError OutcomeKind)).inv h
  rwa [Iso.inv_to, Iso.inv_to] at hinv

theorem validateCampaignOutcome_whole_witnessVerdicts :
    WitnessVerdicts (Pair.whole validateCampaignOutcomeRecord validateCampaignOutcomeDecidesClause)
      (List.replicate (witnesses ValidateCampaignOutcomeFn).length false) := by
  refine witnessVerdicts_whole_all_false_fn rfl rfl
    (fun v => ⟨(HasCode.iso (α := AdmissionResult OutcomeError OutcomeKind)).inv v, rfl⟩) rfl
    validateCampaignOutcomeRecord rfl validateCampaignOutcomeDecidesClause ?_ ?_
  · intro b hb
    cases b with
    | admitted out =>
      exact validCampaignOutcome_and_refusal_disjoint
        ((hb sampleBadOutcomeSelfTarget out).mp rfl).1 sampleBadOutcomeSelfTarget_refusal
    | refused _ _ =>
      cases ((hb sampleValidDiscovery .verifiedDiscoveryCandidate).mpr
        ⟨sampleValidDiscovery_valid, rfl⟩)
  · intro k hk
    have hsplit := declProd_clock_split (by decide) k ((Sig.mem_clocks_iff k).mp hk)
      ((HasCode.iso (α := CampaignOutcomeProposal)).to sampleValidDiscovery)
      ((HasCode.iso (α := CampaignOutcomeProposal)).to sampleBadOutcomeNoRepro)
      ((HasCode.iso (α := CampaignOutcomeProposal)).to sampleBadOutcomeSelfTarget) rfl rfl
    rcases hsplit with hEq | hEq
    · refine ⟨((HasCode.iso (α := CampaignOutcomeProposal)).to sampleValidDiscovery, ()),
        ((HasCode.iso (α := CampaignOutcomeProposal)).to sampleBadOutcomeNoRepro, ()), hEq, fun f hf hsame => ?_⟩
      have hfeq := outcome_eq_of_apply_eq f sampleValidDiscovery sampleBadOutcomeNoRepro hsame
      have h1 : f sampleValidDiscovery = .admitted .verifiedDiscoveryCandidate :=
        (hf sampleValidDiscovery .verifiedDiscoveryCandidate).mpr ⟨sampleValidDiscovery_valid, rfl⟩
      rw [hfeq] at h1
      exact validCampaignOutcome_and_refusal_disjoint
        ((hf sampleBadOutcomeNoRepro .verifiedDiscoveryCandidate).mp h1).1
        sampleBadOutcomeNoRepro_refusal
    · refine ⟨((HasCode.iso (α := CampaignOutcomeProposal)).to sampleValidDiscovery, ()),
        ((HasCode.iso (α := CampaignOutcomeProposal)).to sampleBadOutcomeSelfTarget, ()), hEq, fun f hf hsame => ?_⟩
      have hfeq := outcome_eq_of_apply_eq f sampleValidDiscovery sampleBadOutcomeSelfTarget hsame
      have h1 : f sampleValidDiscovery = .admitted .verifiedDiscoveryCandidate :=
        (hf sampleValidDiscovery .verifiedDiscoveryCandidate).mpr ⟨sampleValidDiscovery_valid, rfl⟩
      rw [hfeq] at h1
      exact validCampaignOutcome_and_refusal_disjoint
        ((hf sampleBadOutcomeSelfTarget .verifiedDiscoveryCandidate).mp h1).1
        sampleBadOutcomeSelfTarget_refusal

noncomputable def validateCampaignOutcomeExtraTestAttack : ValidateCampaignOutcomeFn :=
  fun p =>
    if p == sampleValidDiscovery then .refused (.governance .targetSelfImprovement) []
    else validateCampaignOutcomeModel p

theorem validateCampaignOutcome_extraTest_attack_fails :
    ¬ validateCampaignOutcomeRecord.Meets validateCampaignOutcomeExtraTestAttack := by
  intro hm
  have hok := (hm.2 _ List.mem_cons_self sampleValidDiscovery .verifiedDiscoveryCandidate).mpr
    ⟨sampleValidDiscovery_valid, rfl⟩
  simp [validateCampaignOutcomeExtraTestAttack] at hok

noncomputable def validateCampaignOutcomeRefuseGoodAttack : ValidateCampaignOutcomeFn :=
  fun p =>
    match validateCampaignOutcomeModel p with
    | .admitted _ => .refused (.governance .targetSelfImprovement) []
    | .refused pr es => .refused pr es

theorem validateCampaignOutcome_refuseGood_attack_fails :
    ¬ validateCampaignOutcomeRecord.Meets validateCampaignOutcomeRefuseGoodAttack := by
  intro hm
  have hok : validateCampaignOutcomeModel sampleValidDiscovery = .admitted .verifiedDiscoveryCandidate :=
    (validateCampaignOutcomeModel_meets.2 _ List.mem_cons_self sampleValidDiscovery
      .verifiedDiscoveryCandidate).mpr ⟨sampleValidDiscovery_valid, rfl⟩
  have hbad := (hm.2 _ List.mem_cons_self sampleValidDiscovery .verifiedDiscoveryCandidate).mpr
    ⟨sampleValidDiscovery_valid, rfl⟩
  simp [validateCampaignOutcomeRefuseGoodAttack, hok] at hbad

theorem validateCampaignOutcome_healthy_owed :
    ∀ f p, validateCampaignOutcomeRecord.Meets f → HealthyCampaignOutcome p →
      f p = .admitted p.claim.proposedOutcome :=
  fun _ p hf hh =>
    (hf.2 _ List.mem_cons_self p p.claim.proposedOutcome).mpr
      ⟨(validCampaignOutcome_iff_healthy p).mpr hh, rfl⟩

theorem validateCampaignOutcome_positive_model :
    ∃ f p, validateCampaignOutcomeRecord.Meets f ∧ HealthyCampaignOutcome p ∧
      f p = .admitted p.claim.proposedOutcome :=
  ⟨validateCampaignOutcomeModel, sampleValidDiscovery, validateCampaignOutcomeModel_meets,
    (validCampaignOutcome_iff_healthy _).mp sampleValidDiscovery_valid,
    validateCampaignOutcome_healthy_owed validateCampaignOutcomeModel sampleValidDiscovery
      validateCampaignOutcomeModel_meets ((validCampaignOutcome_iff_healthy _).mp sampleValidDiscovery_valid)⟩

theorem validateCampaignOutcome_negative_model :
    ∃ (f : ValidateCampaignOutcomeFn) (p : CampaignOutcomeProposal),
      (∀ x out, f x = .admitted out → ValidCampaignOutcome x ∧ out = x.claim.proposedOutcome) ∧
      HealthyCampaignOutcome p ∧ f p ≠ .admitted p.claim.proposedOutcome :=
  ⟨fun _ => .refused (.governance .targetSelfImprovement) [], sampleValidDiscovery,
    (fun _ _ h => by cases h),
    (validCampaignOutcome_iff_healthy _).mp sampleValidDiscovery_valid, by decide⟩

theorem validateCampaignOutcome_outside_healthy : ∃ p, ¬ HealthyCampaignOutcome p :=
  ⟨sampleBadOutcomeSelfTarget, outcomeRefusal_classified _ _ sampleBadOutcomeSelfTarget_refusal⟩

theorem validateCampaignOutcome_reason_classified :
    ∀ f p primary extras, validateCampaignOutcomeRecord.Meets f →
      f p = .refused primary extras →
        OutcomeRefusal p primary ∧ ¬ HealthyCampaignOutcome p := by
  intro f p primary extras hf hres
  have hpr := (hf.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) p primary extras hres).1
  exact ⟨hpr, outcomeRefusal_classified p primary hpr⟩

theorem validateCampaignOutcome_disqualifying_preempts_handoff :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p r out, r ∈ p.governance.reviews → r.verdict = .disqualifyingRejection →
        f p ≠ .admitted out := by
  intro f hf p r out hmem hdisq hok
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.disqualifyingVerdictPresent hmem hdisq)

theorem validateCampaignOutcome_discovery_requires_two_referees :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p out, p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
        (acceptedFinalPacketReviews p).length < 2 →
        f p ≠ .admitted out := by
  intro f hf p out hd hlt hok
  have hreq : (acceptedFinalPacketReviews p).length < requiredMinReferees p.claim.proposedOutcome := by
    simpa [hd, requiredMinReferees] using hlt
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.insufficientAcceptedReferees hreq)

theorem validateCampaignOutcome_refuses_self_improvement :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p out, IsArdaTarget p.governance.targetProject → f p ≠ .admitted out := by
  intro f hf p out hs hok
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.targetSelfImprovement hs)

theorem validateCampaignOutcome_refuses_non_canonical_target :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p out, ¬ ValidCanonicalTarget p.governance.targetProject → f p ≠ .admitted out := by
  intro f hf p out hinv hok
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.invalidTargetProject hinv)

theorem validateCampaignOutcome_refuses_role_overlap :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p a₁ a₂ out, a₁ ∈ p.governance.actors → a₂ ∈ p.governance.actors →
        a₁.actorId = a₂.actorId → a₁.role ≠ a₂.role →
        f p ≠ .admitted out := by
  intro f hf p a₁ a₂ out h1 h2 heq hne hok
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.roleOverlap h1 h2 heq hne)

theorem validateCampaignOutcome_refuses_paused_or_halted :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p out, p.governance.campaignState ≠ .active → f p ≠ .admitted out := by
  intro f hf p out hne hok
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.campaignNotActive hne)

theorem validateCampaignOutcome_refuses_failed_holdout_discovery :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p out, p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
        p.confirmation.holdoutState = .spentFailed → f p ≠ .admitted out := by
  intro f hf p out hd hfail hok
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.failedHoldoutForDiscovery hd hfail)

theorem validateCampaignOutcome_refuses_non_structural_discovery :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p out, p.claim.proposedOutcome = .verifiedDiscoveryCandidate →
        p.claim.noveltyClass ≠ .structuralNovelty → f p ≠ .admitted out := by
  intro f hf p out hd hne hok
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.invalidNoveltyForOutcome (.inl ⟨hd, hne⟩))

theorem validateCampaignOutcome_refuses_unresolved_prior_defect :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ p r d out, r ∈ p.governance.reviews → d ∈ r.openDefectIds →
        d ∉ p.governance.resolvedDefectIds → f p ≠ .admitted out := by
  intro f hf p r d out hmem hd hnot hok
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.unresolvedPriorDefect hmem hd hnot)

theorem validateCampaignOutcome_refuses_arda_url_and_git_suffix :
    ∀ f : ValidateCampaignOutcomeFn, validateCampaignOutcomeRecord.Meets f →
      ∀ t, t ∈ [ "rbeauchamp/arda.git"
               , "rbeauchamp/arda.GIT"
               , "rbeauchamp/arda/"
               , "https://github.com/rbeauchamp/arda"
               , "https://www.github.com/rbeauchamp/arda"
               , "http://github.com/rbeauchamp/arda/"
               , "github.com/rbeauchamp/arda.git"
               , "git@github.com:rbeauchamp/arda.git"
               , "ssh://git@github.com/rbeauchamp/arda.git"
               , "ssh://git@github.com:22/rbeauchamp/arda.git"
               , "git+https://github.com/rbeauchamp/arda.git"
               , "https://github.com/rbeauchamp/arda/tree/main"
               , "/arda"
               , "./arda"
               , "rbeauchamp/arda\x00" ] →
        ∀ p out, p.governance.targetProject = t → f p ≠ .admitted out := by
  intro f hf t ht p out htp hok
  have hinv : ¬ ValidCanonicalTarget p.governance.targetProject := by
    rw [htp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact not_validCanonicalTarget_of_bool (by decide)
  exact validCampaignOutcome_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self p out).mp hok).1
    (.invalidTargetProject hinv)

end CampaignOutcomeAdequacy

section CleanRoomAdequacy

theorem validCleanRoomManifest_iff_healthy (m : StagedManifest) :
    ValidCleanRoomManifest m ↔ HealthyCleanRoomManifest m := by
  simp only [ValidCleanRoomManifest, HealthyCleanRoomManifest, healthy_nonBlankText_iff,
    healthy_sha256Digest_iff, healthy_safeRelativePath_iff, healthy_allowedArtifactKind_iff,
    healthy_hasBangFraming_eq, healthy_containsTokenCI_iff, healthy_sumDurationsMs_eq,
    Healthy.forbiddenLocalPathTokens, Records.localPathMarkers,
    Healthy.forbiddenSecretTokens, Records.secretLeakMarkers,
    Healthy.forbiddenAnchoringTokens, Records.antiAnchoringMarkers]

theorem cleanRoomRefusal_classified (m : StagedManifest) (err : CleanRoomError)
    (h : CleanRoomRefusal m err) : ¬ HealthyCleanRoomManifest m := by
  intro hh
  have hv := (validCleanRoomManifest_iff_healthy m).mpr hh
  obtain ⟨hne, henodup, hsnodup, hexp, hstg, hmatch, hcap, hrnb, hrnodup, hsum, hbud⟩ := hv
  cases h with
  | emptyExpectedFrozenArtifacts he => exact hne he
  | duplicateExpectedArtifactPath hcnt => exact not_nodup_of_count_ge_two hcnt henodup
  | duplicateStagedArtifactPath hcnt => exact not_nodup_of_count_ge_two hcnt hsnodup
  | invalidExpectedSha256 hmem hbad => exact hbad (hexp _ hmem).2.1
  | invalidStagedSha256 hmem hbad => exact hbad (hstg _ hmem).2.1
  | unsafeExpectedPath hmem hbad => exact hbad (hexp _ hmem).1
  | unsafeStagedPath hmem hbad => exact hbad (hstg _ hmem).1
  | forbiddenExpectedKind hmem hbad => exact hbad (hexp _ hmem).2.2.1
  | forbiddenStagedKind hmem hbad => exact hbad (hstg _ hmem).2.2.1
  | missingFrozenArtifact hmem hnot => exact hnot (hexp _ hmem).2.2.2
  | unmanifestedStagedArtifact hmem hnot => exact hnot (hstg _ hmem).2.2.2.1
  | artifactIntegrityMismatch hf ha heq hbad =>
    obtain ⟨hk, hs⟩ := hmatch _ hf _ ha heq
    rcases hbad with h1 | h2
    · exact h1 hk
    · exact h2 hs
  | localPathLeak hmem hmk hhit => exact (hstg _ hmem).2.2.2.2.1 _ hmk hhit
  | secretLeak hmem hmk hhit => exact (hstg _ hmem).2.2.2.2.2.1 _ hmk hhit
  | exclamationFraming hmem hk hbang =>
    have hno := ((hstg _ hmem).2.2.2.2.2.2.1 hk).1
    rw [hbang] at hno; cases hno
  | embeddedAntiAnchoring hmem hk hmk hhit =>
    rcases hk with hnar | hpe
    · exact ((hstg _ hmem).2.2.2.2.2.2.1 hnar).2 _ hmk hhit
    · exact (hstg _ hmem).2.2.2.2.2.2.2 hpe _ hmk hhit
  | zeroBudgetCap hz => omega
  | blankComputeField hmem hnb =>
    obtain ⟨h1, h2⟩ := hrnb _ hmem
    rcases hnb with h1' | h2'
    · exact h1' h1
    · exact h2' h2
  | duplicateComputeRunId hcnt => exact not_nodup_of_count_ge_two hcnt hrnodup
  | computeLedgerMismatch hne' => exact hne' hsum
  | computeBudgetExceeded hgt => omega

theorem validCleanRoomManifest_and_refusal_disjoint {m : StagedManifest} {err : CleanRoomError}
    (hv : ValidCleanRoomManifest m) (hr : CleanRoomRefusal m err) : False :=
  cleanRoomRefusal_classified m err hr ((validCleanRoomManifest_iff_healthy m).mp hv)

theorem validCleanRoomManifest_total (m : StagedManifest) :
    ValidCleanRoomManifest m ∨ ∃ err, CleanRoomRefusal m err := by
  by_cases hne : m.expectedFrozenArtifacts = []
  · exact .inr ⟨_, .emptyExpectedFrozenArtifacts hne⟩
  by_cases henodup : (m.expectedFrozenArtifacts.map (·.path)).Nodup
  · by_cases hsnodup : (m.stagedArtifacts.map (·.path)).Nodup
    · by_cases hexp : ∀ f ∈ m.expectedFrozenArtifacts,
          SafeRelativePath f.path ∧ IsSha256Hex f.expectedSha256 ∧
          AllowedArtifactKind m.stageKind f.kind ∧ f.path ∈ m.stagedArtifacts.map (·.path)
      · by_cases hstg : ∀ a ∈ m.stagedArtifacts,
            SafeRelativePath a.path ∧ IsSha256Hex a.contentSha256 ∧
            AllowedArtifactKind m.stageKind a.kind ∧ a.path ∈ m.expectedFrozenArtifacts.map (·.path) ∧
            (∀ mk ∈ localPathMarkers, ¬ ContainsMarker mk a.content) ∧
            (∀ mk ∈ secretLeakMarkers, ¬ ContainsMarker mk a.content) ∧
            (a.kind = .narrativeDoc →
              HasExclamationFraming a.content = false ∧
              ∀ mk ∈ antiAnchoringMarkers, ¬ ContainsMarker mk a.content) ∧
            (a.kind = .primaryEvidence →
              ∀ mk ∈ antiAnchoringMarkers, ¬ ContainsMarker mk a.content)
        · by_cases hmatch : ∀ f ∈ m.expectedFrozenArtifacts, ∀ a ∈ m.stagedArtifacts,
              f.path = a.path → a.kind = f.kind ∧ a.contentSha256 = f.expectedSha256
          · by_cases hcap : m.computeLedger.budgetCapMs > 0
            · by_cases hrnb : ∀ e ∈ m.computeLedger.entries,
                  HasNonWhitespace e.runId ∧ HasNonWhitespace e.evidenceRef
              · by_cases hrnodup : (m.computeLedger.entries.map (·.runId)).Nodup
                · by_cases hsum : itemizedDurationMs m.computeLedger.entries = m.computeLedger.rawEvidenceTotalMs
                  · by_cases hbud : m.computeLedger.rawEvidenceTotalMs ≤ m.computeLedger.budgetCapMs
                    · exact .inl ⟨hne, henodup, hsnodup, hexp, hstg, hmatch, hcap, hrnb, hrnodup, hsum, hbud⟩
                    · exact .inr ⟨_, .computeBudgetExceeded (by omega)⟩
                  · exact .inr ⟨_, .computeLedgerMismatch hsum⟩
                · obtain ⟨rid, hcnt⟩ := exists_count_ge_two_of_not_nodup hrnodup
                  exact .inr ⟨_, .duplicateComputeRunId hcnt⟩
              · obtain ⟨e, he⟩ := Classical.not_forall.mp hrnb
                obtain ⟨hmem, hnb⟩ := Classical.not_imp.mp he
                exact .inr ⟨_, .blankComputeField hmem (Classical.not_and_iff_not_or_not.mp hnb)⟩
            · exact .inr ⟨_, .zeroBudgetCap (by omega)⟩
          · obtain ⟨f, hf⟩ := Classical.not_forall.mp hmatch
            obtain ⟨hfmem, h2⟩ := Classical.not_imp.mp hf
            obtain ⟨a, ha⟩ := Classical.not_forall.mp h2
            obtain ⟨hamem, h3⟩ := Classical.not_imp.mp ha
            obtain ⟨heq, hbad⟩ := Classical.not_imp.mp h3
            exact .inr ⟨_, .artifactIntegrityMismatch hfmem hamem heq (Classical.not_and_iff_not_or_not.mp hbad)⟩
        · obtain ⟨a, ha⟩ := Classical.not_forall.mp hstg
          obtain ⟨hmem, h1⟩ := Classical.not_imp.mp ha
          rcases Classical.not_and_iff_not_or_not.mp h1 with hpath | h2
          · exact .inr ⟨_, .unsafeStagedPath hmem hpath⟩
          · rcases Classical.not_and_iff_not_or_not.mp h2 with hsha | h3
            · exact .inr ⟨_, .invalidStagedSha256 hmem hsha⟩
            · rcases Classical.not_and_iff_not_or_not.mp h3 with hkind | h4
              · exact .inr ⟨_, .forbiddenStagedKind hmem hkind⟩
              · rcases Classical.not_and_iff_not_or_not.mp h4 with hunman | h5
                · exact .inr ⟨_, .unmanifestedStagedArtifact hmem hunman⟩
                · rcases Classical.not_and_iff_not_or_not.mp h5 with hloc | h6
                  · obtain ⟨mk, hmk⟩ := Classical.not_forall.mp hloc
                    obtain ⟨hmkMem, hhit⟩ := Classical.not_imp.mp hmk
                    exact .inr ⟨_, .localPathLeak hmem hmkMem (Classical.not_not.mp hhit)⟩
                  · rcases Classical.not_and_iff_not_or_not.mp h6 with hsec | h7
                    · obtain ⟨mk, hmk⟩ := Classical.not_forall.mp hsec
                      obtain ⟨hmkMem, hhit⟩ := Classical.not_imp.mp hmk
                      exact .inr ⟨_, .secretLeak hmem hmkMem (Classical.not_not.mp hhit)⟩
                    · rcases Classical.not_and_iff_not_or_not.mp h7 with hnar | hpe
                      · obtain ⟨hk, hnb⟩ := Classical.not_imp.mp hnar
                        rcases Classical.not_and_iff_not_or_not.mp hnb with hbang | hanch
                        · exact .inr ⟨_, .exclamationFraming hmem hk (by
                            cases hb : HasExclamationFraming a.content
                            · exact absurd hb hbang
                            · rfl)⟩
                        · obtain ⟨mk, hmk⟩ := Classical.not_forall.mp hanch
                          obtain ⟨hmkMem, hhit⟩ := Classical.not_imp.mp hmk
                          exact .inr ⟨_, .embeddedAntiAnchoring hmem (.inl hk) hmkMem (Classical.not_not.mp hhit)⟩
                      · obtain ⟨hk, hanch⟩ := Classical.not_imp.mp hpe
                        obtain ⟨mk, hmk⟩ := Classical.not_forall.mp hanch
                        obtain ⟨hmkMem, hhit⟩ := Classical.not_imp.mp hmk
                        exact .inr ⟨_, .embeddedAntiAnchoring hmem (.inr hk) hmkMem (Classical.not_not.mp hhit)⟩
      · obtain ⟨f, hf⟩ := Classical.not_forall.mp hexp
        obtain ⟨hmem, h1⟩ := Classical.not_imp.mp hf
        rcases Classical.not_and_iff_not_or_not.mp h1 with hpath | h2
        · exact .inr ⟨_, .unsafeExpectedPath hmem hpath⟩
        · rcases Classical.not_and_iff_not_or_not.mp h2 with hsha | h3
          · exact .inr ⟨_, .invalidExpectedSha256 hmem hsha⟩
          · rcases Classical.not_and_iff_not_or_not.mp h3 with hkind | hmiss
            · exact .inr ⟨_, .forbiddenExpectedKind hmem hkind⟩
            · exact .inr ⟨_, .missingFrozenArtifact hmem hmiss⟩
    · obtain ⟨p, hcnt⟩ := exists_count_ge_two_of_not_nodup hsnodup
      exact .inr ⟨_, .duplicateStagedArtifactPath hcnt⟩
  · obtain ⟨p, hcnt⟩ := exists_count_ge_two_of_not_nodup henodup
    exact .inr ⟨_, .duplicateExpectedArtifactPath hcnt⟩

def sampleValidCleanRoom : StagedManifest where
  stageKind := .refereePacket
  expectedFrozenArtifacts :=
    [ ⟨"remit.md", .narrativeDoc, sampleSha256⟩
    , ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt⟩ ]
  stagedArtifacts :=
    [ ⟨"remit.md", .narrativeDoc, sampleSha256, "Target != arda. > [!NOTE] See ![fig](f.png)."⟩
    , ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt, "opaque sealed payload"⟩ ]
  computeLedger :=
    { entries := [⟨"run-01", "ev-01", 1200⟩, ⟨"run-02", "ev-02", 800⟩]
      rawEvidenceTotalMs := 2000
      budgetCapMs := 10000 }

def sampleLeakedPathText : String :=
  "/Users/" ++ "example/work"

def sampleBadCleanRoomLocalPath : StagedManifest where
  stageKind := .refereePacket
  expectedFrozenArtifacts := sampleValidCleanRoom.expectedFrozenArtifacts
  stagedArtifacts :=
    [ ⟨"remit.md", .narrativeDoc, sampleSha256, sampleLeakedPathText⟩
    , ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt, "opaque sealed payload"⟩ ]
  computeLedger := sampleValidCleanRoom.computeLedger

def sampleBadCleanRoomPublicHoldout : StagedManifest :=
  { sampleValidCleanRoom with stageKind := .publicHandoff }

def sampleBadCleanRoomLedgerGap : StagedManifest where
  stageKind := .refereePacket
  expectedFrozenArtifacts := sampleValidCleanRoom.expectedFrozenArtifacts
  stagedArtifacts := sampleValidCleanRoom.stagedArtifacts
  computeLedger :=
    { entries := [⟨"run-01", "ev-01", 1200⟩, ⟨"run-02", "ev-02", 800⟩]
      rawEvidenceTotalMs := 2156
      budgetCapMs := 10000 }

def sampleBadCleanRoomTwoDefects : StagedManifest where
  stageKind := .refereePacket
  expectedFrozenArtifacts := sampleValidCleanRoom.expectedFrozenArtifacts
  stagedArtifacts :=
    [ ⟨"remit.md", .narrativeDoc, sampleSha256, sampleLeakedPathText⟩
    , ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt, "opaque sealed payload"⟩ ]
  computeLedger :=
    { entries := [⟨"run-01", "ev-01", 1200⟩, ⟨"run-02", "ev-02", 800⟩]
      rawEvidenceTotalMs := 2156
      budgetCapMs := 10000 }

theorem not_containsMarker_of_bool {mk txt : String}
    (h : isInfixBool (mk.toList.map Char.toLower) (txt.toList.map Char.toLower) = false) :
    ¬ ContainsMarker mk txt := by
  intro hc
  have ht := (isInfixBool_eq_true_iff _ _).mpr hc
  rw [h] at ht
  cases ht

theorem containsMarker_of_bool {mk txt : String}
    (h : isInfixBool (mk.toList.map Char.toLower) (txt.toList.map Char.toLower) = true) :
    ContainsMarker mk txt :=
  (isInfixBool_eq_true_iff _ _).mp h

theorem no_marker_in_list_of_all_false {mks : List String} {txt : String}
    (h : mks.all (fun mk => !isInfixBool (mk.toList.map Char.toLower) (txt.toList.map Char.toLower)) = true) :
    ∀ mk ∈ mks, ¬ ContainsMarker mk txt := by
  intro mk hmk
  have hall := List.all_eq_true.mp h mk hmk
  exact not_containsMarker_of_bool (by simpa using hall)

theorem sampleValidCleanRoom_valid : ValidCleanRoomManifest sampleValidCleanRoom := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide, ?_, by decide, by decide, by decide⟩
  · intro f hf
    simp only [sampleValidCleanRoom, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨safeRelativePath_of_bool (by decide), sampleSha256_valid, trivial, by decide⟩
    · exact ⟨safeRelativePath_of_bool (by decide), sampleSha256Alt_valid, trivial, by decide⟩
  · intro a ha
    simp only [sampleValidCleanRoom, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · refine ⟨safeRelativePath_of_bool (by decide),
        sampleSha256_valid, trivial, by decide,
        no_marker_in_list_of_all_false (by decide),
        no_marker_in_list_of_all_false (by decide),
        (fun _ => ⟨by decide, no_marker_in_list_of_all_false (by decide)⟩),
        (fun h => by cases h)⟩
    · refine ⟨safeRelativePath_of_bool (by decide),
        sampleSha256Alt_valid, trivial, by decide,
        no_marker_in_list_of_all_false (by decide),
        no_marker_in_list_of_all_false (by decide),
        (fun h => by cases h),
        (fun h => by cases h)⟩
  · intro f hf a ha heq
    simp only [sampleValidCleanRoom, List.mem_cons, List.not_mem_nil, or_false] at hf ha
    rcases hf with rfl | rfl <;> rcases ha with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | (simp at heq)
  · intro e he
    simp only [sampleValidCleanRoom, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨⟨'r', by decide, by decide⟩, ⟨'e', by decide, by decide⟩⟩

theorem sampleBadCleanRoomLocalPath_refusal :
    CleanRoomRefusal sampleBadCleanRoomLocalPath
      (.hygieneViolation (.localPathLeak "remit.md" "/Users/")) :=
  .localPathLeak
    (a := ⟨"remit.md", .narrativeDoc, sampleSha256, sampleLeakedPathText⟩)
    (mk := "/Users/")
    (by decide) (by decide) (containsMarker_of_bool (by decide))

theorem sampleBadCleanRoomPublicHoldout_refusal :
    CleanRoomRefusal sampleBadCleanRoomPublicHoldout
      (.hygieneViolation (.forbiddenArtifactKind "holdout.bin" .rawHoldoutPayload)) :=
  .forbiddenExpectedKind
    (f := ⟨"holdout.bin", .rawHoldoutPayload, sampleSha256Alt⟩)
    (by decide) (fun h => h)

theorem sampleBadCleanRoomLedgerGap_refusal :
    CleanRoomRefusal sampleBadCleanRoomLedgerGap (.computeLedgerMismatch 2000 2156) :=
  .computeLedgerMismatch (by decide)

theorem sampleBadCleanRoomTwoDefects_localPath :
    CleanRoomRefusal sampleBadCleanRoomTwoDefects
      (.hygieneViolation (.localPathLeak "remit.md" "/Users/")) :=
  .localPathLeak
    (a := ⟨"remit.md", .narrativeDoc, sampleSha256, sampleLeakedPathText⟩)
    (mk := "/Users/")
    (by decide) (by decide) (containsMarker_of_bool (by decide))

theorem sampleBadCleanRoomTwoDefects_ledgerGap :
    CleanRoomRefusal sampleBadCleanRoomTwoDefects (.computeLedgerMismatch 2000 2156) :=
  .computeLedgerMismatch (by decide)

theorem exists_cleanRoomRefusal_of_not_valid (m : StagedManifest) (h : ¬ ValidCleanRoomManifest m) :
    ∃ err, CleanRoomRefusal m err :=
  (validCleanRoomManifest_total m).resolve_left h

noncomputable def validateCleanRoomModelWith (err : CleanRoomError)
    (_herr : CleanRoomRefusal sampleBadCleanRoomTwoDefects err) : ValidateCleanRoomFn :=
  open Classical in
  fun m =>
    if m = sampleBadCleanRoomTwoDefects then
      .refused err []
    else if h : ValidCleanRoomManifest m then
      .admitted
    else
      .refused (Classical.choose (exists_cleanRoomRefusal_of_not_valid m h)) []

noncomputable def validateCleanRoomModel : ValidateCleanRoomFn :=
  validateCleanRoomModelWith (.hygieneViolation (.localPathLeak "remit.md" "/Users/"))
    sampleBadCleanRoomTwoDefects_localPath

theorem validateCleanRoomModelWith_meets (err : CleanRoomError)
    (herr : CleanRoomRefusal sampleBadCleanRoomTwoDefects err) :
    validateCleanRoomRecord.Meets (validateCleanRoomModelWith err herr) := by
  refine ⟨(fun _ h => nomatch h), fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro m
    dsimp [validateCleanRoomModelWith]
    split
    · next heq =>
      subst heq
      exact ⟨(fun h => by cases h), (fun hv => absurd hv (fun h => validCleanRoomManifest_and_refusal_disjoint h herr))⟩
    · split
      · next hv => exact ⟨fun _ => hv, fun _ => rfl⟩
      · next hnv => exact ⟨(fun h => by cases h), (fun hv => absurd hv hnv)⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · intro m primary extras hres
    dsimp [validateCleanRoomModelWith] at hres
    split at hres
    · next heq =>
      cases hres
      subst heq
      exact ⟨herr, fun _ h => nomatch h⟩
    · split at hres
      · cases hres
      · next hnv =>
        cases hres
        exact ⟨Classical.choose_spec (exists_cleanRoomRefusal_of_not_valid m hnv), fun _ h => nomatch h⟩
  exact nomatch hp

theorem validateCleanRoomModel_meets : validateCleanRoomRecord.Meets validateCleanRoomModel :=
  validateCleanRoomModelWith_meets (.hygieneViolation (.localPathLeak "remit.md" "/Users/"))
    sampleBadCleanRoomTwoDefects_localPath

theorem validateCleanRoom_o2 : O2 validateCleanRoomRecord := by
  refine (o2_correct _).mpr ⟨⟨validateCleanRoomModel, (fun _ h => nomatch h)⟩, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨sampleValidCleanRoom, sampleValidCleanRoom_valid⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨(sampleBadCleanRoomLocalPath, .hygieneViolation (.localPathLeak "remit.md" "/Users/")),
      sampleBadCleanRoomLocalPath_refusal⟩
  exact nomatch hp

theorem validateCleanRoom_o2Run : O2Run validateCleanRoomRecord :=
  o2Run_of_meets validateCleanRoomModel_meets

theorem validateCleanRoom_o3 : O3 validateCleanRoomRecord := by
  refine (o3_correct _).mpr fun c hc => ?_
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .admitted, fun h => ?_⟩
    exact validCleanRoomManifest_and_refusal_disjoint
      ((h sampleBadCleanRoomLocalPath).mp rfl) sampleBadCleanRoomLocalPath_refusal
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨fun _ => .refused .emptyExpectedFrozenArtifacts [], fun h => ?_⟩
    exact validCleanRoomManifest_and_refusal_disjoint sampleValidCleanRoom_valid
      (h sampleValidCleanRoom .emptyExpectedFrozenArtifacts [] rfl).1
  exact nomatch hc

theorem validateCleanRoom_o4 : O4 validateCleanRoomRecord := o4_function _ rfl

def ValidateCleanRoomFreedom : Freedom ValidateCleanRoomFn :=
  .rel fun f g => ∀ m, f m = .admitted ↔ g m = .admitted

theorem validateCleanRoom_o5 : O5 validateCleanRoomRecord ValidateCleanRoomFreedom := by
  refine ⟨fun f g hf hg m => ?_, trivial⟩
  exact (hf.2 _ List.mem_cons_self m).trans (hg.2 _ List.mem_cons_self m).symm

theorem validateCleanRoom_not_o5_eq : ¬ O5 validateCleanRoomRecord .eq := by
  refine not_o5_eq validateCleanRoomModel_meets
    (validateCleanRoomModelWith_meets (.computeLedgerMismatch 2000 2156) sampleBadCleanRoomTwoDefects_ledgerGap)
    fun heq => ?_
  have hdiff := congrFun heq sampleBadCleanRoomTwoDefects
  simp [validateCleanRoomModel, validateCleanRoomModelWith] at hdiff

theorem validateCleanRoom_const_fails (c : CheckVerdict CleanRoomError) :
    ¬ validateCleanRoomRecord.Meets (fun _ => c) := by
  intro hm
  cases c with
  | admitted =>
    exact validCleanRoomManifest_and_refusal_disjoint
      ((hm.2 _ List.mem_cons_self sampleBadCleanRoomLocalPath).mp rfl)
      sampleBadCleanRoomLocalPath_refusal
  | refused _ _ =>
    cases ((hm.2 _ List.mem_cons_self sampleValidCleanRoom).mpr sampleValidCleanRoom_valid)

theorem validateCleanRoom_verdicts :
    Verdicts validateCleanRoomRecord
      (List.replicate (degenerate ValidateCleanRoomFn).length false) := by
  exact verdicts_all_false_fn (fun v => ⟨(HasCode.iso (α := CheckVerdict CleanRoomError)).inv v, rfl⟩)
    rfl validateCleanRoomRecord validateCleanRoom_const_fails

def validateCleanRoomDecidesClause : Clause ValidateCleanRoomFn :=
  ⟨"decides_valid_clean_room", fun f => ∀ m, f m = .admitted ↔ ValidCleanRoomManifest m⟩

theorem validateCleanRoom_oPair_whole :
    ∀ c ∈ validateCleanRoomRecord.props,
      OPair (Pair.whole validateCleanRoomRecord c) validateCleanRoomRecord.Meets :=
  fun c hc => (oPair_whole_iff _ _ _).mpr
    ⟨validateCleanRoomModel, validateCleanRoomModel_meets, fun _ => validateCleanRoomModel_meets.2 c hc⟩

def validateCleanRoomPerInputPair : Pair ValidateCleanRoomFn where
  Input := StagedManifest
  pre := fun _ => True
  post := fun m f => f m = .admitted ↔ ValidCleanRoomManifest m

theorem validateCleanRoom_perInput_pairOf :
    validateCleanRoomRecord.PairOf validateCleanRoomDecidesClause validateCleanRoomPerInputPair :=
  ⟨List.mem_cons_self, fun f => by
    simp [IntentRecord.Dom, validateCleanRoomRecord, Pair.Met, validateCleanRoomPerInputPair,
      validateCleanRoomDecidesClause]⟩

theorem validateCleanRoom_perInput_oPair :
    OPair validateCleanRoomPerInputPair validateCleanRoomRecord.Meets :=
  (oPair_correct _ _).mpr ⟨⟨sampleValidCleanRoom, trivial⟩, fun m _ =>
    ⟨validateCleanRoomModel, validateCleanRoomModel_meets,
      validateCleanRoomModel_meets.2 _ List.mem_cons_self m⟩⟩

theorem cleanRoom_eq_of_apply_eq (f : ValidateCleanRoomFn) (x y : StagedManifest)
    (h : ((Covered.iso (W := ValidateCleanRoomFn)).to f).apply ((HasCode.iso (α := StagedManifest)).to x, ()) =
         ((Covered.iso (W := ValidateCleanRoomFn)).to f).apply ((HasCode.iso (α := StagedManifest)).to y, ())) :
    f x = f y := by
  change (HasCode.iso (α := CheckVerdict CleanRoomError)).to
      (f ((HasCode.iso (α := StagedManifest)).inv ((HasCode.iso (α := StagedManifest)).to x))) =
    (HasCode.iso (α := CheckVerdict CleanRoomError)).to
      (f ((HasCode.iso (α := StagedManifest)).inv ((HasCode.iso (α := StagedManifest)).to y))) at h
  rw [Iso.inv_to, Iso.inv_to] at h
  have hinv := congrArg (HasCode.iso (α := CheckVerdict CleanRoomError)).inv h
  rwa [Iso.inv_to, Iso.inv_to] at hinv

theorem validateCleanRoom_whole_witnessVerdicts :
    WitnessVerdicts (Pair.whole validateCleanRoomRecord validateCleanRoomDecidesClause)
      (List.replicate (witnesses ValidateCleanRoomFn).length false) := by
  refine witnessVerdicts_whole_all_false_fn rfl rfl
    (fun v => ⟨(HasCode.iso (α := CheckVerdict CleanRoomError)).inv v, rfl⟩) rfl
    validateCleanRoomRecord rfl validateCleanRoomDecidesClause ?_ ?_
  · intro b hb
    cases b with
    | admitted =>
      exact validCleanRoomManifest_and_refusal_disjoint
        ((hb sampleBadCleanRoomLocalPath).mp rfl) sampleBadCleanRoomLocalPath_refusal
    | refused _ _ =>
      cases ((hb sampleValidCleanRoom).mpr sampleValidCleanRoom_valid)
  · intro k hk
    have hsplit := declProd_clock_split (by decide) k ((Sig.mem_clocks_iff k).mp hk)
      ((HasCode.iso (α := StagedManifest)).to sampleValidCleanRoom)
      ((HasCode.iso (α := StagedManifest)).to sampleBadCleanRoomLocalPath)
      ((HasCode.iso (α := StagedManifest)).to sampleBadCleanRoomPublicHoldout) rfl rfl
    rcases hsplit with hEq | hEq
    · refine ⟨((HasCode.iso (α := StagedManifest)).to sampleValidCleanRoom, ()),
        ((HasCode.iso (α := StagedManifest)).to sampleBadCleanRoomLocalPath, ()), hEq, fun f hf hsame => ?_⟩
      have hfeq := cleanRoom_eq_of_apply_eq f sampleValidCleanRoom sampleBadCleanRoomLocalPath hsame
      have h1 : f sampleValidCleanRoom = .admitted := (hf sampleValidCleanRoom).mpr sampleValidCleanRoom_valid
      rw [hfeq] at h1
      exact validCleanRoomManifest_and_refusal_disjoint
        ((hf sampleBadCleanRoomLocalPath).mp h1) sampleBadCleanRoomLocalPath_refusal
    · refine ⟨((HasCode.iso (α := StagedManifest)).to sampleValidCleanRoom, ()),
        ((HasCode.iso (α := StagedManifest)).to sampleBadCleanRoomPublicHoldout, ()), hEq, fun f hf hsame => ?_⟩
      have hfeq := cleanRoom_eq_of_apply_eq f sampleValidCleanRoom sampleBadCleanRoomPublicHoldout hsame
      have h1 : f sampleValidCleanRoom = .admitted := (hf sampleValidCleanRoom).mpr sampleValidCleanRoom_valid
      rw [hfeq] at h1
      exact validCleanRoomManifest_and_refusal_disjoint
        ((hf sampleBadCleanRoomPublicHoldout).mp h1) sampleBadCleanRoomPublicHoldout_refusal

noncomputable def validateCleanRoomExtraTestAttack : ValidateCleanRoomFn :=
  fun m =>
    if m == sampleValidCleanRoom then .refused .emptyExpectedFrozenArtifacts []
    else validateCleanRoomModel m

theorem validateCleanRoom_extraTest_attack_fails :
    ¬ validateCleanRoomRecord.Meets validateCleanRoomExtraTestAttack := by
  intro hm
  have hok := (hm.2 _ List.mem_cons_self sampleValidCleanRoom).mpr sampleValidCleanRoom_valid
  simp [validateCleanRoomExtraTestAttack] at hok

noncomputable def validateCleanRoomRefuseGoodAttack : ValidateCleanRoomFn :=
  fun m =>
    match validateCleanRoomModel m with
    | .admitted => .refused .emptyExpectedFrozenArtifacts []
    | .refused p es => .refused p es

theorem validateCleanRoom_refuseGood_attack_fails :
    ¬ validateCleanRoomRecord.Meets validateCleanRoomRefuseGoodAttack := by
  intro hm
  have hok : validateCleanRoomModel sampleValidCleanRoom = .admitted :=
    (validateCleanRoomModel_meets.2 _ List.mem_cons_self sampleValidCleanRoom).mpr sampleValidCleanRoom_valid
  have hbad := (hm.2 _ List.mem_cons_self sampleValidCleanRoom).mpr sampleValidCleanRoom_valid
  simp [validateCleanRoomRefuseGoodAttack, hok] at hbad

theorem validateCleanRoom_healthy_owed :
    ∀ f m, validateCleanRoomRecord.Meets f → HealthyCleanRoomManifest m → f m = .admitted :=
  fun _ m hf hh => (hf.2 _ List.mem_cons_self m).mpr ((validCleanRoomManifest_iff_healthy m).mpr hh)

theorem validateCleanRoom_positive_model :
    ∃ f m, validateCleanRoomRecord.Meets f ∧ HealthyCleanRoomManifest m ∧ f m = .admitted :=
  ⟨validateCleanRoomModel, sampleValidCleanRoom, validateCleanRoomModel_meets,
    (validCleanRoomManifest_iff_healthy _).mp sampleValidCleanRoom_valid,
    validateCleanRoom_healthy_owed validateCleanRoomModel sampleValidCleanRoom validateCleanRoomModel_meets
      ((validCleanRoomManifest_iff_healthy _).mp sampleValidCleanRoom_valid)⟩

theorem validateCleanRoom_negative_model :
    ∃ (f : ValidateCleanRoomFn) (m : StagedManifest),
      (∀ x, f x = .admitted → ValidCleanRoomManifest x) ∧
      HealthyCleanRoomManifest m ∧ f m ≠ .admitted :=
  ⟨fun _ => .refused .emptyExpectedFrozenArtifacts [], sampleValidCleanRoom, (fun _ h => by cases h),
    (validCleanRoomManifest_iff_healthy _).mp sampleValidCleanRoom_valid, by decide⟩

theorem validateCleanRoom_outside_healthy : ∃ m, ¬ HealthyCleanRoomManifest m :=
  ⟨sampleBadCleanRoomLocalPath, cleanRoomRefusal_classified _ _ sampleBadCleanRoomLocalPath_refusal⟩

theorem validateCleanRoom_reason_classified :
    ∀ f m primary extras, validateCleanRoomRecord.Meets f →
      f m = .refused primary extras →
        CleanRoomRefusal m primary ∧ ¬ HealthyCleanRoomManifest m := by
  intro f m primary extras hf hres
  have hpr := (hf.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) m primary extras hres).1
  exact ⟨hpr, cleanRoomRefusal_classified m primary hpr⟩

theorem validateCleanRoom_refuses_local_path_leak :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m a mk, a ∈ m.stagedArtifacts → mk ∈ localPathMarkers →
        ContainsMarker mk a.content →
        f m ≠ .admitted := by
  intro f hf m a mk hmem hmk hhit hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.localPathLeak hmem hmk hhit)

theorem validateCleanRoom_refuses_anti_anchoring :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m a mk, a ∈ m.stagedArtifacts →
        (a.kind = .narrativeDoc ∨ a.kind = .primaryEvidence) →
        mk ∈ antiAnchoringMarkers →
        ContainsMarker mk a.content → f m ≠ .admitted := by
  intro f hf m a mk hmem hk hmk hhit hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.embeddedAntiAnchoring hmem hk hmk hhit)

theorem validateCleanRoom_refuses_exclamation_framing :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m a, a ∈ m.stagedArtifacts → a.kind = .narrativeDoc →
        HasExclamationFraming a.content = true → f m ≠ .admitted := by
  intro f hf m a hmem hk hbang hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.exclamationFraming hmem hk hbang)

theorem validateCleanRoom_refuses_missing_frozen_artifact :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m x, x ∈ m.expectedFrozenArtifacts → x.path ∉ m.stagedArtifacts.map (·.path) →
        f m ≠ .admitted := by
  intro f hf m x hmem hnot hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.missingFrozenArtifact hmem hnot)

theorem validateCleanRoom_refuses_unmanifested_staged_artifact :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m a, a ∈ m.stagedArtifacts → a.path ∉ m.expectedFrozenArtifacts.map (·.path) →
        f m ≠ .admitted := by
  intro f hf m a hmem hnot hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.unmanifestedStagedArtifact hmem hnot)

theorem validateCleanRoom_refuses_artifact_integrity_mismatch :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m x a, x ∈ m.expectedFrozenArtifacts → a ∈ m.stagedArtifacts →
        x.path = a.path → (a.kind ≠ x.kind ∨ a.contentSha256 ≠ x.expectedSha256) →
        f m ≠ .admitted := by
  intro f hf m x a hx ha heq hbad hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.artifactIntegrityMismatch hx ha heq hbad)

theorem validateCleanRoom_refuses_compute_ledger_mismatch :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m, itemizedDurationMs m.computeLedger.entries ≠ m.computeLedger.rawEvidenceTotalMs →
        f m ≠ .admitted := by
  intro f hf m hne hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.computeLedgerMismatch hne)

theorem validateCleanRoom_refuses_compute_budget_exceeded :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m, m.computeLedger.rawEvidenceTotalMs > m.computeLedger.budgetCapMs →
        f m ≠ .admitted := by
  intro f hf m hgt hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.computeBudgetExceeded hgt)

theorem validateCleanRoom_refuses_unsafe_path :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m x, x ∈ m.expectedFrozenArtifacts → ¬ SafeRelativePath x.path → f m ≠ .admitted := by
  intro f hf m x hx hunsafe hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.unsafeExpectedPath hx hunsafe)

theorem validateCleanRoom_refuses_unsafe_path_bypasses :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ path, path ∈ [ " /etc/passwd"
                     , "remit.md\x00evil"
                     , "remit.md\n"
                     , "D:/secret.txt"
                     , "./remit.md"
                     , "a/./remit.md"
                     , "a//remit.md"
                     , "."
                     , ".."
                     , "dir/"
                     , "a/ b"
                     , "a\\b"
                     , "remit\u0085.md"
                     , "remit\u202e.md" ] →
        ∀ m x, x ∈ m.expectedFrozenArtifacts → x.path = path → f m ≠ .admitted := by
  intro f hf path hpath m x hx hxp hok
  have hunsafe : ¬ SafeRelativePath x.path := by
    rw [hxp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpath
    rcases hpath with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact not_safeRelativePath_of_bool (by decide)
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.unsafeExpectedPath hx hunsafe)

theorem validateCleanRoom_refuses_secret_leak :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m a mk, a ∈ m.stagedArtifacts → mk ∈ secretLeakMarkers →
        ContainsMarker mk a.content →
        f m ≠ .admitted := by
  intro f hf m a mk hmem hmk hhit hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.secretLeak hmem hmk hhit)

theorem validateCleanRoom_refuses_public_raw_holdout :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m a, m.stageKind = .publicHandoff →
        a ∈ m.stagedArtifacts → a.kind = .rawHoldoutPayload →
        f m ≠ .admitted := by
  intro f hf m a hsk hmem hk hok
  exact validCleanRoomManifest_and_refusal_disjoint
    ((hf.2 _ List.mem_cons_self m).mp hok)
    (.forbiddenStagedKind hmem (by rw [hsk, hk]; exact id))

def samplePriorVerdictManifest (sk : StageKind) : StagedManifest where
  stageKind := sk
  expectedFrozenArtifacts := [⟨"prior-verdict-r1.md", .priorRefereeVerdict, sampleSha256⟩]
  stagedArtifacts :=
    [ ⟨"prior-verdict-r1.md", .priorRefereeVerdict, sampleSha256,
        "Round 1 Defect: remove self-assessed scores, unexecuted ranking tables, and prose bangs!"⟩ ]
  computeLedger := sampleValidCleanRoom.computeLedger

theorem validateCleanRoom_priorRefereeVerdict_admits_quoted_markers :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ sk : StageKind, f (samplePriorVerdictManifest sk) = .admitted := by
  intro f hf sk
  cases sk <;> refine (hf.2 _ List.mem_cons_self _).mpr ?_ <;>
  · refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide, ?_, by decide, by decide, by decide⟩
    · intro x hx
      simp only [samplePriorVerdictManifest, List.mem_singleton] at hx
      subst hx
      exact ⟨safeRelativePath_of_bool (by decide), sampleSha256_valid, trivial, by decide⟩
    · intro a ha
      simp only [samplePriorVerdictManifest, List.mem_singleton] at ha
      subst ha
      exact ⟨safeRelativePath_of_bool (by decide), sampleSha256_valid, trivial, by decide,
        no_marker_in_list_of_all_false (by decide),
        no_marker_in_list_of_all_false (by decide),
        (fun h => by cases h), (fun h => by cases h)⟩
    · intro x hx a ha _
      simp only [samplePriorVerdictManifest, List.mem_singleton] at hx ha
      subst hx; subst ha; exact ⟨rfl, rfl⟩
    · intro e he
      simp only [samplePriorVerdictManifest, sampleValidCleanRoom, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨⟨'r', by decide, by decide⟩, ⟨'e', by decide, by decide⟩⟩

theorem validateCleanRoom_priorRefereeVerdict_refuses_local_path_leak :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m a mk, a ∈ m.stagedArtifacts → a.kind = .priorRefereeVerdict →
        mk ∈ localPathMarkers → ContainsMarker mk a.content →
        f m ≠ .admitted := by
  intro f hf m a mk hmem _ hmk hhit hok
  exact validateCleanRoom_refuses_local_path_leak f hf m a mk hmem hmk hhit hok

theorem validateCleanRoom_priorRefereeVerdict_refuses_secret_leak :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ m a mk, a ∈ m.stagedArtifacts → a.kind = .priorRefereeVerdict →
        mk ∈ secretLeakMarkers → ContainsMarker mk a.content →
        f m ≠ .admitted := by
  intro f hf m a mk hmem _ hmk hhit hok
  exact validateCleanRoom_refuses_secret_leak f hf m a mk hmem hmk hhit hok

def sampleCodeSpanManifest (txt : String) : StagedManifest where
  stageKind := .refereePacket
  expectedFrozenArtifacts := [⟨"code-doc.md", .narrativeDoc, sampleSha256⟩]
  stagedArtifacts := [⟨"code-doc.md", .narrativeDoc, sampleSha256, txt⟩]
  computeLedger := sampleValidCleanRoom.computeLedger

theorem validateCleanRoom_admits_code_span_bang :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ txt, txt ∈ [ "Use `!needExp` when checking flags."
                   , "Nested `` `!a && !b` `` syntax."
                   , "```lean\ndef neg (b : Bool) : Bool := !b\n```"
                   , "~~~sh\nif ! cmd; then exit 1; fi\n~~~"
                   , "  ```lean\n  !needExp\n  ```\nTarget != arda." ] →
        HasExclamationFraming txt = false ∧ f (sampleCodeSpanManifest txt) = .admitted := by
  intro f hf txt htxt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at htxt
  rcases htxt with rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨by decide, (hf.2 _ List.mem_cons_self _).mpr ?_⟩
    refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide, ?_, by decide, by decide, by decide⟩
    · intro x hx
      simp only [sampleCodeSpanManifest, List.mem_singleton] at hx
      subst hx
      exact ⟨safeRelativePath_of_bool (by decide), sampleSha256_valid, trivial, by decide⟩
    · intro a ha
      simp only [sampleCodeSpanManifest, List.mem_singleton] at ha
      subst ha
      exact ⟨safeRelativePath_of_bool (by decide), sampleSha256_valid, trivial, by decide,
        no_marker_in_list_of_all_false (by decide),
        no_marker_in_list_of_all_false (by decide),
        (fun _ => ⟨by decide, no_marker_in_list_of_all_false (by decide)⟩),
        (fun h => by cases h)⟩
    · intro x hx a ha _
      simp only [sampleCodeSpanManifest, List.mem_singleton] at hx ha
      subst hx; subst ha; exact ⟨rfl, rfl⟩
    · intro e he
      simp only [sampleCodeSpanManifest, sampleValidCleanRoom, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> exact ⟨⟨'r', by decide, by decide⟩, ⟨'e', by decide, by decide⟩⟩

theorem validateCleanRoom_refuses_prose_bang_outside_code :
    ∀ f : ValidateCleanRoomFn, validateCleanRoomRecord.Meets f →
      ∀ txt, txt ∈ [ "`!needExp` is a major win!"
                   , "```lean\n!needExp\n```\nMajor win!"
                   , "```lean\n!unclosed"
                   , "Stray ` backtick then win!"
                   , "Para 1 `\n\nMajor win!\n\nPara 3 `"
                   , "```!inline``` Major win!" ] →
        ∀ m a, a ∈ m.stagedArtifacts → a.kind = .narrativeDoc → a.content = txt →
          f m ≠ .admitted := by
  intro f hf txt htxt m a hmem hk hcontent hok
  have hbang : HasExclamationFraming a.content = true := by
    rw [hcontent]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htxt
    rcases htxt with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact validateCleanRoom_refuses_exclamation_framing f hf m a hmem hk hbang hok

end CleanRoomAdequacy

end ArdaSpecification.Adequacy
