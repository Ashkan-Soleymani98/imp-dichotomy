import ImpDichotomy.Algebra.CyclicFilledWindows
import ImpDichotomy.Algebra.AbsorbingRelationPaths
import ImpDichotomy.Algebra.BipartiteWalks

/-!
# Algebraic length one in the absorbing window component

Barto--Kozik Claim 4.14. A bipartite minimal-absorber path from the left
copy of `b` to its right copy maps to a closed window walk of signed length
one. This packages the source's alternating fence followed by a forward edge.
-/

namespace ImpDichotomy.CyclicWindowLengthOne

open Algebra CyclicCriterion CyclicLifting CyclicProjections CyclicProperFork CyclicForks
open CyclicAbsorbingRelations CyclicFilledWindows CyclicWindowGraph
open Algebra.SmoothDigraph

variable {D : Type} {k p : ℕ}

theorem componentLengthOne_at_constant [Fintype D] [NeZero p]
    (hp : p.Prime) (hsize : Fintype.card D < p) {t : (Fin k → D) → D}
    (hk : 0 < k) (ht : IsTaylor t) (hsimple : IsSimple t)
    {R : Set (ZMod p → D)} (hne : R.Nonempty)
    (hshift : TranslationInvariant R) (hclosed : ClosedUnder t R)
    (hfull : coordinateProjection R 0 = Set.univ)
    (hnot : ¬ ∃ a : D, (fun _ : ZMod p => a) ∈ R)
    (n : ℕ) (hnp : n + 1 < p) (hP2 : MinimalProductProperty t R (n + 2))
    {I : Set D} (hI : IsMinimalAbsorbing t Set.univ I) {b : D} (hb : b ∈ I)
    (hpower : powerSubset I (Fin (n + 1)) ⊆ prefixSet R (n + 1)) :
    ComponentLengthOne (windowGraph R (n + 1))
      ⟨fun _ => b, hpower (fun _ => hb)⟩ := by
  classical
  let base : prefixSet R (n + 1) := ⟨fun _ => b, hpower (fun _ => hb)⟩
  let positions : Set (ZMod p) := interiorPositions (n + 1)
  let F := offsetRelation R ((n + 1 : ℕ) : ZMod p)
  let S := constrainedOffsetRelation R I positions ((n + 1 : ℕ) : ZMod p)
  have hnzero : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro hzero
    have hval := ZMod.val_natCast_of_lt hnp
    rw [hzero, ZMod.val_zero] at hval
    omega
  have hFsub : IsSubdirect F := offsetRelation_subdirect hshift hfull _
  have hFlinked : IsLinked F := offsetRelation_isLinked hp hsize hsimple hne hshift
    hclosed hfull hnot _ hnzero
  have hSabs : Absorbs (productOperation t t) F S :=
    constrainedOffsetRelation_absorbs hclosed hI.absorbs positions _
  obtain ⟨a, ha, hab⟩ := base.property
  have habcoord (i : Fin (n + 1)) : a (i.val : ZMod p) = b := congrFun hab i
  have hleftS : (b, a ((n + 1 : ℕ) : ZMod p)) ∈ S := by
    refine ⟨a, ha, ?_, rfl, ?_⟩
    · simpa only [Fin.val_zero, Nat.cast_zero] using habcoord 0
    · rintro q ⟨i, rfl, hi⟩
      exact habcoord i ▸ hb
  have hrightS : (rotate (-1) a 0, b) ∈ S := by
    refine ⟨rotate (-1) a, hshift a ha _, rfl, ?_, ?_⟩
    · have h := habcoord (Fin.last n)
      simpa only [rotate, natCast_sub_one (n + 1) (by omega), Fin.val_last,
        Nat.add_sub_cancel] using h
    · rintro q ⟨i, rfl, hi⟩
      have himinus : i.val - 1 < n + 1 := by omega
      have h := habcoord ⟨i.val - 1, himinus⟩
      have h' : a ((i.val - 1 : ℕ) : ZMod p) ∈ I := h.symm ▸ hb
      simpa only [rotate, natCast_sub_one i.val (by omega : 0 < i.val)] using h'
  have hpath : MinimalConnected t t S (.inl b) (.inr b) :=
    minimalConnected_left_right_in_absorbing_subrelation hk ht ht.1 hFsub hFlinked hSabs
      hI hI hb hb ⟨a ((n + 1 : ℕ) : ZMod p), Set.mem_univ _, hleftS⟩
      ⟨rotate (-1) a 0, Set.mem_univ _, hrightS⟩
  let f : Sum D D → prefixSet R (n + 1)
    | .inl c => if hc : leftWindow n b c ∈ prefixSet R (n + 1) then ⟨_, hc⟩ else base
    | .inr d => if hd : rightWindow n b d ∈ prefixSet R (n + 1) then ⟨_, hd⟩ else base
  have hforward (c d : D) (hc : MinimalVertex t c) (hd : MinimalVertex t d)
      (hcd : (c, d) ∈ S) : (f (.inl c), f (.inr d)) ∈ windowGraph R (n + 1) := by
    have htuple := middleTuple_mem_of_minimal_edge n hP2 hI hb hc hd hcd
    obtain ⟨l, r, hl, hr, hEdge⟩ := windowGraph_of_middleTuple hshift n b c d htuple
    have hL : leftWindow n b c ∈ prefixSet R (n + 1) := hl ▸ l.property
    have hR : rightWindow n b d ∈ prefixSet R (n + 1) := hr ▸ r.property
    have hfL : f (.inl c) = l := by
      apply Subtype.ext
      simpa only [f, dif_pos hL] using hl.symm
    have hfR : f (.inr d) = r := by
      apply Subtype.ext
      simpa only [f, dif_pos hR] using hr.symm
    simpa only [hfL, hfR] using hEdge
  have hbaseL : f (.inl b) = base := by
    have hL : leftWindow n b b ∈ prefixSet R (n + 1) := (leftWindow_self n b).symm ▸ base.property
    apply Subtype.ext
    simpa only [f, dif_pos hL] using leftWindow_self n b
  have hbaseR : f (.inr b) = base := by
    have hR : rightWindow n b b ∈ prefixSet R (n + 1) := (rightWindow_self n b).symm ▸ base.property
    apply Subtype.ext
    simpa only [f, dif_pos hR] using rightWindow_self n b
  obtain ⟨path, hwalk, hlength⟩ := walk_of_minimalConnected (windowGraph R (n + 1)) f hforward hpath
  refine ⟨base, WeakConnected.refl _ _, path, ?_, ?_⟩
  · simpa only [hbaseL, hbaseR] using hwalk
  · simpa only [sideValue, sub_zero] using hlength

end ImpDichotomy.CyclicWindowLengthOne
