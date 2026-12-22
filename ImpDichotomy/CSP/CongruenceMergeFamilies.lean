import ImpDichotomy.CSP.CongruenceCopyExclusion
import ImpDichotomy.CSP.StableCoverSymmetry
import ImpDichotomy.CSP.CongruenceIntersections

/-!
# Actual symmetric key-cover families for the source9.11 contradiction

Both finite key families are selected from the actual incompatible
Upsilon presentations.  Their rectangularity is derived from the precise
three-copy unsatisfiability obligations of the smaller-final-domain9.9
induction.  The ambient fork equalities, intersection inclusions, and
source8.19 bridge are all proved.  This module does not discharge those
local9.9 obligations or assert the full recursive solver theorem.
-/

namespace ImpDichotomy.CSP.CongruenceMerge

open Algebra AlgebraicReductions Relations OrbitCover

variable {D : Type} [Fintype D] {k : ℕ} {w : (Fin k → D) → D}

def swap {E : Type} (a : Fin 2 → E) : Fin 2 → E := ![a 1, a 0]

@[simp] theorem swap_swap {E : Type} (a : Fin 2 → E) : swap (swap a) = a := by
  funext i
  fin_cases i <;> rfl

def swappedBackground {E : Type} (U : Set (Fin 2 → E)) : Set (Fin 2 → E) := swap ⁻¹' U

theorem original_swap_iff (c d e : OperationCongruence w) (B : Finset D)
    (a : Fin 2 → B) (he : e.setoid.r (a 0).val (a 1).val) :
    swap a ∈ (originalPresentation d c e).relation (fun _ => B) ↔
      a ∈ (originalPresentation c d e).relation (fun _ => B) := by
  rw [originalPresentation_relation, originalPresentation_relation]
  constructor
  · rintro ⟨z, hz, hd, hc, hez⟩
    exact ⟨z, hz, hc, hd, e.setoid.trans (e.setoid.symm he) hez⟩
  · rintro ⟨z, hz, hc, hd, hez⟩
    exact ⟨z, hz, hd, hc, e.setoid.trans he hez⟩

theorem swapped_disjoint (c d e : OperationCongruence w) (B : Finset D)
    (U : Set (Fin 2 → B))
    (he : ∀ a ∈ U, e.setoid.r (a 0).val (a 1).val)
    (hdisjoint : Disjoint U ((originalPresentation c d e).relation (fun _ => B))) :
    Disjoint (swappedBackground U) ((originalPresentation d c e).relation (fun _ => B)) := by
  apply Set.disjoint_left.mpr
  intro a ha hsol
  have hsol' : swap a ∈ (originalPresentation c d e).relation (fun _ => B) :=
    (original_swap_iff c d e B (swap a) (he (swap a) ha)).mp (by simpa using hsol)
  exact Set.disjoint_left.mp hdisjoint ha hsol'

/-- These are the actual local three-copy instances to which the
smaller-final-domain source9.9 induction must be applied. -/
def SelectedThreeCopyUnsat (c d e : OperationCongruence w) (B : Finset D)
    (U : Set (Fin 2 → B)) : Prop :=
  ∀ (K : KeyFamily (problem c d e) (fun _ => B) boundary U)
    (r : K.relations) (S : Set (Fin 2)) [DecidablePred (fun i => i ∈ S)],
    Disjoint U ((K.threeCopyReplacement r S).relation (fun _ => B))

private theorem nonlinear_family_intersection (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c) (B : Finset D)
    (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hB : BinaryAbsorbs w Set.univ (↑B : Set D) ∨ IsCenter w (↑B : Set D) ∨
      (NoProperCenter w ∧ IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) (↑B : Set D)))
    {U : Set (Fin 2 → B)} (K : KeyFamily (problem c d e) (fun _ => B) boundary U)
    (hcopy : SelectedThreeCopyUnsat c d e B U) (a : Fin 2 → B) (ha : a ∈ U)
    (hab : ((a 0).val, (a 1).val) ∈ chosenStableCover hc) :
    ¬c.setoid.r (a 0).val (a 1).val ∧
      ∀ x y, d.setoid.r x y → e.setoid.r x y → c.setoid.r x y := by
  classical
  obtain ⟨r, hr⟩ := K.exists_missing ha
  have haeq : ![a 0, a 1] = a := by funext i; fin_cases i <;> rfl
  have hnot : ![a 0, a 1] ∉ (K.cover r).relation (fun _ => B) := by rwa [haeq]
  have hrect := K.rectangular_of_threeCopy_unsat boundary_injective (hcopy K) r 0
  refine ⟨copied_missing_not_congruence c d e (K.cover r) B (a 0) (a 1) hnot, ?_⟩
  rcases hB with hB | hB | ⟨hnc, hB⟩
  · obtain ⟨term, ht⟩ := hB.witness
    exact copied_absorbing_missing_intersection c d e hc (K.cover r) B hw.1.1 hB.closed
      term ht hrect (a 0) (a 1) hab hnot
  · exact copied_central_missing_intersection c d e hc (K.cover r) B hk hB hrect (a 0) (a 1) hab hnot
  · exact copied_pc_missing_intersection c d e hc (K.cover r) B hw hk hnc hB hrect (a 0) (a 1) hab hnot

private theorem linear_family_intersection (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c) (B : Finset D)
    (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hB : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse w) (↑B : Set D))
    {U : Set (Fin 2 → B)} (K : KeyFamily (problem c d e) (fun _ => B) boundary U)
    (hcopy : SelectedThreeCopyUnsat c d e B U) (a : Fin 2 → B) (ha : a ∈ U)
    (hab : ((a 0).val, (a 1).val) ∈ chosenStableCover hc) :
    ¬c.setoid.r (a 0).val (a 1).val ∧
      ∀ x y, d.setoid.r x y → e.setoid.r x y → (linearKernel w).setoid.r x y → c.setoid.r x y := by
  classical
  obtain ⟨r, hr⟩ := K.exists_missing ha
  have haeq : ![a 0, a 1] = a := by funext i; fin_cases i <;> rfl
  have hnot : ![a 0, a 1] ∉ (K.cover r).relation (fun _ => B) := by rwa [haeq]
  have hrect := K.rectangular_of_threeCopy_unsat boundary_injective (hcopy K) r 0
  exact ⟨copied_missing_not_congruence c d e (K.cover r) B (a 0) (a 1) hnot,
    copied_linear_missing_intersection c d e hc (K.cover r) B hw hk hB hrect (a 0) (a 1) hab hnot⟩

theorem nonlinear_adjacent_of_threeCopy_unsat (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    (B : Finset D) (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hB : BinaryAbsorbs w Set.univ (↑B : Set D) ∨ IsCenter w (↑B : Set D) ∨
      (NoProperCenter w ∧ IsMinimalNonemptySubuniverseOf (IsPCSubuniverse w) (↑B : Set D)))
    (U : Set (Fin 2 → B)) (a : Fin 2 → B) (ha : a ∈ U)
    (he : ∀ b ∈ U, e.setoid.r (b 0).val (b 1).val)
    (hdisjoint : Disjoint U ((originalPresentation c d e).relation (fun _ => B)))
    (habc : ((a 0).val, (a 1).val) ∈ chosenStableCover hc)
    (habd : ((a 0).val, (a 1).val) ∈ chosenStableCover hd)
    (hcopy : SelectedThreeCopyUnsat c d e B U)
    (hcopy' : SelectedThreeCopyUnsat d c e B (swappedBackground U)) : AreAdjacent c d := by
  classical
  obtain ⟨K⟩ := exists_keyFamily (problem c d e) (fun _ => B) boundary boundary_injective
    U ⟨a, ha⟩ (originalPresentation c d e) hdisjoint
  have haswap : swap a ∈ swappedBackground U := by simpa only [swappedBackground, Set.mem_preimage, swap_swap] using ha
  obtain ⟨K'⟩ := exists_keyFamily (problem d c e) (fun _ => B) boundary boundary_injective
    (swappedBackground U) ⟨swap a, haswap⟩ (originalPresentation d c e) (swapped_disjoint c d e B U he hdisjoint)
  obtain ⟨hnot, hleft⟩ := nonlinear_family_intersection c d e hc B hw hk hB K hcopy a ha habc
  obtain ⟨_, hright⟩ := nonlinear_family_intersection d c e hd B hw hk hB K' hcopy' (swap a) haswap
    (chosenStableCover_symm hd habd)
  apply adjacent_of_equal_intersections e c d
  · ext p
    change (e.setoid.r p.1 p.2 ∧ c.setoid.r p.1 p.2) ↔
      (e.setoid.r p.1 p.2 ∧ d.setoid.r p.1 p.2)
    exact ⟨fun h => ⟨h.1, hright _ _ h.2 h.1⟩, fun h => ⟨h.1, hleft _ _ h.2 h.1⟩⟩
  · intro hsub
    have hm : ((a 0).val, (a 1).val) ∈ congruencePairs c := hsub (he a ha)
    exact hnot hm

theorem linear_adjacent_of_threeCopy_unsat (c d e : OperationCongruence w)
    (hc : IsIrreducibleCongruence c) (hd : IsIrreducibleCongruence d)
    (B : Finset D) (hw : IsWeakNearUnanimity w) (hk : 2 ≤ k)
    (hB : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse w) (↑B : Set D))
    (U : Set (Fin 2 → B)) (a : Fin 2 → B) (ha : a ∈ U)
    (he : ∀ b ∈ U, e.setoid.r (b 0).val (b 1).val)
    (hdisjoint : Disjoint U ((originalPresentation c d e).relation (fun _ => B)))
    (habc : ((a 0).val, (a 1).val) ∈ chosenStableCover hc)
    (habd : ((a 0).val, (a 1).val) ∈ chosenStableCover hd)
    (hcopy : SelectedThreeCopyUnsat c d e B U)
    (hcopy' : SelectedThreeCopyUnsat d c e B (swappedBackground U)) : AreAdjacent c d := by
  classical
  obtain ⟨K⟩ := exists_keyFamily (problem c d e) (fun _ => B) boundary boundary_injective
    U ⟨a, ha⟩ (originalPresentation c d e) hdisjoint
  have haswap : swap a ∈ swappedBackground U := by simpa only [swappedBackground, Set.mem_preimage, swap_swap] using ha
  obtain ⟨K'⟩ := exists_keyFamily (problem d c e) (fun _ => B) boundary boundary_injective
    (swappedBackground U) ⟨swap a, haswap⟩ (originalPresentation d c e) (swapped_disjoint c d e B U he hdisjoint)
  obtain ⟨hnot, hleft⟩ := linear_family_intersection c d e hc B hw hk hB K hcopy a ha habc
  obtain ⟨_, hright⟩ := linear_family_intersection d c e hd B hw hk hB K' hcopy' (swap a) haswap
    (chosenStableCover_symm hd habd)
  obtain ⟨base, _, hclass⟩ := minimal_nonempty_linear_is_kernel_class hw.1 hk hB
  have hlin (b : B) : (linearKernel w).setoid.r base b.val := by
    have hb : b.val ∈ (↑B : Set D) := b.property
    rwa [hclass] at hb
  have hablin := (linearKernel w).setoid.trans ((linearKernel w).setoid.symm (hlin (a 0))) (hlin (a 1))
  apply adjacent_of_equal_intersections (intersectCongruence e (linearKernel w)) c d
  · ext p
    change ((e.setoid.r p.1 p.2 ∧ (linearKernel w).setoid.r p.1 p.2) ∧ c.setoid.r p.1 p.2) ↔
      ((e.setoid.r p.1 p.2 ∧ (linearKernel w).setoid.r p.1 p.2) ∧ d.setoid.r p.1 p.2)
    exact ⟨fun h => ⟨h.1, hright _ _ h.2 h.1.1 h.1.2⟩,
      fun h => ⟨h.1, hleft _ _ h.2 h.1.1 h.1.2⟩⟩
  · intro hsub
    have hm : ((a 0).val, (a 1).val) ∈ congruencePairs c := hsub ⟨he a ha, hablin⟩
    exact hnot hm

end ImpDichotomy.CSP.CongruenceMerge
