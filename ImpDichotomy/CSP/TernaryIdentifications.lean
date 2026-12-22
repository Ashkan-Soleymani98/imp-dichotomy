import ImpDichotomy.CSP.NonpowerTernaryReduction

/-!
# The equality slices of a ternary invariant

In the actual center-free simple branch, identifying two coordinates gives
a binary invariant, already proved to be equality or full. Thus a ternary
slice is the entire equality hyperplane or contains only constant tuples.
This is the exact slice dichotomy behind Pinsker math/0211420, Lemma 2.1.41.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem ternary_identification_full_or_constant
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 3 → D)} (hR : (OperationClone.polynomial w).Invariant R)
    (i j : Fin 3) (hij : i ≠ j) :
    (∀ a : Fin 3 → D, a i = a j → a ∈ R) ∨
      (∀ a ∈ R, a i = a j → ∀ p q : Fin 3, a p = a q) := by
  classical
  let clone := OperationClone.polynomial w
  let T := R ∩ coordinateHyperplane i j
  let project : (Fin 3 → D) → Fin 2 → D := fun a q => a (j.succAbove q)
  let S := project '' T
  have hT : clone.Invariant T := hR.inter ((isDiagonal_single_equality i j).invariant clone)
  have hS : clone.Invariant S := hT.coordinate_image j.succAbove
  have hproj_inj : Set.InjOn project (coordinateHyperplane (D := D) i j) := by
    intro a ha b hb hab
    have heq := (coordinateHyperplaneEquiv (D := D) i j hij).injective
      (show (coordinateHyperplaneEquiv (D := D) i j hij) ⟨a, ha⟩ =
        (coordinateHyperplaneEquiv (D := D) i j hij) ⟨b, hb⟩ from hab)
    exact congrArg Subtype.val heq
  rcases binary_polynomial_invariant_trivial_of_no_center hw hk hsimple hno hnocenter hS with hdiag | hfull
  · right
    intro a ha haij
    have hmem : project a ∈ S := ⟨a, ⟨ha, haij⟩, rfl⟩
    have hmem' : project a ∈ coordinateHyperplane 0 1 := hdiag ▸ hmem
    have hvalues : project a 0 = project a 1 := hmem'
    have hall (p q : Fin 2) : project a p = project a q := by
      fin_cases p <;> fin_cases q <;> simp_all
    obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hij
    have htoI (p : Fin 3) : a p = a i := by
      by_cases hpj : p = j
      · exact hpj ▸ haij.symm
      · obtain ⟨p₀, hp₀⟩ := Fin.exists_succAbove_eq hpj
        exact hp₀ ▸ hi₀ ▸ hall p₀ i₀
    exact fun p q => (htoI p).trans (htoI q).symm
  · left
    intro a ha
    have hmem : project a ∈ S := hfull.symm ▸ Set.mem_univ _
    obtain ⟨b, hb, hba⟩ := hmem
    have heq : b = a := hproj_inj hb.2 ha hba
    exact heq ▸ hb.1

end ImpDichotomy.CSP.AlgebraicReductions
