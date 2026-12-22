import ImpDichotomy.CSP.SimpleWNUClassification
import ImpDichotomy.Algebra.MaximalCongruences

/-!
# Four cases for finite special-WNU algebras

The source-faithful general-algebra endpoint of Zhuk1704.01914v11,
Theorem 5.1. Proper binary absorbers and centers occur in the original
algebra; polynomial completeness or linearity occurs in an actual proper
congruence quotient. A maximal proper congruence exists by the checked
finite-congruence argument, and its quotient is simple. Absorber-freeness
and center-freeness pass to that quotient by actual preimages.

All relation-type classification inputs in the simple endpoint have been
proved. No Rosenberg, Lau, or CSP-dichotomy assumption is introduced here.
-/

namespace ImpDichotomy.Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

theorem OperationCongruence.quotient_nontrivial (c : OperationCongruence w) (hc : c ≠ ⊤) :
    Nontrivial (Quotient c.setoid) := by
  classical
  have hnot : ¬ ∀ a b : D, c.setoid.r a b := fun h => hc ((OperationCongruence.eq_top_iff c).mpr h)
  push_neg at hnot
  obtain ⟨a, b, hab⟩ := hnot
  exact ⟨⟨Quotient.mk c.setoid a, Quotient.mk c.setoid b, fun h => hab (Quotient.exact h)⟩⟩

end ImpDichotomy.Algebra

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {k : ℕ}

theorem NoProperCenter.of_surjective
    {wD : (Fin k → D) → D} {wE : (Fin k → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h)
    (hw : IsSpecialWeakNearUnanimity wD) (hno : NoProperCenter wD) : NoProperCenter wE := by
  intro C hne hC
  have hprecenter := hC.preimage h hsurj hw
  have hprene : (h ⁻¹' C).Nonempty := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨d, hd⟩ := hsurj c
    refine ⟨d, ?_⟩
    change h d ∈ C
    exact hd.symm ▸ hc
  have hfull := hno _ hprene hprecenter
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro c _
  obtain ⟨d, hd⟩ := hsurj c
  have hmem : d ∈ h ⁻¹' C := hfull.symm ▸ Set.mem_univ _
  change h d ∈ C at hmem
  exact hd ▸ hmem

theorem exists_maximal_pc_or_linear_quotient_of_no_center
    [Fintype D] [Nontrivial D]
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w) :
    ∃ c : OperationCongruence w, c.IsMaximalProper ∧
      (PolynomiallyComplete c.quotientOperation ∨ IsLinear c.quotientOperation) := by
  classical
  have hbot : (⊥ : OperationCongruence w) ≠ ⊤ := by
    intro heq
    obtain ⟨a, b, hab⟩ := exists_pair_ne D
    exact hab ((OperationCongruence.bot_rel a b).mp ((OperationCongruence.eq_top_iff _).mp heq a b))
  obtain ⟨c, _, hc⟩ := (⊥ : OperationCongruence w).exists_maximal_proper_extension hbot
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  letI : Nontrivial (Quotient c.setoid) := c.quotient_nontrivial hc.1
  have hwq := c.quotientOperation_isSpecialWeakNearUnanimity hw
  have hnoq := NoProperBinaryAbsorber.of_surjective c.quotientHom c.quotientHom_surjective hno
  have hnocenterq := NoProperCenter.of_surjective c.quotientHom c.quotientHom_surjective hw hnocenter
  exact ⟨c, hc, simple_special_wnu_pc_or_linear_of_no_center hwq hk hc.quotient_isSimple hnoq hnocenterq⟩

theorem special_wnu_four_cases [Fintype D] [Nontrivial D]
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k) :
    (∃ B : Set D, B.Nonempty ∧ B ≠ Set.univ ∧ BinaryAbsorbs w Set.univ B) ∨
    (∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsCenter w C) ∨
    (∃ c : OperationCongruence w, c.IsMaximalProper ∧ PolynomiallyComplete c.quotientOperation) ∨
    (∃ c : OperationCongruence w, c.IsMaximalProper ∧ IsLinear c.quotientOperation) := by
  classical
  by_cases hno : NoProperBinaryAbsorber w
  · right
    by_cases hnocenter : NoProperCenter w
    · right
      obtain ⟨c, hc, hpc | hlinear⟩ := exists_maximal_pc_or_linear_quotient_of_no_center hw hk hno hnocenter
      · exact Or.inl ⟨c, hc, hpc⟩
      · exact Or.inr ⟨c, hc, hlinear⟩
    · left
      unfold NoProperCenter at hnocenter
      push_neg at hnocenter
      obtain ⟨C, hne, hC, hproper⟩ := hnocenter
      exact ⟨C, hne, hproper, hC⟩
  · left
    unfold NoProperBinaryAbsorber at hno
    push_neg at hno
    obtain ⟨B, hne, hB, hproper⟩ := hno
    exact ⟨B, hne, hproper, hB⟩

end ImpDichotomy.CSP.AlgebraicReductions
