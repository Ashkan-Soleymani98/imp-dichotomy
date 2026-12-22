import ImpDichotomy.Reduction.BooleanLiftInstances
import ImpDichotomy.Complexity.PPManyOneReduction

/-!
# Machine-certified elimination of the Boolean lifted language

Absence of a Taylor polymorphism supplies actual fixed pp gadgets for
every table of the lifted source language, including its variable-universe
relation. The previously compiled general pp reduction eliminates them.
Compiling the preceding Boolean column-block interpretation and proving
the NP-complete Boolean source are separate remaining obligations.
-/

namespace ImpDichotomy.Complexity.BooleanLiftPPReduction

open Algebra Reduction Reduction.BooleanInterpretation

def sourceBound (Δ : Language (Fin 2)) : ℕ := 2 + ∑ r : Fin Δ.relationCount, (Δ.table r).card

theorem sourceTable_card_le (Δ : Language (Fin 2))
    (r : Fin Δ.relationCount ⊕ Fin 1) : (sourceTable Δ r).card ≤ sourceBound Δ := by
  classical
  cases r with
  | inl r =>
    have hr : (Δ.table r).card ≤ ∑ s : Fin Δ.relationCount, (Δ.table s).card :=
      Finset.single_le_sum (f := fun s : Fin Δ.relationCount => (Δ.table s).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    change (Δ.table r).card ≤ 2 + _
    omega
  | inr r =>
    have hcard : (sourceTable Δ (.inr r)).card = 2 := by
      simp [sourceTable, sourceArity]
    rw [hcard]
    exact Nat.le_add_right 2 _

theorem exists_lifted_language_reduction {D : Type} [Fintype D]
    (Γ : Language D) (hnot : ¬HasTaylor Γ) (Δ : Language (Fin 2)) :
    ∃ W : BoundedBooleanCoding (OperationClone.languagePolymorphisms
        (partialSingletonExpansion Γ Finset.univ))
        (Fintype.card (OperationClone.languagePolymorphisms
          (partialSingletonExpansion Γ Finset.univ)).BinaryOperation + sourceBound Δ + 2),
      Nonempty (ManyOneReduction (CSPBinary.satisfiabilityLanguage (language W Δ))
        (CSPBinary.satisfiabilityLanguage (partialSingletonExpansion Γ Finset.univ))) := by
  classical
  obtain ⟨W, _, _⟩ := exists_boolean_pp_obstruction_singletons Γ hnot (sourceBound Δ)
  refine ⟨W, PPSubstitutionBinary.exists_reduction_of_ppDefinable ?_⟩
  apply ppDefinable_language
  intro r
  have hr := sourceTable_card_le Δ r
  omega

end ImpDichotomy.Complexity.BooleanLiftPPReduction
