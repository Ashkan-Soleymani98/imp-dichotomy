import ImpDichotomy.CSP.CrucialIdentityCovers

/-! # Actual crucial constraints form an antichain of predicates -/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m l k : ℕ}

theorem System.IsCrucialConstraint.not_implied_by_other
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} {selected : Fin m}
    (hc : P.IsCrucialConstraint w D selected) {j : Fin m} (hj : j ≠ selected) :
    ¬(P.constraint j).predicate ⊆ (P.constraint selected).predicate := by
  intro himplies
  obtain ⟨a, ha, haD⟩ := hc.weakened_solution
  have hselected := himplies (ha.1 j hj)
  have hsol : a ∈ P.restrictedSolutions D := by
    refine ⟨?_, haD⟩
    intro i
    by_cases hi : i = selected
    · exact hi.symm ▸ hselected
    · exact ha.1 i hi
  have hfalse : a ∈ (∅ : Set (∀ x, A x)) := hc.unsatisfiable ▸ hsol
  exact hfalse

theorem System.IsCrucial.index_eq_of_predicate_implication
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} (hc : P.IsCrucial w D)
    {i j : Fin m} (himplies : (P.constraint i).predicate ⊆ (P.constraint j).predicate) : i = j := by
  by_contra hne
  exact (hc.constraint j).not_implied_by_other hne himplies

theorem System.IsCrucial.eq_retained_constraint
    {P : System X A m} {Q : System X A l} [∀ j, DecidableEq (Q.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} (hc : Q.IsCrucial w D)
    (i : Fin m) (retained j : Fin l)
    (hretain : (Q.constraint retained).SemanticallyEquivalent (P.constraint i))
    (hweak : (Q.constraint j).WeakerOrEquivalent (P.constraint i)) :
    retained = j ∧ (Q.constraint j).SemanticallyEquivalent (P.constraint i) := by
  have himplies : (Q.constraint retained).predicate ⊆ (Q.constraint j).predicate := by
    rw [hretain]
    exact hweak.2
  have heq := hc.index_eq_of_predicate_implication himplies
  exact ⟨heq, heq ▸ hretain⟩

end ImpDichotomy.CSP.Heterogeneous
