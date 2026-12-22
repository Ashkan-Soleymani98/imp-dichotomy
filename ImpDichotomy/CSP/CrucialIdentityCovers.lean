import ImpDichotomy.CSP.CrucialNormalization

/-!
# A crucial identity covering has only actual old-constraint weakenings

A crucial constraint cannot be satisfied by every assignment: its actual
deletion witness would then solve the original restricted instance.  Thus
the reflexive-single-parent branch of an identity expanded covering is
impossible.  Every actual T1 constraint is consequently a distinct-scope
weakening of a concrete original constraint, as needed in source9.12.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m l k : ℕ}

theorem System.IsCrucialConstraint.not_universally_satisfied
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} {selected : Fin m}
    (hc : P.IsCrucialConstraint w D selected) :
    ¬∀ a : ∀ x, A x, (P.constraint selected).Satisfies a := by
  intro hall
  obtain ⟨a, ha, haD⟩ := hc.weakened_solution
  have hsol : a ∈ P.restrictedSolutions D := by
    refine ⟨?_, haD⟩
    intro j
    by_cases hj : j = selected
    · subst j
      exact hall a
    · exact ha.1 j hj
  have hfalse : a ∈ (∅ : Set (∀ x, A x)) := hc.unsatisfiable ▸ hsol
  exact hfalse

theorem System.IsCrucialConstraint.predicate_ne_univ
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} {selected : Fin m}
    (hc : P.IsCrucialConstraint w D selected) : (P.constraint selected).predicate ≠ Set.univ := by
  intro heq
  apply hc.not_universally_satisfied
  intro a
  change a ∈ (P.constraint selected).predicate
  rw [heq]
  exact Set.mem_univ a

theorem System.IsCrucial.identity_cover_constraint_weakening
    {P : System X A m} {Q : System X A l}
    [∀ j, DecidableEq (Q.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)}
    (hc : Q.IsCrucial w D) (hcover : ExpandedCovering P id Q) (j : Fin l) :
    Function.Injective (Q.constraint j).scope ∧
      ∃ i : Fin m, (Q.constraint j).WeakerOrEquivalent (P.constraint i) := by
  rcases hcover.constraint j with ⟨hinj, i, hweak⟩ | ⟨_, href⟩
  · exact ⟨hinj, i, hweak⟩
  · exact False.elim ((hc.constraint j).not_universally_satisfied href)

end ImpDichotomy.CSP.Heterogeneous
