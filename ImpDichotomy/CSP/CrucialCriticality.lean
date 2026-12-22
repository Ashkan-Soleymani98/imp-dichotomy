import ImpDichotomy.CSP.CrucialInstances
import ImpDichotomy.CSP.ConstraintTupleExtensions

/-!
# Actual cruciality forces critical relation tables

A weakened solution violates the selected original constraint.  If that
table were an intersection of two proper compatible extensions, each
extension would be an actual strictly weaker constraint, contradicting
that violation.  The source's no-dummy clause then gives an actual
critical relation without any strategy or criticality premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)} {selected : Fin m}

theorem System.IsCrucialConstraint.exists_violating_weakened_solution
    (hcr : P.IsCrucialConstraint w D selected) :
    ∃ a : ∀ x, A x, a ∈ P.solutionsAfterWeakening w selected ∧
      (∀ x, a x ∈ D x) ∧ ¬(P.constraint selected).Satisfies a := by
  classical
  obtain ⟨a, ha, haD⟩ := hcr.weakened_solution
  refine ⟨a, ha, haD, ?_⟩
  intro hselected
  have hsol : a ∈ P.restrictedSolutions D := by
    refine ⟨?_, haD⟩
    intro j
    by_cases hj : j = selected
    · exact hj ▸ hselected
    · exact ha.1 j hj
  exact (Eq.to_iff (congrArg (fun S => a ∈ S) hcr.unsatisfiable)).mp hsol

/-- The critical-relation assertion at the beginning of source 9.8.  The
parallelogram part still uses the source's reduction/strategy induction. -/
theorem System.IsCrucialConstraint.isCritical [∀ x, Nonempty (A x)]
    (hcr : P.IsCrucialConstraint w D selected)
    (hinj : Function.Injective (P.constraint selected).scope)
    (hclosed : (P.constraint selected).Compatible w) :
    Relations.IsCritical (fun i => w ((P.constraint selected).scope i)) (P.constraint selected).relation := by
  obtain ⟨a, ha, _, hviolates⟩ := hcr.exists_violating_weakened_solution
  refine ⟨⟨hclosed, ?_, ?_⟩, hcr.no_dummy⟩
  · intro heq
    apply hviolates
    change (fun i => a ((P.constraint selected).scope i)) ∈ (P.constraint selected).relation
    rw [heq]
    exact Set.mem_univ _
  · intro S T hS hT heq
    by_cases hRS : (P.constraint selected).relation = S
    · exact Or.inl hRS
    · by_cases hRT : (P.constraint selected).relation = T
      · exact Or.inr hRT
      · have hstrictS : (P.constraint selected).relation ⊂ S :=
          Set.ssubset_iff_subset_ne.mpr ⟨heq ▸ Set.inter_subset_left, hRS⟩
        have hstrictT : (P.constraint selected).relation ⊂ T :=
          Set.ssubset_iff_subset_ne.mpr ⟨heq ▸ Set.inter_subset_right, hRT⟩
        have haS := ha.2 ((P.constraint selected).withRelation S) hS
          ((P.constraint selected).withRelation_weakerThan_of_strict hinj hstrictS)
        have haT := ha.2 ((P.constraint selected).withRelation T) hT
          ((P.constraint selected).withRelation_weakerThan_of_strict hinj hstrictT)
        apply False.elim
        apply hviolates
        change (fun i => a ((P.constraint selected).scope i)) ∈ (P.constraint selected).relation
        rw [heq]
        exact ⟨haS, haT⟩

end ImpDichotomy.CSP.Heterogeneous
