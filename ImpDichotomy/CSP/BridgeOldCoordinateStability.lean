import ImpDichotomy.CSP.RenamedPredicateStability
import ImpDichotomy.CSP.BridgeInsertionSystems

/-! # Stability retained at old, unselected bridge-gadget names -/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Relations

variable {X : Type} {A : X → Type} {m : ℕ} [DecidableEq X] [DecidableEq (Variable X)]
  (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
  (y : X) (σ : Set (A y × A y))

theorem originalConstraint_predicate_stable_old
    (hy : y ≠ (P.constraint selected).scope i)
    (hP : ∀ j, StableAt (P.constraint j).predicate y σ) (j : Fin m) :
    StableAt (originalConstraint P selected i j).predicate (.inl y) σ := by
  by_cases hj : j=selected
  · rw [originalConstraint,if_pos hj]
    exact (P.constraint selected).renamed_predicate_stableAt (parent P selected i)
      (rename P selected i) (parent_rename P selected i) y σ (hP selected) (.inl y)
      (if_neg hy) rfl
  · rw [originalConstraint,if_neg hj]
    exact (P.constraint j).renamed_predicate_stableAt (parent P selected i) Sum.inl
      (fun _ => rfl) y σ (hP j) (.inl y) rfl rfl

omit [DecidableEq X] in
theorem bridgeConstraint_predicate_stable_old
    (hy : y ≠ (P.constraint selected).scope i)
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))) :
    StableAt (bridgeConstraint P selected i B).predicate (.inl y) σ := by
  apply Constraint.predicate_stableAt_of_avoids
  intro q
  change (![.inl ((P.constraint selected).scope i),.inr 0,.inr 1,.inr 2] q : Variable X) ≠ .inl y
  fin_cases q <;> simp [Ne.symm hy]

omit [DecidableEq X] in
theorem diagonalConstraint_predicate_stable_old
    (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))) :
    StableAt (diagonalConstraint P selected i δ).predicate (.inl y) σ := by
  apply Constraint.predicate_stableAt_of_avoids
  intro q
  change (![.inr 1,.inr 2] q : Variable X) ≠ .inl y
  fin_cases q <;> simp

theorem full_clause_predicate_stable_old
    (hy : y ≠ (P.constraint selected).scope i)
    (hP : ∀ j, StableAt (P.constraint j).predicate y σ)
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))))
    (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))
    (C : Constraint (Variable X) (fun z => A (parent P selected i z)))
    (hC : C ∈ fullConstraints P selected i B δ) : StableAt C.predicate (.inl y) σ := by
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hC
      exact originalConstraint_predicate_stable_old P selected i y σ hy hP j
    · rw [List.mem_singleton] at hC
      subst C
      exact bridgeConstraint_predicate_stable_old P selected i y σ hy B
  · rw [List.mem_singleton] at hC
    subst C
    exact diagonalConstraint_predicate_stable_old P selected i y σ δ

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion
