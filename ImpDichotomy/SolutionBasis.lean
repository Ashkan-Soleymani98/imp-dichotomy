import ImpDichotomy.Reconstruction.Numerical
import ImpDichotomy.MonomialCardinality

/-!
# Small spanning families of actual solutions

This proves the exact existence and cardinality claim for actual solution
evaluations. Computing such a family in polynomial time is a separate theorem.
-/

namespace ImpDichotomy

open Reconstruction

variable {X D : Type} [Fintype X] [Fintype D] {Γ : Language D}

omit [Fintype D] in
theorem exists_solution_evaluation_basis
    (d : ℕ) (label : D → ℚ) (P : Instance Γ X) :
    ∃ (r : ℕ) (φ : Fin r → X → D),
      r ≤ (Fintype.card X + d).choose d ∧
      (∀ i, φ i ∈ P.Solutions) ∧
      LinearIndependent ℚ (fun i => evaluationVector d label (φ i)) ∧
      Submodule.span ℚ (Set.range (fun i => evaluationVector d label (φ i))) =
        numericalSpan d label P.Solutions := by
  classical
  let S := evaluationVector d label '' P.Solutions
  obtain ⟨v, hv, hspan, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  have hex : ∀ i, ∃ φ : X → D, φ ∈ P.Solutions ∧ evaluationVector d label φ = v i := by
    intro i
    exact hv i
  choose φ hφ hφeq using hex
  refine ⟨Module.finrank ℚ (Submodule.span ℚ S), φ, ?_, hφ, ?_, ?_⟩
  · calc
      Module.finrank ℚ (Submodule.span ℚ S) ≤
          Module.finrank ℚ (BoundedMonomial X d → ℚ) := Submodule.finrank_le _
      _ = Fintype.card (BoundedMonomial X d) := by simp
      _ = (Fintype.card X + d).choose d := card_boundedMonomial X d
  · simpa only [hφeq] using hlin
  · simpa only [hφeq] using hspan

end ImpDichotomy
