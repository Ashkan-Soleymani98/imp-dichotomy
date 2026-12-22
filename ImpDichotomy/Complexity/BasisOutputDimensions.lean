import ImpDichotomy.Complexity.PaperBasisOutputs

/-! # Exact dimension of the actual solution and evaluation basis outputs

The public basis specifications imply the equality in Proposition 4.3,
in addition to the binomial upper bound. Actual selected solutions are
distinct because their evaluation vectors are linearly independent.
-/

namespace ImpDichotomy.Complexity.PaperBasisOutputs

open Algorithm Reconstruction

variable {D : Type} {d : ℕ}

theorem solution_output_length_eq_finrank {Γ : Language D} {label : D→ℚ}
    {program : Bits→List (List D)}
    (hspec : SpanConditionSolutionBasis.PointBasisSpec Γ label d program) (q : Input Γ d) :
    (program ((BinaryInput.inputCodec Γ d).encode q)).length=
      Module.finrank ℚ (numericalSpan d label q.instance.Solutions) := by
  obtain ⟨selected,houtput,_,hind,hspan,_⟩ := hspec q
  rw [houtput,List.length_map]
  have h := finrank_span_eq_card hind
  rw [hspan,Fintype.card_fin] at h
  exact h.symm

theorem evaluation_output_length_eq_finrank {Γ : Language D} {label : D→ℚ}
    {program : Bits→List (List RationalCoefficient)}
    (hspec : SpanConditionBasisOutputs.EvaluationBasisSpec Γ label d program) (q : Input Γ d) :
    (program ((BinaryInput.inputCodec Γ d).encode q)).length=
      Module.finrank ℚ (numericalSpan d label q.instance.Solutions) := by
  obtain ⟨selected,houtput,_,hind,hspan,_⟩ := hspec q
  rw [houtput,List.length_map,List.length_map]
  have h := finrank_span_eq_card hind
  rw [hspan,Fintype.card_fin] at h
  exact h.symm

theorem selected_solutions_nodup {n : ℕ} (label : D→ℚ) (selected : List (Fin n→D))
    (hind : LinearIndependent ℚ (fun i : Fin selected.length=>evaluationVector d label (selected.get i))) :
    selected.Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  exact hind.injective (congrArg (evaluationVector d label) hij)

end ImpDichotomy.Complexity.PaperBasisOutputs
