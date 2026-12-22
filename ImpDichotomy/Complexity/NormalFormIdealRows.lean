import ImpDichotomy.Complexity.SpanConditionGroebnerOutputs

/-! # Exact ideal-space rows supplied to the normal-form algorithm

The actual solution-basis program supplies the full degree truncation of the
ideal, rather than just the minimal leading generators of its Gröbner basis.
This is the row space needed for simultaneous reduction at every pivot.
-/

namespace ImpDichotomy.Complexity.SpanConditionGroebnerOutputs

open Turing Computability MachineComposition Algorithm LinearAlgebra Reconstruction

variable {D : Type} [Fintype D] {d : ℕ}

theorem sourceInput_spec (Γ : Language D) (label : D → ℚ) (points : Bits → List (List D))
    (hspec : SpanConditionSolutionBasis.PointBasisSpec Γ label d points) (q : Input Γ d) :
    ∃ rows : List (Row (finiteMonomials q.declarations.length d).length),
      sourceInput label d points ((BinaryInput.inputCodec Γ d).encode q) =
        (List.replicate q.declarations.length (), rows.map RationalRowMachine.canonicalRow) ∧
      (rowSpan rows).map (coefficientPolynomialMap q.declarations.length d) =
        Groebner.truncatedIdealSpace (q.instance.vanishingIdeal label) d := by
  obtain ⟨selected,hpoints,_,_,hspan,_⟩ := hspec q
  let rows := selected.map (finiteMonomialEvaluation d label)
  let bs := kernelBasis rows
  have hbs : PointBasisOutputMachine.idealRows label d points ((BinaryInput.inputCodec Γ d).encode q) =
      RowInsertionMachine.canonicalBasis bs := by
    rw [PointBasisOutputMachine.idealRows,PointBasisOutputMachine.kernelInput,PointBasisOutputMachine.declarations_encode,
      TaylorNumericalBasisMachine.monomialUnits_replicate,PointBasisOutputMachine.rawVectors_encode label points q selected hpoints,
      KernelBasisMachine.basis_canonical]
  refine ⟨pivotRows bs,?_,?_⟩
  · rw [sourceInput,PointBasisOutputMachine.declarations_encode,hbs]
    simp only [RowInsertionMachine.canonicalBasis,RowInsertionMachine.canonicalPivot,
      pivotRows,List.map_map,Function.comp_def]
  · have hspace : pivotSpan bs = (rowDotForm (finiteMonomials q.declarations.length d).length).orthogonal
        ((numericalSpan d label q.instance.Solutions).comap
          (finiteNumericalCoordinatesEquiv q.declarations.length d).toLinearMap) := by
      rw [kernelBasis_span]
      change (rowDotForm _).orthogonal (rowSpan rows) = _
      rw [PointBasisOutputMachine.flatSpace_of_pointSpec label q selected hspan]
    change (pivotSpan bs).map _ = _
    rw [hspace]
    apply Submodule.ext
    intro f
    rw [mem_coefficientPolynomialMap_ideal_iff]
    change (f.totalDegree ≤ d ∧ ∀ φ ∈ q.instance.Solutions, evaluate label φ f = 0) ↔
      f ∈ q.instance.vanishingIdeal label ∧ f.totalDegree ≤ d
    rw [mem_vanishingIdeal]
    exact and_comm

end ImpDichotomy.Complexity.SpanConditionGroebnerOutputs
