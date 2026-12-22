import ImpDichotomy.Complexity.MachineNumericalGeneratorClosure

/-! # Literal encoded indicator-basis matrices from algebraic generators

In addition to actual spanning assignments and numerical vectors, this
program writes all rational indicator-basis entries in the checked finite
coordinate order. It has no oracle or runtime premise.
-/

namespace ImpDichotomy.Complexity.GeneratorBasisOutputMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {q k n : ℕ}

def indicatorVectors (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D)
    (input : List Unit × List (List D)) : List (List RationalCoefficient) :=
  GreedyBasisMachine.evaluateRows (GeneratorIndicatorMachine.feature enumeration)
    (FiniteGeneratorClosureMachine.basis enumeration d t input,IndicatorCoordinateMachine.coordinates enumeration d input.1)

noncomputable def indicatorVectorsComputableInPolyTime (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (FiniteGeneratorClosureMachine.encoding (D := D)) RowReductionMachine.encoding
      (indicatorVectors enumeration d t) := by
  have hp := FiniteGeneratorClosureMachine.computableInPolyTime enumeration d t
  have hc := MachineComposition.comp
    (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (GeneratorClosureMachine.pointsEncoding (D := D)))
    (IndicatorCoordinateMachine.computableInPolyTime enumeration d)
  have hm := GreedyBasisMachine.evaluateRowsComputableInPolyTime (GeneratorClosureMachine.pointEncoding (D := D))
    (GeneratorIndicatorMachine.coordinatesEncoding (D := D)) (GeneratorIndicatorMachine.feature enumeration)
    (GeneratorIndicatorMachine.computableInPolyTime enumeration)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hc) hm

theorem indicatorVectors_canonical (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    indicatorVectors enumeration d t (List.replicate n (),G.map List.ofFn)=
      ((FiniteGeneratorClosure.basis enumeration d t G).map (FiniteGeneratorClosure.column enumeration d)).map
        RationalRowMachine.canonicalRow := by
  rw [indicatorVectors,FiniteGeneratorClosureMachine.basis_canonical,IndicatorCoordinateMachine.coordinates_replicate]
  simp only [GreedyBasisMachine.evaluateRows,List.map_map,Function.comp_def,GeneratorIndicatorMachine.feature]
  apply List.map_congr_left
  intro φ _
  exact GeneratorIndicatorMachine.row_canonical enumeration φ

theorem indicatorVectors_spec (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    ∃ out : List (Fin n → D),
      indicatorVectors enumeration d t (List.replicate n (),G.map List.ofFn)=
        (out.map (FiniteGeneratorClosure.column enumeration d)).map RationalRowMachine.canonicalRow ∧
      (∀φ∈out,φ∈Algebra.generated (coordinatewise t) {φ | φ∈G}) ∧
      EvaluationIndependent (FiniteGeneratorClosure.column enumeration d) out ∧
      out.length≤Module.finrank ℚ (IndicatorSpace (Fin n) D d) ∧
      (rowSpan (out.map (FiniteGeneratorClosure.column enumeration d))).map
        (finiteIndicatorCoordinatesEquiv (n := n) enumeration d).toLinearMap=
          indicatorSpan d (Algebra.generated (coordinatewise t) {φ | φ∈G}) := by
  obtain ⟨hgen,hind,hlen,hspan⟩ := FiniteGeneratorClosure.basis_spec enumeration d t G
  refine ⟨FiniteGeneratorClosure.basis enumeration d t G,indicatorVectors_canonical enumeration d t G,hgen,hind,hlen,?_⟩
  exact (FiniteGeneratorClosure.selected_span_map enumeration d _).trans hspan

theorem numericalVectors_spec (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ) (G : List (Fin n → D)) :
    ∃ out : List (Fin n → D),
      NumericalGeneratorClosureMachine.vectors enumeration d t label (List.replicate n (),G.map List.ofFn)=
        (out.map (FiniteGeneratorClosure.numericalColumn d label)).map RationalRowMachine.canonicalRow ∧
      (∀φ∈out,φ∈Algebra.generated (coordinatewise t) {φ | φ∈G}) ∧
      LinearIndependent ℚ (fun i : Fin out.length => evaluationVector d label (out.get i)) ∧
      out.length≤(n+d).choose d ∧
      (rowSpan (out.map (FiniteGeneratorClosure.numericalColumn d label))).map
        (finiteNumericalCoordinatesEquiv n d).toLinearMap=
          numericalSpan d label (Algebra.generated (coordinatewise t) {φ | φ∈G}) := by
  obtain ⟨hgen,hind,hlen,hspan⟩ := FiniteGeneratorClosure.numericalBasis_spec enumeration d t label G
  refine ⟨FiniteGeneratorClosure.numericalBasis enumeration d t label G,
    NumericalGeneratorClosureMachine.vectors_canonical enumeration d t label G,hgen,hind,hlen,?_⟩
  exact (FiniteGeneratorClosure.numerical_selected_span_map d label _).trans hspan

end ImpDichotomy.Complexity.GeneratorBasisOutputMachine
