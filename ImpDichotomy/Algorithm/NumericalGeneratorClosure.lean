import ImpDichotomy.Algorithm.FiniteGeneratorClosure
import ImpDichotomy.Algorithm.FiniteNumericalCoordinates

/-! # Actual independent numerical evaluations after generator closure

Numerical pruning keeps original generated assignments and attains the
binomial cardinality bound. Binary execution of the whole closure loop is
not asserted here.
-/

namespace ImpDichotomy.Algorithm.FiniteGeneratorClosure

open Reconstruction LinearAlgebra
open scoped Classical

variable {D : Type} [Fintype D] {n q k : ℕ}

def numericalColumn (d : ℕ) (label : D → ℚ) (φ : Fin n → D) : Row (finiteMonomials n d).length :=
  fun i => (monomialQuery ((finiteMonomialIndex n d).symm i)).value (label ∘ φ)

theorem numericalColumn_eq (d : ℕ) (label : D → ℚ) (φ : Fin n → D) :
    numericalColumn d label φ=finiteMonomialEvaluation d label φ := by
  funext i
  exact monomialQuery_value _ label φ

theorem numerical_coordinates_column (d : ℕ) (label : D → ℚ) (φ : Fin n → D) :
    finiteNumericalCoordinatesEquiv n d (numericalColumn d label φ)=evaluationVector d label φ := by
  rw [numericalColumn_eq,coordinates_finiteMonomialEvaluation]

theorem numerical_selected_span_map (d : ℕ) (label : D → ℚ) (G : List (Fin n → D)) :
    (selectedEvaluationSpan (numericalColumn d label) G).map (finiteNumericalCoordinatesEquiv n d).toLinearMap=
      numericalSpan d label {φ | φ∈G} := by
  rw [selectedEvaluationSpan,rowSpan,Submodule.map_span,numericalSpan]
  apply congrArg (Submodule.span ℚ)
  ext v
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨φ,hφ,rfl⟩ := List.mem_map.mp hr
    exact ⟨φ,hφ,(numerical_coordinates_column d label φ).symm⟩
  · rintro ⟨φ,hφ,rfl⟩
    exact ⟨numericalColumn d label φ,List.mem_map.mpr ⟨φ,hφ,rfl⟩,numerical_coordinates_column d label φ⟩

def numericalBasis (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D)
    (label : D → ℚ) (G : List (Fin n → D)) : List (Fin n → D) :=
  evaluationPrune (numericalColumn d label) (basis enumeration d t G)

theorem numericalBasis_spec (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D)
    (label : D → ℚ) (G : List (Fin n → D)) :
    (∀ φ∈numericalBasis enumeration d t label G,φ∈Algebra.generated (coordinatewise t) {φ | φ∈G}) ∧
      LinearIndependent ℚ (fun i : Fin (numericalBasis enumeration d t label G).length =>
        evaluationVector d label ((numericalBasis enumeration d t label G).get i)) ∧
      (numericalBasis enumeration d t label G).length≤(n+d).choose d ∧
      numericalSpan d label {φ | φ∈numericalBasis enumeration d t label G}=
        numericalSpan d label (Algebra.generated (coordinatewise t) {φ | φ∈G}) := by
  obtain ⟨hgen,_,_,hspan⟩ := basis_spec enumeration d t G
  refine ⟨evaluationPrune_sound _ _ _ hgen,?_,?_,?_⟩
  · have h := evaluationPrune_independent (numericalColumn d label) (basis enumeration d t G)
    have h' := h.map' (finiteNumericalCoordinatesEquiv n d).toLinearMap
      (by exact LinearEquiv.ker (finiteNumericalCoordinatesEquiv n d))
    simpa only [Function.comp_def,LinearEquiv.coe_toLinearMap,numerical_coordinates_column] using h'
  · exact (evaluationPrune_length_le (numericalColumn d label) _).trans_eq (finiteMonomials_length n d)
  · have h := congrArg (Submodule.map (finiteNumericalCoordinatesEquiv n d).toLinearMap)
      (evaluationPrune_span (numericalColumn d label) (basis enumeration d t G))
    rw [numerical_selected_span_map,numerical_selected_span_map] at h
    exact h.trans (numericalSpan_eq_of_indicatorSpan_eq d label _ _ hspan)

end ImpDichotomy.Algorithm.FiniteGeneratorClosure
