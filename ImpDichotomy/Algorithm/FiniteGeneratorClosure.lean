import ImpDichotomy.Algorithm.GeneratorClosure
import ImpDichotomy.Algorithm.FiniteIndicatorIndices

/-! # Actual finite indicator coordinates for Proposition A.1

The retained points and rank loop are executable. The multilinear extension
is derived from the already proved indicator extension. This file proves
mathematical correctness and the operation-input count; binary execution of
the complete closure program is a separate obligation.
-/

namespace ImpDichotomy.Algorithm.FiniteGeneratorClosure

open Reconstruction LinearAlgebra
open scoped Classical

variable {D : Type} [Fintype D] {n q k : ℕ}

def nativeIndicator (enumeration : D ≃ Fin q) (d : ℕ) (φ : Fin n → D) :
    IndicatorSpace (Fin n) D d := by
  letI : DecidableEq D := indexedDomainDecidableEq enumeration
  exact fun S a => if a=(fun x => φ x.val) then 1 else 0

theorem nativeIndicator_eq (enumeration : D ≃ Fin q) (d : ℕ) (φ : Fin n → D) :
    nativeIndicator enumeration d φ=indicator d φ := by
  funext S a
  by_cases h : a=(fun x => φ x.val)
  · simp only [nativeIndicator,indicator,Pi.single_apply,if_pos h]
  · simp only [nativeIndicator,indicator,Pi.single_apply,if_neg h]

def column (enumeration : D ≃ Fin q) (d : ℕ) (φ : Fin n → D) :
    Row (finiteIndicatorCoordinates (n := n) enumeration d).length :=
  (finiteIndicatorCoordinatesEquiv enumeration d).symm (nativeIndicator enumeration d φ)

theorem column_eq (enumeration : D ≃ Fin q) (d : ℕ) (φ : Fin n → D) :
    column enumeration d φ=(finiteIndicatorCoordinatesEquiv enumeration d).symm (indicator d φ) := by
  rw [column,nativeIndicator_eq]

theorem coordinates_column (enumeration : D ≃ Fin q) (d : ℕ) (φ : Fin n → D) :
    finiteIndicatorCoordinatesEquiv enumeration d (column enumeration d φ)=indicator d φ := by
  rw [column_eq,LinearEquiv.apply_symm_apply]

noncomputable def extension (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) :
    MultilinearMap ℚ (fun _ : Fin k => Row (finiteIndicatorCoordinates (n := n) enumeration d).length)
      (Row (finiteIndicatorCoordinates (n := n) enumeration d).length) :=
  (finiteIndicatorCoordinatesEquiv enumeration d).symm.toLinearMap.compMultilinearMap
    ((blockwiseExtension d t).compLinearMap (fun _ => (finiteIndicatorCoordinatesEquiv enumeration d).toLinearMap))

theorem extension_column (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D)
    (a : Fin k → Fin n → D) :
    extension enumeration d t (fun i => column enumeration d (a i))=
      column enumeration d (coordinatewise t a) := by
  simp only [extension,LinearMap.compMultilinearMap_apply,MultilinearMap.compLinearMap_apply,
    LinearEquiv.coe_toLinearMap,column_eq,LinearEquiv.apply_symm_apply,blockwiseExtension_indicator]

def basis (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    List (Fin n → D) :=
  GeneratorClosure.run (column enumeration d) (coordinatewise t) G
    ((finiteIndicatorCoordinates (n := n) enumeration d).length+1)

theorem selected_span_map (enumeration : D ≃ Fin q) (d : ℕ) (G : List (Fin n → D)) :
    (selectedEvaluationSpan (column enumeration d) G).map (finiteIndicatorCoordinatesEquiv enumeration d).toLinearMap=
      indicatorSpan d {φ | φ∈G} := by
  rw [selectedEvaluationSpan,rowSpan,Submodule.map_span,indicatorSpan]
  apply congrArg (Submodule.span ℚ)
  ext v
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨φ,hφ,rfl⟩ := List.mem_map.mp hr
    exact ⟨φ,hφ,(coordinates_column enumeration d φ).symm⟩
  · rintro ⟨φ,hφ,rfl⟩
    exact ⟨column enumeration d φ,List.mem_map.mpr ⟨φ,hφ,rfl⟩,coordinates_column enumeration d φ⟩

theorem solution_space_map (enumeration : D ≃ Fin q) (d : ℕ) (R : Set (Fin n → D)) :
    (solutionEvaluationSpace (column enumeration d) R).map (finiteIndicatorCoordinatesEquiv enumeration d).toLinearMap=
      indicatorSpan d R := by
  rw [solutionEvaluationSpace,Submodule.map_span,Set.image_image,indicatorSpan]
  apply congrArg (Submodule.span ℚ)
  apply congrArg (fun f : (Fin n → D) → IndicatorSpace (Fin n) D d => f '' R)
  funext φ
  exact coordinates_column enumeration d φ

theorem column_count_eq_dimension (enumeration : D ≃ Fin q) (d : ℕ) :
    (finiteIndicatorCoordinates (n := n) enumeration d).length=
      Module.finrank ℚ (IndicatorSpace (Fin n) D d) := by
  have h := Module.finrank_eq_card_basis
    ((Pi.basisFun ℚ (Fin (finiteIndicatorCoordinates (n := n) enumeration d).length)).map
      (finiteIndicatorCoordinatesEquiv enumeration d))
  simpa only [Fintype.card_fin] using h.symm

theorem basis_spec (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    (∀ φ∈basis enumeration d t G,φ∈Algebra.generated (coordinatewise t) {φ | φ∈G}) ∧
      EvaluationIndependent (column enumeration d) (basis enumeration d t G) ∧
      (basis enumeration d t G).length≤Module.finrank ℚ (IndicatorSpace (Fin n) D d) ∧
      indicatorSpan d {φ | φ∈basis enumeration d t G}=
        indicatorSpan d (Algebra.generated (coordinatewise t) {φ | φ∈G}) := by
  obtain ⟨hgen,hind,hcard,hspan⟩ := GeneratorClosure.closure_basis (column enumeration d) (coordinatewise t)
    (extension enumeration d t) (extension_column enumeration d t) G
  refine ⟨hgen,hind,?_,?_⟩
  · exact hcard.trans_eq (column_count_eq_dimension enumeration d)
  · have h := congrArg (Submodule.map (finiteIndicatorCoordinatesEquiv enumeration d).toLinearMap) hspan
    rw [selected_span_map,solution_space_map] at h
    exact h

theorem examinedInputs_le (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (G : List (Fin n → D)) :
    GeneratorClosure.examinedInputs (column enumeration d) (coordinatewise t) G
      ((finiteIndicatorCoordinates (n := n) enumeration d).length+1)≤
      ((finiteIndicatorCoordinates (n := n) enumeration d).length+1)*
        (finiteIndicatorCoordinates (n := n) enumeration d).length^k :=
  GeneratorClosure.examinedInputs_le _ _ _ _

end ImpDichotomy.Algorithm.FiniteGeneratorClosure
