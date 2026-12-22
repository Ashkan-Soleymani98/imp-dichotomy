import ImpDichotomy.Algebra.MaltsevGeneration
import ImpDichotomy.Reconstruction.PolynomialCoordinates

/-! # The numerical closure step is necessary even for Boolean minority -/

namespace ImpDichotomy.Examples.MaltsevClosure

open Algebra Reconstruction
open scoped Classical

def minority (a : Fin 3 → Bool) : Bool := Bool.xor (Bool.xor (a 0) (a 1)) (a 2)
def generators : Finset (Fin 2 → Bool) := {![false,false],![true,false],![false,true]}
def missing : Fin 2 → Bool := ![true,true]
def label (b : Bool) : ℚ := if b then 1 else 0
noncomputable def query : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0*MvPolynomial.X 1

theorem minority_isMaltsev : IsMaltsev minority := by
  constructor <;> intro a b <;> cases a <;> cases b <;> rfl

theorem missing_generated : missing∈generated (coordinatewise minority) (↑generators : Set (Fin 2 → Bool)) := by
  have h := isSubuniverse_generated (coordinatewise minority) (↑generators : Set (Fin 2 → Bool))
    ![![false,false],![true,false],![false,true]] (by
      intro i
      apply subset_generated
      fin_cases i <;> decide)
  have heq : coordinatewise minority ![![false,false],![true,false],![false,true]]=missing := by
    funext i
    fin_cases i <;> rfl
  exact heq ▸ h

theorem generates_square : generated (coordinatewise minority) (↑generators : Set (Fin 2 → Bool))=Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro φ
  have hc : φ∈generators ∨ φ=missing := by revert φ; decide
  rcases hc with h | rfl
  · exact subset_generated _ _ h
  · exact missing_generated

theorem query_degree : query.totalDegree≤2 := (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem query_generators_zero (φ : Fin 2 → Bool) (hφ : φ∈generators) :
    MvPolynomial.eval (label ∘ φ) query=0 := by
  simp only [generators,Finset.mem_insert,Finset.mem_singleton] at hφ
  rcases hφ with rfl | rfl | rfl <;> norm_num [query,label,Function.comp_def]

theorem query_missing : MvPolynomial.eval (label ∘ missing) query=1 := by
  norm_num [query,label,missing,Function.comp_def]

theorem missing_not_in_generator_span :
    evaluationVector 2 label missing∉numericalSpan 2 label (↑generators : Set (Fin 2 → Bool)) := by
  intro hmem
  have hker := numericalSpan_le_polynomial_ker 2 query query_degree label
    (↑generators : Set (Fin 2 → Bool)) query_generators_zero
  have h : polynomialFunctional 2 query query_degree (evaluationVector 2 label missing)=0 := hker hmem
  rw [polynomialFunctional_evaluation,query_missing] at h
  norm_num at h

theorem closure_adds_numerical_evaluations :
    numericalSpan 2 label (↑generators : Set (Fin 2 → Bool))≠
      numericalSpan 2 label (generated (coordinatewise minority) (↑generators : Set (Fin 2 → Bool))) := by
  intro h
  apply missing_not_in_generator_span
  rw [h]
  exact Submodule.subset_span ⟨missing,missing_generated,rfl⟩

end ImpDichotomy.Examples.MaltsevClosure
