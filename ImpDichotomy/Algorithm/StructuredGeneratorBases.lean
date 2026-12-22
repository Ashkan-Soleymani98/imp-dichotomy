import ImpDichotomy.Algorithm.NumericalGeneratorClosure
import ImpDichotomy.Algebra.MaltsevGeneration
import ImpDichotomy.Algebra.NearUnanimityGeneration

/-! # Actual numerical basis outputs from the supplementary representations

Given the stated actual generator/fork/projection witnesses, the executable
closure and pruning loop returns independent original points with the
binomial bound. This is correctness of the output algorithm; binary sampling
and the complete closure-loop runtime remain separate obligations.
-/

namespace ImpDichotomy.Algorithm.FiniteGeneratorClosure

open Algebra Reconstruction
open scoped Classical

variable {D : Type} [Fintype D] {n q k : ℕ}

def NumericalBasisOutput (d : ℕ) (label : D → ℚ) (R : Set (Fin n → D))
    (B : List (Fin n → D)) : Prop :=
  (∀ φ∈B,φ∈R) ∧
    LinearIndependent ℚ (fun i : Fin B.length => evaluationVector d label (B.get i)) ∧
    B.length≤(n+d).choose d ∧ numericalSpan d label {φ | φ∈B}=numericalSpan d label R

theorem numericalBasis_spec_of_span (enumeration : D ≃ Fin q) (d : ℕ)
    (t : (Fin k → D) → D) (label : D → ℚ) (R : Set (Fin n → D)) (G : List (Fin n → D))
    (hcontained : generated (coordinatewise t) {φ | φ∈G}⊆R)
    (hspan : indicatorSpan d (generated (coordinatewise t) {φ | φ∈G})=indicatorSpan d R) :
    NumericalBasisOutput d label R (numericalBasis enumeration d t label G) := by
  obtain ⟨hgen,hind,hcard,hbasis⟩ := numericalBasis_spec enumeration d t label G
  exact ⟨fun φ hφ => hcontained (hgen φ hφ),hind,hcard,
    hbasis.trans (numericalSpan_eq_of_indicatorSpan_eq d label _ _ hspan)⟩

theorem numericalBasis_spec_of_generating (enumeration : D ≃ Fin q) (d : ℕ)
    (t : (Fin k → D) → D) (label : D → ℚ) (R : Set (Fin n → D)) (G : List (Fin n → D))
    (hgen : generated (coordinatewise t) {φ | φ∈G}=R) :
    NumericalBasisOutput d label R (numericalBasis enumeration d t label G) :=
  numericalBasis_spec_of_span enumeration d t label R G hgen.le (congrArg (indicatorSpan d) hgen)

theorem maltsev_numerical_basis (enumeration : D ≃ Fin q) (d : ℕ) (hn : 0<n)
    (m : (Fin 3 → D) → D) (hm : IsMaltsev m) (label : D → ℚ)
    (R : Set (Fin n → D)) (G : List (Fin n → D))
    (hR : IsSubuniverse (coordinatewise m) R) (hG : {φ | φ∈G}⊆R) (hne : R.Nonempty)
    (hforks : CoversPrefixForks R {φ | φ∈G}) :
    NumericalBasisOutput d label R (numericalBasis enumeration d m label G) :=
  numericalBasis_spec_of_generating enumeration d m label R G
    (generated_eq_of_prefix_forks hn m hm R {φ | φ∈G} hR hG hne hforks)

theorem nearUnanimity_numerical_basis (enumeration : D ≃ Fin q) (d : ℕ)
    (u : (Fin k → D) → D) (hu : IsNearUnanimity u) (hk : 0<k) (label : D → ℚ)
    (R : Set (Fin n → D)) (G : List (Fin n → D))
    (hR : IsSubuniverse (coordinatewise u) R) (hG : {φ | φ∈G}⊆R)
    (hcover : Semilattice.CoversProjections (k-1) R {φ | φ∈G}) :
    NumericalBasisOutput d label R (numericalBasis enumeration d u label G) :=
  numericalBasis_spec_of_generating enumeration d u label R G
    (generated_eq_of_nearUnanimity_projections u hu hk R {φ | φ∈G} hR hG hcover)

theorem semilattice_numerical_basis [SemilatticeInf D] (enumeration : D ≃ Fin q) (d : ℕ)
    (label : D → ℚ) (R : Set (Fin n → D)) (G : List (Fin n → D))
    (hR : ∀ φ∈R,∀ ψ∈R,φ⊓ψ∈R) (hG : {φ | φ∈G}⊆R)
    (hcover : Semilattice.CoversProjections (d+1) R {φ | φ∈G}) :
    NumericalBasisOutput d label R
      (numericalBasis enumeration d (fun a : Fin 2 → D => a 0⊓a 1) label G) :=
  numericalBasis_spec_of_span enumeration d (fun a : Fin 2 → D => a 0⊓a 1) label R G
    (Semilattice.meetGenerated_subset R {φ | φ∈G} hG hR)
    (Semilattice.indicatorSpan_meetGenerated_eq d R {φ | φ∈G} hG hR hcover)

end ImpDichotomy.Algorithm.FiniteGeneratorClosure
