import ImpDichotomy.Complexity.MachineTaylorNumericalBasis
import ImpDichotomy.Complexity.MachineCoefficientPolynomial
import ImpDichotomy.Algorithm.FinitePolynomialCoordinates

/-! # Actual sparse-polynomial basis output for the bounded-degree ideal

This produces a list of sparse polynomials, not merely a Boolean membership
answer. Every coefficient and factor index has the checked binary encoding.
The output is linearly independent and spans precisely the vanishing
polynomials of degree at most d, relative only to the genuine pinned solver.
-/

namespace ImpDichotomy.Complexity.TaylorIdealPolynomialMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D Q : Type} [Fintype D] {k n d : ℕ}

def polynomialEncoding : FinEncoding (List SparseQueryMachine.TermData) := SparseQueryMachine.termsEncoding
def outputEncoding : FinEncoding (List (List SparseQueryMachine.TermData)) := FoldMachine.listEncoding polynomialEncoding

def polynomial (d : ℕ) (pair : RowInsertionMachine.PivotData × List Unit) : List SparseQueryMachine.TermData :=
  CoefficientPolynomialMachine.terms d (pair.2, pair.1.2)

noncomputable def polynomialComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding RowInsertionMachine.pivotEncoding UnitVectorMachine.columnsEncoding)
      polynomialEncoding (polynomial d) := by
  have hb := productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding UnitVectorMachine.columnsEncoding
  have hd := productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding UnitVectorMachine.columnsEncoding
  have hv := MachineComposition.comp hb (productSecondTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hv)
    (CoefficientPolynomialMachine.computableInPolyTime d)

noncomputable def polynomials (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (solver : List (ℕ × D) × Q → Bool) (pair : List Unit × Q) : List (List SparseQueryMachine.TermData) :=
  (TaylorNumericalBasisMachine.idealBasis domain label d solver pair).map
    (fun b => polynomial d (b, pair.1))

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (eq : FinEncoding Q) (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding eq) outputEncoding
      (polynomials domain label d solver) := by
  have hb := TaylorNumericalBasisMachine.idealComputableInPolyTime domain label d eq solver hsolver
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eq
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hd)
    (encodedListMapWithContextComputableInPolyTime RowInsertionMachine.pivotEncoding polynomialEncoding
      UnitVectorMachine.columnsEncoding (polynomial d) (polynomialComputableInPolyTime d))

def erasePolynomial (f : SparsePolynomial (Fin n) d) : List SparseQueryMachine.TermData :=
  f.terms.map IndexedPolynomialMachine.prepareTerm

omit [Fintype D] in
theorem polynomials_of_basis (domain : D ≃ Fin k) (label : D → ℚ)
    (solver : List (ℕ × D) × Q → Bool) (context : Q)
    (bs : List (PivotRow (finiteMonomials n d).length))
    (hb : TaylorNumericalBasisMachine.idealBasis domain label d solver (List.replicate n (), context) =
      RowInsertionMachine.canonicalBasis bs) :
    polynomials domain label d solver (List.replicate n (), context) =
      bs.map (fun b => erasePolynomial (coefficientQuery b.row)) := by
  unfold polynomials
  rw [hb]
  simp only [RowInsertionMachine.canonicalBasis, RowInsertionMachine.canonicalPivot, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro b _
  exact CoefficientPolynomialMachine.terms_canonical b.row

theorem basis_spec [DecidableEq D] {Γ : Language D} (domain : D ≃ Fin k)
    (hΓ : HasTaylor Γ) (label : D → ℚ) (P : Instance Γ (Fin n))
    (solver : List (ℕ × D) × Q → Bool) (oracle : List (Fin n × D) → Bool) (context : Q)
    (horacle : ∀ pins, oracle pins = true ↔ Reduction.PinListSatisfiable P pins)
    (hmatch : ∀ pins, solver (pins.map (fun p => (p.1.val, p.2)), context) = oracle pins) :
    ∃ bs : List (PivotRow (finiteMonomials n d).length),
      polynomials domain label d solver (List.replicate n (), context) =
        bs.map (fun b => erasePolynomial (coefficientQuery b.row)) ∧
      LinearIndependent ℚ (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial) ∧
      (∀ f : MvPolynomial (Fin n) ℚ,
        f ∈ Submodule.span ℚ (Set.range (fun i : Fin bs.length => (coefficientQuery (bs.get i).row).toMvPolynomial)) ↔
          f.totalDegree ≤ d ∧ f ∈ P.vanishingIdeal label) ∧
      bs.length ≤ (n+d).choose d := by
  obtain ⟨bs, hb, hechelon, hspan, hlen⟩ := TaylorNumericalBasisMachine.idealBasis_spec
    domain hΓ label P solver oracle context horacle hmatch
  refine ⟨bs, polynomials_of_basis domain label solver context bs hb,
    polynomialBasis_linearIndependent bs hechelon, ?_, hlen⟩
  intro f
  rw [polynomialBasis_span_iff label P.Solutions bs hspan f, mem_vanishingIdeal]

end ImpDichotomy.Complexity.TaylorIdealPolynomialMachine
