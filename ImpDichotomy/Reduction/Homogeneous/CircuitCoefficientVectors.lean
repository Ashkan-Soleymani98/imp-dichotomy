import ImpDichotomy.Reduction.Homogeneous.CircuitPolynomials
import ImpDichotomy.Algorithm.FinitePolynomialCoordinates

/-!
# Exact finite coefficient vectors for shared homogeneous circuit queries

The constant scale input is the unit vector at exponent0. Each displayed
monomial input is the unit vector at the sum of its scoped positive
exponents. The finite catalogue is the project's actual explicit bounded
monomial list. Linear decoding commutes with every actual shared gate,
so every intermediate vector and the final vector decode to the literal
circuit polynomial. Duplicate monomial inputs share coordinates exactly;
the empty-variable and degree0 constant coordinate is retained.
-/

namespace ImpDichotomy.Reduction.Homogeneous

open Algorithm LinearAlgebra
open scoped BigOperators
noncomputable section

namespace MonomialInput

def exponents {n d : ℕ} (m : MonomialInput (Fin n) d) : Fin n →₀ ℕ :=
  ∑ i : Fin m.shape.arity,Finsupp.single (m.scope i) (m.shape.exponent i)

theorem polynomial_eq_monomial {n d : ℕ} (m : MonomialInput (Fin n) d) :
    m.polynomial=MvPolynomial.monomial m.exponents (1 : ℚ) := by
  rw [polynomial,exponents,MvPolynomial.monomial_sum_one]
  apply Finset.prod_congr rfl
  intro i _
  exact MvPolynomial.X_pow_eq_monomial

theorem exponents_degree {n d : ℕ} (m : MonomialInput (Fin n) d) :
    m.exponents.sum (fun _ k => k)≤d := by
  have h := m.degree_le
  rw [m.polynomial_eq_monomial,MvPolynomial.totalDegree_monomial _ (by norm_num : (1 : ℚ)≠0)] at h
  exact h

def boundedExponent {n d : ℕ} (m : MonomialInput (Fin n) d) : BoundedMonomial (Fin n) d :=
  ⟨m.exponents,m.exponents_degree⟩

end MonomialInput

namespace CoefficientVectors

abbrev Vector (n d : ℕ) := Row (finiteMonomials n d).length

def unit {n d : ℕ} (α : BoundedMonomial (Fin n) d) : Vector n d :=
  fun j => if j=finiteMonomialIndex n d α then 1 else 0

def constantIndex (n d : ℕ) : BoundedMonomial (Fin n) d := ⟨0,by simp⟩

theorem decode_unit {n d : ℕ} (α : BoundedMonomial (Fin n) d) :
    coefficientPolynomialMap n d (unit α)=MvPolynomial.monomial α.val (1 : ℚ) := by
  simp only [coefficientPolynomialMap,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  rw [Finset.sum_eq_single (finiteMonomialIndex n d α)]
  · simp only [unit,if_true,Equiv.symm_apply_apply]
  · intro j _ hj
    simp only [unit,if_neg hj,map_zero]
  · simp

theorem unit_zero_or_one {n d : ℕ} (α : BoundedMonomial (Fin n) d)
    (j : Fin (finiteMonomials n d).length) : unit α j=0 ∨ unit α j=1 := by
  unfold unit
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem decode_constant (n d : ℕ) : coefficientPolynomialMap n d (unit (constantIndex n d))=1 := by
  rw [decode_unit]
  simp only [constantIndex,MvPolynomial.monomial_zero',MvPolynomial.C_1]

theorem decode_monomial {n d : ℕ} (m : MonomialInput (Fin n) d) :
    coefficientPolynomialMap n d (unit m.boundedExponent)=m.polynomial := by
  rw [decode_unit,m.polynomial_eq_monomial]
  rfl

end CoefficientVectors

namespace CircuitQuery

def inputCoefficientVectors {n d : ℕ} (Q : CircuitQuery (Fin n) d) :
    Unit ⊕ Fin Q.monomialCount → CoefficientVectors.Vector n d :=
  Sum.elim (fun _ => CoefficientVectors.unit (CoefficientVectors.constantIndex n d))
    (fun i => CoefficientVectors.unit (Q.monomials i).boundedExponent)

def runCoefficientVectors {n d : ℕ} (Q : CircuitQuery (Fin n) d) :
    Fin Q.gateCount → CoefficientVectors.Vector n d := Q.circuit.run Q.inputCoefficientVectors

def outputCoefficientVector {n d : ℕ} (Q : CircuitQuery (Fin n) d) :
    CoefficientVectors.Vector n d := Q.circuit.output Q.outputRef Q.inputCoefficientVectors

theorem decode_inputCoefficientVectors {n d : ℕ} (Q : CircuitQuery (Fin n) d)
    (i : Unit ⊕ Fin Q.monomialCount) :
    coefficientPolynomialMap n d (Q.inputCoefficientVectors i)=Q.inputPolynomial i := by
  cases i with
  | inl u => exact CoefficientVectors.decode_constant n d
  | inr i => exact CoefficientVectors.decode_monomial (Q.monomials i)

theorem inputCoefficientVectors_zero_or_one {n d : ℕ} (Q : CircuitQuery (Fin n) d)
    (i : Unit ⊕ Fin Q.monomialCount) (j : Fin (finiteMonomials n d).length) :
    Q.inputCoefficientVectors i j=0 ∨ Q.inputCoefficientVectors i j=1 := by
  cases i with
  | inl u => exact CoefficientVectors.unit_zero_or_one _ j
  | inr i => exact CoefficientVectors.unit_zero_or_one _ j

theorem decode_runCoefficientVectors {n d : ℕ} (Q : CircuitQuery (Fin n) d) (i : Fin Q.gateCount) :
    coefficientPolynomialMap n d (Q.runCoefficientVectors i)=Q.circuit.run Q.inputPolynomial i := by
  have h := Q.circuit.run_map (coefficientPolynomialMap n d)
    (fun a b => map_add _ a b) (fun c a => map_smul _ c a) Q.inputCoefficientVectors
  have hin : (coefficientPolynomialMap n d) ∘ Q.inputCoefficientVectors=Q.inputPolynomial :=
    funext (Q.decode_inputCoefficientVectors)
  rw [hin] at h
  exact congrFun h i

theorem decode_outputCoefficientVector {n d : ℕ} (Q : CircuitQuery (Fin n) d) :
    coefficientPolynomialMap n d Q.outputCoefficientVector=Q.polynomial := by
  have h := Q.circuit.output_map Q.outputRef (coefficientPolynomialMap n d)
    (fun a b => map_add _ a b) (fun c a => map_smul _ c a) Q.inputCoefficientVectors
  have hin : (coefficientPolynomialMap n d) ∘ Q.inputCoefficientVectors=Q.inputPolynomial :=
    funext (Q.decode_inputCoefficientVectors)
  rw [hin] at h
  exact h

theorem outputCoefficientVector_coeff {n d : ℕ} (Q : CircuitQuery (Fin n) d)
    (α : BoundedMonomial (Fin n) d) :
    Q.outputCoefficientVector (finiteMonomialIndex n d α)=Q.polynomial.coeff α.val := by
  exact (coefficientPolynomialMap_coeff Q.outputCoefficientVector α).symm.trans
    (congrArg (fun f : MvPolynomial (Fin n) ℚ => f.coeff α.val) Q.decode_outputCoefficientVector)

theorem runCoefficientVectors_degree {n d : ℕ} (Q : CircuitQuery (Fin n) d) (i : Fin Q.gateCount) :
    (coefficientPolynomialMap n d (Q.runCoefficientVectors i)).totalDegree≤d :=
  coefficientPolynomialMap_degree _

theorem outputCoefficientVector_degree {n d : ℕ} (Q : CircuitQuery (Fin n) d) :
    (coefficientPolynomialMap n d Q.outputCoefficientVector).totalDegree≤d :=
  coefficientPolynomialMap_degree _

theorem coefficientQuery_output_polynomial {n d : ℕ} (Q : CircuitQuery (Fin n) d) :
    (coefficientQuery Q.outputCoefficientVector).toMvPolynomial=Q.polynomial := by
  rw [←coefficientPolynomialMap_eq_query,decode_outputCoefficientVector]

theorem outputCoefficientVector_unique {n d : ℕ} (Q : CircuitQuery (Fin n) d)
    (row : CoefficientVectors.Vector n d) (hrow : coefficientPolynomialMap n d row=Q.polynomial) :
    row=Q.outputCoefficientVector :=
  coefficientPolynomialMap_injective (hrow.trans Q.decode_outputCoefficientVector.symm)

end CircuitQuery
end
end ImpDichotomy.Reduction.Homogeneous
