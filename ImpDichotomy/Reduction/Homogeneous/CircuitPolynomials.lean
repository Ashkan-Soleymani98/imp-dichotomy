import ImpDichotomy.Reduction.Homogeneous.CircuitSemantics

/-! # The bounded-degree polynomial decoded from an actual acyclic circuit -/

namespace ImpDichotomy.Reduction.Homogeneous

open scoped BigOperators
noncomputable section

structure MonomialInput (X : Type) (d : ℕ) where
  shape : MonomialShape d
  scope : Fin shape.arity → X
  distinct : Function.Injective scope

namespace MonomialInput

def polynomial {X : Type} {d : ℕ} (m : MonomialInput X d) : MvPolynomial X ℚ :=
  ∏ i,MvPolynomial.X (m.scope i)^m.shape.exponent i

theorem eval_polynomial {X : Type} {d : ℕ} (m : MonomialInput X d) (a : X → ℚ) :
    MvPolynomial.eval a m.polynomial=m.shape.value (a ∘ m.scope) := by
  classical
  simp [polynomial,MonomialShape.value,Function.comp_def]

theorem degree_le {X : Type} {d : ℕ} (m : MonomialInput X d) :
    m.polynomial.totalDegree≤d := by
  classical
  apply le_trans (MvPolynomial.totalDegree_finset_prod _ _)
  apply le_trans _ m.shape.total_le
  apply Finset.sum_le_sum
  intro i hi
  exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)

end MonomialInput

namespace Circuit

theorem output_eval {X I : Type} {n : ℕ} (C : Circuit I n)
    (ref : I ⊕ Fin n) (input : I → MvPolynomial X ℚ) (a : X → ℚ) :
    MvPolynomial.eval a (C.output ref input)=
      C.output ref (fun i => MvPolynomial.eval a (input i)) := by
  apply C.output_map
  · intro p q
    exact map_add (MvPolynomial.eval a) p q
  · intro c p
    exact MvPolynomial.smul_eval a p c

theorem run_degree_le {X I : Type} {n d : ℕ} (C : Circuit I n)
    (input : I → MvPolynomial X ℚ) (hinput : ∀ i,(input i).totalDegree≤d) :
    ∀ i,(C.run input i).totalDegree≤d := by
  induction C with
  | empty => intro i; exact Fin.elim0 i
  | @append n C g ih =>
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [run,Fin.snoc_last]
      have href : ∀ j,(Sum.elim input (C.run input) j).totalDegree≤d := by
        intro j
        cases j with
        | inl j => exact hinput j
        | inr j => exact ih j
      cases g with
      | add a b => exact (MvPolynomial.totalDegree_add _ _).trans (max_le (href a) (href b))
      | scale c a => exact (MvPolynomial.totalDegree_smul_le _ _).trans (href a)
    · simpa [run] using ih j

theorem output_degree_le {X I : Type} {n d : ℕ} (C : Circuit I n)
    (ref : I ⊕ Fin n) (input : I → MvPolynomial X ℚ)
    (hinput : ∀ i,(input i).totalDegree≤d) : (C.output ref input).totalDegree≤d := by
  cases ref with
  | inl i => exact hinput i
  | inr i => exact C.run_degree_le input hinput i

end Circuit

/-- Inputs are exactly the common scale and the displayed monomial outputs. -/
structure CircuitQuery (X : Type) (d : ℕ) where
  monomialCount : ℕ
  monomials : Fin monomialCount → MonomialInput X d
  gateCount : ℕ
  circuit : Circuit (Unit ⊕ Fin monomialCount) gateCount
  outputRef : (Unit ⊕ Fin monomialCount) ⊕ Fin gateCount

namespace CircuitQuery

def inputPolynomial {X : Type} {d : ℕ} (Q : CircuitQuery X d) :
    Unit ⊕ Fin Q.monomialCount → MvPolynomial X ℚ :=
  Sum.elim (fun _ => 1) (fun i => (Q.monomials i).polynomial)

def polynomial {X : Type} {d : ℕ} (Q : CircuitQuery X d) : MvPolynomial X ℚ :=
  Q.circuit.output Q.outputRef Q.inputPolynomial

def inputValues {X : Type} {d : ℕ} (Q : CircuitQuery X d) (a : X → ℚ) :
    Unit ⊕ Fin Q.monomialCount → ℚ :=
  Sum.elim (fun _ => 1) (fun i => (Q.monomials i).shape.value (a ∘ (Q.monomials i).scope))

theorem polynomial_degree_le {X : Type} {d : ℕ} (Q : CircuitQuery X d) :
    Q.polynomial.totalDegree≤d := by
  apply Q.circuit.output_degree_le
  intro i
  cases i with
  | inl i => simp [inputPolynomial]
  | inr i => exact (Q.monomials i).degree_le

theorem eval_polynomial {X : Type} {d : ℕ} (Q : CircuitQuery X d) (a : X → ℚ) :
    MvPolynomial.eval a Q.polynomial=Q.circuit.output Q.outputRef (Q.inputValues a) := by
  rw [polynomial,Circuit.output_eval]
  congr 1
  funext i
  cases i with
  | inl i => simp [inputPolynomial,inputValues]
  | inr i => exact (Q.monomials i).eval_polynomial a

end CircuitQuery

end
end ImpDichotomy.Reduction.Homogeneous
