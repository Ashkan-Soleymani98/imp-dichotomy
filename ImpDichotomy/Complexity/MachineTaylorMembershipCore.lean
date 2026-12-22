import ImpDichotomy.Complexity.FiniteEquationMatrixCorrectness
import ImpDichotomy.Complexity.MachineKernelTest
import ImpDichotomy.Complexity.MachineFiniteSparseQuery

/-! # Actual Taylor membership computation with an explicit pinned solver

The compiled machine builds every local component equation, constructs the
query vector from sparse terms, and runs checked binary rational Gaussian
rank tests. The pinned solver is supplied with an actual TM2 polynomial-time
certificate and a stack-held context. This complete arithmetic-and-assembly
core proves exact membership under Taylor and pinned-solver correctness;
constructing that solver and the final external-input wrapper are separate.
-/

namespace ImpDichotomy.Complexity.TaylorMembershipCoreMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D Q : Type} [Fintype D] {k n d : ℕ}

def encoding (eq : FinEncoding Q) : FinEncoding (List Unit × (List SparseQueryMachine.TermData × Q)) :=
  ProductMachine.encoding UnitVectorMachine.columnsEncoding (ProductMachine.encoding SparseQueryMachine.termsEncoding eq)

noncomputable def check (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (solver : List (ℕ × D) × Q → Bool) (pair : List Unit × (List SparseQueryMachine.TermData × Q)) : Bool :=
  KernelTestMachine.check
    (FiniteEquationMatrixMachine.matrix domain d solver (pair.1,pair.2.2),
      FiniteSparseQueryMachine.query domain label d (pair.1,pair.2.1))

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ)
    (eq : FinEncoding Q) (solver : List (ℕ × D) × Q → Bool)
    (hsolver : TM2ComputableInPolyTime (ProductMachine.encoding (NumberedPinMachine.pinsEncoding (D := D)) eq)
      finEncodingBoolBool solver) :
    TM2ComputableInPolyTime (encoding eq) finEncodingBoolBool (check domain label d solver) := by
  let eb := ProductMachine.encoding SparseQueryMachine.termsEncoding eq
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eb
  have hb := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding eb
  have ht := MachineComposition.comp hb (productFirstTotalComputableInPolyTime SparseQueryMachine.termsEncoding eq)
  have hc := MachineComposition.comp hb (productSecondTotalComputableInPolyTime SparseQueryMachine.termsEncoding eq)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hc)
    (FiniteEquationMatrixMachine.computableInPolyTime domain d eq solver hsolver)
  have hq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd ht)
    (FiniteSparseQueryMachine.computableInPolyTime domain label d)
  simpa only [Function.comp_def,check,encoding,eb] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hq) KernelTestMachine.computableInPolyTime

omit [Fintype D] in
theorem check_exact [DecidableEq D] {Γ : Language D} (domain : D ≃ Fin k) (label : D → ℚ)
    (P : Instance Γ (Fin n)) (f : SparsePolynomial (Fin n) d)
    (solver : List (ℕ × D) × Q → Bool) (oracle : List (Fin n × D) → Bool) (context : Q)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins)
    (hmatch : ∀ pins,solver (pins.map (fun p => (p.1.val,p.2)),context)=oracle pins) :
    check domain label d solver (List.replicate n (),f.terms.map IndexedPolynomialMachine.prepareTerm,context) =
      directTaylorMembershipCheck domain P oracle horacle label f := by
  rw [check,FiniteEquationMatrixMachine.matrix_exact domain P solver oracle context horacle hmatch,
    FiniteSparseQueryMachine.query_exact,KernelTestMachine.check_canonical]
  rfl

omit [Fintype D] in
theorem check_correct [DecidableEq D] {Γ : Language D} (domain : D ≃ Fin k) (label : D → ℚ) (hΓ : HasTaylor Γ)
    (P : Instance Γ (Fin n)) (f : SparsePolynomial (Fin n) d)
    (solver : List (ℕ × D) × Q → Bool) (oracle : List (Fin n × D) → Bool) (context : Q)
    (horacle : ∀ pins,oracle pins=true ↔ Reduction.PinListSatisfiable P pins)
    (hmatch : ∀ pins,solver (pins.map (fun p => (p.1.val,p.2)),context)=oracle pins) :
    check domain label d solver (List.replicate n (),f.terms.map IndexedPolynomialMachine.prepareTerm,context)=true ↔
      f.toMvPolynomial ∈ P.vanishingIdeal label := by
  rw [check_exact domain label P f solver oracle context horacle hmatch]
  exact directTaylorMembershipCheck_eq_true_iff domain hΓ P oracle horacle label f

end ImpDichotomy.Complexity.TaylorMembershipCoreMachine
