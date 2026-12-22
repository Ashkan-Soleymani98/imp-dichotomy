import ImpDichotomy.Complexity.MachineFiniteGeneratorClosure
import ImpDichotomy.Complexity.EvaluationPruningCorrectness
import ImpDichotomy.Algorithm.NumericalGeneratorClosure

/-! # Actual numerical spanning-point output from algebraic generators

The complete indicator closure is followed by genuine rational Gaussian
pruning and vector evaluation. The returned assignments are actual generated
points, with independent numerical evaluations and the binomial size bound.
No CSP solver, Taylor assumption, or runtime premise occurs.
-/

namespace ImpDichotomy.Complexity.NumericalGeneratorClosureMachine

open Turing Computability MachineComposition Algorithm Reconstruction LinearAlgebra

variable {D : Type} [Fintype D] {q k n : ℕ}

abbrev encoding := FiniteGeneratorClosureMachine.encoding (D := D)

def rowInput (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D)
    (input : List Unit × List (List D)) : List (List D) × List Unit :=
  (FiniteGeneratorClosureMachine.basis enumeration d t input,input.1)

noncomputable def rowInputComputableInPolyTime (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) :
    TM2ComputableInPolyTime (encoding (D := D)) (EvaluationPruningMachine.stateEncoding (D := D)) (rowInput enumeration d t) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (FiniteGeneratorClosureMachine.computableInPolyTime enumeration d t)
    (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (GeneratorClosureMachine.pointsEncoding (D := D)))

def basis (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ)
    (input : List Unit × List (List D)) : List (List D) :=
  EvaluationPruningMachine.prune label d (rowInput enumeration d t input)

noncomputable def computableInPolyTime (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ) :
    TM2ComputableInPolyTime (encoding (D := D)) (GeneratorClosureMachine.pointsEncoding (D := D)) (basis enumeration d t label) :=
  MachineComposition.comp (rowInputComputableInPolyTime enumeration d t) (EvaluationPruningMachine.computableInPolyTime label d)

theorem basis_canonical (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ) (G : List (Fin n → D)) :
    basis enumeration d t label (List.replicate n (),G.map List.ofFn)=
      (FiniteGeneratorClosure.numericalBasis enumeration d t label G).map List.ofFn := by
  rw [basis,rowInput,FiniteGeneratorClosureMachine.basis_canonical,EvaluationPruningMachine.prune_canonical]
  have heval : FiniteGeneratorClosure.numericalColumn (D := D) (n := n) d label=finiteMonomialEvaluation d label := by
    funext φ
    exact FiniteGeneratorClosure.numericalColumn_eq d label φ
  rw [FiniteGeneratorClosure.numericalBasis,heval]

theorem basis_spec (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ) (G : List (Fin n → D)) :
    ∃ out : List (Fin n → D),
      basis enumeration d t label (List.replicate n (),G.map List.ofFn)=out.map List.ofFn ∧
      (∀φ∈out,φ∈Algebra.generated (coordinatewise t) {φ | φ∈G}) ∧
      LinearIndependent ℚ (fun i : Fin out.length => evaluationVector d label (out.get i)) ∧
      out.length≤(n+d).choose d ∧
      numericalSpan d label {φ | φ∈out}=numericalSpan d label (Algebra.generated (coordinatewise t) {φ | φ∈G}) :=
  ⟨FiniteGeneratorClosure.numericalBasis enumeration d t label G,basis_canonical enumeration d t label G,
    FiniteGeneratorClosure.numericalBasis_spec enumeration d t label G⟩

def vectorInput (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ)
    (input : List Unit × List (List D)) : List (List D) × List Unit :=
  (basis enumeration d t label input,input.1)

def vectors (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ)
    (input : List Unit × List (List D)) : List (List RationalCoefficient) :=
  EvaluationPruningMachine.evaluateRows label d (vectorInput enumeration d t label input)

noncomputable def vectorsComputableInPolyTime (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ) :
    TM2ComputableInPolyTime (encoding (D := D)) RowReductionMachine.encoding (vectors enumeration d t label) := by
  have hi := fanoutComputableInPolyTime ProductMachine.Symbol.separator (computableInPolyTime enumeration d t label)
    (productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding (GeneratorClosureMachine.pointsEncoding (D := D)))
  exact MachineComposition.comp hi (EvaluationPruningMachine.evaluateRowsComputableInPolyTime label d)

theorem vectors_canonical (enumeration : D ≃ Fin q) (d : ℕ) (t : (Fin k → D) → D) (label : D → ℚ) (G : List (Fin n → D)) :
    vectors enumeration d t label (List.replicate n (),G.map List.ofFn)=
      ((FiniteGeneratorClosure.numericalBasis enumeration d t label G).map (FiniteGeneratorClosure.numericalColumn d label)).map
        RationalRowMachine.canonicalRow := by
  rw [vectors,vectorInput,basis_canonical,EvaluationPruningMachine.evaluateRows_canonical]
  congr 2
  funext φ
  exact (FiniteGeneratorClosure.numericalColumn_eq d label φ).symm

end ImpDichotomy.Complexity.NumericalGeneratorClosureMachine
