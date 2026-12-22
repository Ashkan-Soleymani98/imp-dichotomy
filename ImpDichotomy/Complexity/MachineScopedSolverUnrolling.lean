import ImpDichotomy.Complexity.MachineFiniteSolverUnrolling
import ImpDichotomy.Complexity.ScopedSolverRecursionMeasure

/-!
# Actual finite TM2 solver unfolding with both legal recursive call kinds

The public compiler constructs a concrete total program, its finite TM2
machine and its polynomial time certificate. It uses the fixed depth
computed from the actual maximum domain size and filtered relation rank.
Malformed raw arrays also have total polynomial execution.

Correctness is conditional only on the local specification of the chosen
concrete program layer. That obligation must be proved for the real solver
body; it is not a substitute solver theorem or an oracle assumption.
-/

namespace ImpDichotomy.Complexity.ScopedSolverRecursion

open Turing Computability Algebra FiniteSolverUnrolling

variable {D : Type} [Fintype D] [DecidableEq D] {n m R : ℕ}

abbrev Layer (D : Type) [Fintype D] :=
  ProgramLayer (ScopedInstanceMachine.Data (D := D)) (ScopedInstanceMachine.encoding (D := D))

def EarlierCorrect (w : (Fin m→D)→D) (R : ℕ) (P : CSP.ScopedInstance (Fin n) D)
    (child : ScopedInstanceMachine.Data (D := D) → Bool) : Prop :=
  ∀ N (Q : CSP.ScopedInstance (Fin N) D) raw,Good w R Q →
    ScopedInstanceMachine.Represents Q raw → Earlier R P Q →
    (child raw=true ↔ Q.Solutions.Nonempty)

def LayerCorrect (w : (Fin m→D)→D) (R : ℕ) (layer : Layer D) : Prop :=
  ∀ child n (P : CSP.ScopedInstance (Fin n) D) raw,Good w R P →
    ScopedInstanceMachine.Represents P raw → EarlierCorrect w R P child →
    (layer.body child raw=true ↔ P.Solutions.Nonempty)

def solverAt (layer : Layer D) (levels : ℕ) : ScopedInstanceMachine.Data (D := D) → Bool :=
  FiniteSolverUnrolling.run layer levels

noncomputable def compiledAt (layer : Layer D) (levels : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool
      (solverAt layer levels) := FiniteSolverUnrolling.compiled layer levels

def solve (R : ℕ) (layer : Layer D) : ScopedInstanceMachine.Data (D := D) → Bool :=
  solverAt layer (depth D R)

noncomputable def compiledSolver (R : ℕ) (layer : Layer D) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool
      (solve R layer) := compiledAt layer (depth D R)

theorem solverAt_correct (w : (Fin m→D)→D) (layer : Layer D) (hstep : LayerCorrect w R layer) :
    ∀ levels n (P : CSP.ScopedInstance (Fin n) D) raw,Good w R P →
      ScopedInstanceMachine.Represents P raw → measure R P<levels →
      (solverAt layer levels raw=true ↔ P.Solutions.Nonempty) := by
  intro levels
  induction levels with
  | zero => intro n P raw _ _ h; omega
  | succ levels ih =>
      intro n P raw hgood hraw hlevel
      apply hstep (solverAt layer levels) n P raw hgood hraw
      intro N Q rawQ hQ hrawQ hearlier
      apply ih N Q rawQ hQ hrawQ
      have hsmall := measure_lt_of_earlier P Q hQ.1 hearlier
      omega

theorem solve_correct (w : (Fin m→D)→D) (layer : Layer D) (hstep : LayerCorrect w R layer)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hgood : Good w R P) (hraw : ScopedInstanceMachine.Represents P raw) :
    solve R layer raw=true ↔ P.Solutions.Nonempty :=
  solverAt_correct w layer hstep (depth D R) n P raw hgood hraw (measure_lt_depth P hgood.1)

structure CertifiedSolver (w : (Fin m→D)→D) (R : ℕ) where
  program : ScopedInstanceMachine.Data (D := D) → Bool
  machine : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool program
  correct : ∀ n (P : CSP.ScopedInstance (Fin n) D) raw,Good w R P →
    ScopedInstanceMachine.Represents P raw → (program raw=true ↔ P.Solutions.Nonempty)

noncomputable def compileSolver (w : (Fin m→D)→D) (layer : Layer D) (hstep : LayerCorrect w R layer) :
    CertifiedSolver w R where
  program := solve R layer
  machine := compiledSolver R layer
  correct := fun _ P raw hgood hraw => solve_correct w layer hstep P raw hgood hraw

theorem compiled_polynomialTime (R : ℕ) (layer : Layer D) :
    PolynomialTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool (solve R layer) :=
  ⟨compiledSolver R layer⟩

end ImpDichotomy.Complexity.ScopedSolverRecursion
