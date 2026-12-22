import ImpDichotomy.Complexity.MaintainedImageSourceContracts
import ImpDichotomy.Complexity.ImageLearningTerminalCompleteness
import ImpDichotomy.Complexity.ImageLearningTerminalSoundness
import ImpDichotomy.Complexity.TaylorSolverBodyCorrectness

/-!
# Correctness of the actual terminal CSP program

Both image-learning branches, source retention, pre-feasibility failures,
summed-rank termination and the fixed-fuel terminal test are discharged
from the actual special-WNU source and the genuine smaller-instance
callback. No round contract, quotient-lifting or solver premise remains.
-/

namespace ImpDichotomy.Complexity.ImageLearningTerminalMachine

open Algebra CSP

variable {D : Type} [Fintype D] [DecidableEq D] {m n R : ℕ}

theorem decision_correct_of_terminal
    (w : (Fin m → D) → D) (hm : 2 ≤ m) (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m)
    (P : ScopedInstance (Fin n) D) (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (hbound : P.BoundedArity R)
    (htables : ∀c∈P.constraints,∀a : Fin m → c.scope → D,
      (∀i,a i∈c.table) → (fun x => w (fun i => a i x))∈c.table)
    (hterm : NonlinearWeakerPreprocessingMachine.Terminal P ⟨P.domains,hclosed⟩)
    (hmax : 1 < P.maxDomainSize)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hIH : LinearFibreCallMachine.SmallerCorrect P w R solve) :
    decision w hm R solve raw=true ↔ P.Solutions.Nonempty := by
  refine ⟨decision_sound_of_terminal w hm hw.1.1 P hclosed hbound htables hterm hmax raw hraw solve hIH,?_⟩
  exact decision_complete_of_roundContract w hm P hclosed hterm.1.2.2.2.1 hbound htables raw hraw solve
    (MaintainedImageSemantic.roundContract_of_terminal w hm hw hr P hclosed hbound htables hterm hmax raw hraw solve hIH)

end ImpDichotomy.Complexity.ImageLearningTerminalMachine

namespace ImpDichotomy.Complexity.TaylorSolverBodyMachine

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem terminalCorrect_of_specialWNU (w : (Fin m → D) → D) (hm : 2 ≤ m)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3 ≤ m) (R : ℕ) : TerminalCorrect w hm R := by
  intro child n P raw hgood hraw hterm hmax hchild
  exact ImageLearningTerminalMachine.decision_correct_of_terminal w hm hw hr P hgood.2.1 hgood.1 hgood.2.2
    hterm hmax raw hraw child hchild

end ImpDichotomy.Complexity.TaylorSolverBodyMachine
