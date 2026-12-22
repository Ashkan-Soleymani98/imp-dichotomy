import ImpDichotomy.Complexity.NonlinearDomainStepCorrectness
import ImpDichotomy.Complexity.ScopedReductionStepSize

/-! # Constant retained binary state size for every nonlinear domain step -/

namespace ImpDichotomy.Complexity.NonlinearDomainStepMachine

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}

theorem run_sameShape (w : (Fin r→D)→D) (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw (run w raw).2 := by
  dsimp only [run,applyDecision]
  split_ifs
  · exact ScopedReductionStepMachine.update_shape _ _
  · exact ScopedReductionStepMachine.SameShape.refl _

theorem run_encoding_length (w : (Fin r→D)→D) (raw : ScopedInstanceMachine.Data (D := D)) :
    ((ScopedInstanceMachine.encoding (D := D)).encode (run w raw).2).length=
      ((ScopedInstanceMachine.encoding (D := D)).encode raw).length :=
  (run_sameShape w raw).encoding_length

end ImpDichotomy.Complexity.NonlinearDomainStepMachine
