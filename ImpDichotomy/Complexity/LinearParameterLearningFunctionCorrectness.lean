import ImpDichotomy.Complexity.MachineLinearParameterLearning
import ImpDichotomy.Complexity.AffineLearningFunctionCorrectness

/-! # Literal source-learner output of the actual smaller-fibre program

The equation equality is unconditional on the queried program's answers.
Its separate actual TM2 execution certificate is `fullLearnComputableInPolyTime`.
-/

namespace ImpDichotomy.Complexity.LinearParameterFibreMachine

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : ℕ) [Fact p.Prime]

theorem fullLearn_decodes_source (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ) (alphabet : List (Scalar p))
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    AnchoredAffineLearningMachine.decodeEquation (directions p w hm R raw).length
      (fullLearn p w hm R alphabet solve raw)=
      (CSP.AffineLearning.learnEquation alphabet
        (fun parameters : Parameters p w hm R raw => test p w hm R solve (List.ofFn parameters,raw))).1 := by
  rw [fullLearn,declarations_eq_replicate]
  exact AffineLearningMachine.decode_fullEquation_replicate alphabet _ raw _ (fun _ => rfl)

end ImpDichotomy.Complexity.LinearParameterFibreMachine
