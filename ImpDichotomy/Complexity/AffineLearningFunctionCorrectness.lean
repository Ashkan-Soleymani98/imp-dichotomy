import ImpDichotomy.Complexity.MachineAffineLearning

/-! # Literal decoded agreement with the paper's executable learner

This equality holds for every queried Boolean function, beyond the affine
correctness domain. Query counts in the pure source program are not used as
a surrogate for the separate actual TM2 execution certificate.
-/

namespace ImpDichotomy.CSP.AffineLearning

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

theorem learnEquation_first (alphabet : List F) (oracle : (Fin n → F) → Bool) :
    (learnEquation alphabet oracle).1=
      match (outsideProbes F n).find? (fun v => Bool.not (oracle v)) with
      | none => ⟨0,0,0⟩
      | some t => equationFromOutside alphabet oracle t := by
  unfold learnEquation
  dsimp only
  split
  · rename_i hnone
    have hf:=(countedFind_result (fun v => Bool.not (oracle v)) (outsideProbes F n)).symm.trans hnone
    rw [hf]
  · rename_i t hsome
    have hf:=(countedFind_result (fun v => Bool.not (oracle v)) (outsideProbes F n)).symm.trans hsome
    rw [hf]
    exact equationFromOutsideResult_equation alphabet oracle t

end ImpDichotomy.CSP.AffineLearning

namespace ImpDichotomy.Complexity.AffineLearningMachine

variable {F C : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

theorem decode_fullEquation_replicate (alphabet : List F) (oracle : List F × C → Bool)
    (context : C) (o : (Fin n → F) → Bool) (ho : ∀ v,oracle (List.ofFn v,context)=o v) :
    AnchoredAffineLearningMachine.decodeEquation n (fullEquation alphabet oracle (List.replicate n (),context))=
      (CSP.AffineLearning.learnEquation alphabet o).1 := by
  rw [CSP.AffineLearning.learnEquation_first,fullEquation,outside_replicate oracle context o ho]
  cases hfind : (CSP.AffineLearning.outsideProbes F n).find? (fun v => Bool.not (o v)) with
  | none =>
    simp [zero,AnchoredAffineLearningMachine.decodeEquation]
    rfl
  | some t =>
    exact AnchoredAffineLearningMachine.decode_equation_ofFn alphabet oracle context o ho t

end ImpDichotomy.Complexity.AffineLearningMachine
