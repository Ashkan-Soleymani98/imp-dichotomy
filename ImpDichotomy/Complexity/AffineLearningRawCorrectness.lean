import ImpDichotomy.Complexity.AffineLearningFunctionCorrectness

/-! # Exact field-word output of the source affine learner -/

namespace ImpDichotomy.Complexity.AffineLearningMachine

variable {F C : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

def encodeEquation (equation : CSP.AffineLearning.AnchoredEquation F n) : List F × (List F × F) :=
  (List.ofFn equation.anchor,(List.ofFn equation.coefficients,equation.target))

theorem fullEquation_replicate (alphabet : List F) (oracle : List F × C → Bool) (context : C)
    (o : (Fin n → F) → Bool) (ho : ∀ v,oracle (List.ofFn v,context)=o v) :
    fullEquation alphabet oracle (List.replicate n (),context)=
      encodeEquation (CSP.AffineLearning.learnEquation alphabet o).1 := by
  rw [CSP.AffineLearning.learnEquation_first,fullEquation,outside_replicate oracle context o ho]
  cases hfind : (CSP.AffineLearning.outsideProbes F n).find? (fun v => Bool.not (o v)) with
  | none =>
    simp only [Bool.false_eq_true,if_false,zero,List.map_replicate,encodeEquation]
    have hz : List.ofFn (0 : Fin n → F)=List.replicate n (0 : F):=List.ofFn_const n 0
    rw [hz]
  | some t =>
    simp only [if_true,AnchoredAffineLearningMachine.equation,
      AnchoredAffineLearningMachine.coefficients_ofFn alphabet oracle context o ho,
      encodeEquation,CSP.AffineLearning.equationFromOutside]

theorem fullEquation_word_lengths (alphabet : List F) (oracle : List F × C → Bool) (context : C) :
    (fullEquation alphabet oracle (List.replicate n (),context)).1.length=n ∧
      (fullEquation alphabet oracle (List.replicate n (),context)).2.1.length=n := by
  rw [fullEquation_replicate alphabet oracle context
    (fun v => oracle (List.ofFn v,context)) (fun _ => rfl)]
  simp only [encodeEquation,List.length_ofFn,and_self]

end ImpDichotomy.Complexity.AffineLearningMachine
