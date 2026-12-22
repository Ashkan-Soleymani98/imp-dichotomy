import ImpDichotomy.Complexity.NonlinearWeakerPreprocessingCorrectness

/-!
# Literal output shape and recursive-caller guards of combined preprocessing

The output retains the original variable and constraint words, including
false nullaries and unused names. Only the declared-domain letters change.
The actual current filtered language rank and maximum domain size do not
increase, so the same earlier-program callback remains valid at the output.
-/

namespace ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine

open Algebra Algorithm CSP.ScopedInstance ScopedSolverRecursion

variable {D : Type} [Fintype D] [DecidableEq D] {R n k m : ℕ}

theorem advance_shape (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (child : ScopedInstanceMachine.Data (D := D) → Bool) (a : Unit) (state : State (D := D)) :
    ScopedReductionStepMachine.SameShape state.2.2
      (advance (R := R) domain w child (a,state)).2.2 := by
  dsimp only [advance]
  split
  · exact ScopedReductionStepMachine.SameShape.refl _
  · exact step_shape domain w child _

theorem fold_shape (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (child : ScopedInstanceMachine.Data (D := D) → Bool) (xs : List Unit) (state : State (D := D)) :
    ScopedReductionStepMachine.SameShape state.2.2
      (FoldMachine.fold (advance (R := R) domain w child) xs state).2.2 := by
  induction xs generalizing state with
  | nil => exact ScopedReductionStepMachine.SameShape.refl _
  | cons a xs ih =>
      rw [FoldMachine.fold_cons]
      exact (advance_shape domain w child a state).trans (ih _)

theorem run_shape (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (child : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw (run (R := R) domain w child raw).2.2 :=
  fold_shape domain w child _ (ScopedReductionIterationMachine.setup raw).2

theorem run_encoding_length (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (child : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ((stateEncoding (D := D)).encode (run (R := R) domain w child raw)).length =
      ((ScopedInstanceMachine.encoding (D := D)).encode raw).length + 4 := by
  rw [ScopedReductionStepMachine.result_encoding_length,(run_shape domain w child raw).encoding_length]

theorem restricted_caller_guards (P : CSP.ScopedInstance (Fin n) D)
    (domains : CSP.Domains (Fin n) D) (hsub : ∀ x,domains x ⊆ P.domains x) :
    (P.withDomains domains).maxDomainSize ≤ P.maxDomainSize ∧
      FiniteLanguageRanks.languageRank R domains P.constraints ≤
        FiniteLanguageRanks.languageRank R P.domains P.constraints :=
  ⟨ScopedReductionStepMachine.maxDomainSize_withDomains_le P domains hsub,
    FiniteLanguageRanks.languageRank_mono R P.domains domains hsub P.constraints⟩

theorem StateSpec.caller (P : CSP.ScopedInstance (Fin n) D) (w : (Fin m → D) → D)
    (output : State (D := D)) (h : StateSpec P w output)
    (child : ScopedInstanceMachine.Data (D := D) → Bool) (hchild : EarlierCorrect w R P child) :
    ∃ B : ClosedDomains (X := Fin n) w,
      ScopedInstanceMachine.Represents (P.withDomains B.domains) output.2.2 ∧
      EarlierCorrect w R (P.withDomains B.domains) child := by
  obtain ⟨B,hrep,hsub,_⟩ := h
  exact ⟨B,hrep,earlierCorrect_withDomains P B.domains hsub child hchild⟩

end ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine
