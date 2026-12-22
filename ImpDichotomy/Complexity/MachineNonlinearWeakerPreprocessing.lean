import ImpDichotomy.Complexity.MachineNonlinearPreprocessing
import ImpDichotomy.Complexity.MachineCheckWeakerInstance
import ImpDichotomy.Complexity.MachineListLength

/-!
# Actual finite-mass nonlinear and simultaneous-weaker preprocessing

Every outer round runs the complete nonlinear preprocessing, then checks
unary supports of the simultaneous strict weakening. A changed support
updates only original domains and restarts all preprocessing. Empty clause
lists bypass the recursive support check. All raw retained states have
exactly the original encoded size, and fuel is the original explicit
ambient domain mass plus one. The child is an actual compiled program.
-/

namespace ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R k m : ℕ}

abbrev State := ScopedReductionStepMachine.Result (D := D)
abbrev stateEncoding := ScopedReductionStepMachine.resultEncoding (D := D)

def emptyConstraints (raw : ScopedInstanceMachine.Data (D := D)) : Bool := decide (raw.2.2.length=0)

noncomputable def emptyConstraintsComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool emptyConstraints := by
  have ht := productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime
    (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hn := MachineComposition.comp hc (ListLengthMachine.computableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)))
  have hz := constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingNatBool 0
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hz) natEqualityComputableInPolyTime

def stop (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) := (false,(false,raw))

noncomputable def stopComputableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D)) stop := by
  have hf := constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool false
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf (idComputableInPolyTime _))

noncomputable def weaker (w : (Fin m→D)→D) (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) :=
  (false,CheckWeakerInstanceMachine.check (R := R) w child raw)

noncomputable def weakerComputableInPolyTime (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D)) (weaker (R := R) w child) := by
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime _ finEncodingBoolBool false)
    (CheckWeakerInstanceMachine.checkComputableInPolyTime (R := R) w child hchild)

noncomputable def afterTerminal (w : (Fin m→D)→D) (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) :=
  if emptyConstraints raw then stop raw else weaker (R := R) w child raw

noncomputable def afterTerminalComputableInPolyTime (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D))
      (afterTerminal (R := R) w child) :=
  ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator
    emptyConstraintsComputableInPolyTime stopComputableInPolyTime (weakerComputableInPolyTime w child hchild)

noncomputable def step (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) :=
  let report := NonlinearPreprocessingMachine.run (R := R) domain w child raw
  if report.1 then report else afterTerminal (R := R) w child report.2.2

noncomputable def stepComputableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D))
      (step (R := R) domain w child) := by
  let tail := ProductMachine.encoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D))
  have hp := NonlinearPreprocessingMachine.computableInPolyTime (R := R) domain w child hchild
  have hf := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingBoolBool tail)
  have ht := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool tail)
  have hr := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hf hp
    (MachineComposition.comp hr (afterTerminalComputableInPolyTime w child hchild))

theorem nonlinear_advance_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    ScopedReductionStepMachine.SameShape state.2.2
      (NonlinearPreprocessingMachine.advance (R := R) domain w child (a,state)).2.2 := by
  dsimp only [NonlinearPreprocessingMachine.advance]
  split
  · exact ScopedReductionStepMachine.SameShape.refl _
  · exact NonlinearPreprocessingMachine.step_shape domain w child _

theorem nonlinear_fold_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    ScopedReductionStepMachine.SameShape state.2.2
      (FoldMachine.fold (NonlinearPreprocessingMachine.advance (R := R) domain w child) xs state).2.2 := by
  induction xs generalizing state with
  | nil => exact ScopedReductionStepMachine.SameShape.refl _
  | cons a xs ih =>
      rw [FoldMachine.fold_cons]
      exact (nonlinear_advance_shape domain w child a state).trans (ih _)

theorem nonlinear_run_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw (NonlinearPreprocessingMachine.run (R := R) domain w child raw).2.2 :=
  nonlinear_fold_shape domain w child _ (ScopedReductionIterationMachine.setup raw).2

theorem weaker_shape (w : (Fin m→D)→D) (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw (weaker (R := R) w child raw).2.2 := by
  dsimp only [weaker,CheckWeakerInstanceMachine.check,CheckWeakerInstanceMachine.applySelected]
  split
  · exact ScopedReductionStepMachine.update_shape _ _
  · exact ScopedReductionStepMachine.SameShape.refl _

theorem afterTerminal_shape (w : (Fin m→D)→D) (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw (afterTerminal (R := R) w child raw).2.2 := by
  dsimp only [afterTerminal]
  split
  · exact ScopedReductionStepMachine.SameShape.refl _
  · exact weaker_shape w child raw

theorem step_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw (step (R := R) domain w child raw).2.2 := by
  dsimp only [step]
  split
  · exact nonlinear_run_shape domain w child raw
  · exact (nonlinear_run_shape domain w child raw).trans (afterTerminal_shape w child _)

theorem step_encoding_length (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ((stateEncoding (D := D)).encode (step (R := R) domain w child raw)).length=
      ((ScopedInstanceMachine.encoding (D := D)).encode raw).length+4 := by
  rw [ScopedReductionStepMachine.result_encoding_length,(step_shape domain w child raw).encoding_length]

noncomputable def advance (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (data : Unit×State (D := D)) : State (D := D) :=
  if data.2.1 || !data.2.2.1 then data.2 else step (R := R) domain w child data.2.2.2

noncomputable def advanceComputableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (advance (R := R) domain w child) := by
  let tail := ProductMachine.encoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D))
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D))
  have hrj := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool tail)
  have ht := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool tail)
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  have hn := MachineComposition.comp hc booleanNotComputableInPolyTime
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrj hn) ContextBooleanScanMachine.orComputableInPolyTime
  have hr := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator htest hs
    (MachineComposition.comp hr (stepComputableInPolyTime domain w child hchild))

theorem advance_length (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    ((stateEncoding (D := D)).encode (advance (R := R) domain w child (a,state))).length=
      ((stateEncoding (D := D)).encode state).length := by
  dsimp only [advance]
  split
  · rfl
  · rw [step_encoding_length,ScopedReductionStepMachine.result_encoding_length]

theorem fold_length (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    ((stateEncoding (D := D)).encode (FoldMachine.fold (advance (R := R) domain w child) xs state)).length=
      ((stateEncoding (D := D)).encode state).length := by
  induction xs generalizing state with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih,advance_length]

theorem prefixSizeBound (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (stateEncoding (D := D))
      (advance (R := R) domain w child) Polynomial.X := by
  intro xs state before after _
  rw [fold_length,Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  dsimp only
  omega

noncomputable def roundsComputableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (fun data => FoldMachine.fold (advance (R := R) domain w child) data.1 data.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D)) (advance (R := R) domain w child)
    (advanceComputableInPolyTime (R := R) domain w child hchild) Polynomial.X (prefixSizeBound (R := R) domain w child)

noncomputable def run (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) :=
  FoldMachine.fold (advance (R := R) domain w child)
    (ScopedReductionIterationMachine.setup raw).1 (ScopedReductionIterationMachine.setup raw).2

noncomputable def computableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D)
    (child : ScopedInstanceMachine.Data (D := D)→Bool)
    (hchild : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool child) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D))
      (run (R := R) domain w child) :=
  MachineComposition.comp ScopedReductionIterationMachine.setupComputableInPolyTime
    (roundsComputableInPolyTime (R := R) domain w child hchild)

end ImpDichotomy.Complexity.NonlinearWeakerPreprocessingMachine
