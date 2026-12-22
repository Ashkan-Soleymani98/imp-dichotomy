import ImpDichotomy.Complexity.NonlinearDomainStepSize
import ImpDichotomy.Complexity.MachineScopedReductionIteration

/-!
# Actual bounded consistency-to-nonlinear preprocessing

Every round runs the checked full arc/cycle/irreducibility preprocessing
and then, unless it rejected, the fixed-catalogue nonlinear domain step.
The outer fuel is emitted from the input's explicit domain letters. The
only program premise is a total actual smaller-instance TM2 certificate.
All raw inputs have the same retained-state word length throughout;
no unbounded counter or input is placed in finite control.
-/

namespace ImpDichotomy.Complexity.NonlinearPreprocessingMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R k m : ℕ}

abbrev State := ScopedReductionStepMachine.Result (D := D)
abbrev stateEncoding := ScopedReductionStepMachine.resultEncoding (D := D)

noncomputable def nonlinear (w : (Fin m→D)→D) (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) :=
  let report := NonlinearDomainStepMachine.run w raw
  (false,(report.1.1,report.2))

noncomputable def nonlinearComputableInPolyTime (w : (Fin m→D)→D) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D)) (nonlinear w) := by
  let en := NonlinearDomainStepMachine.decisionEncoding (D := D)
  let et := ProductMachine.encoding (singletonEncoding NonlinearDomainCatalogue.Kind)
    (ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hn := NonlinearDomainStepMachine.computableInPolyTime w
  have hc := MachineComposition.comp hn (productFirstTotalComputableInPolyTime en (ScopedInstanceMachine.encoding (D := D)))
  have hf := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool et)
  have hr := MachineComposition.comp hn (productSecondTotalComputableInPolyTime en (ScopedInstanceMachine.encoding (D := D)))
  have hz := constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool false
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hz
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hr)

noncomputable def step (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) :=
  let report := ScopedReductionIterationMachine.run (R := R) domain w solve raw
  if report.1 then report else nonlinear w report.2.2

noncomputable def stepComputableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D))
      (step (R := R) domain w solve) := by
  let et := ProductMachine.encoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D))
  have hp := ScopedReductionIterationMachine.computableInPolyTime (R := R) domain w solve hsolve
  have hb := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingBoolBool et)
  have ht := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingBoolBool et)
  have hr := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  have hn := MachineComposition.comp hr (nonlinearComputableInPolyTime w)
  exact ConditionalMachine.branchComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
    (stateEncoding (D := D)) ProductMachine.Symbol.separator hb hp hn

theorem preprocessing_advance_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    ScopedReductionStepMachine.SameShape state.2.2
      (ScopedReductionIterationMachine.advance (R := R) domain w solve (a,state)).2.2 := by
  dsimp only [ScopedReductionIterationMachine.advance]
  split
  · exact ScopedReductionStepMachine.SameShape.refl _
  · exact ScopedReductionStepMachine.step_shape domain w solve _

theorem preprocessing_fold_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    ScopedReductionStepMachine.SameShape state.2.2
      (FoldMachine.fold (ScopedReductionIterationMachine.advance (R := R) domain w solve) xs state).2.2 := by
  induction xs generalizing state with
  | nil => exact ScopedReductionStepMachine.SameShape.refl _
  | cons a xs ih =>
    rw [FoldMachine.fold_cons]
    exact (preprocessing_advance_shape domain w solve a state).trans (ih _)

theorem preprocessing_run_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw
      (ScopedReductionIterationMachine.run (R := R) domain w solve raw).2.2 :=
  preprocessing_fold_shape domain w solve _ (ScopedReductionIterationMachine.setup raw).2

theorem step_shape (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ScopedReductionStepMachine.SameShape raw (step (R := R) domain w solve raw).2.2 := by
  dsimp only [step]
  split
  · exact preprocessing_run_shape domain w solve raw
  · exact (preprocessing_run_shape domain w solve raw).trans (NonlinearDomainStepMachine.run_sameShape w _)

theorem step_encoding_length (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :
    ((stateEncoding (D := D)).encode (step (R := R) domain w solve raw)).length=
      ((ScopedInstanceMachine.encoding (D := D)).encode raw).length+4 := by
  rw [ScopedReductionStepMachine.result_encoding_length,(step_shape domain w solve raw).encoding_length]

noncomputable def advance (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (data : Unit×State (D := D)) : State (D := D) :=
  if data.2.1 || !data.2.2.1 then data.2 else step (R := R) domain w solve data.2.2.2

noncomputable def advanceComputableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (advance (R := R) domain w solve) := by
  let et := ProductMachine.encoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D))
  have hs := productSecondTotalComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D))
  have hb := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool et)
  have ht := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool et)
  have hf := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  have hn := MachineComposition.comp hf booleanNotComputableInPolyTime
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hn) ContextBooleanScanMachine.orComputableInPolyTime
  have hr := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
  have hstep := MachineComposition.comp hr (stepComputableInPolyTime (R := R) domain w solve hsolve)
  exact ConditionalMachine.branchComputableInPolyTime _ (stateEncoding (D := D)) ProductMachine.Symbol.separator htest hs hstep

theorem advance_length (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (a : Unit) (state : State (D := D)) :
    ((stateEncoding (D := D)).encode (advance (R := R) domain w solve (a,state))).length=
      ((stateEncoding (D := D)).encode state).length := by
  dsimp only [advance]
  split
  · rfl
  · rw [step_encoding_length,ScopedReductionStepMachine.result_encoding_length]

theorem fold_length (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (xs : List Unit) (state : State (D := D)) :
    ((stateEncoding (D := D)).encode (FoldMachine.fold (advance (R := R) domain w solve) xs state)).length=
      ((stateEncoding (D := D)).encode state).length := by
  induction xs generalizing state with
  | nil => rfl
  | cons a xs ih => rw [FoldMachine.fold_cons,ih,advance_length]

theorem prefixSizeBound (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) :
    FoldMachine.PrefixSizeBound (singletonEncoding Unit) (stateEncoding (D := D))
      (advance (R := R) domain w solve) Polynomial.X := by
  intro xs state before after _
  rw [fold_length,Polynomial.eval_X,FoldMachine.inputEncoding,ProductMachine.encoding_length]
  dsimp only
  omega

noncomputable def roundsComputableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (stateEncoding (D := D)))
      (stateEncoding (D := D)) (fun data => FoldMachine.fold (advance (R := R) domain w solve) data.1 data.2) :=
  foldComputableInPolyTime (singletonEncoding Unit) (stateEncoding (D := D)) (advance (R := R) domain w solve)
    (advanceComputableInPolyTime (R := R) domain w solve hsolve) Polynomial.X (prefixSizeBound (R := R) domain w solve)

noncomputable def run (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) : State (D := D) :=
  FoldMachine.fold (advance (R := R) domain w solve)
    (ScopedReductionIterationMachine.setup raw).1 (ScopedReductionIterationMachine.setup raw).2

noncomputable def computableInPolyTime (domain : D≃Fin k) (w : (Fin m→D)→D)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (stateEncoding (D := D))
      (run (R := R) domain w solve) :=
  MachineComposition.comp ScopedReductionIterationMachine.setupComputableInPolyTime
    (roundsComputableInPolyTime (R := R) domain w solve hsolve)

end ImpDichotomy.Complexity.NonlinearPreprocessingMachine
