import ImpDichotomy.Complexity.MachineNonlinkedLearningStep
import ImpDichotomy.Complexity.MachineMaintainedLearningBranch

set_option maxHeartbeats 0

/-! # Actual linked and nonlinked maintained equation-learning round

The linked branch uses a selected nonzero prime cut. The nonlinked branch
learns the whole image and appends every learned equation. Both regenerate
all prime charts on the same fixed reference. Their success and feasibility
bits remain separate from original full-coverage acceptance.
-/

namespace ImpDichotomy.Complexity.MaintainedImageRoundMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Store := MaintainedEquationChartMachine.Input (D := D)
abbrev Candidate := Bool×(Store (D := D)×Bool)
abbrev encoding := MaintainedEquationChartMachine.encoding (D := D)
def candidateEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding (encoding (D := D)) finEncodingBoolBool)

noncomputable def linked (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : Candidate (D := D) :=
  let result := MaintainedLinearRoundMachine.mixed w hm R solve store
  (result.2.1,(result.2.2.1,result.2.2.2.1))

noncomputable def linkedComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (candidateEncoding (D := D)) (linked w hm R solve) := by
  let eg := ProductMachine.encoding finEncodingBoolBool MaintainedLinearChartMachine.encoding
  let es := encoding (D := D)
  let et := ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding es eg)
  have hmixed := MaintainedLinearRoundMachine.mixedComputableInPolyTime w hm R solve hsolve
  have ht := MachineComposition.comp hmixed (productSecondTotalComputableInPolyTime finEncodingBoolBool et)
  have hf := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding es eg))
  have hn := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding es eg))
  have hs := MachineComposition.comp hn (productFirstTotalComputableInPolyTime es eg)
  have hg := MachineComposition.comp (MachineComposition.comp hn (productSecondTotalComputableInPolyTime es eg))
    (productFirstTotalComputableInPolyTime finEncodingBoolBool MaintainedLinearChartMachine.encoding)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hg)

noncomputable def nonlinked (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : Candidate (D := D) :=
  let result := NonlinkedLearningStepMachine.run w hm solve (MaintainedLinearRoundMachine.stepInput w hm R solve store)
  (result.1,(result.2.1,result.2.2.1))

noncomputable def nonlinkedComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (candidateEncoding (D := D)) (nonlinked w hm R solve) := by
  let eg := MaintainedEquationChartMachine.resultEncoding
  let es := encoding (D := D)
  let en := ProductMachine.encoding es eg
  have hrun := MachineComposition.comp (MaintainedLinearRoundMachine.stepInputComputableInPolyTime w hm R solve hsolve)
    (NonlinkedLearningStepMachine.computableInPolyTime w hm solve hsolve)
  have hf := MachineComposition.comp hrun (productFirstTotalComputableInPolyTime finEncodingBoolBool en)
  have ht := MachineComposition.comp hrun (productSecondTotalComputableInPolyTime finEncodingBoolBool en)
  have hs := MachineComposition.comp ht (productFirstTotalComputableInPolyTime es eg)
  have hg := MachineComposition.comp (MachineComposition.comp ht (productSecondTotalComputableInPolyTime es eg))
    (productFirstTotalComputableInPolyTime finEncodingBoolBool MaintainedLinearChartMachine.encoding)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hg)

noncomputable def candidate (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : Candidate (D := D) :=
  if MaintainedLearningBranchMachine.isNonlinked w hm R solve store then nonlinked w hm R solve store
  else linked w hm R solve store

noncomputable def candidateComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (candidateEncoding (D := D)) (candidate w hm R solve) :=
  ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator
    (MaintainedLearningBranchMachine.isNonlinkedComputableInPolyTime w hm R solve hsolve)
    (nonlinkedComputableInPolyTime w hm R solve hsolve) (linkedComputableInPolyTime w hm R solve hsolve)

noncomputable def go (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : Bool :=
  (MaintainedEquationChartMachine.run w hm store).1 && !MaintainedLinearRoundMachine.full w hm solve store &&
    (candidate w hm R solve store).1 && (candidate w hm R solve store).2.2

noncomputable def goComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding finEncodingBoolBool (go w hm R solve) := by
  let es := encoding (D := D)
  let et := ProductMachine.encoding es finEncodingBoolBool
  have hgold := MachineComposition.comp (MaintainedEquationChartMachine.computableInPolyTime w hm)
    (productFirstTotalComputableInPolyTime finEncodingBoolBool MaintainedLinearChartMachine.encoding)
  have hnotfull := MachineComposition.comp (MaintainedLinearRoundMachine.fullComputableInPolyTime w hm solve hsolve)
    booleanNotComputableInPolyTime
  have hfirst := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hgold hnotfull)
    BooleanListMachine.andComputableInPolyTime
  have hc := candidateComputableInPolyTime w hm R solve hsolve
  have hf := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool et)
  have hnew := MachineComposition.comp (MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingBoolBool et))
    (productSecondTotalComputableInPolyTime es finEncodingBoolBool)
  have hthird := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfirst hf)
    BooleanListMachine.andComputableInPolyTime
  simpa only [go,Function.comp_def] using MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hthird hnew)
    BooleanListMachine.andComputableInPolyTime

noncomputable def next (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) : Store (D := D) :=
  if go w hm R solve store then (candidate w hm R solve store).2.1 else store

noncomputable def nextComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding encoding (next w hm R solve) := by
  let es := encoding (D := D)
  have hc := candidateComputableInPolyTime w hm R solve hsolve
  have ht := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding es finEncodingBoolBool))
  have hs := MachineComposition.comp ht (productFirstTotalComputableInPolyTime es finEncodingBoolBool)
  simpa only [next,Function.comp_def] using ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator
    (goComputableInPolyTime w hm R solve hsolve) hs (idComputableInPolyTime es)

theorem go_spec (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) :
    go w hm R solve store=true ↔ (MaintainedEquationChartMachine.run w hm store).1=true ∧
      MaintainedLinearRoundMachine.full w hm solve store=false ∧
      (candidate w hm R solve store).1=true ∧ (candidate w hm R solve store).2.2=true := by
  simp only [go,Bool.and_eq_true,Bool.not_eq_true',and_assoc]

theorem candidate_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) :
    (candidate w hm R solve store).2.1.2=store.2 := by
  unfold candidate
  split
  · change (NonlinkedLearningStepMachine.run w hm solve (store,MaintainedLinearRoundMachine.query w hm R solve store)).2.1.2=store.2
    exact NonlinkedLearningStepMachine.reference_unchanged w hm solve (store,MaintainedLinearRoundMachine.query w hm R solve store)
  · change (MaintainedMixedStepMachine.next w hm solve (MaintainedLinearRoundMachine.stepInput w hm R solve store)).2=store.2
    exact MaintainedMixedStepMachine.next_reference w hm solve (MaintainedLinearRoundMachine.stepInput w hm R solve store)

theorem next_reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (store : Store (D := D)) :
    (next w hm R solve store).2=store.2 := by
  unfold next
  split
  · exact candidate_reference w hm R solve store
  · rfl

end ImpDichotomy.Complexity.MaintainedImageRoundMachine
