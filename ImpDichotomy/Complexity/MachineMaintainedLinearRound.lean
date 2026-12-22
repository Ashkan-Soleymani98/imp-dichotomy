import ImpDichotomy.Complexity.MaintainedMixedStepCorrectness
import ImpDichotomy.Complexity.MachineCrucialRepresentativeQuery

/-!
# Actual current-chart coverage, maximal weakening, and cut round

Every prime chart is regenerated from the retained sparse equation store.
The maximal weakening program uses those exact anchors and directions; the
learner receives its literal first-minimal-representative query. The failed
named probe is recomputed at the final mask. Feasibility, coverage, selection,
and new feasibility remain separate flags.
-/

namespace ImpDichotomy.Complexity.MaintainedLinearRoundMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Input := MaintainedEquationChartMachine.Input (D := D)
abbrev MixedResult := Bool×(Bool×(Input (D := D)×(Bool×MaintainedLinearChartMachine.Data)))
abbrev Result := Bool×(Bool×((ScopedInstanceMachine.Data (D := D)×(Bool×CrucialFibreCoverageMachine.Probe (D := D)))×MixedResult (D := D)))
abbrev encoding := MaintainedEquationChartMachine.encoding (D := D)
def resultEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingBoolBool
    (ProductMachine.encoding (MaximalCrucialQueryMachine.reportEncoding (D := D)) (MaintainedMixedStepMachine.resultEncoding (D := D))))

noncomputable def reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) :
    MaintainedLinearChartMachine.Reference (D := D) :=
  (MaintainedEquationChartMachine.charts w hm input,input.2)

noncomputable def referenceComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime encoding (MaintainedLinearChartMachine.referenceEncoding (D := D)) (reference w hm) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MaintainedEquationChartMachine.chartsComputableInPolyTime w hm)
    (productSecondTotalComputableInPolyTime MaintainedEquationChartMachine.rowsEncoding (ScopedInstanceMachine.encoding (D := D)))

noncomputable def prepare (w : (Fin m→D)→D) (hm : 2 ≤ m) (input : Input (D := D)) :=
  MaintainedLinearChartMachine.prepare w hm (reference w hm input)

noncomputable def prepareComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) :
    TM2ComputableInPolyTime encoding (CrucialRoundMachine.referenceEncoding (D := D)) (prepare w hm) :=
  MachineComposition.comp (referenceComputableInPolyTime w hm) (MaintainedLinearChartMachine.prepareComputableInPolyTime w hm)

noncomputable def full (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : Bool :=
  CrucialFibreCoverageMachine.full solve (prepare w hm input)

noncomputable def fullComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding finEncodingBoolBool (full w hm solve) :=
  MachineComposition.comp (prepareComputableInPolyTime w hm) (CrucialFibreCoverageMachine.computableInPolyTime solve hsolve)

noncomputable def crucialState (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :=
  CrucialIterationMachine.run solve (MaximalCrucialQueryMachine.setup (R := R) w (prepare w hm input))

noncomputable def crucialStateComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (CrucialIterationMachine.encoding (D := D)) (crucialState w hm R solve) := by
  have hp := prepareComputableInPolyTime w hm
  have hs := MaximalCrucialQueryMachine.setupComputableInPolyTime (R := R) w
  have hsetup := MachineComposition.comp hp hs
  exact MachineComposition.comp hsetup (CrucialIterationMachine.computableInPolyTime solve hsolve)

noncomputable def query (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :=
  CrucialRepresentativeMachine.query (crucialState w hm R solve input)

noncomputable def queryComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (ScopedInstanceMachine.encoding (D := D)) (query w hm R solve) :=
  MachineComposition.comp (crucialStateComputableInPolyTime w hm R solve hsolve) CrucialRepresentativeMachine.queryComputableInPolyTime

noncomputable def stepInput (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : MaintainedMixedStepMachine.Input (D := D) :=
  (input,query w hm R solve input)

noncomputable def stepInputComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (MaintainedMixedStepMachine.encoding (D := D)) (stepInput w hm R solve) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator (idComputableInPolyTime encoding)
    (queryComputableInPolyTime w hm R solve hsolve)

noncomputable def mixed (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : MixedResult (D := D) :=
  MaintainedMixedStepMachine.run w hm solve (stepInput w hm R solve input)

noncomputable def mixedComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (MaintainedMixedStepMachine.resultEncoding (D := D)) (mixed w hm R solve) :=
  MachineComposition.comp (stepInputComputableInPolyTime w hm R solve hsolve) (MaintainedMixedStepMachine.computableInPolyTime w hm solve hsolve)

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) : Result (D := D) :=
  ((MaintainedEquationChartMachine.run w hm input).1,(full w hm solve input,
    (MaximalCrucialQueryMachine.report solve (crucialState w hm R solve input),mixed w hm R solve input)))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime encoding (resultEncoding (D := D)) (run w hm R solve) := by
  have hg := MachineComposition.comp (MaintainedEquationChartMachine.computableInPolyTime w hm)
    (productFirstTotalComputableInPolyTime finEncodingBoolBool MaintainedLinearChartMachine.encoding)
  have hr := MachineComposition.comp (crucialStateComputableInPolyTime w hm R solve hsolve)
    (MaximalCrucialQueryMachine.reportComputableInPolyTime solve hsolve)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hg
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator (fullComputableInPolyTime w hm solve hsolve)
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr (mixedComputableInPolyTime w hm R solve hsolve)))

theorem query_names (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :
    (query w hm R solve input).1=input.2.1 := by
  change (crucialState w hm R solve input).1.2.1=input.2.1
  rw [crucialState,CrucialIterationMachine.run_reference]
  rfl

theorem query_domains (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D)) :
    (query w hm R solve input).2.1=input.2.2.1 := by
  change (crucialState w hm R solve input).1.2.2.1=input.2.2.1
  rw [crucialState,CrucialIterationMachine.run_reference]
  rfl

theorem selected_rank_drop (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : Input (D := D))
    (hcolumns : ∀q : primePalette w hm,
      (ActiveLinearCoordinateMachine.columns w hm q.val input.2).Nodup)
    (hold : (mixed w hm R solve input).1=true)
    (hselected : (mixed w hm R solve input).2.1=true)
    (hnew : (mixed w hm R solve input).2.2.2.1=true) :
    MaintainedEquationChartMachine.rank w hm (mixed w hm R solve input).2.2.1 < MaintainedEquationChartMachine.rank w hm input :=
  MaintainedMixedStepMachine.selected_step_rank_drop w hm solve (stepInput w hm R solve input) hcolumns hold hselected hnew

end ImpDichotomy.Complexity.MaintainedLinearRoundMachine
