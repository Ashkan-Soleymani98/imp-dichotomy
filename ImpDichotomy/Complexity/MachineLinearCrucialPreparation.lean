import ImpDichotomy.Complexity.InitialLinearCoverage

/-!
# Actual mixed-prime initial Gaussian/coverage/maximal-query preparation

All three flags retain their literal meanings. Gaussian failure, full chart
coverage, and existence of a displayed failed final probe are separate
outputs. This is a checked preparation stage, not a complete terminal solver:
the learned equation and subsequent strict affine dimension drop are later
stages of the algorithm.
-/

namespace ImpDichotomy.Complexity.LinearCrucialPreparationMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def reference (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : MaintainedLinearChartMachine.Reference (D := D) :=
  (MaintainedLinearChartMachine.initialCharts w hm R raw,raw)

noncomputable def referenceComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (MaintainedLinearChartMachine.referenceEncoding (D := D)) (reference w hm R) :=
  fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (MaintainedLinearChartMachine.initialChartsComputableInPolyTime w hm R)
    (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)))

noncomputable def prepare (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (raw : ScopedInstanceMachine.Data (D := D)) : CrucialRoundMachine.Reference (D := D) :=
  MaintainedLinearChartMachine.prepare w hm (reference w hm R raw)

noncomputable def prepareComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
      (CrucialRoundMachine.referenceEncoding (D := D)) (prepare w hm R) :=
  MachineComposition.comp (referenceComputableInPolyTime w hm R)
    (MaintainedLinearChartMachine.prepareComputableInPolyTime w hm)

def resultEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingBoolBool (MaximalCrucialQueryMachine.reportEncoding (D := D)))

noncomputable def run (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool) (raw : ScopedInstanceMachine.Data (D := D)) :=
  ((ActiveMixedLinearOutputMachine.run w hm R raw).1,
    (CrucialFibreCoverageMachine.full solve (prepare w hm R raw),
      MaximalCrucialQueryMachine.run (R := R) w solve (prepare w hm R raw)))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) (run w hm R solve) := by
  have hg := MachineComposition.comp (ActiveMixedLinearOutputMachine.computableInPolyTime w hm R)
    (productFirstTotalComputableInPolyTime finEncodingBoolBool MixedPrimeAffineOutputMachine.blocksEncoding)
  have hp := prepareComputableInPolyTime w hm R
  have hf := MachineComposition.comp hp (CrucialFibreCoverageMachine.computableInPolyTime solve hsolve)
  have hmax := MachineComposition.comp hp (MaximalCrucialQueryMachine.computableInPolyTime (R := R) w solve hsolve)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hg
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hmax)

end ImpDichotomy.Complexity.LinearCrucialPreparationMachine
