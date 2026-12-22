import ImpDichotomy.Complexity.MaintainedCrucialTerminalCertificate

/-! # Actual polynomial writer for representatives and the recomputed final probe -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

noncomputable def certificateReport (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (input : Reference (D := D)) :
    ScopedInstanceMachine.Data (D := D) × (Bool × CrucialFibreCoverageMachine.Probe (D := D)) :=
  let state := crucialState w hm R input.1 solve input.2
  (CrucialRepresentativeMachine.query state,(MaximalCrucialQueryMachine.report solve state).2)

noncomputable def crucialStateComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (referenceEncoding (D := D)) (CrucialIterationMachine.encoding (D := D))
      (fun input : Reference (D := D) => crucialState w hm R input.1 solve input.2) :=
  by
    have hp := prepareComputableInPolyTime w hm
    have hs := MaximalCrucialQueryMachine.setupComputableInPolyTime (R := R) w
    have hi := MachineComposition.comp hp hs
    exact MachineComposition.comp hi (CrucialIterationMachine.computableInPolyTime solve hsolve)

noncomputable def certificateReportComputableInPolyTime (w : (Fin m → D) → D) (hm : 2 ≤ m) (R : ℕ)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (referenceEncoding (D := D)) (MaximalCrucialQueryMachine.reportEncoding (D := D))
      (certificateReport w hm R solve) := by
  have hs := crucialStateComputableInPolyTime w hm R solve hsolve
  have hrows := MachineComposition.comp hs CrucialRepresentativeMachine.queryComputableInPolyTime
  have hreport := MachineComposition.comp hs (MaximalCrucialQueryMachine.reportComputableInPolyTime solve hsolve)
  have hprobe := MachineComposition.comp hreport (productSecondTotalComputableInPolyTime
    (ScopedInstanceMachine.encoding (D := D)) (CrucialFibreCoverageMachine.outsideEncoding (D := D)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hprobe

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
