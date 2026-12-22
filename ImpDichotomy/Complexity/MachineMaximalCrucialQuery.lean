import ImpDichotomy.Complexity.CrucialIterationCorrectness
import ImpDichotomy.Complexity.MachineAllLocalWeakenings

/-!
# Actual fixed-pool maximal-query program and a recomputed omitted probe

The input includes a literal list of class-fibre probes. Their relationship
to a maintained affine chart is a semantic obligation, not a runtime oracle.
Every constraint from the finite local weakening pool is initially enabled.
The final failed probe is recomputed after all accepted weakening rounds.
-/

namespace ImpDichotomy.Complexity.MaximalCrucialQueryMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R m : ℕ}

def initialMask (input : CrucialRoundMachine.Reference (D := D)×List (CrucialMaskMachine.Clause (D := D))) :
    CrucialRoundMachine.Input (D := D) := (input.1,input.2.map (fun c=>(true,c)))

noncomputable def initialMaskComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (CrucialRoundMachine.referenceEncoding (D := D))
        (PartitionEdgeMachine.constraintsEncoding (D := D)))
      (CrucialRoundMachine.encoding (D := D)) initialMask := by
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let er := CrucialRoundMachine.referenceEncoding (D := D)
  let el := PartitionEdgeMachine.constraintsEncoding (D := D)
  have href := productFirstTotalComputableInPolyTime er el
  have hlist := productSecondTotalComputableInPolyTime er el
  have hentry := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime ec finEncodingBoolBool true) (idComputableInPolyTime ec)
  have hmask := MachineComposition.comp hlist
    (encodedListMapComputableInPolyTime ec (CrucialMaskMachine.elementEncoding (D := D)) (fun c=>(true,c)) hentry)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator href hmask

noncomputable def setup (w : (Fin m→D)→D) (input : CrucialRoundMachine.Reference (D := D)) :
    CrucialRoundMachine.Input (D := D) := initialMask (input,LocalWeakeningMachine.available (R := R) w input.2)

noncomputable def setupComputableInPolyTime (w : (Fin m→D)→D) :
    TM2ComputableInPolyTime (CrucialRoundMachine.referenceEncoding (D := D)) (CrucialRoundMachine.encoding (D := D))
      (setup (R := R) w) := by
  have hraw := productSecondTotalComputableInPolyTime (CrucialFibreCoverageMachine.probesEncoding (D := D))
    (ScopedInstanceMachine.encoding (D := D))
  have hpool := MachineComposition.comp hraw (LocalWeakeningMachine.availableComputableInPolyTime (R := R) w)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (idComputableInPolyTime (CrucialRoundMachine.referenceEncoding (D := D))) hpool)
    initialMaskComputableInPolyTime

def query (state : CrucialIterationMachine.State (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  CrucialMaskMachine.query (state.1.2,state.2.2)

noncomputable def queryComputableInPolyTime :
    TM2ComputableInPolyTime (CrucialIterationMachine.encoding (D := D)) (ScopedInstanceMachine.encoding (D := D)) query := by
  let er := CrucialRoundMachine.referenceEncoding (D := D)
  let em := CrucialMaskMachine.encoding (D := D)
  let et := CrucialRoundMachine.resultEncoding (D := D)
  have href := productFirstTotalComputableInPolyTime er et
  have hraw := MachineComposition.comp href (productSecondTotalComputableInPolyTime
    (CrucialFibreCoverageMachine.probesEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
  have ht := productSecondTotalComputableInPolyTime er et
  have hmask := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingBoolBool em)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hraw hmask)
    CrucialMaskMachine.queryComputableInPolyTime

def reportEncoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D))
  (CrucialFibreCoverageMachine.outsideEncoding (D := D))

def report (solve : ScopedInstanceMachine.Data (D := D)→Bool) (state : CrucialIterationMachine.State (D := D)) :
    ScopedInstanceMachine.Data (D := D)×(Bool×CrucialFibreCoverageMachine.Probe (D := D)) :=
  (query state,CrucialFibreCoverageMachine.outside solve (state.1.1,query state))

noncomputable def reportComputableInPolyTime (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (CrucialIterationMachine.encoding (D := D)) (reportEncoding (D := D)) (report solve) := by
  have href := productFirstTotalComputableInPolyTime (CrucialRoundMachine.referenceEncoding (D := D))
    (CrucialRoundMachine.resultEncoding (D := D))
  have hp := MachineComposition.comp href (productFirstTotalComputableInPolyTime
    (CrucialFibreCoverageMachine.probesEncoding (D := D)) (ScopedInstanceMachine.encoding (D := D)))
  have houtside := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp queryComputableInPolyTime)
    (CrucialFibreCoverageMachine.outsideComputableInPolyTime solve hsolve)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator queryComputableInPolyTime houtside

noncomputable def run (w : (Fin m→D)→D) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (input : CrucialRoundMachine.Reference (D := D)) :=
  report solve (CrucialIterationMachine.run solve (setup (R := R) w input))

noncomputable def computableInPolyTime (w : (Fin m→D)→D) (solve : ScopedInstanceMachine.Data (D := D)→Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (CrucialRoundMachine.referenceEncoding (D := D)) (reportEncoding (D := D))
      (run (R := R) w solve) :=
  MachineComposition.comp (MachineComposition.comp (setupComputableInPolyTime (R := R) w)
    (CrucialIterationMachine.computableInPolyTime solve hsolve)) (reportComputableInPolyTime solve hsolve)

theorem report_failed_probe (solve : ScopedInstanceMachine.Data (D := D)→Bool) (input : CrucialRoundMachine.Input (D := D))
    (h : CrucialFibreCoverageMachine.full solve (input.1.1,CrucialMaskMachine.query (input.1.2,input.2))=false) :
    let result := report solve (CrucialIterationMachine.run solve input)
    result.2.1=true ∧ result.2.2∈input.1.1 ∧
      solve (LinearFibreMachine.fibre (result.1,result.2.2))=false := by
  have hbad := CrucialIterationMachine.run_notFull solve input h
  have hspec := CrucialFibreCoverageMachine.outside_spec solve _ _ hbad
  simpa only [report,query,CrucialIterationMachine.run_reference] using hspec

end ImpDichotomy.Complexity.MaximalCrucialQueryMachine
