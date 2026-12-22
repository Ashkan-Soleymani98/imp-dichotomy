import ImpDichotomy.Complexity.ScopedArcNormalizationContract
import ImpDichotomy.Complexity.ScopedCycleResultCorrectness
import ImpDichotomy.Complexity.ScopedDomainUpdateCorrectness
import ImpDichotomy.Complexity.IrreducibilityRepresentationCorrectness

/-! # Actual combined arc, cycle and irreducibility preprocessing step

The sole computational input premise is a total actual polynomial-time
program for the smaller-instance Boolean calls. All branching, restoration,
ambient-index decoding and domain changes are actual compiled machines.
An ok result certifies stable preprocessing, not satisfiability.
-/

namespace ImpDichotomy.Complexity.ScopedReductionStepMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {R k m : ℕ}

abbrev Result := Bool × (Bool × ScopedInstanceMachine.Data (D := D))
def resultEncoding := ProductMachine.encoding finEncodingBoolBool
  (ProductMachine.encoding finEncodingBoolBool (ScopedInstanceMachine.encoding (D := D)))
def finishEncoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (CycleConsistencyMachine.resultEncoding (D := D))

def finish (data : ScopedInstanceMachine.Data (D := D) × CycleConsistencyMachine.Result (D := D)) : Result (D := D) :=
  if data.2.1 then (true,(false,data.1)) else
    (false,(data.2.2.1,if data.2.2.1 then ScopedDomainUpdateMachine.update (data.1,data.2.2.2) else data.1))

noncomputable def finishComputableInPolyTime :
    TM2ComputableInPolyTime (finishEncoding (D := D)) (resultEncoding (D := D)) finish := by
  let er := ScopedInstanceMachine.encoding (D := D)
  let eo := CycleConsistencyMachine.resultEncoding (D := D)
  let es := CycleSelectionMachine.encoding (D := D)
  let eu := ScopedDomainUpdateMachine.updateEncoding (D := D)
  have hr := productFirstTotalComputableInPolyTime er eo
  have ho := productSecondTotalComputableInPolyTime er eo
  have hb := MachineComposition.comp ho (productFirstTotalComputableInPolyTime finEncodingBoolBool es)
  have hs := MachineComposition.comp ho (productSecondTotalComputableInPolyTime finEncodingBoolBool es)
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool eu)
  have hu := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool eu)
  have hupdated := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hr hu) ScopedDomainUpdateMachine.computableInPolyTime
  have hstate := ConditionalMachine.branchComputableInPolyTime (finishEncoding (D := D)) er .separator hf hupdated hr
  have ht := constantEncodedComputableInPolyTime (finishEncoding (D := D)) finEncodingBoolBool true
  have hfalse := constantEncodedComputableInPolyTime (finishEncoding (D := D)) finEncodingBoolBool false
  have hyes := fanoutComputableInPolyTime ProductMachine.Symbol.separator ht
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfalse hr)
  have hno := fanoutComputableInPolyTime ProductMachine.Symbol.separator hfalse
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hstate)
  exact ConditionalMachine.branchComputableInPolyTime (finishEncoding (D := D)) (resultEncoding (D := D)) .separator hb hyes hno

noncomputable def afterCycle (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Result (D := D) :=
  let report := ScopedCycleResultMachine.check (R := R) raw
  if report.1 || report.2.1 then finish (raw,report)
  else finish (raw,IrreducibilityCheckerMachine.check domain w solve raw)

noncomputable def afterCycleComputableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) (afterCycle (R := R) domain w solve) := by
  have hc := ScopedCycleResultMachine.computableInPolyTime (D := D) (R := R)
  have hb := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingBoolBool (CycleSelectionMachine.encoding (D := D)))
  have hs := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingBoolBool (CycleSelectionMachine.encoding (D := D)))
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool (ScopedDomainUpdateMachine.updateEncoding (D := D)))
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hf) ContextBooleanScanMachine.orComputableInPolyTime
  have hid := idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D))
  have hy := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hid hc) finishComputableInPolyTime
  have hi := IrreducibilityCheckerMachine.computableInPolyTime domain w solve hsolve
  have hn := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hid hi) finishComputableInPolyTime
  exact ConditionalMachine.branchComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) .separator htest hy hn

noncomputable def step (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool) (raw : ScopedInstanceMachine.Data (D := D)) : Result (D := D) :=
  let report := ScopedArcNormalizationMachine.normalize (R := R) raw
  if report.1 then (true,(false,report.2.1)) else afterCycle (R := R) domain w solve report.2.1

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (w : (Fin m → D) → D)
    (solve : ScopedInstanceMachine.Data (D := D) → Bool)
    (hsolve : TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) (step (R := R) domain w solve) := by
  have ha := ScopedArcNormalizationMachine.computableInPolyTime (D := D) (R := R)
  have hb := MachineComposition.comp ha (productFirstTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) finEncodingNatBool))
  have ht := MachineComposition.comp ha (productSecondTotalComputableInPolyTime finEncodingBoolBool
    (ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) finEncodingNatBool))
  have hr := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingNatBool)
  have hy := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool true)
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator
      (constantEncodedComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) finEncodingBoolBool false) hr)
  have hn := MachineComposition.comp hr (afterCycleComputableInPolyTime (R := R) domain w solve hsolve)
  exact ConditionalMachine.branchComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (resultEncoding (D := D)) .separator hb hy hn

end ImpDichotomy.Complexity.ScopedReductionStepMachine
