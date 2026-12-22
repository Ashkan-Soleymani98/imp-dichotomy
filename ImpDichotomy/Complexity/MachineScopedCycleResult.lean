import ImpDichotomy.Complexity.ScopedPaletteCycleTransport

/-! # Actual ambient-index decoding of the scoped cycle-check result

The ordinal returned by fixed-palette preprocessing is looked up in the
actual active-label list. Rejection and ok keep the exact zero placeholder.
All labels remain binary stack values, including malformed out-of-range data.
-/

namespace ImpDichotomy.Complexity.ScopedCycleResultMachine

open Turing Computability MachineComposition Algorithm

variable {D : Type} [Fintype D] [DecidableEq D] {R n : ℕ}

def encoding := ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (CycleConsistencyMachine.resultEncoding (D := D))

def relabel (data : ScopedInstanceMachine.Data (D := D) × CycleConsistencyMachine.Result (D := D)) : CycleConsistencyMachine.Result (D := D) :=
  (data.2.1,(data.2.2.1,
    ((if data.2.2.1 then (ScopedPaletteMachine.activeIndices data.1)[data.2.2.2.1]?.getD 0 else 0),data.2.2.2.2)))

noncomputable def relabelComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (CycleConsistencyMachine.resultEncoding (D := D)) relabel := by
  let eo := CycleConsistencyMachine.resultEncoding (D := D)
  let es := CycleSelectionMachine.encoding (D := D)
  let ep := ProductMachine.encoding finEncodingNatBool (DomainTableMachine.elementEncoding (D := D))
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) eo
  have ho := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) eo
  have hb := MachineComposition.comp ho (productFirstTotalComputableInPolyTime finEncodingBoolBool es)
  have hs := MachineComposition.comp ho (productSecondTotalComputableInPolyTime finEncodingBoolBool es)
  have hf := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool ep)
  have hp := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool ep)
  have hi := MachineComposition.comp hp (productFirstTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hv := MachineComposition.comp hp (productSecondTotalComputableInPolyTime finEncodingNatBool (DomainTableMachine.elementEncoding (D := D)))
  have hvars := MachineComposition.comp hr (ScopedPaletteMachine.activeIndicesComputableInPolyTime (D := D))
  have hl := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hvars hi)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hnum := MachineComposition.comp hl (optionGetDComputableInPolyTime finEncodingNatBool 0)
  have hindex := ConditionalMachine.branchComputableInPolyTime (encoding (D := D)) finEncodingNatBool .separator hf hnum
    (constantEncodedComputableInPolyTime (encoding (D := D)) finEncodingNatBool 0)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hb
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hindex hv))

noncomputable def check (raw : ScopedInstanceMachine.Data (D := D)) : CycleConsistencyMachine.Result (D := D) :=
  relabel (raw,ScopedPreprocessingMachine.cycle (R := R) raw)

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (CycleConsistencyMachine.resultEncoding (D := D)) (check (R := R)) :=
  MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (idComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)))
    (ScopedPreprocessingMachine.cycleComputableInPolyTime (R := R))) relabelComputableInPolyTime

omit [Fintype D] [DecidableEq D] in
theorem get_scopeData (S : Finset (Fin n)) (i : Fin S.card) :
    (ScopedTableMachine.scopeData S)[i.val]?.getD 0=((finiteScopeIndex S).symm i).val.val := by
  have hi : i.val<(ScopedTableMachine.scopeData S).length := by
    simpa only [ScopedTableMachine.scopeData,List.length_map,finiteScopeEnumeration_length] using i.isLt
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  simp only [ScopedTableMachine.scopeData,List.getElem_map]
  rfl

theorem relabel_codeResult (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw) (output : CSP.CycleCheckResult (Fin P.vars.card) D) :
    relabel (raw,CycleConsistencyMachine.codeResult Fin.val output)=CycleConsistencyMachine.codeResult
      (fun i => ((finiteScopeIndex P.vars).symm i).val.val) output := by
  cases output with
  | noSolution => rfl
  | ok => rfl
  | reduce i values =>
    simp only [relabel,CycleConsistencyMachine.codeResult,if_true,ScopedPaletteMachine.activeIndices_represents P raw hraw,get_scopeData]

theorem check_on_representation (P : CSP.ScopedInstance (Fin n) D) (hcard : P.BoundedArity R)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw) :
    check (R := R) raw=CycleConsistencyMachine.codeResult
      (fun i => ((finiteScopeIndex P.vars).symm i).val.val)
      (CSP.checkFiniteCycleConsistency (ScopedPaletteMachine.numberedInstance P hcard) (ScopedPaletteMachine.numberedDomains P)) := by
  rw [check,ScopedPreprocessingMachine.cycle_on_representation P hcard raw hraw,relabel_codeResult P raw hraw]

end ImpDichotomy.Complexity.ScopedCycleResultMachine
