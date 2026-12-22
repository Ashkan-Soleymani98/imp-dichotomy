import ImpDichotomy.Complexity.MachineMaintainedLinearCharts

/-! # Actual coordinate lookup in stack-held mixed-prime affine charts -/

namespace ImpDichotomy.Complexity.MaintainedLinearChartMachine

open Turing Computability MachineComposition Algebra LinearKernelWitnessCatalogue LinearEquationDictionary

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

abbrev Reference := Data×ScopedInstanceMachine.Data (D := D)
def referenceEncoding := ProductMachine.encoding encoding (ScopedInstanceMachine.encoding (D := D))
abbrev Context := LinearAffineProbeMachine.Probe×Reference (D := D)
def contextEncoding := ProductMachine.encoding LinearAffineProbeMachine.probeEncoding (referenceEncoding (D := D))
def valueInputEncoding := ProductMachine.encoding finEncodingNatBool (contextEncoding (D := D))
def pointInputEncoding := ProductMachine.encoding finEncodingNatBool (referenceEncoding (D := D))

noncomputable def pointValue (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ)
    (input : ℕ×Reference (D := D)) : ℕ :=
  let found := ListIndexOfMachine.indexOf (ActiveLinearCoordinateMachine.columns w hm p input.2.2,input.1)
  if found.1 then (lookup (input.2.1,p)).1[found.2]?.getD 0 else 0

noncomputable def pointValueComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (pointInputEncoding (D := D)) finEncodingNatBool (pointValue w hm p) := by
  let er := referenceEncoding (D := D)
  let es := ScopedInstanceMachine.encoding (D := D)
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool er
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool er
  have hcharts := MachineComposition.comp hc (productFirstTotalComputableInPolyTime encoding es)
  have hraw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime encoding es)
  have hcols := MachineComposition.comp hraw (ActiveLinearCoordinateMachine.columnsComputableInPolyTime w hm p)
  have hfound := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols hx)
    ListIndexOfMachine.natComputableInPolyTime
  have hflag := MachineComposition.comp hfound (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hindex := MachineComposition.comp hfound (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hchart := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcharts
    (constantEncodedComputableInPolyTime (pointInputEncoding (D := D)) finEncodingNatBool p)) lookupComputableInPolyTime
  have hpoint := MachineComposition.comp hchart (productFirstTotalComputableInPolyTime
    UnboundedParserMachine.natListEncoding directionWordsEncoding)
  have hget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hpoint hindex)
    (MachineComposition.comp (ListIndexMachine.computableInPolyTime finEncodingNatBool)
      (optionGetDComputableInPolyTime finEncodingNatBool 0))
  exact ConditionalMachine.branchComputableInPolyTime _ finEncodingNatBool ProductMachine.Symbol.separator hflag hget
    (constantEncodedComputableInPolyTime (pointInputEncoding (D := D)) finEncodingNatBool 0)

noncomputable def displacement (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ)
    (input : ℕ×Context (D := D)) : ℕ :=
  LinearAffineProbeMachine.displacement w hm p (input.1,(input.2.1,input.2.2.2))

noncomputable def displacementComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) :
    TM2ComputableInPolyTime (valueInputEncoding (D := D)) finEncodingNatBool (displacement w hm p) := by
  let er := referenceEncoding (D := D)
  let ep := LinearAffineProbeMachine.probeEncoding
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hp := MachineComposition.comp hc (productFirstTotalComputableInPolyTime ep er)
  have hr := MachineComposition.comp hc (productSecondTotalComputableInPolyTime ep er)
  have hraw := MachineComposition.comp hr (productSecondTotalComputableInPolyTime encoding (ScopedInstanceMachine.encoding (D := D)))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hraw))
    (LinearAffineProbeMachine.displacementComputableInPolyTime w hm p)

noncomputable def value (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) [Fact p.Prime]
    (input : ℕ×Context (D := D)) : ℕ :=
  ((pointValue w hm p (input.1,input.2.2) : ZMod p)+(displacement w hm p input : ZMod p)).val

noncomputable def valueComputableInPolyTime (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) [Fact p.Prime] :
    TM2ComputableInPolyTime (valueInputEncoding (D := D)) finEncodingNatBool (value w hm p) := by
  have hx := productFirstTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool (contextEncoding (D := D))
  have hr := MachineComposition.comp hc (productSecondTotalComputableInPolyTime
    LinearAffineProbeMachine.probeEncoding (referenceEncoding (D := D)))
  have hpoint := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hr)
    (pointValueComputableInPolyTime w hm p)
  have ha := MachineComposition.comp hpoint (NatPrimeResidueMachine.computableInPolyTime p)
  have hb := MachineComposition.comp (displacementComputableInPolyTime w hm p) (NatPrimeResidueMachine.computableInPolyTime p)
  have hadd := FiniteEncodedFunctionMachine.computableInPolyTime
    (ProductMachine.encoding (singletonEncoding (ZMod p)) (singletonEncoding (ZMod p)))
    (singletonEncoding (ZMod p)) (0 : ZMod p) 0 (fun pair : ZMod p×ZMod p=>pair.1+pair.2)
  exact MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb) hadd)
    (finiteInputFunctionComputableInPolyTime finEncodingNatBool false (fun a : ZMod p=>a.val))

theorem pointValue_absent (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) (input : ℕ×Reference (D := D))
    (h : input.1∉ActiveLinearCoordinateMachine.columns w hm p input.2.2) : pointValue w hm p input=0 := by
  simp only [pointValue,ListIndexOfMachine.indexOf_absent _ _ h,Bool.false_eq_true,ite_false]

theorem pointValue_get (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) (reference : Reference (D := D))
    (hn : (ActiveLinearCoordinateMachine.columns w hm p reference.2).Nodup)
    (i : Fin (ActiveLinearCoordinateMachine.columns w hm p reference.2).length) :
    pointValue w hm p ((ActiveLinearCoordinateMachine.columns w hm p reference.2).get i,reference)=
      ((lookup (reference.1,p)).1[i.val]?).getD 0 := by
  rw [pointValue,ListIndexOfMachine.indexOf_get _ hn i]
  rfl

theorem value_canonical (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) [Fact p.Prime]
    (input : ℕ×Context (D := D)) : ((value w hm p input : ZMod p)).val=value w hm p input := by
  unfold value
  rw [ZMod.natCast_zmod_val]

theorem value_absent (w : (Fin m→D)→D) (hm : 2 ≤ m) (p : ℕ) [Fact p.Prime]
    (input : ℕ×Context (D := D)) (h : input.1∉ActiveLinearCoordinateMachine.columns w hm p input.2.2.2) :
    value w hm p input=0 := by
  have hp : pointValue w hm p (input.1,input.2.2)=0 := pointValue_absent w hm p (input.1,input.2.2) h
  have hd : displacement w hm p input=0 :=
    LinearAffineProbeMachine.displacement_absent w hm p input.2.2.2 input.2.1 input.1 h
  rw [value,hp,hd]
  simp only [Nat.cast_zero,add_zero,ZMod.val_zero]

end ImpDichotomy.Complexity.MaintainedLinearChartMachine
