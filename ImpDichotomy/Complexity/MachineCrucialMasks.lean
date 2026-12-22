import ImpDichotomy.Complexity.MachineScopedWeakening
import ImpDichotomy.Complexity.MachineContextBooleanScans
import ImpDichotomy.Complexity.MachineScopedInstanceProjection

/-! # Actual enabled-clause masks and minimal-weakening scans -/

namespace ImpDichotomy.Complexity.CrucialMaskMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Clause := ScopedTableMachine.ConstraintData (D := D)
abbrev Tagged := Bool×Clause (D := D)
abbrev State := List (Tagged (D := D))
def elementEncoding := ProductMachine.encoding finEncodingBoolBool (ScopedTableMachine.constraintEncoding (D := D))
def encoding := FoldMachine.listEncoding (elementEncoding (D := D))

def piece (tagged : Tagged (D := D)) : List (Clause (D := D)) := if tagged.1 then [tagged.2] else []

noncomputable def pieceComputableInPolyTime :
    TM2ComputableInPolyTime (elementEncoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)) piece := by
  have hf := productFirstTotalComputableInPolyTime finEncodingBoolBool (ScopedTableMachine.constraintEncoding (D := D))
  have hc := productSecondTotalComputableInPolyTime finEncodingBoolBool (ScopedTableMachine.constraintEncoding (D := D))
  have hy := MachineComposition.comp hc (FoldMachine.singletonComputableInPolyTime (ScopedTableMachine.constraintEncoding (D := D)))
  have hn := constantEncodedComputableInPolyTime (elementEncoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)) []
  exact ConditionalMachine.branchComputableInPolyTime _ _ ProductMachine.Symbol.separator hf hy hn

def rows (state : State (D := D)) : List (Clause (D := D)) := state.flatMap piece

noncomputable def rowsComputableInPolyTime :
    TM2ComputableInPolyTime (encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D)) rows :=
  ListFlattenMachine.flatMapComputableInPolyTime (elementEncoding (D := D))
    (ScopedTableMachine.constraintEncoding (D := D)) piece pieceComputableInPolyTime

theorem mem_rows (state : State (D := D)) (c : Clause (D := D)) :
    c∈rows state ↔ (true,c)∈state := by
  simp only [rows,List.mem_flatMap]
  constructor
  · rintro ⟨⟨enabled,d⟩,hm,hc⟩
    cases enabled
    · simp only [piece,Bool.false_eq_true,if_false,List.not_mem_nil] at hc
    · simp only [piece,if_true,List.mem_singleton] at hc
      exact hc ▸ hm
  · intro h
    exact ⟨(true,c),h,by simp only [piece,if_true,List.mem_singleton]⟩

def query (input : ScopedInstanceMachine.Data (D := D)×State (D := D)) : ScopedInstanceMachine.Data (D := D) :=
  (input.1.1,(input.1.2.1,rows input.2))

noncomputable def queryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (ScopedInstanceMachine.encoding (D := D)) (encoding (D := D)))
      (ScopedInstanceMachine.encoding (D := D)) query := by
  have hr := productFirstTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (encoding (D := D))
  have hm := productSecondTotalComputableInPolyTime (ScopedInstanceMachine.encoding (D := D)) (encoding (D := D))
  have hv := MachineComposition.comp hr (productFirstTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have ht := MachineComposition.comp hr (productSecondTotalComputableInPolyTime FiniteSupportMachine.encoding
    (ProductMachine.encoding (DomainTableMachine.encoding (D := D)) (PartitionEdgeMachine.constraintsEncoding (D := D))))
  have hd := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (DomainTableMachine.encoding (D := D))
    (PartitionEdgeMachine.constraintsEncoding (D := D)))
  have hc := MachineComposition.comp hm rowsComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hv
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hc)

abbrev MinimalContext := Clause (D := D)×List (Finset D)
def minimalContextEncoding := ProductMachine.encoding (ScopedTableMachine.constraintEncoding (D := D)) (DomainTableMachine.encoding (D := D))
def testEncoding := ProductMachine.encoding (elementEncoding (D := D)) (minimalContextEncoding (D := D))

def minimalTest (input : Tagged (D := D)×MinimalContext (D := D)) : Bool :=
  !input.1.1 || !ScopedWeakeningMachine.weaker (input.2.1,(input.1.2,input.2.2)) ||
    ScopedWeakeningMachine.weaker (input.1.2,(input.2.1,input.2.2))

noncomputable def minimalTestComputableInPolyTime :
    TM2ComputableInPolyTime (testEncoding (D := D)) finEncodingBoolBool minimalTest := by
  let ec := ScopedTableMachine.constraintEncoding (D := D)
  let ed := DomainTableMachine.encoding (D := D)
  let es := elementEncoding (D := D)
  let et := minimalContextEncoding (D := D)
  have hr := productFirstTotalComputableInPolyTime es et
  have hc := productSecondTotalComputableInPolyTime es et
  have hb := MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingBoolBool ec)
  have hj := MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingBoolBool ec)
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime ec ed)
  have hd := MachineComposition.comp hc (productSecondTotalComputableInPolyTime ec ed)
  have hji := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hd)) ScopedWeakeningMachine.computableInPolyTime
  have hij := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hj hc)
    ScopedWeakeningMachine.computableInPolyTime
  have hbools := fanoutComputableInPolyTime ProductMachine.Symbol.separator hb
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hji hij)
  exact MachineComposition.comp hbools (FinitePredicateMachine.computableInPolyTime
    (ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding finEncodingBoolBool finEncodingBoolBool))
    (fun bits : Bool×(Bool×Bool) => !bits.1 || !bits.2.1 || bits.2.2))

def minimal (input : State (D := D)×MinimalContext (D := D)) : Bool :=
  input.1.all (fun tagged => minimalTest (tagged,input.2))

noncomputable def minimalComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (encoding (D := D)) (minimalContextEncoding (D := D)))
      finEncodingBoolBool minimal :=
  ContextBooleanScanMachine.allComputableInPolyTime (elementEncoding (D := D))
    (minimalContextEncoding (D := D)) minimalTest minimalTestComputableInPolyTime

end ImpDichotomy.Complexity.CrucialMaskMachine
