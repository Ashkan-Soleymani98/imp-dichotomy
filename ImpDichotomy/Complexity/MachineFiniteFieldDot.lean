import ImpDichotomy.Complexity.MachineFiniteFieldSum
import ImpDichotomy.Complexity.MachineFiniteEncodedFunction
import ImpDichotomy.Complexity.AffineEquationTransport

/-! # Actual finite-field word dot products with zero-padded lookup -/

namespace ImpDichotomy.Complexity.FiniteFieldDotMachine

open Turing Computability MachineComposition

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev scalarEncoding := singletonEncoding F
abbrev vectorEncoding := FoldMachine.listEncoding (scalarEncoding (F := F))
def inputEncoding := ProductMachine.encoding (vectorEncoding (F := F)) (vectorEncoding (F := F))
def entryEncoding := ProductMachine.encoding (scalarEncoding (F := F))
  (ProductMachine.encoding finEncodingNatBool (vectorEncoding (F := F)))

def entry (input : F × (ℕ × List F)) : F := input.1*input.2.2[input.2.1]?.getD 0

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (F := F)) (scalarEncoding (F := F)) entry := by
  have ha:=productFirstTotalComputableInPolyTime (scalarEncoding (F := F)) (ProductMachine.encoding finEncodingNatBool (vectorEncoding (F := F)))
  have hc:=productSecondTotalComputableInPolyTime (scalarEncoding (F := F)) (ProductMachine.encoding finEncodingNatBool (vectorEncoding (F := F)))
  have hi:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool (vectorEncoding (F := F)))
  have hv:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool (vectorEncoding (F := F)))
  have hb:=MachineComposition.comp (MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hi)
    (ListIndexMachine.computableInPolyTime (scalarEncoding (F := F))))
    (optionGetDComputableInPolyTime (scalarEncoding (F := F)) (0 : F))
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb)
    (FiniteEncodedFunctionMachine.computableInPolyTime
      (ProductMachine.encoding (scalarEncoding (F := F)) (scalarEncoding (F := F))) (scalarEncoding (F := F))
      (0 : F) 0 (fun pair : F × F => pair.1*pair.2))

def dot (input : List F × List F) : F :=
  (IndexedContextMapMachine.mapFrom entry input.2 0 input.1).sum

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (inputEncoding (F := F)) (scalarEncoding (F := F)) dot :=
  MachineComposition.comp (IndexedContextMapMachine.computableInPolyTime (scalarEncoding (F := F)) (scalarEncoding (F := F))
    (vectorEncoding (F := F)) entry entryComputableInPolyTime) FiniteFieldRowMachine.sumComputableInPolyTime

theorem dot_ofFn {n : ℕ} (a x : Fin n → F) :
    dot (List.ofFn a,List.ofFn x)=AffineEquationTransport.dot a x := by
  rw [dot,RationalRowMachine.mapFrom_ofFn,List.sum_ofFn]
  simp only [entry,Nat.zero_add,List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.getD_some,AffineEquationTransport.dot]

end ImpDichotomy.Complexity.FiniteFieldDotMachine
