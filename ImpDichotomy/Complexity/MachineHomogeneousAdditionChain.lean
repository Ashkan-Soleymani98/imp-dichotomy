import ImpDichotomy.Reduction.Homogeneous.AdditionChains
import ImpDichotomy.Complexity.MachineNatDivision
import ImpDichotomy.Complexity.MachineListMapIndexedContext
import ImpDichotomy.Complexity.MachineListFlatten
import ImpDichotomy.Complexity.MachineNatEquality
import ImpDichotomy.Complexity.MachineRationalRows

/-! # An actual binary writer for addition-chain rows

The indexed scan traverses MSB digits. Fresh names use checked binary
arithmetic. There is no loop indexed by the numeric coefficient value.
-/

namespace ImpDichotomy.Complexity.HomogeneousAdditionChainMachine

open Turing Computability MachineComposition
open Reduction.Homogeneous.AdditionChains

abbrev Context := ℕ × ℕ × ℕ
def contextEncoding : FinEncoding Context := ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
abbrev rowEncoding := contextEncoding
def rowsEncoding := FoldMachine.listEncoding rowEncoding
def digitEncoding := ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding finEncodingNatBool contextEncoding)
def inputEncoding := ProductMachine.encoding finEncodingNatBool contextEncoding

def digit (data : Bool × (ℕ × Context)) : List (ℕ × ℕ × ℕ) :=
  let (bit,i,z,u,base):=(data.1,data.2.1,data.2.2.1,data.2.2.2.1,data.2.2.2.2)
  let before:=if i=0 then z else base+2*i-1
  [(before,before,base+2*i),(base+2*i,(if bit then u else z),base+2*i+1)]

noncomputable def digitComputableInPolyTime : TM2ComputableInPolyTime digitEncoding rowsEncoding digit := by
  have hb:=productFirstTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding finEncodingNatBool contextEncoding)
  have hr:=productSecondTotalComputableInPolyTime finEncodingBoolBool (ProductMachine.encoding finEncodingNatBool contextEncoding)
  have hi:=MachineComposition.comp hr (productFirstTotalComputableInPolyTime finEncodingNatBool contextEncoding)
  have hc:=MachineComposition.comp hr (productSecondTotalComputableInPolyTime finEncodingNatBool contextEncoding)
  have hz:=MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool))
  have hub:=MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool (ProductMachine.encoding finEncodingNatBool finEncodingNatBool))
  have hu:=MachineComposition.comp hub (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hbase:=MachineComposition.comp hub (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hzero:=constantEncodedComputableInPolyTime digitEncoding finEncodingNatBool 0
  have hone:=constantEncodedComputableInPolyTime digitEncoding finEncodingNatBool 1
  have htwo:=constantEncodedComputableInPolyTime digitEncoding finEncodingNatBool 2
  have htwice:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hi) NatDivisionMachine.mulComputableInPolyTime
  have hd:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hbase htwice) NatDivisionMachine.addComputableInPolyTime
  have hn:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hone) NatDivisionMachine.addComputableInPolyTime
  have hp:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hone) NatDivisionMachine.subComputableInPolyTime
  have hiszero:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hzero) natEqualityComputableInPolyTime
  have hprev:=ConditionalMachine.branchComputableInPolyTime digitEncoding finEncodingNatBool .separator hiszero hz hp
  have hadd:=ConditionalMachine.branchComputableInPolyTime digitEncoding finEncodingNatBool .separator hb hu hz
  have hrow1:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hprev (fanoutComputableInPolyTime ProductMachine.Symbol.separator hprev hd)
  have hrow2:=fanoutComputableInPolyTime ProductMachine.Symbol.separator hd (fanoutComputableInPolyTime ProductMachine.Symbol.separator hadd hn)
  have hl1:=MachineComposition.comp hrow1 (FoldMachine.singletonComputableInPolyTime rowEncoding)
  have hl2:=MachineComposition.comp hrow2 (FoldMachine.singletonComputableInPolyTime rowEncoding)
  simpa [Function.comp_def,digit] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl1 hl2) (FoldMachine.appendComputableInPolyTime rowEncoding)

def write (data : ℕ × Context) : List (ℕ × ℕ × ℕ) :=
  (IndexedContextMapMachine.mapFrom digit data.2 0 (digits data.1)).flatten

noncomputable def computableInPolyTime : TM2ComputableInPolyTime inputEncoding rowsEncoding write := by
  have hn:=productFirstTotalComputableInPolyTime finEncodingNatBool contextEncoding
  have hc:=productSecondTotalComputableInPolyTime finEncodingNatBool contextEncoding
  have hbits:=MachineComposition.comp hn NatDivisionMachine.msbDigitsComputableInPolyTime
  have hm:=MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hbits hc)
    (IndexedContextMapMachine.computableInPolyTime finEncodingBoolBool rowsEncoding contextEncoding digit digitComputableInPolyTime)
  exact MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime rowEncoding)

def name (z u s fresh : ℕ) : Wire → ℕ
  | .inl .zero => z
  | .inl .input => u
  | .inl .output => s
  | .inr k => fresh+k

def renameRow {A B : Type} (f : A → B) (r : Row A) : Row B := (f r.1,f r.2.1,f r.2.2)

theorem name_select (z u s fresh : ℕ) (bit : Bool) (v : Wire) :
    name z u s fresh (if bit then v else zero)=(if bit then name z u s fresh v else z) := by
  cases bit <;> rfl

theorem write_eq_named (n z u fresh : ℕ) : write (n,(z,u,fresh))=
    (chain (digits n) input 0).map (renameRow (name z u 0 fresh)) := by
  have hm:=RationalRowMachine.mapFrom_ofFn digit (z,u,fresh) 0 (digits n).length (digits n).get
  rw [List.ofFn_get] at hm
  rw [write,hm,chain,List.map_flatten,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_def,Nat.zero_add,digitRows,List.map_cons,List.map_nil,renameRow,name_select]
  by_cases hi : i.val=0
  · simp [name,input,aux,zero,digit,previous,hi]
  · have h : fresh+(2*i.val-1)=fresh+2*i.val-1 := by omega
    simp [name,input,aux,zero,digit,previous,hi,h,Nat.add_assoc]

theorem write_length (n z u fresh : ℕ) : (write (n,(z,u,fresh))).length=2*n.size := by
  rw [write_eq_named,List.length_map,chain_length]
  simp only [digits,List.length_reverse,PrefixCodec.encodeNat_length]

end ImpDichotomy.Complexity.HomogeneousAdditionChainMachine
