import ImpDichotomy.Complexity.MachineFinitePartitions
import ImpDichotomy.Complexity.MachineFindFirst
import ImpDichotomy.Complexity.MachineRationalRows
import ImpDichotomy.Complexity.MachinePairTables

/-! # Actual first-eligible-edge partition updates

Only a fixed labelled partition is a symbol. Edges, binary vertex indices,
the complete current state, and the selected update remain on stacks.
The ordered search scans the actual edge list and preserves its first-match
semantics. Out-of-range endpoints have the explicit absent-state fallback.
-/

namespace ImpDichotomy.Complexity.PartitionUpdateMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] [DecidableEq D] {k : ℕ}

abbrev Code := FinitePartitionMachine.Code D k
abbrev Edge := (ℕ × ℕ) × Finset (D × D)
abbrev State := List (Option (Code (D := D) (k := k)))
abbrev Update := ℕ × Option (Code (D := D) (k := k))
def elementEncoding := singletonEncoding (Option (Code (D := D) (k := k)))
def stateEncoding := FoldMachine.listEncoding (elementEncoding (D := D) (k := k))
def edgeEncoding := ProductMachine.encoding PairTableMachine.indicesEncoding (DomainTableMachine.elementEncoding (D := D × D))
def updateEncoding := ProductMachine.encoding finEncodingNatBool (elementEncoding (D := D) (k := k))
def edgeStateEncoding := ProductMachine.encoding (edgeEncoding (D := D)) (stateEncoding (D := D) (k := k))

def lookup (data : ℕ × State (D := D) (k := k)) : Option (Code (D := D) (k := k)) := data.2[data.1]?.getD none

noncomputable def lookupComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool (stateEncoding (D := D) (k := k)))
      (elementEncoding (D := D) (k := k)) lookup := by
  have hi := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool (stateEncoding (D := D) (k := k)))
    (ListIndexMachine.computableInPolyTime (elementEncoding (D := D) (k := k)))
  exact MachineComposition.comp hi (optionGetDComputableInPolyTime (elementEncoding (D := D) (k := k)) none)

def transfer (data : Option (Code (D := D) (k := k)) ×
    (Option (Code (D := D) (k := k)) × Finset (D × D))) : Option (Code (D := D) (k := k)) :=
  match data.1,data.2.1 with
  | some F,none => if FinitePartitionMachine.check (F,data.2.2) then some (FinitePartitionMachine.images (F,data.2.2)) else none
  | _,_ => none

noncomputable def transferComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (elementEncoding (D := D) (k := k))
      (ProductMachine.encoding (elementEncoding (D := D) (k := k)) (DomainTableMachine.elementEncoding (D := D × D))))
      (elementEncoding (D := D) (k := k)) transfer :=
  FiniteEncodedFunctionMachine.computableInPolyTime _ _ none none transfer

def candidate (data : Edge (D := D) × State (D := D) (k := k)) : Update (D := D) (k := k) :=
  (data.1.1.2,transfer (lookup (data.1.1.1,data.2),(lookup (data.1.1.2,data.2),data.1.2)))

noncomputable def candidateComputableInPolyTime :
    TM2ComputableInPolyTime (edgeStateEncoding (D := D) (k := k)) (updateEncoding (D := D) (k := k)) candidate := by
  have he := productFirstTotalComputableInPolyTime (edgeEncoding (D := D)) (stateEncoding (D := D) (k := k))
  have hs := productSecondTotalComputableInPolyTime (edgeEncoding (D := D)) (stateEncoding (D := D) (k := k))
  have hxy := MachineComposition.comp he (productFirstTotalComputableInPolyTime PairTableMachine.indicesEncoding (DomainTableMachine.elementEncoding (D := D × D)))
  have hr := MachineComposition.comp he (productSecondTotalComputableInPolyTime PairTableMachine.indicesEncoding (DomainTableMachine.elementEncoding (D := D × D)))
  have hx := MachineComposition.comp hxy (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hy := MachineComposition.comp hxy (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hsource := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hs) lookupComputableInPolyTime
  have htarget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hy hs) lookupComputableInPolyTime
  have hout := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hsource
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator htarget hr)) transferComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hy hout

def first (data : List (Edge (D := D)) × State (D := D) (k := k)) : Update (D := D) (k := k) :=
  (FindFirstMachine.select (fun u => u.2.isSome) (0,none) (data.1.map (fun e => candidate (e,data.2)))).2

noncomputable def firstComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding (edgeEncoding (D := D)))
      (stateEncoding (D := D) (k := k))) (updateEncoding (D := D) (k := k)) first := by
  have hm := encodedListMapWithContextComputableInPolyTime (edgeEncoding (D := D)) (updateEncoding (D := D) (k := k))
    (stateEncoding (D := D) (k := k)) candidate candidateComputableInPolyTime
  have hp := MachineComposition.comp
    (productSecondTotalComputableInPolyTime finEncodingNatBool (elementEncoding (D := D) (k := k)))
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (fun u : Option (Code (D := D) (k := k)) => u.isSome))
  have hf := MachineComposition.comp hm (FindFirstMachine.computableInPolyTime (updateEncoding (D := D) (k := k)) (0,none)
    (fun u => u.2.isSome) hp)
  exact MachineComposition.comp hf (productSecondTotalComputableInPolyTime finEncodingBoolBool (updateEncoding (D := D) (k := k)))

def entryEncoding := ProductMachine.encoding (elementEncoding (D := D) (k := k))
  (ProductMachine.encoding finEncodingNatBool (updateEncoding (D := D) (k := k)))

def entry (data : Option (Code (D := D) (k := k)) × (ℕ × Update (D := D) (k := k))) : Option (Code (D := D) (k := k)) :=
  if data.2.1=data.2.2.1 ∧ data.2.2.2.isSome then data.2.2.2 else data.1

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (D := D) (k := k)) (elementEncoding (D := D) (k := k)) entry := by
  have hold := productFirstTotalComputableInPolyTime (elementEncoding (D := D) (k := k))
    (ProductMachine.encoding finEncodingNatBool (updateEncoding (D := D) (k := k)))
  have ht := productSecondTotalComputableInPolyTime (elementEncoding (D := D) (k := k))
    (ProductMachine.encoding finEncodingNatBool (updateEncoding (D := D) (k := k)))
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool (updateEncoding (D := D) (k := k)))
  have hu := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool (updateEncoding (D := D) (k := k)))
  have hx := MachineComposition.comp hu (productFirstTotalComputableInPolyTime finEncodingNatBool (elementEncoding (D := D) (k := k)))
  have hnew := MachineComposition.comp hu (productSecondTotalComputableInPolyTime finEncodingNatBool (elementEncoding (D := D) (k := k)))
  have heq := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hx) natEqualityComputableInPolyTime
  have hsome := MachineComposition.comp hnew (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false
    (fun u : Option (Code (D := D) (k := k)) => u.isSome))
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator heq hsome) BooleanListMachine.andComputableInPolyTime
  simpa only [Function.comp_def,entry,Bool.and_eq_true,decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime (entryEncoding (D := D) (k := k)) (elementEncoding (D := D) (k := k)) .separator htest hnew hold

def apply (data : State (D := D) (k := k) × Update (D := D) (k := k)) : State (D := D) (k := k) :=
  IndexedContextMapMachine.mapFrom entry data.2 0 data.1

noncomputable def applyComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (stateEncoding (D := D) (k := k)) (updateEncoding (D := D) (k := k)))
      (stateEncoding (D := D) (k := k)) apply :=
  IndexedContextMapMachine.computableInPolyTime (elementEncoding (D := D) (k := k)) (elementEncoding (D := D) (k := k))
    (updateEncoding (D := D) (k := k)) entry entryComputableInPolyTime

omit [DecidableEq D] in
theorem stateEncoding_length (state : State (D := D) (k := k)) :
    ((stateEncoding (D := D) (k := k)).encode state).length=2*state.length := by
  change (FoldMachine.encodeList (singletonEncoding (Option (Code (D := D) (k := k)))) state).length=_
  rw [CertificateListMachine.encodeList_singleton,CertificateListMachine.recode_length]

theorem apply_length (data : State (D := D) (k := k) × Update (D := D) (k := k)) : (apply data).length=data.1.length := by
  have h := RationalRowMachine.mapFrom_ofFn entry data.2 0 data.1.length data.1.get
  rw [List.ofFn_get] at h
  rw [apply,h,List.length_ofFn]

end ImpDichotomy.Complexity.PartitionUpdateMachine
