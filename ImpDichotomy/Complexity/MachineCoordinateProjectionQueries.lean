import ImpDichotomy.Complexity.MachineAffineLearning
import ImpDichotomy.Complexity.MachineListMapIndexedContext

/-! # Literal partial-coordinate queries for variable-length prime projections

Coordinate names and values live on stacks. A short value word is padded
with zero; all displayed names receive a pin. The caller supplies an actual
polynomial-time pin-query program, rather than an uncosted membership oracle.
-/

namespace ImpDichotomy.Complexity.CoordinateProjectionQueryMachine

open Turing Computability MachineComposition

variable {K F C : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev Pin := K×F
abbrev pinEncoding (ek : FinEncoding K) := ProductMachine.encoding ek (singletonEncoding F)
abbrev namesEncoding (ek : FinEncoding K) := FoldMachine.listEncoding ek
abbrev valuesEncoding := FoldMachine.listEncoding (singletonEncoding F)
def pinsEncoding (ek : FinEncoding K) := FoldMachine.listEncoding (pinEncoding (F := F) ek)
def contextEncoding (ek : FinEncoding K) (ec : FinEncoding C) :=
  ProductMachine.encoding (namesEncoding ek) ec
def inputEncoding (ek : FinEncoding K) (ec : FinEncoding C) :=
  ProductMachine.encoding (valuesEncoding (F := F)) (contextEncoding ek ec)

def entry (data : K×(ℕ×List F)) : Pin (K := K) (F := F) :=
  (data.1,data.2.2[data.2.1]?.getD 0)

noncomputable def entryComputableInPolyTime (ek : FinEncoding K) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding ek (ProductMachine.encoding finEncodingNatBool (valuesEncoding (F := F))))
      (pinEncoding (F := F) ek) entry := by
  let ev := valuesEncoding (F := F)
  have hk := productFirstTotalComputableInPolyTime ek (ProductMachine.encoding finEncodingNatBool ev)
  have ht := productSecondTotalComputableInPolyTime ek (ProductMachine.encoding finEncodingNatBool ev)
  have hi := MachineComposition.comp ht (productFirstTotalComputableInPolyTime finEncodingNatBool ev)
  have hv := MachineComposition.comp ht (productSecondTotalComputableInPolyTime finEncodingNatBool ev)
  have hlookup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hi)
    (ListIndexMachine.computableInPolyTime (singletonEncoding F))
  have hvalue := MachineComposition.comp hlookup (optionGetDComputableInPolyTime (singletonEncoding F) (0 : F))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hk hvalue

def pins (data : List K×List F) : List (Pin (K := K) (F := F)) :=
  IndexedContextMapMachine.mapFrom entry data.2 0 data.1

noncomputable def pinsComputableInPolyTime (ek : FinEncoding K) :
    TM2ComputableInPolyTime
      (ProductMachine.encoding (namesEncoding ek) (valuesEncoding (F := F)))
      (pinsEncoding (F := F) ek) pins :=
  IndexedContextMapMachine.computableInPolyTime ek (pinEncoding (F := F) ek)
    (valuesEncoding (F := F)) entry (entryComputableInPolyTime ek)

def query (solve : List (Pin (K := K) (F := F))×C→Bool)
    (data : List F×(List K×C)) : Bool := solve (pins (data.2.1,data.1),data.2.2)

noncomputable def computableInPolyTime (ek : FinEncoding K) (ec : FinEncoding C)
    (solve : List (Pin (K := K) (F := F))×C→Bool)
    (hsolve : TM2ComputableInPolyTime
      (ProductMachine.encoding (pinsEncoding (F := F) ek) ec) finEncodingBoolBool solve) :
    TM2ComputableInPolyTime (inputEncoding (F := F) ek ec) finEncodingBoolBool (query solve) := by
  let ev := valuesEncoding (F := F)
  have hv := productFirstTotalComputableInPolyTime ev (contextEncoding ek ec)
  have ht := productSecondTotalComputableInPolyTime ev (contextEncoding ek ec)
  have hn := MachineComposition.comp ht (productFirstTotalComputableInPolyTime (namesEncoding ek) ec)
  have hc := MachineComposition.comp ht (productSecondTotalComputableInPolyTime (namesEncoding ek) ec)
  have hp := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hv)
    (pinsComputableInPolyTime ek)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hc) hsolve

theorem pins_ofFn {n : ℕ} (names : Fin n→K) (values : Fin n→F) :
    pins (List.ofFn names,List.ofFn values)=List.ofFn (fun j => (names j,values j)) := by
  rw [pins,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [entry,Nat.zero_add,List.getElem?_ofFn,dif_pos j.isLt,Option.getD_some]

theorem query_ofFn {n : ℕ} (solve : List (Pin (K := K) (F := F))×C→Bool)
    (names : Fin n→K) (values : Fin n→F) (context : C) :
    query solve (List.ofFn values,(List.ofFn names,context))=
      solve (List.ofFn (fun j => (names j,values j)),context) := by
  rw [query,pins_ofFn]

end ImpDichotomy.Complexity.CoordinateProjectionQueryMachine
