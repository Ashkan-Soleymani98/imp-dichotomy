import ImpDichotomy.Complexity.MachineListTail
import ImpDichotomy.Complexity.MachineFindFirst
import ImpDichotomy.Complexity.MachineFiniteEncodedFunction
import ImpDichotomy.Complexity.MachineListMapIndexedContext

/-!
# Actual row cancellation over a fixed finite field

Field elements are fixed finite alphabet letters. Rows and pivot rows are
stack-held lists. Every dynamic coordinate lookup and coefficient update
is an actual checked machine invocation.
-/

namespace ImpDichotomy.Complexity.FiniteFieldRowMachine

open Turing Computability MachineComposition

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

abbrev RowData (F : Type) := F × List F
def scalarEncoding : FinEncoding F := singletonEncoding F
def coefficientsEncoding : FinEncoding (List F) := FoldMachine.listEncoding (scalarEncoding (F := F))
def rowEncoding : FinEncoding (RowData F) := ProductMachine.encoding (scalarEncoding (F := F)) coefficientsEncoding
def rowsEncoding : FinEncoding (List (RowData F)) := FoldMachine.listEncoding rowEncoding

def head (xs : List F) : F := xs[0]?.getD 0

noncomputable def headComputableInPolyTime :
    TM2ComputableInPolyTime (coefficientsEncoding (F := F)) scalarEncoding head := by
  have harg := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator
    (idComputableInPolyTime (coefficientsEncoding (F := F)))
    (constantEncodedComputableInPolyTime coefficientsEncoding finEncodingNatBool 0)
  exact MachineComposition.comp (MachineComposition.comp harg (ListIndexMachine.computableInPolyTime scalarEncoding))
    (optionGetDComputableInPolyTime scalarEncoding (0 : F))

def tripleEncoding : FinEncoding (F × (F × F)) :=
  ProductMachine.encoding scalarEncoding (ProductMachine.encoding scalarEncoding scalarEncoding)

noncomputable def ternaryComputableInPolyTime (f : F × (F × F) → F) :
    TM2ComputableInPolyTime tripleEncoding scalarEncoding f :=
  FiniteEncodedFunctionMachine.computableInPolyTime tripleEncoding scalarEncoding (0 : F) 0 f

def subtractProduct (arg : F × (F × F)) : F := arg.1-arg.2.1*arg.2.2

def entryContextEncoding : FinEncoding (F × List F) := ProductMachine.encoding scalarEncoding coefficientsEncoding
def entryEncoding : FinEncoding (F × (ℕ × (F × List F))) :=
  ProductMachine.encoding scalarEncoding (ProductMachine.encoding finEncodingNatBool entryContextEncoding)

def entry (arg : F × (ℕ × (F × List F))) : F :=
  arg.1-arg.2.2.1*(arg.2.2.2[arg.2.1]?.getD 0)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (entryEncoding (F := F)) scalarEncoding entry := by
  let ec := ProductMachine.encoding finEncodingNatBool (entryContextEncoding (F := F))
  have ha := productFirstTotalComputableInPolyTime (scalarEncoding (F := F)) ec
  have hc := productSecondTotalComputableInPolyTime (scalarEncoding (F := F)) ec
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool entryContextEncoding)
  have hctx := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool entryContextEncoding)
  have hf := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime scalarEncoding coefficientsEncoding)
  have hp := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime scalarEncoding coefficientsEncoding)
  have hget := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hi)
    (ListIndexMachine.computableInPolyTime scalarEncoding)
  have hv := MachineComposition.comp hget (optionGetDComputableInPolyTime scalarEncoding (0 : F))
  exact MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hv))
    (ternaryComputableInPolyTime subtractProduct)

def factor (arg : RowData F × RowData F) : F := head arg.1.2*(head arg.2.2)⁻¹

noncomputable def factorComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (rowEncoding (F := F)) rowEncoding) scalarEncoding factor := by
  have hr := productFirstTotalComputableInPolyTime (rowEncoding (F := F)) (rowEncoding (F := F))
  have hp := productSecondTotalComputableInPolyTime (rowEncoding (F := F)) (rowEncoding (F := F))
  have hrc := MachineComposition.comp hr (productSecondTotalComputableInPolyTime scalarEncoding coefficientsEncoding)
  have hpc := MachineComposition.comp hp (productSecondTotalComputableInPolyTime scalarEncoding coefficientsEncoding)
  have ha := MachineComposition.comp hrc headComputableInPolyTime
  have hb := MachineComposition.comp hpc headComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb)
    (FiniteEncodedFunctionMachine.computableInPolyTime (ProductMachine.encoding scalarEncoding scalarEncoding)
      scalarEncoding (0 : F) 0 (fun pair : F × F => pair.1*pair.2⁻¹))

def cancel (arg : RowData F × RowData F) : RowData F :=
  (arg.1.1-factor arg*arg.2.1,
    IndexedContextMapMachine.mapFrom entry (factor arg,arg.2.2.tail) 0 arg.1.2.tail)

noncomputable def cancelComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (rowEncoding (F := F)) rowEncoding) rowEncoding cancel := by
  have hr := productFirstTotalComputableInPolyTime (rowEncoding (F := F)) (rowEncoding (F := F))
  have hp := productSecondTotalComputableInPolyTime (rowEncoding (F := F)) (rowEncoding (F := F))
  have hb := MachineComposition.comp hr (productFirstTotalComputableInPolyTime scalarEncoding coefficientsEncoding)
  have hpb := MachineComposition.comp hp (productFirstTotalComputableInPolyTime scalarEncoding coefficientsEncoding)
  have hcoeff := MachineComposition.comp hr (productSecondTotalComputableInPolyTime scalarEncoding coefficientsEncoding)
  have hpcoeff := MachineComposition.comp hp (productSecondTotalComputableInPolyTime scalarEncoding coefficientsEncoding)
  have htail := MachineComposition.comp hcoeff (ListTailMachine.computableInPolyTime scalarEncoding)
  have hptail := MachineComposition.comp hpcoeff (ListTailMachine.computableInPolyTime scalarEncoding)
  have hf := factorComputableInPolyTime (F := F)
  have hrhs := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb
      (fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hpb))
    (ternaryComputableInPolyTime subtractProduct)
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hf hptail
  have hnew := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htail hctx)
    (IndexedContextMapMachine.computableInPolyTime scalarEncoding scalarEncoding entryContextEncoding entry entryComputableInPolyTime)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hrhs hnew

def nonzeroHead (row : RowData F) : Bool := decide (head row.2 ≠ 0)

noncomputable def nonzeroHeadComputableInPolyTime :
    TM2ComputableInPolyTime (rowEncoding (F := F)) finEncodingBoolBool nonzeroHead := by
  have hh := MachineComposition.comp (productSecondTotalComputableInPolyTime (scalarEncoding (F := F)) (coefficientsEncoding (F := F))) headComputableInPolyTime
  exact MachineComposition.comp hh
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (fun a : F => decide (a≠0)))

def pivot (rows : List (RowData F)) : RowData F := (FindFirstMachine.select nonzeroHead (0,[]) rows).2

noncomputable def pivotComputableInPolyTime :
    TM2ComputableInPolyTime (rowsEncoding (F := F)) rowEncoding pivot :=
  MachineComposition.comp (FindFirstMachine.computableInPolyTime rowEncoding (0,[]) nonzeroHead nonzeroHeadComputableInPolyTime)
    (productSecondTotalComputableInPolyTime finEncodingBoolBool rowEncoding)

def advance (rows : List (RowData F)) : List (RowData F) := rows.map (fun r => cancel (r,pivot rows))

noncomputable def advanceComputableInPolyTime :
    TM2ComputableInPolyTime (rowsEncoding (F := F)) rowsEncoding advance :=
  MachineComposition.comp
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator (idComputableInPolyTime rowsEncoding) pivotComputableInPolyTime)
    (encodedListMapWithContextComputableInPolyTime rowEncoding rowEncoding rowEncoding cancel cancelComputableInPolyTime)

end ImpDichotomy.Complexity.FiniteFieldRowMachine
