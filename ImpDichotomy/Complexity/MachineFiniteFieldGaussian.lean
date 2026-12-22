import ImpDichotomy.Complexity.MachineFiniteFieldRows

/-! # A genuine polynomial-time column-elimination program over a fixed finite field -/

namespace ImpDichotomy.Complexity.FiniteFieldRowMachine

open Turing Computability MachineComposition

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem mapFrom_length {A B C : Type} (f : A × (ℕ × C) → B) (context : C)
    (start : ℕ) (xs : List A) : (IndexedContextMapMachine.mapFrom f context start xs).length=xs.length := by
  induction xs generalizing start with
  | nil => rfl
  | cons a xs ih => simp only [IndexedContextMapMachine.mapFrom,List.length_cons,ih]

theorem cancel_length (r p : RowData F) : (cancel (r,p)).2.length=r.2.tail.length :=
  mapFrom_length _ _ _ _

theorem row_encoding_length (r : RowData F) : ((rowEncoding (F := F)).encode r).length=2*r.2.length+2 := by
  rw [rowEncoding,ProductMachine.encoding_length]
  change 1+(FoldMachine.encodeList (singletonEncoding F) r.2).length+1=_
  rw [CertificateListMachine.encodeList_singleton,CertificateListMachine.recode_length]
  omega

theorem rows_encoding_length (rows : List (RowData F)) :
    ((rowsEncoding (F := F)).encode rows).length=(rows.map (fun r => 2*r.2.length+3)).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    change (FoldMachine.encodeList rowEncoding (r::rows)).length=_
    simp only [FoldMachine.encodeList_cons,List.length_append,List.length_map,List.length_cons,
      row_encoding_length,List.map_cons,List.sum_cons]
    change _+(rowsEncoding.encode rows).length+1=_
    rw [ih]
    omega

theorem advance_size_le (rows : List (RowData F)) :
    ((rowsEncoding (F := F)).encode (advance rows)).length ≤ (rowsEncoding.encode rows).length := by
  rw [rows_encoding_length,rows_encoding_length]
  unfold advance
  rw [List.map_map]
  apply List.sum_le_sum
  intro r hr
  change 2*(cancel (r,pivot rows)).2.length+3≤2*r.2.length+3
  rw [cancel_length,List.length_tail]
  omega

def step (arg : Unit × List (RowData F)) : List (RowData F) := advance arg.2

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit) (rowsEncoding (F := F))) rowsEncoding step :=
  MachineComposition.comp (productSecondTotalComputableInPolyTime (singletonEncoding Unit) rowsEncoding) advanceComputableInPolyTime

theorem fold_size_le (markers : List Unit) (rows : List (RowData F)) :
    ((rowsEncoding (F := F)).encode (FoldMachine.fold step markers rows)).length≤(rowsEncoding.encode rows).length := by
  induction markers generalizing rows with
  | nil => exact le_rfl
  | cons _ markers ih =>
    exact (ih (advance rows)).trans (advance_size_le rows)

theorem prefixSizeBound : FoldMachine.PrefixSizeBound (singletonEncoding Unit) (rowsEncoding (F := F)) step Polynomial.X := by
  intro markers initial before after hdecomp
  have hsize:=fold_size_le before initial
  have hinput:=ProductMachine.encoding_length (FoldMachine.listEncoding (singletonEncoding Unit)) rowsEncoding (markers,initial)
  dsimp only at hinput
  simp only [Polynomial.eval_X]
  change (rowsEncoding.encode (FoldMachine.fold step before initial)).length≤
    ((ProductMachine.encoding (FoldMachine.listEncoding (singletonEncoding Unit)) rowsEncoding).encode (markers,initial)).length
  omega

def finish (rows : List (RowData F)) : Bool := rows.all (fun r => decide (r.1=0))

noncomputable def finishComputableInPolyTime :
    TM2ComputableInPolyTime (rowsEncoding (F := F)) finEncodingBoolBool finish := by
  have hb := MachineComposition.comp (productFirstTotalComputableInPolyTime (scalarEncoding (F := F)) (coefficientsEncoding (F := F)))
    (finiteInputFunctionComputableInPolyTime finEncodingBoolBool false (fun a : F => decide (a=0)))
  have hm := encodedListMapComputableInPolyTime rowEncoding finEncodingBoolBool (fun r : RowData F => decide (r.1=0)) hb
  simpa only [Function.comp_def,List.all_map,id_eq,finish] using
    MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

def solve (arg : List Unit × List (RowData F)) : Bool := finish (FoldMachine.fold step arg.1 arg.2)

noncomputable def solveComputableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding (singletonEncoding Unit) (rowsEncoding (F := F)))
      finEncodingBoolBool solve :=
  MachineComposition.comp (foldComputableInPolyTime (singletonEncoding Unit) rowsEncoding step
    stepComputableInPolyTime Polynomial.X prefixSizeBound) finishComputableInPolyTime

end ImpDichotomy.Complexity.FiniteFieldRowMachine
