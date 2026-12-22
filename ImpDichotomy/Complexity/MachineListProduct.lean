import ImpDichotomy.Complexity.MachineFixedTuples

/-! # Actual Cartesian products of two encoded lists

The right list is a stack-held mapping context. Both scans consume actual
encoded list items; arbitrary growing products are covered by the source
output-length bounds in the checked map compilers.
-/

namespace ImpDichotomy.Complexity.ListProductMachine

open Turing Computability MachineComposition

variable {A B : Type}

def row (pair : A × List B) : List (A × B) := pair.2.map (fun b => (pair.1,b))

noncomputable def rowComputableInPolyTime (ea : FinEncoding A) (eb : FinEncoding B) :
    TM2ComputableInPolyTime (ProductMachine.encoding ea (FoldMachine.listEncoding eb))
      (FoldMachine.listEncoding (ProductMachine.encoding ea eb)) row := by
  have hs := productSwapComputableInPolyTime eb ea
  have hm := encodedListMapWithContextComputableInPolyTime eb (ProductMachine.encoding ea eb) ea
    Prod.swap hs
  simpa only [Function.comp_def,row] using MachineComposition.comp
    (productSwapComputableInPolyTime ea (FoldMachine.listEncoding eb)) hm

noncomputable def computableInPolyTime (ea : FinEncoding A) (eb : FinEncoding B) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) (FoldMachine.listEncoding eb))
      (FoldMachine.listEncoding (ProductMachine.encoding ea eb)) (fun p : List A × List B => p.1.product p.2) := by
  have hm := encodedListMapWithContextComputableInPolyTime ea (FoldMachine.listEncoding (ProductMachine.encoding ea eb))
    (FoldMachine.listEncoding eb) row (rowComputableInPolyTime ea eb)
  simpa only [Function.comp_def,row,List.product,List.flatMap_def] using MachineComposition.comp hm
    (ListFlattenMachine.computableInPolyTime (ProductMachine.encoding ea eb))

end ImpDichotomy.Complexity.ListProductMachine
