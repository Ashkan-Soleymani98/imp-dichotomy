import ImpDichotomy.Complexity.MachineListMap

/-! # Actual polynomial-time flattening and filter-map of encoded lists -/

namespace ImpDichotomy.Complexity.ListFlattenMachine

open Turing Computability MachineComposition

def letter {G : Type} : FoldMachine.ListSymbol (FoldMachine.ListSymbol G) → Option (FoldMachine.ListSymbol G)
  | .data g => some g
  | .separator => none

theorem flatten_encode {A : Type} (ea : FinEncoding A) (lists : List (List A)) :
    (FoldMachine.encodeList (FoldMachine.listEncoding ea) lists).filterMap letter =
      FoldMachine.encodeList ea lists.flatten := by
  induction lists with
  | nil => rfl
  | cons xs lists ih =>
    simp only [FoldMachine.encodeList_cons, List.filterMap_append, List.filterMap_cons,
      List.filterMap_map, Function.comp_def, letter, List.filterMap_some, ih,
      List.flatten_cons, FoldMachine.encodeList_append]
    rfl

noncomputable def computableInPolyTime {A : Type} (ea : FinEncoding A) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding (FoldMachine.listEncoding ea))
      (FoldMachine.listEncoding ea) List.flatten :=
  encodedFilterMapComputableInPolyTime _ _ List.flatten letter .separator (flatten_encode ea)

noncomputable def flatMapComputableInPolyTime {A B : Type} (ea : FinEncoding A) (eb : FinEncoding B)
    (f : A → List B) (hf : TM2ComputableInPolyTime ea (FoldMachine.listEncoding eb) f) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea) (FoldMachine.listEncoding eb)
      (fun xs => xs.flatMap f) := by
  have h := MachineComposition.comp (encodedListMapComputableInPolyTime ea (FoldMachine.listEncoding eb) f hf)
    (computableInPolyTime eb)
  simpa only [Function.comp_def, List.flatMap_def] using h

end ImpDichotomy.Complexity.ListFlattenMachine
