import ImpDichotomy.Complexity.MachineFilterReencode
import ImpDichotomy.Complexity.MachineListOperations

/-! # Actual delimited-list tail, including empty items and empty alphabets -/

namespace ImpDichotomy.Complexity.ListTailMachine

open Turing Computability

def filter {G : Type} : FiniteFilter (FoldMachine.ListSymbol G) (FoldMachine.ListSymbol G) Bool where
  start := false
  step done token := if done then (true,some token) else
    match token with
    | .data _ => (false,none)
    | .separator => (true,none)
  accept _ := true

theorem keep {G : Type} (input : List (FoldMachine.ListSymbol G)) :
    filter.runFrom true input=some input := by
  induction input with
  | nil => rfl
  | cons a input ih =>
    rw [FiniteFilter.runFrom_cons]
    simpa only [filter,if_true,Option.toList_some,List.singleton_append,
      Option.map_some] using congrArg (Option.map (List.cons a)) ih

theorem skip {G : Type} (word : List G) (rest : List (FoldMachine.ListSymbol G)) :
    filter.runFrom false (word.map .data ++ .separator::rest)=some rest := by
  induction word with
  | nil =>
    rw [List.map_nil,List.nil_append,FiniteFilter.runFrom_cons]
    simpa only [filter,Bool.false_eq_true,if_false,Option.toList_none,List.nil_append,id_eq] using keep rest
  | cons a word ih =>
    rw [List.map_cons,List.cons_append,FiniteFilter.runFrom_cons]
    simpa only [filter,Bool.false_eq_true,if_false,Option.toList_none,List.nil_append,id_eq] using ih

theorem run_encode {A : Type} (ea : FinEncoding A) (xs : List A) :
    filter.run ((FoldMachine.listEncoding ea).encode xs)=some ((FoldMachine.listEncoding ea).encode xs.tail) := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    exact skip (ea.encode a) (FoldMachine.encodeList ea xs)

noncomputable def computableInPolyTime {A : Type} (ea : FinEncoding A) :
    TM2ComputableInPolyTime (FoldMachine.listEncoding ea) (FoldMachine.listEncoding ea) List.tail :=
  encodedFiniteFilterComputableInPolyTime _ _ List.tail filter (run_encode ea)

end ImpDichotomy.Complexity.ListTailMachine
