import ImpDichotomy.Complexity.MachineBooleanLists

/-! # Actual erasure of Boolean-list separators

Boolean lists produced by a list-map compiler become ordinary binary words
by a two-stack filter. Empty lists give empty words. This is a concrete
encoding adapter rather than a change in the represented Boolean list.
-/

namespace ImpDichotomy.Complexity.BooleanWordMachine

open Turing Computability

def letter : FoldMachine.ListSymbol Bool → Option Bool
  | .data bit => some bit
  | .separator => none

theorem erase_encode (xs : List Bool) :
    (FoldMachine.encodeList finEncodingBoolBool xs).filterMap letter=xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (b::(FoldMachine.encodeList finEncodingBoolBool xs).filterMap letter)=b::xs
    rw [ih]

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (FoldMachine.listEncoding finEncodingBoolBool) bitsEncoding id :=
  encodedFilterMapComputableInPolyTime _ _ id letter false erase_encode

end ImpDichotomy.Complexity.BooleanWordMachine
