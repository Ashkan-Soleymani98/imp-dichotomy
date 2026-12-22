import ImpDichotomy.Complexity.MachineListMapIndexedContext
import ImpDichotomy.Complexity.MachineBooleanLists

/-!
# Indexed Boolean scans with an exact position specification

The current position is the checked binary length of the output prefix.
The final conjunction therefore tests the actual entry at each list index,
with the original unbounded context retained on stacks.
-/

namespace ImpDichotomy.Complexity.IndexedBooleanScanMachine

open Turing Computability MachineComposition

variable {A C : Type}

def check (f : A × (ℕ × C) → Bool) (pair : List A × C) : Bool :=
  (IndexedContextMapMachine.mapFrom f pair.2 0 pair.1).all id

theorem mapFrom_all_iff (f : A × (ℕ × C) → Bool) (c : C) (start : ℕ) (xs : List A) :
    (IndexedContextMapMachine.mapFrom f c start xs).all id=true ↔
      ∀ i : Fin xs.length,f (xs.get i,(start+i.val,c))=true := by
  induction xs generalizing start with
  | nil =>
    constructor
    · intro _ i
      exact Fin.elim0 i
    · intro _
      rfl
  | cons a xs ih =>
    rw [IndexedContextMapMachine.mapFrom,List.all_cons,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨ha,ht⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht j
    · intro h
      constructor
      · simpa using h ⟨0,by simp⟩
      · intro j
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h j.succ

theorem check_eq_true_iff (f : A × (ℕ × C) → Bool) (pair : List A × C) :
    check f pair=true ↔ ∀ i : Fin pair.1.length,f (pair.1.get i,(i.val,pair.2))=true := by
  simpa only [check,Nat.zero_add] using mapFrom_all_iff f pair.2 0 pair.1

noncomputable def computableInPolyTime (ea : FinEncoding A) (ec : FinEncoding C)
    (f : A × (ℕ × C) → Bool)
    (hf : TM2ComputableInPolyTime
      (ProductMachine.encoding ea (ProductMachine.encoding finEncodingNatBool ec)) finEncodingBoolBool f) :
    TM2ComputableInPolyTime (ProductMachine.encoding (FoldMachine.listEncoding ea) ec)
      finEncodingBoolBool (check f) := by
  have hm := IndexedContextMapMachine.computableInPolyTime ea finEncodingBoolBool ec f hf
  simpa only [Function.comp_def,check] using MachineComposition.comp hm BooleanListMachine.allComputableInPolyTime

end ImpDichotomy.Complexity.IndexedBooleanScanMachine
