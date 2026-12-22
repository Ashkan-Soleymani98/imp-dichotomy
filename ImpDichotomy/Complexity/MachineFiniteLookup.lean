import ImpDichotomy.Complexity.MachineFiniteWords
import ImpDichotomy.Complexity.MachineGeneralComposition

/-!
# Machine-certified lookup in a fixed finite dictionary

A dictionary is part of the fixed program. The scan state records only tails
of its keys, in an explicitly finite type. It scans every input bit, selects
the first matching dictionary row (or no row), and a checked finite-word
expander writes that row's value. The certificate holds for all bitstrings.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace FiniteLookupMachine

abbrev Table := List (Bits × Bits)

def consumeBit (state : Option Bits) (bit : Bool) : Option Bits :=
  match state with
  | none => none
  | some [] => none
  | some (head :: rest) => if head = bit then some rest else none

def consume (state : Option Bits) (input : Bits) : Option Bits :=
  input.foldl consumeBit state

theorem consume_cons (state : Option Bits) (bit : Bool) (input : Bits) :
    consume state (bit :: input) = consume (consumeBit state bit) input := rfl

@[simp] theorem consume_none (input : Bits) : consume none input = none := by
  induction input with
  | nil => rfl
  | cons bit rest ih => simpa [consume, consumeBit] using ih

theorem consume_some_iff (key input suffix : Bits) :
    consume (some key) input = some suffix ↔ key = input ++ suffix := by
  induction input generalizing key with
  | nil => simp [consume]
  | cons bit rest ih =>
    cases key with
    | nil => simp [consume_cons, consumeBit]
    | cons head key =>
      by_cases h : head = bit
      · subst head
        simpa [consume_cons, consumeBit] using ih key
      · simp [consume_cons, consumeBit, h]

def indices (table : Table) : List (Fin table.length) := List.finRange table.length

theorem indices_complete (table : Table) (i : Fin table.length) : i ∈ indices table := by
  simp [indices]

def key (table : Table) (i : Fin table.length) : Bits := (table.get i).1

def value (table : Table) : Option (Fin table.length) → Bits
  | none => []
  | some i => (table.get i).2

abbrev KeyWord (table : Table) := FiniteWordMachine.Word (key table) (indices table)
abbrev State (table : Table) := Fin table.length → Option (KeyWord table)

def start (table : Table) : State table :=
  fun i => some (FiniteWordMachine.selectedWord (key table) (indices table) (indices_complete table) (some i))

def advanceWord {table : Table} (state : Option (KeyWord table)) (bit : Bool) : Option (KeyWord table) :=
  match state with
  | none => none
  | some word => match word.val with
    | [] => none
    | head :: _ => if head = bit then some (FiniteWordMachine.tailWord word) else none

theorem advanceWord_val {table : Table} (state : Option (KeyWord table)) (bit : Bool) :
    (advanceWord state bit).map Subtype.val = consumeBit (state.map Subtype.val) bit := by
  cases state with
  | none => rfl
  | some word =>
    cases hword : word.val with
    | nil => simp [advanceWord, consumeBit, hword]
    | cons head rest =>
      by_cases h : head = bit
      · simp [advanceWord, consumeBit, hword, h, FiniteWordMachine.tailWord]
      · simp [advanceWord, consumeBit, hword, h]

def advance (table : Table) (state : State table) (bit : Bool) : State table :=
  fun i => advanceWord (state i) bit

def finish (table : Table) (state : State table) : Option (Fin table.length) :=
  (indices table).find? (fun i => (state i).map Subtype.val = some [])

def automaton (table : Table) : FiniteAutomaton Bool (Option (Fin table.length)) (State table) :=
  ⟨start table, advance table, finish table⟩

def lookupIndex (table : Table) (input : Bits) : Option (Fin table.length) :=
  (indices table).find? (fun i => key table i = input)

/-- First matching dictionary value, with `[]` for an absent key. -/
def lookup (table : Table) (input : Bits) : Bits := value table (lookupIndex table input)

theorem fold_state_val (table : Table) (input : Bits) (state : State table) (i : Fin table.length) :
    ((input.foldl (advance table) state) i).map Subtype.val =
      consume ((state i).map Subtype.val) input := by
  induction input generalizing state with
  | nil => rfl
  | cons bit rest ih =>
    simpa only [List.foldl_cons, advance, advanceWord_val, consume] using ih (advance table state bit)

theorem automaton_run_eq (table : Table) (input : Bits) :
    (automaton table).run input = lookupIndex table input := by
  change (indices table).find? (fun i => decide
    (((input.foldl (advance table) (start table)) i).map Subtype.val = some [])) =
      (indices table).find? (fun i => decide (key table i = input))
  apply congrArg (fun p : Fin table.length → Bool => (indices table).find? p)
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, fold_state_val, start, Option.map_some, FiniteWordMachine.selectedWord]
  simpa using consume_some_iff (key table i) input []

def outputAlphabet (table : Table) : List (Option (Fin table.length)) :=
  none :: (indices table).map some

theorem outputAlphabet_complete (table : Table) (i : Option (Fin table.length)) :
    i ∈ outputAlphabet table := by
  cases i with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, indices_complete table i, rfl⟩)

noncomputable def computableInPolyTime (table : Table) :
    TM2ComputableInPolyTime bitsEncoding bitsEncoding (lookup table) := by
  have hscan := FiniteAutomatonMachine.computableInPolyTime (automaton table)
  have hwrite := FiniteWordMachine.computableInPolyTime (value table)
    (outputAlphabet table) (outputAlphabet_complete table)
  have h := MachineComposition.comp hscan hwrite
  simpa only [Function.comp_def, automaton_run_eq, lookup] using h

end FiniteLookupMachine

end ImpDichotomy.Complexity
