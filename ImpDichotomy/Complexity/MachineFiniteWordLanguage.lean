import ImpDichotomy.Complexity.MachineFiniteWords

/-!
# Linear-time recognition of a fixed finite word language

The carrier alphabet is arbitrary finite data. Scan control consists only of
remaining tails of the fixed dictionary keys. This supplies a real machine
for fixed relation-table recognition and rejects every extra or missing
symbol, including malformed serialized tuples.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace FiniteWordLanguageMachine

variable {A : Type} [DecidableEq A]

def consumeLetter (state : Option (List A)) (letter : A) : Option (List A) :=
  match state with
  | none | some [] => none
  | some (head :: rest) => if head = letter then some rest else none

def consume (state : Option (List A)) (input : List A) : Option (List A) := input.foldl consumeLetter state

theorem consume_cons (state : Option (List A)) (letter : A) (input : List A) :
    consume state (letter :: input) = consume (consumeLetter state letter) input := rfl

@[simp] theorem consume_none (input : List A) : consume none input = none := by
  induction input with
  | nil => rfl
  | cons letter input ih => simpa [consume, consumeLetter] using ih

theorem consume_some_iff (key input suffix : List A) :
    consume (some key) input = some suffix ↔ key = input ++ suffix := by
  induction input generalizing key with
  | nil => simp [consume]
  | cons letter input ih =>
    cases key with
    | nil => simp [consume_cons, consumeLetter]
    | cons head key =>
      by_cases h : head = letter
      · subst head; simpa [consume_cons, consumeLetter] using ih key
      · simp [consume_cons, consumeLetter, h]

def indices (dictionary : List (List A)) : List (Fin dictionary.length) := List.finRange dictionary.length

theorem indices_complete (dictionary : List (List A)) (i : Fin dictionary.length) : i ∈ indices dictionary := by
  simp [indices]

abbrev KeyWord (dictionary : List (List A)) := FiniteWordMachine.Word dictionary.get (indices dictionary)
abbrev State (dictionary : List (List A)) := Fin dictionary.length → Option (KeyWord dictionary)

def start (dictionary : List (List A)) : State dictionary := fun i =>
  some (FiniteWordMachine.selectedWord dictionary.get (indices dictionary) (indices_complete dictionary) (some i))

def advanceWord {dictionary : List (List A)} (state : Option (KeyWord dictionary)) (letter : A) :
    Option (KeyWord dictionary) :=
  match state with
  | none => none
  | some word => match word.val with
    | [] => none
    | head :: _ => if head = letter then some (FiniteWordMachine.tailWord word) else none

theorem advanceWord_val {dictionary : List (List A)} (state : Option (KeyWord dictionary)) (letter : A) :
    (advanceWord state letter).map Subtype.val = consumeLetter (state.map Subtype.val) letter := by
  cases state with
  | none => rfl
  | some word =>
    cases hword : word.val with
    | nil => simp [advanceWord, consumeLetter, hword]
    | cons head rest =>
      by_cases h : head = letter
      · simp [advanceWord, consumeLetter, hword, h, FiniteWordMachine.tailWord]
      · simp [advanceWord, consumeLetter, hword, h]

def advance (dictionary : List (List A)) (state : State dictionary) (letter : A) : State dictionary :=
  fun i => advanceWord (state i) letter

def automaton (dictionary : List (List A)) : FiniteAutomaton A Bool (State dictionary) where
  start := start dictionary
  step := advance dictionary
  finish state := (indices dictionary).any (fun i => (state i).map Subtype.val = some [])

theorem fold_state_val (dictionary : List (List A)) (input : List A) (state : State dictionary)
    (i : Fin dictionary.length) : ((input.foldl (advance dictionary) state) i).map Subtype.val =
      consume ((state i).map Subtype.val) input := by
  induction input generalizing state with
  | nil => rfl
  | cons letter input ih =>
    simpa only [List.foldl_cons, advance, advanceWord_val, consume] using ih (advance dictionary state letter)

theorem run_eq (dictionary : List (List A)) (input : List A) :
    (automaton dictionary).run input = decide (input ∈ dictionary) := by
  apply Bool.eq_iff_iff.mpr
  change (indices dictionary).any (fun i => decide
    (((input.foldl (advance dictionary) (start dictionary)) i).map Subtype.val = some [])) = true ↔ _
  simp only [List.any_eq_true, decide_eq_true_eq, fold_state_val, start, Option.map_some,
    FiniteWordMachine.selectedWord, consume_some_iff, List.append_nil]
  constructor
  · rintro ⟨i, _, h⟩
    exact h ▸ dictionary.get_mem i
  · intro h
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
    exact ⟨i, indices_complete dictionary i, hi⟩

noncomputable def computableInPolyTime [Fintype A] (dictionary : List (List A)) :
    TM2ComputableInPolyTime (listEncoding A) finEncodingBoolBool (fun input => decide (input ∈ dictionary)) := by
  have h := FiniteAutomatonMachine.computableInPolyTime (automaton dictionary)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun input := by simpa only [run_eq] using h.outputsFun input
  }

end FiniteWordLanguageMachine

end ImpDichotomy.Complexity
