import ImpDichotomy.Complexity.MachineFiniteWords
import ImpDichotomy.Complexity.MachineEncodingSize

/-! # Genuine fixed dictionaries over any finite input alphabet

The scanner stores only tails of fixed program keys. Its result is one
optional finite value, with no unbounded input word or numeric counter in
control. The exact first matching row is returned after a complete scan.
-/

namespace ImpDichotomy.Complexity.FiniteAlphabetLookupMachine

open Turing Computability MachineComposition

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

def consumeLetter (state : Option (List A)) (a : A) : Option (List A) :=
  match state with
  | none => none
  | some [] => none
  | some (head::rest) => if head=a then some rest else none

def consume (state : Option (List A)) (input : List A) := input.foldl consumeLetter state

omit [Fintype A] in
theorem consume_cons (state : Option (List A)) (a : A) (input : List A) :
    consume state (a::input)=consume (consumeLetter state a) input := rfl

omit [Fintype A] in
@[simp] theorem consume_none (input : List A) : consume none input=none := by
  induction input with
  | nil => rfl
  | cons a input ih => simpa [consume,consumeLetter] using ih

omit [Fintype A] in
theorem consume_some_iff (key input suffix : List A) : consume (some key) input=some suffix ↔ key=input++suffix := by
  induction input generalizing key with
  | nil => simp [consume]
  | cons a input ih =>
    cases key with
    | nil => simp [consume_cons,consumeLetter]
    | cons b key =>
      by_cases h : b=a
      · subst b
        simpa [consume_cons,consumeLetter] using ih key
      · simp [consume_cons,consumeLetter,h]

abbrev Table (A B : Type) := List (List A × B)
def indices (table : Table A B) := List.finRange table.length
omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem indices_complete (table : Table A B) (i : Fin table.length) : i∈indices table := by simp [indices]
def key (table : Table A B) (i : Fin table.length) := (table.get i).1
abbrev KeyWord (table : Table A B) := FiniteWordMachine.Word (key table) (indices table)
abbrev State (table : Table A B) := Fin table.length → Option (KeyWord table)

def start (table : Table A B) : State table :=
  fun i => some (FiniteWordMachine.selectedWord (key table) (indices table) (indices_complete table) (some i))

def advanceWord {table : Table A B} (state : Option (KeyWord table)) (a : A) : Option (KeyWord table) :=
  match state with
  | none => none
  | some word => match word.val with
    | [] => none
    | head::_ => if head=a then some (FiniteWordMachine.tailWord word) else none

omit [Fintype A] [Fintype B] in
theorem advanceWord_val {table : Table A B} (state : Option (KeyWord table)) (a : A) :
    (advanceWord state a).map Subtype.val=consumeLetter (state.map Subtype.val) a := by
  cases state with
  | none => rfl
  | some word =>
    cases hw : word.val with
    | nil => simp [advanceWord,consumeLetter,hw]
    | cons b rest =>
      by_cases h : b=a <;> simp [advanceWord,consumeLetter,hw,h,FiniteWordMachine.tailWord]

def advance (table : Table A B) (state : State table) (a : A) : State table := fun i => advanceWord (state i) a
def finish (table : Table A B) (state : State table) : Option B :=
  ((indices table).find? (fun i => (state i).map Subtype.val=some [])).map (fun i => (table.get i).2)
def automaton (table : Table A B) : FiniteAutomaton A (Option B) (State table) := ⟨start table,advance table,finish table⟩
def lookup (table : Table A B) (input : List A) : Option B :=
  ((indices table).find? (fun i => key table i=input)).map (fun i => (table.get i).2)

omit [Fintype A] [Fintype B] in
theorem fold_state_val (table : Table A B) (input : List A) (state : State table) (i : Fin table.length) :
    ((input.foldl (advance table) state) i).map Subtype.val=consume ((state i).map Subtype.val) input := by
  induction input generalizing state with
  | nil => rfl
  | cons a input ih => simpa only [List.foldl_cons,advance,advanceWord_val,consume] using ih (advance table state a)

omit [Fintype A] [Fintype B] in
theorem run_eq (table : Table A B) (input : List A) : (automaton table).run input=lookup table input := by
  change ((indices table).find? (fun i => decide
    (((input.foldl (advance table) (start table)) i).map Subtype.val=some []))).map _=
      ((indices table).find? (fun i => decide (key table i=input))).map _
  congr 2
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,fold_state_val,start,Option.map_some,FiniteWordMachine.selectedWord]
  simpa using consume_some_iff (key table i) input []

noncomputable def computableInPolyTime (table : Table A B) :
    TM2ComputableInPolyTime (listEncoding A) (singletonEncoding (Option B)) (lookup table) := by
  have h := FiniteAutomatonMachine.computableInPolyTime (automaton table)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun input := by simpa only [run_eq] using h.outputsFun input }

omit [Fintype A] [Fintype B] in
theorem lookup_sound (table : Table A B) (input : List A) (b : B) (h : lookup table input=some b) : (input,b)∈table := by
  unfold lookup at h
  cases hi : (indices table).find? (fun i => decide (key table i=input)) with
  | none => simp only [hi,Option.map_none,reduceCtorEq] at h
  | some i =>
    have hv : (table.get i).2=b := by simpa only [hi,Option.map_some,Option.some.injEq] using h
    have hk : key table i=input := of_decide_eq_true
      (List.find?_some (p := fun j => decide (key table j=input)) hi)
    have hm := List.get_mem table i
    simpa only [key,← hk,← hv,Prod.mk.eta] using hm

omit [Fintype A] [Fintype B] in
theorem lookup_of_unique (table : Table A B) (input : List A) (b : B) (hmem : (input,b)∈table)
    (hunique : ∀b',(input,b')∈table → b'=b) : lookup table input=some b := by
  have hne : lookup table input≠none := by
    obtain ⟨i,hi⟩:=List.mem_iff_get.mp hmem
    have hk : key table i=input := congrArg Prod.fst hi
    have hfind : (indices table).find? (fun j => decide (key table j=input))≠none := by
      intro hn
      exact (List.find?_eq_none.mp hn i (indices_complete table i)) (by simp only [hk,decide_true])
    unfold lookup
    cases hf : (indices table).find? (fun i => decide (key table i=input)) with
    | none => exact False.elim (hfind hf)
    | some i => simp
  cases hl : lookup table input with
  | none => exact False.elim (hne hl)
  | some b' => exact congrArg some (hunique b' (lookup_sound table input b' hl))

end ImpDichotomy.Complexity.FiniteAlphabetLookupMachine
