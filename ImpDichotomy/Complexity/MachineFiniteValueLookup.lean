import ImpDichotomy.Complexity.MachineFiniteLookup

/-!
# Fixed finite dictionaries with finite data values

Keys are arbitrary bit words, scanned by the actual first-match automaton.
The output is an optional value of a fixed finite carrier, including the
empty carrier. This permits decoding a fixed collection of natural tags
without a partial function or an unbounded value in finite control.
-/

namespace ImpDichotomy.Complexity.FiniteValueLookupMachine

open Turing Computability

variable {B : Type} [Fintype B]

def keyTable (table : List (Bits × B)) : FiniteLookupMachine.Table := table.map (fun pair => (pair.1, []))

def entry (table : List (Bits × B)) (i : Fin (keyTable table).length) : Bits × B :=
  table.get ⟨i.val, by simpa only [keyTable, List.length_map] using i.isLt⟩

theorem key_eq (table : List (Bits × B)) (i : Fin (keyTable table).length) :
    FiniteLookupMachine.key (keyTable table) i = (entry table i).1 := by
  simp [FiniteLookupMachine.key, keyTable, entry, List.get_eq_getElem]

def lookup (table : List (Bits × B)) (bits : Bits) : Option B :=
  (FiniteLookupMachine.lookupIndex (keyTable table) bits).map (fun i => (entry table i).2)

def automaton (table : List (Bits × B)) :
    FiniteAutomaton Bool (Option B) (FiniteLookupMachine.State (keyTable table)) where
  start := FiniteLookupMachine.start (keyTable table)
  step := FiniteLookupMachine.advance (keyTable table)
  finish state := (FiniteLookupMachine.finish (keyTable table) state).map (fun i => (entry table i).2)

theorem run_eq (table : List (Bits × B)) (bits : Bits) :
    (automaton table).run bits = lookup table bits := by
  change ((FiniteLookupMachine.automaton (keyTable table)).run bits).map (fun i => (entry table i).2) = _
  rw [FiniteLookupMachine.automaton_run_eq]
  rfl

noncomputable def computableInPolyTime (table : List (Bits × B)) :
    TM2ComputableInPolyTime bitsEncoding (singletonEncoding (Option B)) (lookup table) := by
  let h := FiniteAutomatonMachine.computableInPolyTime (automaton table)
  exact {
    tm := h.tm
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := h.time
    outputsFun bits := by simpa only [run_eq] using h.outputsFun bits
  }

theorem lookup_sound (table : List (Bits × B)) (bits : Bits) (b : B)
    (h : lookup table bits = some b) : (bits, b) ∈ table := by
  cases hi : FiniteLookupMachine.lookupIndex (keyTable table) bits with
  | none => simp only [lookup, hi, Option.map_none, reduceCtorEq] at h
  | some i =>
    have hb : (entry table i).2 = b := by simpa only [lookup, hi, Option.map_some, Option.some.injEq] using h
    have hk : FiniteLookupMachine.key (keyTable table) i = bits := of_decide_eq_true
      (List.find?_some (p := fun j => decide (FiniteLookupMachine.key (keyTable table) j = bits)) hi)
    rw [key_eq] at hk
    have hm : entry table i ∈ table := List.get_mem table _
    simpa only [← hb, ← hk, Prod.mk.eta] using hm

theorem lookup_ne_none_of_mem (table : List (Bits × B)) (bits : Bits) (b : B)
    (hmem : (bits, b) ∈ table) : lookup table bits ≠ none := by
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem
  let i : Fin (keyTable table).length := ⟨j.val, by simpa only [keyTable, List.length_map] using j.isLt⟩
  have hk : FiniteLookupMachine.key (keyTable table) i = bits := by
    rw [key_eq]
    exact congrArg Prod.fst hj
  have hnot : FiniteLookupMachine.lookupIndex (keyTable table) bits ≠ none := by
    intro hn
    have hf := List.find?_eq_none.mp hn i (FiniteLookupMachine.indices_complete _ i)
    exact hf (by simpa only [hk, decide_true])
  cases hi : FiniteLookupMachine.lookupIndex (keyTable table) bits with
  | none => exact False.elim (hnot hi)
  | some i => simp only [lookup, hi, Option.map_some, ne_eq, reduceCtorEq, not_false_eq_true]

theorem lookup_of_unique (table : List (Bits × B)) (bits : Bits) (b : B)
    (hmem : (bits, b) ∈ table) (hunique : ∀ b', (bits, b') ∈ table → b' = b) :
    lookup table bits = some b := by
  have hne := lookup_ne_none_of_mem table bits b hmem
  cases hl : lookup table bits with
  | none => exact False.elim (hne hl)
  | some b' => exact congrArg some (hunique b' (lookup_sound table bits b' hl))

end ImpDichotomy.Complexity.FiniteValueLookupMachine
