import ImpDichotomy.Complexity.MachinePrefixResultEncoding
import ImpDichotomy.Complexity.MachineFilterStateMap
import ImpDichotomy.Complexity.MachineGeneralComposition

/-! # Rejecting unconsumed suffixes on an actual finite machine

The finite filter retains provisional value letters only when the parser
succeeds and its suffix is empty. Any suffix bit causes rejection and the
compiler discards every provisional output letter.
-/

namespace ImpDichotomy.Complexity.PrefixParserMachine

open Turing Computability MachineComposition

def finish {A : Type} : Option (A × Bits) → Option A
  | some (a, []) => some a
  | _ => none

namespace Decode

inductive Mode | start | value | done | bad deriving DecidableEq, Fintype

def filter {G : Type} : FiniteFilter (ResultSymbol G) G Mode where
  start := .start
  step mode token := match mode, token with
    | .start, .success => (.value, none)
    | .value, .letter (.left a) => (.value, some a)
    | .value, .letter .separator => (.done, none)
    | _, _ => (.bad, none)
  accept mode := decide (mode = .done)

theorem from_bad {G : Type} (input : List (ResultSymbol G)) : filter.runFrom .bad input = none := by
  induction input with
  | nil => rfl
  | cons head input ih =>
    rw [FiniteFilter.runFrom_cons]
    change (fun word => word) <$> filter.runFrom .bad input = none
    rw [ih]
    rfl

theorem from_done {G : Type} (suffix : Bits) :
    (filter (G := G)).runFrom .done (suffix.map (fun bit => .letter (.right bit))) =
      if suffix = [] then some [] else none := by
  cases suffix with
  | nil => rfl
  | cons head suffix =>
    rw [List.map_cons, FiniteFilter.runFrom_cons]
    change (fun word => word) <$> filter.runFrom .bad (suffix.map (fun bit => .letter (.right bit))) = none
    rw [from_bad]
    rfl

theorem from_value {G : Type} (word : List G) (suffix : Bits) :
    filter.runFrom .value (word.map (fun a => .letter (.left a)) ++
      .letter .separator :: suffix.map (fun bit => .letter (.right bit))) =
      if suffix = [] then some word else none := by
  induction word with
  | nil =>
    rw [List.map_nil, List.nil_append, FiniteFilter.runFrom_cons]
    change (fun word => word) <$> filter.runFrom .done (suffix.map (fun bit => .letter (.right bit))) = _
    rw [from_done]
    cases suffix <;> rfl
  | cons a word ih =>
    rw [List.map_cons, List.cons_append, FiniteFilter.runFrom_cons]
    change (fun word => a :: word) <$> filter.runFrom .value
      (word.map (fun a => .letter (.left a)) ++ .letter .separator :: suffix.map (fun bit => .letter (.right bit))) = _
    rw [ih]
    cases suffix <;> rfl

theorem run_result {A : Type} (ea : FinEncoding A) (result : Option (A × Bits)) :
    filter.run (encodeResult ea result) = ea.encode <$> finish result := by
  cases result with
  | none => rfl
  | some pair =>
    rcases pair with ⟨a, suffix⟩
    change filter.runFrom .start (encodeResult ea (some (a, suffix))) = _
    rw [encodeResult_some]
    simp only [List.cons_append]
    rw [FiniteFilter.runFrom_cons]
    change (fun word => word) <$> filter.runFrom .value
      ((ea.encode a).map (fun a => .letter (.left a)) ++ .letter .separator :: suffix.map (fun bit => .letter (.right bit))) = _
    rw [from_value]
    cases suffix <;> rfl

end Decode

noncomputable def finishComputableInPolyTime {A : Type} (ea : FinEncoding A) :
    TM2ComputableInPolyTime (resultEncoding ea) (ListIndexMachine.optionEncoding ea) finish := by
  letI := ea.ΓFin
  exact {
    tm := FiniteFilterMachine.computer Decode.filter
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := 2 * Polynomial.X + 2
    outputsFun result := by
      have h := FiniteFilterMachine.computer_outputs Decode.filter (encodeResult ea result)
      rw [Decode.run_result] at h
      change TM2OutputsInTime (FiniteFilterMachine.computer Decode.filter)
        ((encodeResult ea result).map id)
        (some ((ListIndexMachine.encodeOption ea (finish result)).map id)) _
      simpa only [List.map_id, ListIndexMachine.encodeOption, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] using h
  }

noncomputable def decodeComputableInPolyTime {A : Type} (ea : FinEncoding A) (C : PrefixCodec A)
    (hparse : TM2ComputableInPolyTime bitsEncoding (resultEncoding ea) C.parse) :
    TM2ComputableInPolyTime bitsEncoding (ListIndexMachine.optionEncoding ea) C.decode := by
  have h := MachineComposition.comp hparse (finishComputableInPolyTime ea)
  have heq : finish ∘ C.parse = C.decode := by
    funext input
    cases hp : C.parse input with
    | none => simp [PrefixCodec.decode, finish, hp]
    | some pair =>
      rcases pair with ⟨a, suffix⟩
      cases suffix <;> simp [PrefixCodec.decode, finish, hp]
  rw [heq] at h
  exact h

end ImpDichotomy.Complexity.PrefixParserMachine
