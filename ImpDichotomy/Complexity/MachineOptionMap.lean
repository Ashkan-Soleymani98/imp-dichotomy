import ImpDichotomy.Complexity.MachineFilterReencode
import ImpDichotomy.Complexity.MachineFanout

/-! # Actual polynomial-time mapping of optional encoded values

The original optional tag is retained on a stack. A source machine runs on
the present value or a fixed fallback, and a finite filter uses the retained
tag to keep or discard its result. No optional data is stored in control.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace OptionPackMachine

variable {G H : Type}

def filter : FiniteFilter (ProductMachine.Symbol (FiniteFilterMachine.Symbol G) H)
    (FiniteFilterMachine.Symbol H) Bool where
  start := false
  step state token := match token with
    | .left .success => (true, some .success)
    | .left .failure => (false, some .failure)
    | .left (.letter _) | .separator => (state, none)
    | .right h => (state, if state then some (.letter h) else none)
  accept _ := true

theorem from_success (rest : List (ProductMachine.Symbol (FiniteFilterMachine.Symbol G) H)) :
    filter.runFrom false (.left .success :: rest) =
      (fun word => .success :: word) <$> filter.runFrom true rest := by
  rw [FiniteFilter.runFrom_cons]
  rfl

theorem from_failure (rest : List (ProductMachine.Symbol (FiniteFilterMachine.Symbol G) H)) :
    filter.runFrom false (.left .failure :: rest) =
      (fun word => .failure :: word) <$> filter.runFrom false rest := by
  rw [FiniteFilter.runFrom_cons]
  rfl

theorem from_separator (state : Bool) (rest : List (ProductMachine.Symbol (FiniteFilterMachine.Symbol G) H)) :
    filter.runFrom state (.separator :: rest) = filter.runFrom state rest := by
  rw [FiniteFilter.runFrom_cons]
  change (fun word => word) <$> filter.runFrom state rest = _
  cases filter.runFrom state rest <;> rfl

theorem from_leftLetters (state : Bool) (word : List G)
    (rest : List (ProductMachine.Symbol (FiniteFilterMachine.Symbol G) H)) :
    filter.runFrom state ((word.map FiniteFilterMachine.Symbol.letter).map .left ++ rest) =
      filter.runFrom state rest := by
  induction word with
  | nil => rfl
  | cons g word ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, FiniteFilter.runFrom_cons]
    change (fun word => word) <$> filter.runFrom state
      ((word.map FiniteFilterMachine.Symbol.letter).map .left ++ rest) = _
    rw [ih]
    cases filter.runFrom state rest <;> rfl

theorem from_right (state : Bool) (word : List H) :
    (filter (G := G)).runFrom state (word.map .right) =
      some (if state then word.map FiniteFilterMachine.Symbol.letter else []) := by
  induction word with
  | nil => cases state <;> rfl
  | cons h word ih =>
    rw [List.map_cons, FiniteFilter.runFrom_cons]
    cases state <;> simp only [filter, Bool.false_eq_true, if_false, if_true] at * <;>
      rw [ih] <;> rfl

theorem run_encode {A B : Type} (ea : FinEncoding A) (eb : FinEncoding B) (pair : Option A × B) :
    (filter (G := ea.Γ)).run ((ProductMachine.encoding (ListIndexMachine.optionEncoding ea) eb).encode pair) =
      some ((ListIndexMachine.optionEncoding eb).encode (pair.1.map (fun _ => pair.2))) := by
  rcases pair with ⟨result, b⟩
  change filter.runFrom false (ProductMachine.encode (ListIndexMachine.encodeOption ea result) (eb.encode b)) = _
  cases result with
  | none =>
    change filter.runFrom false (.left .failure :: .separator :: (eb.encode b).map .right) = some [.failure]
    rw [from_failure, from_separator, from_right]
    rfl
  | some a =>
    change filter.runFrom false (.left .success ::
      ((ea.encode a).map FiniteFilterMachine.Symbol.letter).map .left ++
        .separator :: (eb.encode b).map .right) = some (.success :: (eb.encode b).map .letter)
    simp only [List.cons_append]
    rw [from_success, from_leftLetters, from_separator, from_right]
    rfl

noncomputable def computableInPolyTime {A B : Type} (ea : FinEncoding A) (eb : FinEncoding B) :
    TM2ComputableInPolyTime (ProductMachine.encoding (ListIndexMachine.optionEncoding ea) eb)
      (ListIndexMachine.optionEncoding eb) (fun pair : Option A × B => pair.1.map (fun _ => pair.2)) :=
  encodedFiniteFilterComputableInPolyTime _ _ _ filter (run_encode ea eb)

end OptionPackMachine

noncomputable def optionMapComputableInPolyTime {A B : Type} (ea : FinEncoding A) (eb : FinEncoding B)
    (f : A → B) (fallback : A) (hf : TM2ComputableInPolyTime ea eb f) :
    TM2ComputableInPolyTime (ListIndexMachine.optionEncoding ea) (ListIndexMachine.optionEncoding eb)
      (Option.map f) := by
  let hget := optionGetDComputableInPolyTime ea fallback
  let hvalue := MachineComposition.comp hget hf
  let hboth := fanoutComputableInPolyTime (FiniteFilterMachine.Symbol.failure)
    (idComputableInPolyTime (ListIndexMachine.optionEncoding ea)) hvalue
  have h := MachineComposition.comp hboth (OptionPackMachine.computableInPolyTime ea eb)
  have heq : (fun pair : Option A × B => pair.1.map (fun _ => pair.2)) ∘
      (fun result : Option A => (result, f (result.getD fallback))) = Option.map f := by
    funext result
    cases result <;> rfl
  change TM2ComputableInPolyTime _ _
    ((fun pair : Option A × B => pair.1.map (fun _ => pair.2)) ∘
      (fun result : Option A => (result, f (result.getD fallback)))) at h
  rw [heq] at h
  exact h

end ImpDichotomy.Complexity
