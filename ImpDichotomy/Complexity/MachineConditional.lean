import ImpDichotomy.Complexity.MachineFilterReencode
import ImpDichotomy.Complexity.MachineFanout

/-!
# Actual polynomial-time selection between encoded values

A finite Boolean state selects one of two stack-encoded arms. The values can
have arbitrary size and an empty alphabet. Selection does not require a
default value or put either arm in finite control.
-/

namespace ImpDichotomy.Complexity.ConditionalMachine

open Turing Computability MachineComposition

variable {G A : Type}

abbrev Token (G : Type) := ProductMachine.Symbol Bool (ProductMachine.Symbol G G)

def filter : FiniteFilter (Token G) G Bool where
  start := false
  step state token := match token with
    | .left choice => (choice, none)
    | .right (.left g) => (state, if state then some g else none)
    | .right (.right g) => (state, if state then none else some g)
    | .right .separator | .separator => (state, none)
  accept _ := true

def select (pair : Bool × (A × A)) : A := if pair.1 then pair.2.1 else pair.2.2

theorem from_separator (state : Bool) (rest : List (Token G)) :
    filter.runFrom state (.separator :: rest) = filter.runFrom state rest := by
  rw [FiniteFilter.runFrom_cons]
  change (fun word => word) <$> filter.runFrom state rest = _
  cases filter.runFrom state rest <;> rfl

theorem from_inner_separator (state : Bool) (rest : List (Token G)) :
    filter.runFrom state (.right .separator :: rest) = filter.runFrom state rest := by
  rw [FiniteFilter.runFrom_cons]
  change (fun word => word) <$> filter.runFrom state rest = _
  cases filter.runFrom state rest <;> rfl

theorem from_choice (state choice : Bool) (rest : List (Token G)) :
    filter.runFrom state (.left choice :: rest) = filter.runFrom choice rest := by
  rw [FiniteFilter.runFrom_cons]
  change (fun word => word) <$> filter.runFrom choice rest = _
  cases filter.runFrom choice rest <;> rfl

theorem from_left (state : Bool) (word : List G) (rest : List (Token G)) :
    filter.runFrom state (word.map (fun g => .right (.left g)) ++ rest) =
      (fun output => (if state then word else []) ++ output) <$> filter.runFrom state rest := by
  induction word with
  | nil => cases state <;> rfl
  | cons g word ih =>
    rw [List.map_cons, List.cons_append, FiniteFilter.runFrom_cons]
    cases state <;> simp only [filter, Bool.false_eq_true, if_false, if_true] at * <;>
      rw [ih] <;> simp [Option.map_map, Function.comp_def]

theorem from_right (state : Bool) (word : List G) :
    filter.runFrom state (word.map (fun g => .right (.right g))) =
      some (if state then [] else word) := by
  induction word with
  | nil => cases state <;> rfl
  | cons g word ih =>
    rw [List.map_cons, FiniteFilter.runFrom_cons]
    cases state <;> simp only [filter, Bool.false_eq_true, if_false, if_true] at * <;>
      rw [ih] <;> rfl

theorem run_encode (ea : FinEncoding A) (pair : Bool × (A × A)) :
    filter.run ((ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding ea ea)).encode pair) =
      some (ea.encode (select pair)) := by
  rcases pair with ⟨choice, left, right⟩
  change filter.runFrom false (ProductMachine.encode [choice]
    (ProductMachine.encode (ea.encode left) (ea.encode right))) = _
  simp only [ProductMachine.encode, List.map_cons, List.map_nil, List.singleton_append,
    List.map_append, List.map_map, Function.comp_def]
  rw [from_choice, from_separator, from_left, from_inner_separator, from_right]
  cases choice <;> simp [select]

noncomputable def computableInPolyTime (ea : FinEncoding A) :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingBoolBool (ProductMachine.encoding ea ea)) ea select :=
  encodedFiniteFilterComputableInPolyTime _ _ select filter (run_encode ea)

/-- Compose two actual machines and choose their outputs using a computed
Boolean. Both execution bounds are included in the resulting certificate. -/
noncomputable def branchComputableInPolyTime {X : Type}
    (ex : FinEncoding X) (ea : FinEncoding A) (blank : ex.Γ)
    {test : X → Bool} {yes no : X → A}
    (htest : TM2ComputableInPolyTime ex finEncodingBoolBool test)
    (hyes : TM2ComputableInPolyTime ex ea yes) (hno : TM2ComputableInPolyTime ex ea no) :
    TM2ComputableInPolyTime ex ea (fun x => if test x then yes x else no x) := by
  have harms := fanoutComputableInPolyTime blank hyes hno
  have hpair := fanoutComputableInPolyTime blank htest harms
  simpa only [Function.comp_def, select] using MachineComposition.comp hpair (computableInPolyTime ea)

end ImpDichotomy.Complexity.ConditionalMachine
