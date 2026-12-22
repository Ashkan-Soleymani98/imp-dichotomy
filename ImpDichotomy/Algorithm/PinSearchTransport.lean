import ImpDichotomy.Algorithm.WitnessSearch

/-! # Transport of actual pin search along an explicit variable injection -/

namespace ImpDichotomy.Algorithm

variable {X Y D : Type}

theorem pinSearch_map_variables (f : X → Y) (alphabet : List D)
    (oracleX : List (X × D) → Bool) (oracleY : List (Y × D) → Bool)
    (hmatch : ∀ pins, oracleY (pins.map (fun p => (f p.1, p.2))) = oracleX pins)
    (vars : List X) (pins : List (X × D)) :
    (pinSearch alphabet oracleY (vars.map f) (pins.map (fun p => (f p.1, p.2)))).1 =
      ((pinSearch alphabet oracleX vars pins).1).map (List.map (fun p => (f p.1, p.2))) := by
  induction vars generalizing pins with
  | nil => rfl
  | cons x vars ih =>
    have ht : (fun a => oracleY ((f x, a) :: pins.map (fun p => (f p.1, p.2)))) =
        (fun a => oracleX ((x, a) :: pins)) := by
      funext a
      exact hmatch ((x,a)::pins)
    simp only [List.map_cons, pinSearch, ht]
    cases hs : (firstSupported (fun a => oracleX ((x,a)::pins)) alphabet).1 with
    | none => simp only [Option.map_none]
    | some a => simpa only [hs, List.map_cons] using ih ((x,a)::pins)

theorem lookup_map_variables [DecidableEq X] [DecidableEq Y] (f : X → Y) (hf : Function.Injective f)
    (pins : List (X × D)) (x : X) :
    (pins.map (fun p => (f p.1, p.2))).lookup (f x) = pins.lookup x := by
  induction pins with
  | nil => rfl
  | cons pin pins ih =>
    rcases pin with ⟨y,a⟩
    simp only [List.map_cons, List.lookup_cons]
    have hbeq : (f x == f y) = (x == y) := by
      by_cases h : x = y
      · simp [h]
      · have hne : f x ≠ f y := fun heq => h (hf heq)
        simp [h, hne]
    rw [hbeq, ih]

theorem assignmentOfPins_map_variables [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) (default : D) (pins : List (X × D)) (x : X) :
    assignmentOfPins default (pins.map (fun p => (f p.1, p.2))) (f x) = assignmentOfPins default pins x := by
  unfold assignmentOfPins Reduction.pinMapOfList
  rw [lookup_map_variables f hf]

theorem witnessSearch_map_variables [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) (alphabet : List D) (default : D)
    (oracleX : List (X × D) → Bool) (oracleY : List (Y × D) → Bool)
    (hmatch : ∀ pins, oracleY (pins.map (fun p => (f p.1, p.2))) = oracleX pins)
    (vars : List X) :
    ((witnessSearch alphabet default (vars.map f) oracleY).1).map (fun φ => φ ∘ f) =
      (witnessSearch alphabet default vars oracleX).1 := by
  have hempty : oracleY [] = oracleX [] := hmatch []
  simp only [witnessSearch, hempty]
  cases hx : oracleX []
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_none]
  · simp only [↓reduceIte]
    have hp := pinSearch_map_variables f alphabet oracleX oracleY hmatch vars []
    simp only [List.map_nil] at hp
    rw [hp]
    simp only [Option.map_map]
    apply congrArg (fun fn => ((pinSearch alphabet oracleX vars []).1).map fn)
    funext pins x
    exact assignmentOfPins_map_variables f hf default pins x

end ImpDichotomy.Algorithm
