import ImpDichotomy.Complexity.MachineRawFractionArithmetic
import ImpDichotomy.Complexity.MachineFiniteAutomaton

/-!
# Actual linear-time nonzero test for unreduced rational coefficients

The canonical signed numerator has exactly one left-tagged symbol precisely
when it is zero. A three-state automaton counts left symbols up to two and
ignores the denominator. Its concrete machine consumes every encoded symbol,
resets control and emits the ordinary Boolean encoding. It does not normalize
or divide a fraction.
-/

namespace ImpDichotomy.Complexity

open Turing Computability

namespace RawFractionZeroMachine

abbrev Symbol := ProductMachine.Symbol Bool Bool

def advance (state : Option Bool) : Symbol → Option Bool
  | .left _ => some state.isSome
  | .separator | .right _ => state

def automaton : FiniteAutomaton Symbol Bool (Option Bool) :=
  ⟨none, advance, fun state => state.getD false⟩

theorem fold_left_saturated (word : Bits) :
    (word.map ProductMachine.Symbol.left).foldl advance (some true) = some true := by
  induction word with
  | nil => rfl
  | cons b rest ih => simpa only [List.map_cons, List.foldl_cons, advance, Option.isSome_some] using ih

theorem fold_left_one (word : Bits) :
    (word.map ProductMachine.Symbol.left).foldl advance (some false) = some (!word.isEmpty) := by
  cases word with
  | nil => rfl
  | cons bit word => simpa only [List.map_cons, List.foldl_cons, advance,
      Option.isSome_some, List.isEmpty_cons, Bool.not_false] using fold_left_saturated word

theorem fold_right (word : Bits) (state : Option Bool) :
    (word.map ProductMachine.Symbol.right).foldl advance state = state := by
  induction word with
  | nil => rfl
  | cons b rest ih => simpa only [List.map_cons, List.foldl_cons, advance] using ih

theorem run_encode (c : RationalCoefficient) :
    automaton.run (RawFractionMachine.encode c) = decide (c.numerator ≠ 0) := by
  change ((RawFractionMachine.encode c).foldl advance none).getD false = _
  simp only [RawFractionMachine.encode, ProductMachine.encode, IntMagnitudeMachine.encode,
    List.map_cons, List.foldl_append, List.foldl_cons, advance, Option.isSome_none,
    fold_left_one, fold_right, Option.getD_some]
  apply Bool.eq_iff_iff.mpr
  simp [IntMagnitudeMachine.encodeNat_eq_nil_iff, Int.natAbs_eq_zero]

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding finEncodingBoolBool
      (fun c => decide (c.numerator ≠ 0)) where
  tm := FiniteAutomatonMachine.computer automaton
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun c := by
    change TM2OutputsInTime (FiniteAutomatonMachine.computer automaton)
      ((RawFractionMachine.encode c).map id) (some ([decide (c.numerator ≠ 0)].map id))
      ((Polynomial.X + 1 : Polynomial ℕ).eval (RawFractionMachine.encode c).length)
    simpa only [List.map_id, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      run_encode] using FiniteAutomatonMachine.computer_outputs automaton (RawFractionMachine.encode c)

end RawFractionZeroMachine

end ImpDichotomy.Complexity
