import ImpDichotomy.Complexity.MachineConstantWord

/-!
# Compiling a fixed number of actual solver-program layers

A layer contains its concrete total function and a transformer of genuine
TM2 programs with polynomial output-time proofs. At depth zero the program
is the constant-false machine. Every successor compiles the concrete body
with the already compiled lower program. No oracle transition or supplied
unbounded solver occurs in the resulting finite machine.

The correctness theorem still requires the local correctness proof of the
actual chosen layer. This module does not postulate such a layer or prove
an unspecified CSP solver correct.
-/

namespace ImpDichotomy.Complexity.FiniteSolverUnrolling

open Turing Computability

structure ProgramLayer (A : Type) (encoding : FinEncoding A) where
  body : (A → Bool) → A → Bool
  compile : ∀ child : A → Bool,
    TM2ComputableInPolyTime encoding finEncodingBoolBool child →
    TM2ComputableInPolyTime encoding finEncodingBoolBool (body child)

variable {A : Type} {encoding : FinEncoding A}

def run (layer : ProgramLayer A encoding) : ℕ → A → Bool
  | 0 => fun _ => false
  | depth+1 => layer.body (run layer depth)

noncomputable def compiled (layer : ProgramLayer A encoding) :
    ∀ depth,TM2ComputableInPolyTime encoding finEncodingBoolBool (run layer depth)
  | 0 => constantEncodedComputableInPolyTime encoding finEncodingBoolBool false
  | depth+1 => layer.compile (run layer depth) (compiled layer depth)

theorem polynomialTime (layer : ProgramLayer A encoding) (depth : ℕ) :
    PolynomialTime encoding finEncodingBoolBool (run layer depth) := ⟨compiled layer depth⟩

noncomputable def outputs_compiled (layer : ProgramLayer A encoding) (depth : ℕ) (input : A) :
    TM2OutputsInTime (compiled layer depth).tm
      (List.map (compiled layer depth).inputAlphabet.invFun (encoding.encode input))
      (some (List.map (compiled layer depth).outputAlphabet.invFun
        (finEncodingBoolBool.encode (run layer depth input))))
      ((compiled layer depth).time.eval (encoding.encode input).length) :=
  (compiled layer depth).outputsFun input

theorem correct_below {S : Type} (layer : ProgramLayer A encoding)
    (valid : S → A → Prop) (rank : S → ℕ) (spec : S → Bool → Prop)
    (step_spec : ∀ child : A → Bool,∀ state input,valid state input →
      (∀ query queryInput,valid query queryInput → rank query<rank state → spec query (child queryInput)) →
      spec state (layer.body child input)) :
    ∀ depth state input,valid state input → rank state<depth →
      spec state (run layer depth input) := by
  intro depth
  induction depth with
  | zero => intro state input _ h; omega
  | succ depth ih =>
      intro state input hvalid hrank
      apply step_spec (run layer depth) state input hvalid
      intro query queryInput hquery hsmall
      exact ih query queryInput hquery (by omega)

theorem fixed_depth_correct {S : Type} (layer : ProgramLayer A encoding)
    (valid : S → A → Prop) (rank : S → ℕ) (spec : S → Bool → Prop) (bound : ℕ)
    (hbound : ∀ state input,valid state input → rank state≤bound)
    (step_spec : ∀ child : A → Bool,∀ state input,valid state input →
      (∀ query queryInput,valid query queryInput → rank query<rank state → spec query (child queryInput)) →
      spec state (layer.body child input)) :
    ∀ state input,valid state input → spec state (run layer (bound+1) input) := by
  intro state input hvalid
  exact correct_below layer valid rank spec step_spec (bound+1) state input hvalid
    (Nat.lt_succ_of_le (hbound state input hvalid))

end ImpDichotomy.Complexity.FiniteSolverUnrolling
