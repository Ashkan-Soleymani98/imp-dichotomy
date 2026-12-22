import ImpDichotomy.Complexity.Machine

/-!
# Small actual machine certificates

Boolean negation is computed by a fixed finite TM2 program. A separate
constant-output program consumes every input bit before halting, so its
certificate respects the required empty work stacks and exact output format.
-/

namespace ImpDichotomy.Complexity

open Turing Computability Turing.TM2.Stmt

def booleanNotComputer : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop () (fun _ b => !(b.getD false))
    (.push () id (.load (fun _ => false) .halt))

noncomputable def booleanNotComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingBoolBool finEncodingBoolBool Bool.not where
  tm := booleanNotComputer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 1
  outputsFun b := by
    cases b <;> exact {
      steps := 1
      evals_in_steps := rfl
      steps_le_m := by simp
    }

def constantBooleanComputer (b : Bool) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Option Bool
  initialState := none
  m _ := .peek () (fun _ head => head)
    (.branch Option.isSome
      (.pop () (fun _ _ => none) (.goto (fun _ => ())))
      (.push () (fun _ => b) (.load (fun _ => none) .halt)))

theorem constantBooleanComputer_cons_step (b a : Bool) (rest : Bits) :
    (constantBooleanComputer b).step (initList (constantBooleanComputer b) (a :: rest)) =
      some (initList (constantBooleanComputer b) rest) := by
  rfl

theorem constantBooleanComputer_nil_step (b : Bool) :
    (constantBooleanComputer b).step (initList (constantBooleanComputer b) []) =
      some (haltList (constantBooleanComputer b) [b]) := by
  rfl

def constantBooleanComputer_outputs (b : Bool) (input : Bits) :
    TM2OutputsInTime (constantBooleanComputer b) input (some [b]) (input.length + 1) := by
  induction input with
  | nil => exact {
      steps := 1
      evals_in_steps := rfl
      steps_le_m := by simp
    }
  | cons a rest ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      constantBooleanComputer_cons_step] using ih.evals_in_steps

noncomputable def constantBooleanComputableInPolyTime (b : Bool) :
    TM2ComputableInPolyTime bitsEncoding finEncodingBoolBool (fun _ => b) where
  tm := constantBooleanComputer b
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.X + 1
  outputsFun input := by
    change TM2OutputsInTime (constantBooleanComputer b) (input.map id)
      (some ((encodeBool b).map id)) ((Polynomial.X + 1).eval input.length)
    simpa [encodeBool] using constantBooleanComputer_outputs b input

theorem inP_empty : InP ∅ := by
  refine ⟨fun _ => false, ⟨constantBooleanComputableInPolyTime false⟩, ?_⟩
  simp

theorem inP_univ : InP Set.univ := by
  refine ⟨fun _ => true, ⟨constantBooleanComputableInPolyTime true⟩, ?_⟩
  simp

end ImpDichotomy.Complexity
