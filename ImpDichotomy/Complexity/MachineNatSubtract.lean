import ImpDichotomy.Complexity.BinarySubtraction

/-!
# Actual binary comparison and truncated subtraction

A Boolean parameter selects the final output: the last borrow is the strict
comparison, while subtraction discards an underflowed result and otherwise
trims its high zero bits. Every mode empties all nonoutput stacks.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace NatSubtractMachine

abbrev Stack := NatAddMachine.Stack
abbrev alphabet := NatAddMachine.alphabet
abbrev Control := NatAddMachine.Control
abbrev initial := NatAddMachine.initial
abbrev tokenBit := NatAddMachine.tokenBit

inductive Label
  | collect
  | prepare
  | subtract
  | finish
  | discard
  | trim
  | reverse
  deriving DecidableEq, Fintype

def computer (comparison : Bool) : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype PairSymbol)
  Λ := Label
  main := .collect
  σ := Control
  initialState := initial
  m
    | .collect => .pop .input (fun state token => { state with token := token })
        (.branch (fun state => (tokenBit state.token).isSome)
          (.push .temporary (fun state => (tokenBit state.token).getD false)
            (.load (fun _ => initial) (.goto (fun _ => .collect))))
          (.load (fun _ => initial) (.goto (fun _ => .prepare))))
    | .prepare => .pop .temporary (fun _ head => { initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.push .left (fun state => state.left.getD false)
            (.load (fun _ => initial) (.goto (fun _ => .prepare))))
          (.load (fun _ => initial) (.goto (fun _ => .subtract))))
    | .subtract => .pop .left (fun state head => { state with left := head })
        (.pop .input (fun state token => { state with right := tokenBit token })
          (.branch (fun state => state.left.isSome || state.right.isSome)
            (.push .sum (fun state => NatAddMachine.sumBit state.carry
                (state.left.getD false) (state.right.getD false))
              (.load (fun state => ⟨nextBorrow state.carry (state.left.getD false)
                  (state.right.getD false), none, none, none⟩)
                (.goto (fun _ => .subtract))))
            (.load (fun state => ⟨state.carry, none, none, none⟩)
              (.goto (fun _ => .finish)))))
    | .finish => if comparison then
        .push .output NatAddMachine.Control.carry (.load (fun _ => initial) (.goto (fun _ => .discard)))
      else .branch NatAddMachine.Control.carry
        (.load (fun _ => initial) (.goto (fun _ => .discard)))
        (.load (fun _ => initial) (.goto (fun _ => .trim)))
    | .discard => .pop .sum (fun _ head => { initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.load (fun _ => initial) (.goto (fun _ => .discard)))
          (.load (fun _ => initial) .halt))
    | .trim => .pop .sum (fun _ head => { initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.branch (fun state => state.left.getD false)
            (.push .output (fun _ => true)
              (.load (fun _ => initial) (.goto (fun _ => .reverse))))
            (.load (fun _ => initial) (.goto (fun _ => .trim))))
          (.load (fun _ => initial) .halt))
    | .reverse => .pop .sum (fun _ head => { initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.push .output (fun state => state.left.getD false)
            (.load (fun _ => initial) (.goto (fun _ => .reverse))))
          (.load (fun _ => initial) .halt))

def cfg (comparison : Bool) (label : Label) (borrow : Bool) (input : List PairSymbol)
    (temporary left sum output : Bits) : (computer comparison).Cfg where
  l := some label
  var := ⟨borrow, none, none, none⟩
  stk
    | .input => input
    | .temporary => temporary
    | .left => left
    | .sum => sum
    | .output => output

macro "prove_subtract_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · rfl
             · rfl
             · funext k; cases k <;> rfl))

theorem init_eq_cfg (comparison : Bool) (input : List PairSymbol) :
    initList (computer comparison) input = cfg comparison .collect false input [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem collect_cons_step (comparison bit : Bool) (input : List PairSymbol)
    (temporary left sum output : Bits) :
    (computer comparison).step (cfg comparison .collect false (.bit bit :: input) temporary left sum output) =
      some (cfg comparison .collect false input (bit :: temporary) left sum output) := by
  prove_subtract_step

theorem collect_separator_step (comparison : Bool) (input : List PairSymbol)
    (temporary left sum output : Bits) :
    (computer comparison).step (cfg comparison .collect false (.separator :: input) temporary left sum output) =
      some (cfg comparison .prepare false input temporary left sum output) := by
  prove_subtract_step

theorem prepare_cons_step (comparison bit : Bool) (input : List PairSymbol)
    (temporary left sum output : Bits) :
    (computer comparison).step (cfg comparison .prepare false input (bit :: temporary) left sum output) =
      some (cfg comparison .prepare false input temporary (bit :: left) sum output) := by
  prove_subtract_step

theorem prepare_nil_step (comparison : Bool) (input : List PairSymbol) (left sum output : Bits) :
    (computer comparison).step (cfg comparison .prepare false input [] left sum output) =
      some (cfg comparison .subtract false input [] left sum output) := by
  prove_subtract_step

theorem subtract_cons_cons_step (comparison borrow a b : Bool) (left right sum output : Bits) :
    (computer comparison).step
      (cfg comparison .subtract borrow (.bit b :: right.map .bit) [] (a :: left) sum output) =
      some (cfg comparison .subtract (nextBorrow borrow a b) (right.map .bit) [] left
        (NatAddMachine.sumBit borrow a b :: sum) output) := by
  prove_subtract_step

theorem subtract_left_step (comparison borrow a : Bool) (left sum output : Bits) :
    (computer comparison).step (cfg comparison .subtract borrow [] [] (a :: left) sum output) =
      some (cfg comparison .subtract (nextBorrow borrow a false) [] [] left
        (NatAddMachine.sumBit borrow a false :: sum) output) := by
  prove_subtract_step

theorem subtract_right_step (comparison borrow b : Bool) (right sum output : Bits) :
    (computer comparison).step (cfg comparison .subtract borrow (.bit b :: right.map .bit) [] [] sum output) =
      some (cfg comparison .subtract (nextBorrow borrow false b) (right.map .bit) [] []
        (NatAddMachine.sumBit borrow false b :: sum) output) := by
  prove_subtract_step

theorem subtract_nil_step (comparison borrow : Bool) (sum output : Bits) :
    (computer comparison).step (cfg comparison .subtract borrow [] [] [] sum output) =
      some (cfg comparison .finish borrow [] [] [] sum output) := by
  prove_subtract_step

theorem finish_comparison_step (borrow : Bool) (sum : Bits) :
    (computer true).step (cfg true .finish borrow [] [] [] sum []) =
      some (cfg true .discard false [] [] [] sum [borrow]) := by
  prove_subtract_step

theorem finish_underflow_step (sum : Bits) :
    (computer false).step (cfg false .finish true [] [] [] sum []) =
      some (cfg false .discard false [] [] [] sum []) := by
  prove_subtract_step

theorem finish_noUnderflow_step (sum : Bits) :
    (computer false).step (cfg false .finish false [] [] [] sum []) =
      some (cfg false .trim false [] [] [] sum []) := by
  prove_subtract_step

theorem discard_cons_step (comparison bit : Bool) (sum output : Bits) :
    (computer comparison).step (cfg comparison .discard false [] [] [] (bit :: sum) output) =
      some (cfg comparison .discard false [] [] [] sum output) := by
  prove_subtract_step

theorem discard_nil_step (comparison : Bool) (output : Bits) :
    (computer comparison).step (cfg comparison .discard false [] [] [] [] output) =
      some (haltList (computer comparison) output) := by
  prove_subtract_step

theorem trim_false_step (comparison : Bool) (sum : Bits) :
    (computer comparison).step (cfg comparison .trim false [] [] [] (false :: sum) []) =
      some (cfg comparison .trim false [] [] [] sum []) := by
  prove_subtract_step

theorem trim_true_step (comparison : Bool) (sum : Bits) :
    (computer comparison).step (cfg comparison .trim false [] [] [] (true :: sum) []) =
      some (cfg comparison .reverse false [] [] [] sum [true]) := by
  prove_subtract_step

theorem trim_nil_step (comparison : Bool) :
    (computer comparison).step (cfg comparison .trim false [] [] [] [] []) =
      some (haltList (computer comparison) []) := by
  prove_subtract_step

theorem reverse_cons_step (comparison bit : Bool) (sum output : Bits) :
    (computer comparison).step (cfg comparison .reverse false [] [] [] (bit :: sum) output) =
      some (cfg comparison .reverse false [] [] [] sum (bit :: output)) := by
  prove_subtract_step

theorem reverse_nil_step (comparison : Bool) (output : Bits) :
    (computer comparison).step (cfg comparison .reverse false [] [] [] [] output) =
      some (haltList (computer comparison) output) := by
  prove_subtract_step

def collect_run (comparison : Bool) (left right temporary saved sum output : Bits) :
    EvalsToInTime (computer comparison).step
      (cfg comparison .collect false (left.map .bit ++ .separator :: right.map .bit) temporary saved sum output)
      (some (cfg comparison .prepare false (right.map .bit) (left.reverse ++ temporary) saved sum output))
      (left.length + 1) := by
  induction left generalizing temporary with
  | nil => exact ⟨⟨1, collect_separator_step comparison _ _ _ _ _⟩, le_refl _⟩
  | cons bit left ih =>
    let htail := ih (bit :: temporary)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      List.map_cons, List.cons_append, collect_cons_step, List.reverse_cons,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def prepare_run (comparison : Bool) (input : List PairSymbol) (temporary left sum output : Bits) :
    EvalsToInTime (computer comparison).step (cfg comparison .prepare false input temporary left sum output)
      (some (cfg comparison .subtract false input [] (temporary.reverse ++ left) sum output))
      (temporary.length + 1) := by
  induction temporary generalizing left with
  | nil => exact ⟨⟨1, prepare_nil_step comparison _ _ _ _⟩, le_refl _⟩
  | cons bit temporary ih =>
    let htail := ih (bit :: left)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      prepare_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append]
      using htail.evals_in_steps

def subtract_run (comparison borrow : Bool) (left right sum output : Bits) :
    EvalsToInTime (computer comparison).step
      (cfg comparison .subtract borrow (right.map .bit) [] left sum output)
      (some (cfg comparison .finish (subtractBits borrow left right).2 [] [] []
        ((subtractBits borrow left right).1.reverse ++ sum) output))
      (left.length + right.length + 1) := by
  induction left generalizing borrow right sum with
  | nil =>
    induction right generalizing borrow sum with
    | nil =>
      refine ⟨⟨1, ?_⟩, le_refl _⟩
      simpa only [subtractBits, List.map_nil, List.reverse_nil, List.nil_append] using
        subtract_nil_step comparison borrow sum output
    | cons bit right ih =>
      let htail := ih (nextBorrow borrow false bit) (NatAddMachine.sumBit borrow false bit :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
        List.map_cons, subtract_right_step, subtractBits, List.reverse_cons,
        List.append_assoc, List.singleton_append] using htail.evals_in_steps
  | cons bit left ih =>
    cases right with
    | nil =>
      let htail := ih (nextBorrow borrow bit false) [] (NatAddMachine.sumBit borrow bit false :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
        List.map_nil, subtract_left_step, subtractBits, List.reverse_cons,
        List.append_assoc, List.singleton_append] using htail.evals_in_steps
    | cons bit' right =>
      let htail := ih (nextBorrow borrow bit bit') right (NatAddMachine.sumBit borrow bit bit' :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by have h := htail.steps_le_m; simp only [List.length_cons]; omega
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
        List.map_cons, subtract_cons_cons_step, subtractBits, List.reverse_cons,
        List.append_assoc, List.singleton_append] using htail.evals_in_steps

def reverse_run (comparison : Bool) (sum output : Bits) :
    EvalsToInTime (computer comparison).step (cfg comparison .reverse false [] [] [] sum output)
      (some (haltList (computer comparison) (sum.reverse ++ output))) (sum.length + 1) := by
  induction sum generalizing output with
  | nil => exact ⟨⟨1, reverse_nil_step comparison output⟩, le_refl _⟩
  | cons bit sum ih =>
    let htail := ih (bit :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      reverse_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append]
      using htail.evals_in_steps

def discard_run (comparison : Bool) (sum output : Bits) :
    EvalsToInTime (computer comparison).step (cfg comparison .discard false [] [] [] sum output)
      (some (haltList (computer comparison) output)) (sum.length + 1) := by
  induction sum with
  | nil => exact ⟨⟨1, discard_nil_step comparison output⟩, le_refl _⟩
  | cons bit sum ih =>
    refine {
      steps := ih.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right ih.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      discard_cons_step] using ih.evals_in_steps

private def within {comparison : Bool} {start : (computer comparison).Cfg}
    {finish : Option (computer comparison).Cfg} {m n : ℕ}
    (h : EvalsToInTime (computer comparison).step start finish m) (hle : m ≤ n) :
    EvalsToInTime (computer comparison).step start finish n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def oneStep {comparison : Bool} {start finish : (computer comparison).Cfg}
    (h : (computer comparison).step start = some finish) :
    EvalsToInTime (computer comparison).step start (some finish) 1 := ⟨⟨1, h⟩, le_refl _⟩

def trim_run (comparison : Bool) (sum : Bits) :
    EvalsToInTime (computer comparison).step (cfg comparison .trim false [] [] [] sum [])
      (some (haltList (computer comparison) (trimReverse sum))) (sum.length + 2) := by
  induction sum with
  | nil => exact within (oneStep (trim_nil_step comparison)) (by simp)
  | cons bit sum ih =>
    cases bit
    · let hstep := oneStep (trim_false_step comparison sum)
      exact within (EvalsToInTime.trans (computer comparison).step _ _ _ _ _ hstep ih) (by simp)
    · let hstep := oneStep (trim_true_step comparison sum)
      let hrest := reverse_run comparison sum [true]
      exact within (EvalsToInTime.trans (computer comparison).step _ _ _ _ _ hstep hrest) (by simp)

def finishOutput (comparison borrow : Bool) (sum : Bits) : Bits :=
  if comparison then [borrow] else if borrow then [] else trimReverse sum

def finish_run (comparison borrow : Bool) (sum : Bits) :
    EvalsToInTime (computer comparison).step (cfg comparison .finish borrow [] [] [] sum [])
      (some (haltList (computer comparison) (finishOutput comparison borrow sum)))
      (sum.length + 3) := by
  cases comparison
  · cases borrow
    · let hstep := oneStep (finish_noUnderflow_step sum)
      exact within (EvalsToInTime.trans (computer false).step _ _ _ _ _ hstep (trim_run false sum))
        (by simp)
    · let hstep := oneStep (finish_underflow_step sum)
      exact within (EvalsToInTime.trans (computer false).step _ _ _ _ _ hstep (discard_run false sum []))
        (by simp)
  · let hstep := oneStep (finish_comparison_step borrow sum)
    exact within (EvalsToInTime.trans (computer true).step _ _ _ _ _ hstep (discard_run true sum [borrow]))
      (by simp)

def computer_outputs (comparison : Bool) (left right : Bits) :
    TM2OutputsInTime (computer comparison) (left.map .bit ++ .separator :: right.map .bit)
      (some (finishOutput comparison (subtractBits false left right).2
        (subtractBits false left right).1.reverse)) (6 * (left.length + right.length + 1) + 2) := by
  have hc : EvalsToInTime (computer comparison).step
      (initList (computer comparison) (left.map .bit ++ .separator :: right.map .bit))
      (some (cfg comparison .prepare false (right.map .bit) left.reverse [] [] [])) (left.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using collect_run comparison left right [] [] [] []
  have hp : EvalsToInTime (computer comparison).step
      (cfg comparison .prepare false (right.map .bit) left.reverse [] [] [])
      (some (cfg comparison .subtract false (right.map .bit) [] left [] [])) (left.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      prepare_run comparison (right.map .bit) left.reverse [] [] []
  have hs : EvalsToInTime (computer comparison).step
      (cfg comparison .subtract false (right.map .bit) [] left [] [])
      (some (cfg comparison .finish (subtractBits false left right).2 [] [] []
        (subtractBits false left right).1.reverse [])) (left.length + right.length + 1) := by
    simpa only [List.append_nil] using subtract_run comparison false left right [] []
  let hf := finish_run comparison (subtractBits false left right).2 (subtractBits false left right).1.reverse
  let hcp := EvalsToInTime.trans (computer comparison).step _ _ _ _ _ hc hp
  let hcps := EvalsToInTime.trans (computer comparison).step _ _ _ _ _ hcp hs
  let h := EvalsToInTime.trans (computer comparison).step _ _ _ _ _ hcps hf
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  rw [List.length_reverse, subtractBits_length]
  have hmax : max left.length right.length ≤ left.length + right.length := max_le (by omega) (by omega)
  omega

theorem finishOutput_subtract (left right : Bits) :
    finishOutput false (subtractBits false left right).2 (subtractBits false left right).1.reverse =
      truncatedSubtract left right := by
  simp only [finishOutput, Bool.false_eq_true, ↓reduceIte, truncatedSubtract,
    trimReverse_eq_normalize, List.reverse_reverse]

theorem finalBorrow_eq_decide (left right : Bits) :
    (subtractBits false left right).2 = decide (value left < value right) := by
  apply Bool.eq_iff_iff.mpr
  simp [subtractBits_finalBorrow]

end NatSubtractMachine

noncomputable def natSubtractionComputableInPolyTime :
    TM2ComputableInPolyTime NatAddMachine.pairEncoding finEncodingNatBool
      (fun p : ℕ × ℕ => p.1 - p.2) where
  tm := NatSubtractMachine.computer false
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 6 * Polynomial.X + 2
  outputsFun p := by
    change TM2OutputsInTime (NatSubtractMachine.computer false) ((NatAddMachine.encodePair p).map id)
      (some ((encodeNat (p.1 - p.2)).map id))
      ((6 * Polynomial.X + 2).eval (NatAddMachine.encodePair p).length)
    simpa [NatAddMachine.encodePair, NatSubtractMachine.finishOutput_subtract,
      NatSubtractMachine.truncatedSubtract_encodeNat] using
      NatSubtractMachine.computer_outputs false (encodeNat p.1) (encodeNat p.2)

noncomputable def natLessThanComputableInPolyTime :
    TM2ComputableInPolyTime NatAddMachine.pairEncoding finEncodingBoolBool
      (fun p : ℕ × ℕ => decide (p.1 < p.2)) where
  tm := NatSubtractMachine.computer true
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 6 * Polynomial.X + 2
  outputsFun p := by
    change TM2OutputsInTime (NatSubtractMachine.computer true) ((NatAddMachine.encodePair p).map id)
      (some ((encodeBool (decide (p.1 < p.2))).map id))
      ((6 * Polynomial.X + 2).eval (NatAddMachine.encodePair p).length)
    simpa [NatAddMachine.encodePair, NatSubtractMachine.finishOutput,
      NatSubtractMachine.finalBorrow_eq_decide, encodeBool] using
      NatSubtractMachine.computer_outputs true (encodeNat p.1) (encodeNat p.2)

theorem polynomialTime_natSubtraction :
    PolynomialTime NatAddMachine.pairEncoding finEncodingNatBool (fun p : ℕ × ℕ => p.1 - p.2) :=
  ⟨natSubtractionComputableInPolyTime⟩

theorem polynomialTime_natLessThan :
    PolynomialTime NatAddMachine.pairEncoding finEncodingBoolBool (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  ⟨natLessThanComputableInPolyTime⟩

end ImpDichotomy.Complexity
