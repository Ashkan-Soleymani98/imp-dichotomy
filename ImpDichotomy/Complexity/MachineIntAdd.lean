import ImpDichotomy.Complexity.BinarySignedAddition

/-!
# Signed binary addition on an actual finite TM2 machine

Equal signs select carry addition. Opposite signs select borrow subtraction;
an underflowed word is reversed and negated with one finite carry bit before
its high zero bits are removed. Signs and carry are finite control only.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace IntAddMachine

open NatSubtractMachine

abbrev Stack := NatAddMachine.Stack
abbrev alphabet := NatAddMachine.alphabet

inductive Label
  | firstSign | collect | secondSign | prepare | arithmetic
  | negPrepare | negate | trim | reverse | finish
  deriving DecidableEq, Fintype

set_option synthInstance.maxSize 256 in
structure Control where
  signLeft : Bool
  signRight : Bool
  carry : Bool
  left : Option Bool
  right : Option Bool
  token : Option PairSymbol
  deriving DecidableEq, Fintype

def state (signLeft signRight carry : Bool) : Control :=
  ⟨signLeft, signRight, carry, none, none, none⟩

def initial : Control := state false false false

def reset (control : Control) (carry : Bool) : Control :=
  state control.signLeft control.signRight carry

def nextArithmeticCarry (sx sy carry left right : Bool) : Bool :=
  if sx = sy then NatAddMachine.nextCarry carry left right else nextBorrow carry left right

def go (label : Label) : TM2.Stmt alphabet Label Control :=
  .load (fun control => reset control false) (.goto (fun _ => label))

def computer : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype PairSymbol)
  Λ := Label
  main := .firstSign
  σ := Control
  initialState := initial
  m
    | .firstSign => .pop .input
        (fun _ token => state ((NatAddMachine.tokenBit token).getD false) false false)
        (.goto (fun _ => .collect))
    | .collect => .pop .input (fun control token => { control with token := token })
        (.branch (fun control => (NatAddMachine.tokenBit control.token).isSome)
          (.push .temporary (fun control => (NatAddMachine.tokenBit control.token).getD false) (go .collect))
          (go .secondSign))
    | .secondSign => .pop .input
        (fun control token => state control.signLeft ((NatAddMachine.tokenBit token).getD false) false)
        (.goto (fun _ => .prepare))
    | .prepare => .pop .temporary (fun control head => { control with left := head })
        (.branch (fun control => control.left.isSome)
          (.push .left (fun control => control.left.getD false) (go .prepare))
          (go .arithmetic))
    | .arithmetic => .pop .left (fun control head => { control with left := head })
        (.pop .input (fun control token => { control with right := NatAddMachine.tokenBit token })
          (.branch (fun control => control.left.isSome || control.right.isSome)
            (.push .sum (fun control => NatAddMachine.sumBit control.carry
                (control.left.getD false) (control.right.getD false))
              (.load (fun control => reset control (nextArithmeticCarry control.signLeft control.signRight
                  control.carry (control.left.getD false) (control.right.getD false)))
                (.goto (fun _ => .arithmetic))))
            (.branch (fun control => decide (control.signLeft = control.signRight))
              (.branch Control.carry (.push .sum (fun _ => true) (go .trim)) (go .trim))
              (.branch Control.carry
                (.load (fun control => state control.signRight control.signRight true)
                  (.goto (fun _ => .negPrepare)))
                (go .trim)))))
    | .negPrepare => .pop .sum (fun control head => { control with left := head })
        (.branch (fun control => control.left.isSome)
          (.push .left (fun control => control.left.getD false)
            (.load (fun control => reset control true) (.goto (fun _ => .negPrepare))))
          (.load (fun control => reset control true) (.goto (fun _ => .negate))))
    | .negate => .pop .left (fun control head => { control with left := head })
        (.branch (fun control => control.left.isSome)
          (.push .sum (fun control => if control.carry then control.left.getD false else !(control.left.getD false))
            (.load (fun control => reset control (control.carry && !(control.left.getD false)))
              (.goto (fun _ => .negate))))
          (go .trim))
    | .trim => .pop .sum (fun control head => { control with left := head })
        (.branch (fun control => control.left.isSome)
          (.branch (fun control => control.left.getD false)
            (.push .output (fun _ => true) (go .reverse)) (go .trim))
          (go .finish))
    | .reverse => .pop .sum (fun control head => { control with left := head })
        (.branch (fun control => control.left.isSome)
          (.push .output (fun control => control.left.getD false) (go .reverse)) (go .finish))
    | .finish => .peek .output (fun control head => { control with left := head })
        (.push .output (fun control => control.left.isSome && control.signLeft)
          (.load (fun _ => initial) .halt))

def cfg (label : Label) (sx sy carry : Bool) (input : List PairSymbol)
    (temporary left sum output : Bits) : computer.Cfg where
  l := some label
  var := state sx sy carry
  stk
    | .input => input
    | .temporary => temporary
    | .left => left
    | .sum => sum
    | .output => output

macro "prove_int_add_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · rfl
             · rfl
             · funext k; cases k <;> rfl))

theorem init_eq_cfg (input : List PairSymbol) :
    initList computer input = cfg .firstSign false false false input [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem firstSign_step (sign : Bool) (input : List PairSymbol) :
    computer.step (cfg .firstSign false false false (.bit sign :: input) [] [] [] []) =
      some (cfg .collect sign false false input [] [] [] []) := by prove_int_add_step

theorem collect_cons_step (sx sy bit : Bool) (input : List PairSymbol) (temporary left sum output : Bits) :
    computer.step (cfg .collect sx sy false (.bit bit :: input) temporary left sum output) =
      some (cfg .collect sx sy false input (bit :: temporary) left sum output) := by prove_int_add_step

theorem collect_separator_step (sx sy : Bool) (input : List PairSymbol) (temporary left sum output : Bits) :
    computer.step (cfg .collect sx sy false (.separator :: input) temporary left sum output) =
      some (cfg .secondSign sx sy false input temporary left sum output) := by prove_int_add_step

theorem secondSign_step (sx sy sign : Bool) (input : List PairSymbol) (temporary left sum output : Bits) :
    computer.step (cfg .secondSign sx sy false (.bit sign :: input) temporary left sum output) =
      some (cfg .prepare sx sign false input temporary left sum output) := by prove_int_add_step

theorem prepare_cons_step (sx sy bit : Bool) (input : List PairSymbol) (temporary left sum output : Bits) :
    computer.step (cfg .prepare sx sy false input (bit :: temporary) left sum output) =
      some (cfg .prepare sx sy false input temporary (bit :: left) sum output) := by prove_int_add_step

theorem prepare_nil_step (sx sy : Bool) (input : List PairSymbol) (left sum output : Bits) :
    computer.step (cfg .prepare sx sy false input [] left sum output) =
      some (cfg .arithmetic sx sy false input [] left sum output) := by prove_int_add_step

theorem arithmetic_cons_cons_step (sx sy carry a b : Bool) (left right sum output : Bits) :
    computer.step (cfg .arithmetic sx sy carry (.bit b :: right.map .bit) [] (a :: left) sum output) =
      some (cfg .arithmetic sx sy (nextArithmeticCarry sx sy carry a b)
        (right.map .bit) [] left (NatAddMachine.sumBit carry a b :: sum) output) := by prove_int_add_step

theorem arithmetic_left_step (sx sy carry a : Bool) (left sum output : Bits) :
    computer.step (cfg .arithmetic sx sy carry [] [] (a :: left) sum output) =
      some (cfg .arithmetic sx sy (nextArithmeticCarry sx sy carry a false)
        [] [] left (NatAddMachine.sumBit carry a false :: sum) output) := by prove_int_add_step

theorem arithmetic_right_step (sx sy carry b : Bool) (right sum output : Bits) :
    computer.step (cfg .arithmetic sx sy carry (.bit b :: right.map .bit) [] [] sum output) =
      some (cfg .arithmetic sx sy (nextArithmeticCarry sx sy carry false b)
        (right.map .bit) [] [] (NatAddMachine.sumBit carry false b :: sum) output) := by prove_int_add_step

theorem addition_nil_step (sign carry : Bool) (sum output : Bits) :
    computer.step (cfg .arithmetic sign sign carry [] [] [] sum output) =
      some (cfg .trim sign sign false [] [] []
        ((NatAddMachine.addBits carry [] []).reverse ++ sum) output) := by
  cases sign <;> cases carry <;> prove_int_add_step

def subtractionEnd (sx sy borrow : Bool) (sum output : Bits) : computer.Cfg :=
  if borrow then cfg .negPrepare sy sy true [] [] [] sum output
  else cfg .trim sx sy false [] [] [] sum output

theorem subtraction_nil_step (sx sy borrow : Bool) (hsign : sx ≠ sy) (sum output : Bits) :
    computer.step (cfg .arithmetic sx sy borrow [] [] [] sum output) =
      some (subtractionEnd sx sy borrow sum output) := by
  cases sx <;> cases sy <;> cases borrow <;> simp_all <;> prove_int_add_step

theorem negPrepare_cons_step (sx sy bit : Bool) (left sum output : Bits) :
    computer.step (cfg .negPrepare sx sy true [] [] left (bit :: sum) output) =
      some (cfg .negPrepare sx sy true [] [] (bit :: left) sum output) := by prove_int_add_step

theorem negPrepare_nil_step (sx sy : Bool) (left output : Bits) :
    computer.step (cfg .negPrepare sx sy true [] [] left [] output) =
      some (cfg .negate sx sy true [] [] left [] output) := by prove_int_add_step

theorem negate_cons_step (sx sy carry bit : Bool) (left sum output : Bits) :
    computer.step (cfg .negate sx sy carry [] [] (bit :: left) sum output) =
      some (cfg .negate sx sy (carry && !bit) [] [] left
        ((if carry then bit else !bit) :: sum) output) := by prove_int_add_step

theorem negate_nil_step (sx sy carry : Bool) (sum output : Bits) :
    computer.step (cfg .negate sx sy carry [] [] [] sum output) =
      some (cfg .trim sx sy false [] [] [] sum output) := by prove_int_add_step

theorem trim_false_step (sx sy : Bool) (sum : Bits) :
    computer.step (cfg .trim sx sy false [] [] [] (false :: sum) []) =
      some (cfg .trim sx sy false [] [] [] sum []) := by prove_int_add_step

theorem trim_true_step (sx sy : Bool) (sum : Bits) :
    computer.step (cfg .trim sx sy false [] [] [] (true :: sum) []) =
      some (cfg .reverse sx sy false [] [] [] sum [true]) := by prove_int_add_step

theorem trim_nil_step (sx sy : Bool) :
    computer.step (cfg .trim sx sy false [] [] [] [] []) =
      some (cfg .finish sx sy false [] [] [] [] []) := by prove_int_add_step

theorem reverse_cons_step (sx sy bit : Bool) (sum output : Bits) :
    computer.step (cfg .reverse sx sy false [] [] [] (bit :: sum) output) =
      some (cfg .reverse sx sy false [] [] [] sum (bit :: output)) := by prove_int_add_step

theorem reverse_nil_step (sx sy : Bool) (output : Bits) :
    computer.step (cfg .reverse sx sy false [] [] [] [] output) =
      some (cfg .finish sx sy false [] [] [] [] output) := by prove_int_add_step

theorem finish_step (sx sy : Bool) (output : Bits) :
    computer.step (cfg .finish sx sy false [] [] [] [] output) =
      some (haltList computer (signedWord sx output)) := by
  cases output <;> prove_int_add_step

private def within {start : computer.Cfg} {finish : Option computer.Cfg} {m n : ℕ}
    (h : EvalsToInTime computer.step start finish m) (hle : m ≤ n) :
    EvalsToInTime computer.step start finish n := ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def oneStep {start finish : computer.Cfg} (h : computer.step start = some finish) :
    EvalsToInTime computer.step start (some finish) 1 := ⟨⟨1, h⟩, le_refl _⟩

def collect_run (sx sy : Bool) (left : Bits) (right : List PairSymbol)
    (temporary saved sum output : Bits) :
    EvalsToInTime computer.step
      (cfg .collect sx sy false (left.map .bit ++ .separator :: right) temporary saved sum output)
      (some (cfg .secondSign sx sy false right (left.reverse ++ temporary) saved sum output))
      (left.length + 1) := by
  induction left generalizing temporary with
  | nil => exact oneStep (collect_separator_step _ _ _ _ _ _ _)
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

def prepare_run (sx sy : Bool) (input : List PairSymbol) (temporary left sum output : Bits) :
    EvalsToInTime computer.step (cfg .prepare sx sy false input temporary left sum output)
      (some (cfg .arithmetic sx sy false input [] (temporary.reverse ++ left) sum output))
      (temporary.length + 1) := by
  induction temporary generalizing left with
  | nil => exact oneStep (prepare_nil_step _ _ _ _ _ _)
  | cons bit temporary ih =>
    let htail := ih (bit :: left)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      prepare_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def addition_run (sign carry : Bool) (left right sum output : Bits) :
    EvalsToInTime computer.step (cfg .arithmetic sign sign carry (right.map .bit) [] left sum output)
      (some (cfg .trim sign sign false [] [] [] ((NatAddMachine.addBits carry left right).reverse ++ sum) output))
      (left.length + right.length + 1) := by
  induction left generalizing carry right sum with
  | nil =>
    induction right generalizing carry sum with
    | nil => exact oneStep (addition_nil_step sign carry sum output)
    | cons bit right ih =>
      let htail := ih (NatAddMachine.nextCarry carry false bit) (NatAddMachine.sumBit carry false bit :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
        arithmetic_right_step, nextArithmeticCarry, ↓reduceIte, NatAddMachine.addBits_right_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps
  | cons bit left ih =>
    cases right with
    | nil =>
      let htail := ih (NatAddMachine.nextCarry carry bit false) [] (NatAddMachine.sumBit carry bit false :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_nil,
        arithmetic_left_step, nextArithmeticCarry, ↓reduceIte, NatAddMachine.addBits_left_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps
    | cons bit' right =>
      let htail := ih (NatAddMachine.nextCarry carry bit bit') right (NatAddMachine.sumBit carry bit bit' :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by have h := htail.steps_le_m; simp only [List.length_cons]; omega
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
        arithmetic_cons_cons_step, nextArithmeticCarry, ↓reduceIte, NatAddMachine.addBits,
        List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def subtraction_run (sx sy carry : Bool) (hsign : sx ≠ sy) (left right sum output : Bits) :
    EvalsToInTime computer.step (cfg .arithmetic sx sy carry (right.map .bit) [] left sum output)
      (some (subtractionEnd sx sy (subtractBits carry left right).2
        ((subtractBits carry left right).1.reverse ++ sum) output)) (left.length + right.length + 1) := by
  induction left generalizing carry right sum with
  | nil =>
    induction right generalizing carry sum with
    | nil =>
      simpa only [subtractBits, List.map_nil, List.reverse_nil, List.nil_append] using
        oneStep (subtraction_nil_step sx sy carry hsign sum output)
    | cons bit right ih =>
      let htail := ih (nextBorrow carry false bit) (NatAddMachine.sumBit carry false bit :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
        arithmetic_right_step, nextArithmeticCarry, hsign, ↓reduceIte, subtractBits,
        List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps
  | cons bit left ih =>
    cases right with
    | nil =>
      let htail := ih (nextBorrow carry bit false) [] (NatAddMachine.sumBit carry bit false :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_nil,
        arithmetic_left_step, nextArithmeticCarry, hsign, ↓reduceIte, subtractBits,
        List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps
    | cons bit' right =>
      let htail := ih (nextBorrow carry bit bit') right (NatAddMachine.sumBit carry bit bit' :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by have h := htail.steps_le_m; simp only [List.length_cons]; omega
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some, List.map_cons,
        arithmetic_cons_cons_step, nextArithmeticCarry, hsign, ↓reduceIte, subtractBits,
        List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def negPrepare_run (sx sy : Bool) (sum left output : Bits) :
    EvalsToInTime computer.step (cfg .negPrepare sx sy true [] [] left sum output)
      (some (cfg .negate sx sy true [] [] (sum.reverse ++ left) [] output)) (sum.length + 1) := by
  induction sum generalizing left with
  | nil => exact oneStep (negPrepare_nil_step _ _ _ _)
  | cons bit sum ih =>
    let htail := ih (bit :: left)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      negPrepare_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def negate_run (sx sy carry : Bool) (left sum output : Bits) :
    EvalsToInTime computer.step (cfg .negate sx sy carry [] [] left sum output)
      (some (cfg .trim sx sy false [] [] [] ((negateBits carry left).1.reverse ++ sum) output))
      (left.length + 1) := by
  induction left generalizing carry sum with
  | nil => exact oneStep (negate_nil_step _ _ _ _ _)
  | cons bit left ih =>
    let htail := ih (carry && !bit) ((if carry then bit else !bit) :: sum)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      negate_cons_step, negateBits, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def reverse_run (sx sy : Bool) (sum output : Bits) :
    EvalsToInTime computer.step (cfg .reverse sx sy false [] [] [] sum output)
      (some (cfg .finish sx sy false [] [] [] [] (sum.reverse ++ output))) (sum.length + 1) := by
  induction sum generalizing output with
  | nil => exact oneStep (reverse_nil_step _ _ _)
  | cons bit sum ih =>
    let htail := ih (bit :: output)
    refine {
      steps := htail.steps + 1
      evals_in_steps := ?_
      steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
    }
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      reverse_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append] using htail.evals_in_steps

def trim_run (sx sy : Bool) (sum : Bits) :
    EvalsToInTime computer.step (cfg .trim sx sy false [] [] [] sum [])
      (some (cfg .finish sx sy false [] [] [] [] (trimReverse sum))) (sum.length + 2) := by
  induction sum with
  | nil => exact within (oneStep (trim_nil_step sx sy)) (by simp)
  | cons bit sum ih =>
    cases bit
    · exact within (EvalsToInTime.trans computer.step _ _ _ _ _
        (oneStep (trim_false_step sx sy sum)) ih) (by simp)
    · exact within (EvalsToInTime.trans computer.step _ _ _ _ _
        (oneStep (trim_true_step sx sy sum)) (reverse_run sx sy sum [true])) (by simp)

def trim_outputs (sx sy : Bool) (word : Bits) :
    EvalsToInTime computer.step (cfg .trim sx sy false [] [] [] word.reverse [])
      (some (haltList computer (signedWord sx (normalize word)))) (word.length + 3) := by
  have ht := trim_run sx sy word.reverse
  have hf := oneStep (finish_step sx sy (trimReverse word.reverse))
  simpa only [List.length_reverse, trimReverse_eq_normalize, List.reverse_reverse,
    Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    EvalsToInTime.trans computer.step _ _ _ _ _ ht hf

def negate_outputs (sign : Bool) (word : Bits) :
    EvalsToInTime computer.step (cfg .negPrepare sign sign true [] [] [] word.reverse [])
      (some (haltList computer (signedWord sign (normalize (negateBits true word).1))))
      (3 * word.length + 5) := by
  have hp : EvalsToInTime computer.step
      (cfg .negPrepare sign sign true [] [] [] word.reverse [])
      (some (cfg .negate sign sign true [] [] word [] [])) (word.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      negPrepare_run sign sign word.reverse [] []
  have hn : EvalsToInTime computer.step (cfg .negate sign sign true [] [] word [] [])
      (some (cfg .trim sign sign false [] [] [] (negateBits true word).1.reverse []))
      (word.length + 1) := by simpa only [List.append_nil] using negate_run sign sign true word [] []
  let hpn := EvalsToInTime.trans computer.step _ _ _ _ _ hp hn
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ hpn (trim_outputs sign sign (negateBits true word).1)
  refine within h ?_
  rw [negateBits_length]
  omega

def arithmetic_outputs (sx sy : Bool) (left right : Bits) :
    EvalsToInTime computer.step (cfg .arithmetic sx sy false (right.map .bit) [] left [] [])
      (some (haltList computer (signedAddBits sx sy left right)))
      (5 * (left.length + right.length + 1) + 10) := by
  by_cases hsign : sx = sy
  · subst sy
    have ha : EvalsToInTime computer.step
        (cfg .arithmetic sx sx false (right.map .bit) [] left [] [])
        (some (cfg .trim sx sx false [] [] [] (NatAddMachine.addBits false left right).reverse []))
        (left.length + right.length + 1) := by
      simpa only [List.append_nil] using addition_run sx false left right [] []
    have h := EvalsToInTime.trans computer.step _ _ _ _ _ ha
      (trim_outputs sx sx (NatAddMachine.addBits false left right))
    simp only [signedAddBits, ↓reduceIte]
    refine within h ?_
    have hl := NatAddMachine.addBits_length_le false left right
    omega
  · have hs := subtraction_run sx sy false hsign left right [] []
    cases hborrow : (subtractBits false left right).2
    · have hs' : EvalsToInTime computer.step
          (cfg .arithmetic sx sy false (right.map .bit) [] left [] [])
          (some (cfg .trim sx sy false [] [] [] (subtractBits false left right).1.reverse []))
          (left.length + right.length + 1) := by
        simpa only [subtractionEnd, hborrow, Bool.false_eq_true, ↓reduceIte, List.append_nil] using hs
      have h := EvalsToInTime.trans computer.step _ _ _ _ _ hs'
        (trim_outputs sx sy (subtractBits false left right).1)
      simp only [signedAddBits, hsign, ↓reduceIte, hborrow, Bool.false_eq_true, ↓reduceIte]
      refine within h ?_
      rw [subtractBits_length]
      have hm : max left.length right.length ≤ left.length + right.length := max_le (by omega) (by omega)
      omega
    · have hs' : EvalsToInTime computer.step
          (cfg .arithmetic sx sy false (right.map .bit) [] left [] [])
          (some (cfg .negPrepare sy sy true [] [] [] (subtractBits false left right).1.reverse []))
          (left.length + right.length + 1) := by
        simpa only [subtractionEnd, hborrow, ↓reduceIte, List.append_nil] using hs
      have h := EvalsToInTime.trans computer.step _ _ _ _ _ hs'
        (negate_outputs sy (subtractBits false left right).1)
      simp only [signedAddBits, hsign, ↓reduceIte, hborrow]
      refine within h ?_
      rw [subtractBits_length]
      have hm : max left.length right.length ≤ left.length + right.length := max_le (by omega) (by omega)
      omega

def computer_outputs (sx sy : Bool) (left right : Bits) :
    TM2OutputsInTime computer
      (.bit sx :: left.map .bit ++ .separator :: .bit sy :: right.map .bit)
      (some (signedAddBits sx sy left right)) (10 * (left.length + right.length + 3) + 10) := by
  have hfirst : EvalsToInTime computer.step
      (initList computer (.bit sx :: left.map .bit ++ .separator :: .bit sy :: right.map .bit))
      (some (cfg .collect sx false false
        (left.map .bit ++ .separator :: .bit sy :: right.map .bit) [] [] [] [])) 1 := by
    rw [init_eq_cfg]
    exact oneStep (firstSign_step _ _)
  have hc := collect_run sx false left (.bit sy :: right.map .bit) [] [] [] []
  have hsecond := oneStep (secondSign_step sx false sy (right.map .bit) (left.reverse ++ []) [] [] [])
  have hp : EvalsToInTime computer.step
      (cfg .prepare sx sy false (right.map .bit) (left.reverse ++ []) [] [] [])
      (some (cfg .arithmetic sx sy false (right.map .bit) [] left [] [])) (left.length + 1) := by
    simpa only [List.append_nil, List.reverse_reverse, List.length_reverse] using
      prepare_run sx sy (right.map .bit) left.reverse [] [] []
  let h1 := EvalsToInTime.trans computer.step _ _ _ _ _ hfirst hc
  let h2 := EvalsToInTime.trans computer.step _ _ _ _ _ h1 hsecond
  let h3 := EvalsToInTime.trans computer.step _ _ _ _ _ h2 hp
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ h3 (arithmetic_outputs sx sy left right)
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  omega

end IntAddMachine

noncomputable def intAdditionComputableInPolyTime :
    TM2ComputableInPolyTime IntMagnitudeMachine.pairEncoding IntMagnitudeMachine.encoding
      (fun pair : ℤ × ℤ => pair.1 + pair.2) where
  tm := IntAddMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 10 * Polynomial.X + 10
  outputsFun pair := by
    change TM2OutputsInTime IntAddMachine.computer ((IntMagnitudeMachine.encodePair pair).map id)
      (some ((IntMagnitudeMachine.encode (pair.1 + pair.2)).map id))
      ((10 * Polynomial.X + 10).eval (IntMagnitudeMachine.encodePair pair).length)
    simpa [IntMagnitudeMachine.encodePair, IntMagnitudeMachine.encode,
      IntAddMachine.signedAddBits_encode, Nat.add_assoc] using
      IntAddMachine.computer_outputs (IntMagnitudeMachine.negative pair.1)
        (IntMagnitudeMachine.negative pair.2) (encodeNat pair.1.natAbs) (encodeNat pair.2.natAbs)

theorem polynomialTime_intAddition :
    PolynomialTime IntMagnitudeMachine.pairEncoding IntMagnitudeMachine.encoding
      (fun pair : ℤ × ℤ => pair.1 + pair.2) := ⟨intAdditionComputableInPolyTime⟩

end ImpDichotomy.Complexity
