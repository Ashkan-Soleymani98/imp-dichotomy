import ImpDichotomy.Complexity.MachineNatAdd
import ImpDichotomy.Complexity.MachineStackFrame

/-!
# Binary multiplication foundations

Multiplication is organized as a scan of multiplier digits, with binary shifts
and the checked binary adder. The recursive word specification below processes
the high digits first; its finite-machine loop uses the reversed digit stack.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace NatMultiplyMachine

def shiftBits : Bits → Bits
  | [] => []
  | bit :: rest => false :: bit :: rest

theorem shiftBits_length_le (bits : Bits) : (shiftBits bits).length ≤ bits.length + 1 := by
  cases bits <;> simp [shiftBits]

theorem shiftBits_encodeNum (n : Num) : shiftBits (encodeNum n) = encodeNum (Num.bit0 n) := by
  cases n with
  | zero => rfl
  | pos n => cases n <;> rfl

theorem shiftBits_encodeNat (n : ℕ) : shiftBits (encodeNat n) = encodeNat (2 * n) := by
  change shiftBits (encodeNum (n : Num)) = encodeNum ((2 * n : ℕ) : Num)
  rw [shiftBits_encodeNum]
  congr 1
  apply Num.to_nat_inj.mp
  calc
    ((Num.bit0 (n : Num)) : ℕ) = 2 * ((n : Num) : ℕ) := Num.cast_bit0 _
    _ = 2 * n := by rw [Num.to_of_nat]
    _ = (((2 * n : ℕ) : Num) : ℕ) := (Num.to_of_nat _).symm

def digitStep (left accumulator : Bits) (bit : Bool) : Bits :=
  NatAddMachine.addBits false (if bit then left else []) (shiftBits accumulator)

def multiplyBits (left : Bits) : Bits → Bits
  | [] => []
  | bit :: rest => digitStep left (multiplyBits left rest) bit

theorem multiplyBits_eq_reverse_fold (left right : Bits) :
    multiplyBits left right = right.reverse.foldl (digitStep left) [] := by
  induction right with
  | nil => rfl
  | cons bit right ih => simp [multiplyBits, List.reverse_cons, List.foldl_append, ih]

theorem multiplyBits_encodePosNum (left : ℕ) (right : PosNum) :
    multiplyBits (encodeNat left) (encodePosNum right) = encodeNat (left * (right : ℕ)) := by
  induction right with
  | one =>
    simp [encodePosNum, multiplyBits, digitStep, shiftBits,
      IncrementMachine.withCarry]
  | bit0 right ih =>
    simp only [encodePosNum, multiplyBits, digitStep, Bool.false_eq_true, ↓reduceIte,
      NatAddMachine.addBits_nil_left, IncrementMachine.withCarry, ih]
    rw [shiftBits_encodeNat, PosNum.cast_bit0]
    congr 1
    ring
  | bit1 right ih =>
    simp only [encodePosNum, multiplyBits, digitStep, ↓reduceIte, ih]
    rw [shiftBits_encodeNat, NatAddMachine.addBits_encodeNat, PosNum.cast_bit1]
    congr 1
    ring

theorem multiplyBits_encodeNat (left right : ℕ) :
    multiplyBits (encodeNat left) (encodeNat right) = encodeNat (left * right) := by
  have h (q : Num) : multiplyBits (encodeNat left) (encodeNum q) = encodeNat (left * (q : ℕ)) := by
    cases q with
    | zero => simp [encodeNum, multiplyBits, encodeNat]
    | pos q => exact multiplyBits_encodePosNum left q
  simpa using h (right : Num)

theorem digitStep_length_le (left accumulator : Bits) (bit : Bool) :
    (digitStep left accumulator bit).length ≤ accumulator.length + left.length + 2 := by
  have hadd := NatAddMachine.addBits_length_le false (if bit then left else []) (shiftBits accumulator)
  have hshift := shiftBits_length_le accumulator
  cases bit <;> simp only [digitStep, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hadd ⊢ <;> omega

theorem multiplyBits_length_le (left right : Bits) :
    (multiplyBits left right).length ≤ right.length * (left.length + 2) := by
  induction right with
  | nil => simp [multiplyBits]
  | cons bit right ih =>
    have h := digitStep_length_le left (multiplyBits left right) bit
    change (digitStep left (multiplyBits left right) bit).length ≤ _
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

inductive WorkStack
  | input
  | digits
  | multiplicand
  | restore
  deriving DecidableEq, Fintype

inductive WorkLabel
  | collectLeft
  | collectRight
  | prepareLeft
  | digit
  | shift
  | copyMultiplicand
  | restoreMultiplicand
  | encodeAccumulator
  | restoreAccumulator
  | cleanup
  deriving DecidableEq, Fintype

def workAlphabet : WorkStack → Type
  | .input => PairSymbol
  | .digits | .multiplicand | .restore => Bool

abbrev Stack := NatAddMachine.Stack ⊕ WorkStack
abbrev Label := NatAddMachine.Label ⊕ WorkLabel
def alphabet : Stack → Type := StackFrame.alphabet NatAddMachine.alphabet workAlphabet

def go (label : WorkLabel) : TM2.Stmt alphabet Label NatAddMachine.Control :=
  .load (fun _ => NatAddMachine.initial) (.goto (fun _ => .inr label))

def afterShift : TM2.Stmt alphabet Label NatAddMachine.Control :=
  .branch NatAddMachine.Control.carry (go .copyMultiplicand) (go .digit)

def outerProgram : WorkLabel → TM2.Stmt alphabet Label NatAddMachine.Control
  | .collectLeft => .pop (.inr .input) (fun state token => { state with token := token })
      (.branch (fun state => (NatAddMachine.tokenBit state.token).isSome)
        (.push (.inr .restore) (fun state => (NatAddMachine.tokenBit state.token).getD false)
          (go .collectLeft))
        (go .collectRight))
  | .collectRight => .pop (.inr .input) (fun state token => { state with token := token })
      (.branch (fun state => (NatAddMachine.tokenBit state.token).isSome)
        (.push (.inr .digits) (fun state => (NatAddMachine.tokenBit state.token).getD false)
          (go .collectRight))
        (go .prepareLeft))
  | .prepareLeft => .pop (.inr .restore) (fun _ head => { NatAddMachine.initial with left := head })
      (.branch (fun state => state.left.isSome)
        (.push (.inr .multiplicand) (fun state => state.left.getD false) (go .prepareLeft))
        (go .digit))
  | .digit => .pop (.inr .digits) (fun _ head => { NatAddMachine.initial with left := head })
      (.branch (fun state => state.left.isSome)
        (.load (fun state => ⟨state.left.getD false, none, none, none⟩)
          (.goto (fun _ => .inr .shift)))
        (go .cleanup))
  | .shift => .peek (.inl .output) (fun state head => { state with left := head })
      (.branch (fun state => state.left.isSome)
        (.push (.inl .output) (fun _ => false) afterShift)
        afterShift)
  | .copyMultiplicand =>
      .pop (.inr .multiplicand) (fun _ head => { NatAddMachine.initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.push (.inr .restore) (fun state => state.left.getD false) (go .copyMultiplicand))
          (go .restoreMultiplicand))
  | .restoreMultiplicand =>
      .pop (.inr .restore) (fun _ head => { NatAddMachine.initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.push (.inr .multiplicand) (fun state => state.left.getD false)
            (.push (.inl .left) (fun state => state.left.getD false) (go .restoreMultiplicand)))
          (go .encodeAccumulator))
  | .encodeAccumulator =>
      .pop (.inl .output) (fun _ head => { NatAddMachine.initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.push (.inl .temporary) (fun state => state.left.getD false) (go .encodeAccumulator))
          (go .restoreAccumulator))
  | .restoreAccumulator =>
      .pop (.inl .temporary) (fun _ head => { NatAddMachine.initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.push (.inl .input) (fun state => .bit (state.left.getD false)) (go .restoreAccumulator))
          (.load (fun _ => NatAddMachine.initial) (.goto (fun _ => .inl .add))))
  | .cleanup =>
      .pop (.inr .multiplicand) (fun _ head => { NatAddMachine.initial with left := head })
        (.branch (fun state => state.left.isSome) (go .cleanup)
          (.load (fun _ => NatAddMachine.initial) .halt))

def program : Label → TM2.Stmt alphabet Label NatAddMachine.Control
  | .inl label => StackFrame.compile .digit (NatAddMachine.computer.m label)
  | .inr label => outerProgram label

def computer : FinTM2 where
  K := Stack
  k₀ := .inr .input
  k₁ := .inl .output
  Γ := alphabet
  Γk₀Fin := inferInstanceAs (Fintype PairSymbol)
  Λ := Label
  main := .inr .collectLeft
  σ := NatAddMachine.Control
  initialState := NatAddMachine.initial
  m := program

def workFrame (input : List PairSymbol) (digits multiplicand restore : Bits) :
    ∀ k, List (workAlphabet k)
  | .input => input
  | .digits => digits
  | .multiplicand => multiplicand
  | .restore => restore

def sourceStacks (input : List PairSymbol) (temporary left sum accumulator : Bits) :
    ∀ k, List (NatAddMachine.alphabet k)
  | .input => input
  | .temporary => temporary
  | .left => left
  | .sum => sum
  | .output => accumulator

def cfg (label : Label) (carry : Bool) (input : List PairSymbol) (digits multiplicand restore : Bits)
    (addInput : List PairSymbol) (temporary left sum accumulator : Bits) : computer.Cfg :=
  ⟨some label, ⟨carry, none, none, none⟩,
    StackFrame.joinStacks (sourceStacks addInput temporary left sum accumulator)
      (workFrame input digits multiplicand restore)⟩

def additionKernel_run (left right : Bits) :
    EvalsToInTime NatAddMachine.computer.step
      (NatAddMachine.cfg .add false (right.map .bit) [] left [] [])
      (some (haltList NatAddMachine.computer (NatAddMachine.addBits false left right)))
      (2 * (left.length + right.length) + 3) := by
  have ha : EvalsToInTime NatAddMachine.computer.step
      (NatAddMachine.cfg .add false (right.map .bit) [] left [] [])
      (some (NatAddMachine.cfg .reverse false [] [] [] (NatAddMachine.addBits false left right).reverse []))
      (left.length + right.length + 1) := by
    simpa only [List.append_nil] using NatAddMachine.add_run false left right [] []
  have hr : EvalsToInTime NatAddMachine.computer.step
      (NatAddMachine.cfg .reverse false [] [] [] (NatAddMachine.addBits false left right).reverse [])
      (some (haltList NatAddMachine.computer (NatAddMachine.addBits false left right)))
      ((NatAddMachine.addBits false left right).length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      NatAddMachine.reverse_run (NatAddMachine.addBits false left right).reverse []
  let h := EvalsToInTime.trans NatAddMachine.computer.step _ _ _ _ _ ha hr
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  have hlen := NatAddMachine.addBits_length_le false left right
  omega

theorem lift_addition_start (left right digits multiplicand : Bits) :
    StackFrame.liftCfg (workFrame [] digits multiplicand []) .digit
      (NatAddMachine.cfg .add false (right.map .bit) [] left [] []) =
      cfg (.inl .add) false [] digits multiplicand [] (right.map .bit) [] left [] [] := rfl

theorem lift_addition_halt (result digits multiplicand : Bits) :
    StackFrame.liftCfg (workFrame [] digits multiplicand []) .digit
      (haltList NatAddMachine.computer result) =
      cfg (.inr .digit) false [] digits multiplicand [] [] [] [] [] result := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => cases k <;> rfl
    | inr k => cases k <;> rfl

def framed_addition_run (left right digits multiplicand : Bits) :
    EvalsToInTime computer.step
      (cfg (.inl .add) false [] digits multiplicand [] (right.map .bit) [] left [] [])
      (some (cfg (.inr .digit) false [] digits multiplicand [] [] [] [] []
        (NatAddMachine.addBits false left right)))
      (2 * (left.length + right.length) + 3) := by
  have h := StackFrame.run .digit NatAddMachine.computer.m program (fun _ => rfl)
    (workFrame [] digits multiplicand []) _ _ _ (additionKernel_run left right)
  rw [lift_addition_start, lift_addition_halt] at h
  exact h

macro "prove_mul_step" : tactic =>
  `(tactic| (apply congrArg some; apply MachineEmbedding.cfg_ext
             · rfl
             · rfl
             · funext k; cases k with
               | inl k => cases k <;> rfl
               | inr k => cases k <;> rfl))

theorem init_eq_cfg (input : List PairSymbol) : initList computer input =
    cfg (.inr .collectLeft) false input [] [] [] [] [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k with
    | inl k => cases k <;> rfl
    | inr k => cases k <;> rfl

theorem collectLeft_cons_step (bit : Bool) (input : List PairSymbol) (digits left saved : Bits) :
    computer.step (cfg (.inr .collectLeft) false (.bit bit :: input) digits left saved [] [] [] [] []) =
      some (cfg (.inr .collectLeft) false input digits left (bit :: saved) [] [] [] [] []) := by
  prove_mul_step

theorem collectLeft_separator_step (input : List PairSymbol) (digits left saved : Bits) :
    computer.step (cfg (.inr .collectLeft) false (.separator :: input) digits left saved [] [] [] [] []) =
      some (cfg (.inr .collectRight) false input digits left saved [] [] [] [] []) := by
  prove_mul_step

theorem collectRight_cons_step (bit : Bool) (input : List PairSymbol) (digits left saved : Bits) :
    computer.step (cfg (.inr .collectRight) false (.bit bit :: input) digits left saved [] [] [] [] []) =
      some (cfg (.inr .collectRight) false input (bit :: digits) left saved [] [] [] [] []) := by
  prove_mul_step

theorem collectRight_nil_step (digits left saved : Bits) :
    computer.step (cfg (.inr .collectRight) false [] digits left saved [] [] [] [] []) =
      some (cfg (.inr .prepareLeft) false [] digits left saved [] [] [] [] []) := by
  prove_mul_step

theorem prepareLeft_cons_step (bit : Bool) (digits left saved : Bits) :
    computer.step (cfg (.inr .prepareLeft) false [] digits left (bit :: saved) [] [] [] [] []) =
      some (cfg (.inr .prepareLeft) false [] digits (bit :: left) saved [] [] [] [] []) := by
  prove_mul_step

theorem prepareLeft_nil_step (digits left : Bits) :
    computer.step (cfg (.inr .prepareLeft) false [] digits left [] [] [] [] [] []) =
      some (cfg (.inr .digit) false [] digits left [] [] [] [] [] []) := by
  prove_mul_step

theorem digit_cons_step (bit : Bool) (digits left accumulator : Bits) :
    computer.step (cfg (.inr .digit) false [] (bit :: digits) left [] [] [] [] [] accumulator) =
      some (cfg (.inr .shift) bit [] digits left [] [] [] [] [] accumulator) := by
  prove_mul_step

theorem digit_nil_step (left accumulator : Bits) :
    computer.step (cfg (.inr .digit) false [] [] left [] [] [] [] [] accumulator) =
      some (cfg (.inr .cleanup) false [] [] left [] [] [] [] [] accumulator) := by
  prove_mul_step

theorem shift_step (bit : Bool) (digits left accumulator : Bits) :
    computer.step (cfg (.inr .shift) bit [] digits left [] [] [] [] [] accumulator) =
      some (cfg (.inr (if bit then .copyMultiplicand else .digit)) false [] digits left []
        [] [] [] [] (shiftBits accumulator)) := by
  cases bit <;> cases accumulator <;> prove_mul_step

theorem copyMultiplicand_cons_step (bit : Bool) (digits left saved accumulator : Bits) :
    computer.step (cfg (.inr .copyMultiplicand) false [] digits (bit :: left) saved [] [] [] [] accumulator) =
      some (cfg (.inr .copyMultiplicand) false [] digits left (bit :: saved) [] [] [] [] accumulator) := by
  prove_mul_step

theorem copyMultiplicand_nil_step (digits saved accumulator : Bits) :
    computer.step (cfg (.inr .copyMultiplicand) false [] digits [] saved [] [] [] [] accumulator) =
      some (cfg (.inr .restoreMultiplicand) false [] digits [] saved [] [] [] [] accumulator) := by
  prove_mul_step

theorem restoreMultiplicand_cons_step (bit : Bool) (digits left saved addLeft accumulator : Bits) :
    computer.step (cfg (.inr .restoreMultiplicand) false [] digits left (bit :: saved)
      [] [] addLeft [] accumulator) =
      some (cfg (.inr .restoreMultiplicand) false [] digits (bit :: left) saved
        [] [] (bit :: addLeft) [] accumulator) := by
  prove_mul_step

theorem restoreMultiplicand_nil_step (digits left addLeft accumulator : Bits) :
    computer.step (cfg (.inr .restoreMultiplicand) false [] digits left [] [] [] addLeft [] accumulator) =
      some (cfg (.inr .encodeAccumulator) false [] digits left [] [] [] addLeft [] accumulator) := by
  prove_mul_step

theorem encodeAccumulator_cons_step (bit : Bool) (digits left temporary addLeft accumulator : Bits) :
    computer.step (cfg (.inr .encodeAccumulator) false [] digits left [] [] temporary addLeft []
      (bit :: accumulator)) =
      some (cfg (.inr .encodeAccumulator) false [] digits left [] [] (bit :: temporary)
        addLeft [] accumulator) := by
  prove_mul_step

theorem encodeAccumulator_nil_step (digits left temporary addLeft : Bits) :
    computer.step (cfg (.inr .encodeAccumulator) false [] digits left [] [] temporary addLeft [] []) =
      some (cfg (.inr .restoreAccumulator) false [] digits left [] [] temporary addLeft [] []) := by
  prove_mul_step

theorem restoreAccumulator_cons_step (bit : Bool) (digits left temporary addLeft : Bits)
    (addInput : List PairSymbol) :
    computer.step (cfg (.inr .restoreAccumulator) false [] digits left [] addInput (bit :: temporary)
      addLeft [] []) =
      some (cfg (.inr .restoreAccumulator) false [] digits left [] (.bit bit :: addInput) temporary
        addLeft [] []) := by
  prove_mul_step

theorem restoreAccumulator_nil_step (digits left addLeft : Bits) (addInput : List PairSymbol) :
    computer.step (cfg (.inr .restoreAccumulator) false [] digits left [] addInput [] addLeft [] []) =
      some (cfg (.inl .add) false [] digits left [] addInput [] addLeft [] []) := by
  prove_mul_step

theorem cleanup_cons_step (bit : Bool) (left accumulator : Bits) :
    computer.step (cfg (.inr .cleanup) false [] [] (bit :: left) [] [] [] [] [] accumulator) =
      some (cfg (.inr .cleanup) false [] [] left [] [] [] [] [] accumulator) := by
  prove_mul_step

theorem cleanup_nil_step (accumulator : Bits) :
    computer.step (cfg (.inr .cleanup) false [] [] [] [] [] [] [] [] accumulator) =
      some (haltList computer accumulator) := by
  prove_mul_step

def within {a : computer.Cfg} {b : Option computer.Cfg} {m n : ℕ}
    (h : EvalsToInTime computer.step a b m) (hmn : m ≤ n) :
    EvalsToInTime computer.step a b n := ⟨h.toEvalsTo, h.steps_le_m.trans hmn⟩

def oneStep (a b : computer.Cfg) (h : computer.step a = some b) :
    EvalsToInTime computer.step a (some b) 1 := ⟨⟨1, h⟩, le_refl _⟩

def collectLeft_run (left right digits current saved : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .collectLeft) false (left.map .bit ++ .separator :: right.map .bit)
        digits current saved [] [] [] [] [])
      (some (cfg (.inr .collectRight) false (right.map .bit) digits current (left.reverse ++ saved)
        [] [] [] [] [])) (left.length + 1) := by
  induction left generalizing saved with
  | nil => exact oneStep _ _ (collectLeft_separator_step _ _ _ _)
  | cons bit left ih =>
    let htail := ih (bit :: saved)
    refine ⟨⟨htail.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right htail.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      List.map_cons, List.cons_append, collectLeft_cons_step, List.reverse_cons,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def collectRight_run (right digits current saved : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .collectRight) false (right.map .bit) digits current saved [] [] [] [] [])
      (some (cfg (.inr .prepareLeft) false [] (right.reverse ++ digits) current saved [] [] [] [] []))
      (right.length + 1) := by
  induction right generalizing digits with
  | nil => exact oneStep _ _ (collectRight_nil_step _ _ _)
  | cons bit right ih =>
    let htail := ih (bit :: digits)
    refine ⟨⟨htail.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right htail.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      List.map_cons, collectRight_cons_step, List.reverse_cons,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def prepareLeft_run (digits current saved : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .prepareLeft) false [] digits current saved [] [] [] [] [])
      (some (cfg (.inr .digit) false [] digits (saved.reverse ++ current) [] [] [] [] [] []))
      (saved.length + 1) := by
  induction saved generalizing current with
  | nil => exact oneStep _ _ (prepareLeft_nil_step _ _)
  | cons bit saved ih =>
    let htail := ih (bit :: current)
    refine ⟨⟨htail.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right htail.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      prepareLeft_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append]
      using htail.evals_in_steps

def copyMultiplicand_run (digits current saved accumulator : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .copyMultiplicand) false [] digits current saved [] [] [] [] accumulator)
      (some (cfg (.inr .restoreMultiplicand) false [] digits [] (current.reverse ++ saved)
        [] [] [] [] accumulator)) (current.length + 1) := by
  induction current generalizing saved with
  | nil => exact oneStep _ _ (copyMultiplicand_nil_step _ _ _)
  | cons bit current ih =>
    let htail := ih (bit :: saved)
    refine ⟨⟨htail.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right htail.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      copyMultiplicand_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append]
      using htail.evals_in_steps

def restoreMultiplicand_run (digits current saved addLeft accumulator : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .restoreMultiplicand) false [] digits current saved [] [] addLeft [] accumulator)
      (some (cfg (.inr .encodeAccumulator) false [] digits (saved.reverse ++ current) []
        [] [] (saved.reverse ++ addLeft) [] accumulator)) (saved.length + 1) := by
  induction saved generalizing current addLeft with
  | nil => exact oneStep _ _ (restoreMultiplicand_nil_step _ _ _ _)
  | cons bit saved ih =>
    let htail := ih (bit :: current) (bit :: addLeft)
    refine ⟨⟨htail.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right htail.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreMultiplicand_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append]
      using htail.evals_in_steps

def encodeAccumulator_run (digits current temporary addLeft accumulator : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .encodeAccumulator) false [] digits current [] [] temporary addLeft [] accumulator)
      (some (cfg (.inr .restoreAccumulator) false [] digits current [] []
        (accumulator.reverse ++ temporary) addLeft [] [])) (accumulator.length + 1) := by
  induction accumulator generalizing temporary with
  | nil => exact oneStep _ _ (encodeAccumulator_nil_step _ _ _ _)
  | cons bit accumulator ih =>
    let htail := ih (bit :: temporary)
    refine ⟨⟨htail.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right htail.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      encodeAccumulator_cons_step, List.reverse_cons, List.append_assoc, List.singleton_append]
      using htail.evals_in_steps

def restoreAccumulator_run (digits current temporary addLeft : Bits) (addInput : List PairSymbol) :
    EvalsToInTime computer.step
      (cfg (.inr .restoreAccumulator) false [] digits current [] addInput temporary addLeft [] [])
      (some (cfg (.inl .add) false [] digits current []
        (temporary.reverse.map .bit ++ addInput) [] addLeft [] [])) (temporary.length + 1) := by
  induction temporary generalizing addInput with
  | nil => exact oneStep _ _ (restoreAccumulator_nil_step _ _ _ _)
  | cons bit temporary ih =>
    let htail := ih (.bit bit :: addInput)
    refine ⟨⟨htail.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right htail.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      restoreAccumulator_cons_step, List.reverse_cons, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append] using htail.evals_in_steps

def cleanup_run (current accumulator : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .cleanup) false [] [] current [] [] [] [] [] accumulator)
      (some (haltList computer accumulator)) (current.length + 1) := by
  induction current with
  | nil => exact oneStep _ _ (cleanup_nil_step _)
  | cons bit current ih =>
    refine ⟨⟨ih.steps + 1, ?_⟩, by simpa using Nat.add_le_add_right ih.steps_le_m 1⟩
    simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
      cleanup_cons_step] using ih.evals_in_steps

def trueDigit_run (digits left accumulator : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .copyMultiplicand) false [] digits left [] [] [] [] [] accumulator)
      (some (cfg (.inr .digit) false [] digits left [] [] [] [] []
        (NatAddMachine.addBits false left accumulator)))
      (4 * left.length + 4 * accumulator.length + 7) := by
  have hc : EvalsToInTime computer.step
      (cfg (.inr .copyMultiplicand) false [] digits left [] [] [] [] [] accumulator)
      (some (cfg (.inr .restoreMultiplicand) false [] digits [] left.reverse [] [] [] [] accumulator))
      (left.length + 1) := by
    simpa only [List.append_nil] using copyMultiplicand_run digits left [] accumulator
  have hr : EvalsToInTime computer.step
      (cfg (.inr .restoreMultiplicand) false [] digits [] left.reverse [] [] [] [] accumulator)
      (some (cfg (.inr .encodeAccumulator) false [] digits left [] [] [] left [] accumulator))
      (left.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreMultiplicand_run digits [] left.reverse [] accumulator
  have he : EvalsToInTime computer.step
      (cfg (.inr .encodeAccumulator) false [] digits left [] [] [] left [] accumulator)
      (some (cfg (.inr .restoreAccumulator) false [] digits left [] [] accumulator.reverse left [] []))
      (accumulator.length + 1) := by
    simpa only [List.append_nil] using encodeAccumulator_run digits left [] left accumulator
  have hs : EvalsToInTime computer.step
      (cfg (.inr .restoreAccumulator) false [] digits left [] [] accumulator.reverse left [] [])
      (some (cfg (.inl .add) false [] digits left [] (accumulator.map .bit) [] left [] []))
      (accumulator.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      restoreAccumulator_run digits left accumulator.reverse left []
  let hcr := EvalsToInTime.trans computer.step _ _ _ _ _ hc hr
  let hcre := EvalsToInTime.trans computer.step _ _ _ _ _ hcr he
  let hcres := EvalsToInTime.trans computer.step _ _ _ _ _ hcre hs
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ hcres
    (framed_addition_run left accumulator digits left)
  exact within h (by omega)

def digit_run (bit : Bool) (digits left accumulator : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .digit) false [] (bit :: digits) left [] [] [] [] [] accumulator)
      (some (cfg (.inr .digit) false [] digits left [] [] [] [] []
        (digitStep left accumulator bit)))
      (4 * left.length + 4 * accumulator.length + 13) := by
  let hd := oneStep _ _ (digit_cons_step bit digits left accumulator)
  let hs := oneStep _ _ (shift_step bit digits left accumulator)
  let hds := EvalsToInTime.trans computer.step _ _ _ _ _ hd hs
  cases bit with
  | false =>
    have h := within hds (show 2 ≤ 4 * left.length + 4 * accumulator.length + 13 by omega)
    simpa [digitStep, IncrementMachine.withCarry] using h
  | true =>
    let h := EvalsToInTime.trans computer.step _ _ _ _ _ hds
      (trueDigit_run digits left (shiftBits accumulator))
    have hshift := shiftBits_length_le accumulator
    exact within h (by omega)

def loopTime (left accumulator digits : ℕ) : ℕ :=
  20 * (digits + 1) * (accumulator + (digits + 1) * (left + 2) + 1)

def loop_run (digits left accumulator : Bits) :
    EvalsToInTime computer.step
      (cfg (.inr .digit) false [] digits left [] [] [] [] [] accumulator)
      (some (haltList computer (digits.foldl (digitStep left) accumulator)))
      (loopTime left.length accumulator.length digits.length) := by
  induction digits generalizing accumulator with
  | nil =>
    let h := EvalsToInTime.trans computer.step _ _ _ _ _
      (oneStep _ _ (digit_nil_step left accumulator)) (cleanup_run left accumulator)
    exact within h (by simp only [loopTime, List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
  | cons bit digits ih =>
    let hd := digit_run bit digits left accumulator
    let ht := ih (digitStep left accumulator bit)
    let h := EvalsToInTime.trans computer.step _ _ _ _ _ hd ht
    apply within h
    let B := accumulator.length + (digits.length + 2) * (left.length + 2) + 1
    have hnew := digitStep_length_le left accumulator bit
    have hinner : (digitStep left accumulator bit).length +
        (digits.length + 1) * (left.length + 2) + 1 ≤ B := by
      dsimp [B]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    have hrec : loopTime left.length (digitStep left accumulator bit).length digits.length ≤
        20 * (digits.length + 1) * B :=
      Nat.mul_le_mul_left (20 * (digits.length + 1)) hinner
    have hBlower : accumulator.length + 2 * left.length + 5 ≤ B := by
      dsimp [B]
      rw [Nat.add_mul]
      omega
    have hbody : 4 * left.length + 4 * accumulator.length + 13 ≤ 20 * B := by omega
    calc
      loopTime left.length (digitStep left accumulator bit).length digits.length +
          (4 * left.length + 4 * accumulator.length + 13)
          ≤ 20 * (digits.length + 1) * B + 20 * B := Nat.add_le_add hrec hbody
      _ = loopTime left.length accumulator.length (bit :: digits).length := by
        simp only [List.length_cons, loopTime]
        dsimp [B]
        ring

def computer_outputs (left right : Bits) :
    TM2OutputsInTime computer (left.map .bit ++ .separator :: right.map .bit)
      (some (multiplyBits left right)) (100 * (left.length + right.length + 2) ^ 3) := by
  have hl : EvalsToInTime computer.step
      (initList computer (left.map .bit ++ .separator :: right.map .bit))
      (some (cfg (.inr .collectRight) false (right.map .bit) [] [] left.reverse [] [] [] [] []))
      (left.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using collectLeft_run left right [] [] []
  have hr : EvalsToInTime computer.step
      (cfg (.inr .collectRight) false (right.map .bit) [] [] left.reverse [] [] [] [] [])
      (some (cfg (.inr .prepareLeft) false [] right.reverse [] left.reverse [] [] [] [] []))
      (right.length + 1) := by
    simpa only [List.append_nil] using collectRight_run right [] [] left.reverse
  have hp : EvalsToInTime computer.step
      (cfg (.inr .prepareLeft) false [] right.reverse [] left.reverse [] [] [] [] [])
      (some (cfg (.inr .digit) false [] right.reverse left [] [] [] [] [] [])) (left.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      prepareLeft_run right.reverse [] left.reverse
  have hm : EvalsToInTime computer.step
      (cfg (.inr .digit) false [] right.reverse left [] [] [] [] [] [])
      (some (haltList computer (multiplyBits left right)))
      (loopTime left.length 0 right.length) := by
    rw [multiplyBits_eq_reverse_fold]
    simpa only [List.length_nil, List.length_reverse] using
      loop_run right.reverse left []
  let hlr := EvalsToInTime.trans computer.step _ _ _ _ _ hl hr
  let hlrp := EvalsToInTime.trans computer.step _ _ _ _ _ hlr hp
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ hlrp hm
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  let T := left.length + right.length + 2
  have hleft : left.length + 2 ≤ T := by dsimp [T]; omega
  have hright : right.length + 1 ≤ T := by dsimp [T]; omega
  have hinner : (right.length + 1) * (left.length + 2) + 1 ≤ T * T + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul hright hleft) 1
  have hloop : loopTime left.length 0 right.length ≤ 20 * T * (T * T + 1) := by
    simpa only [loopTime, Nat.zero_add] using
      Nat.mul_le_mul (Nat.mul_le_mul_left 20 hright) hinner
  have hpre : (left.length + 1) + ((right.length + 1) + (left.length + 1)) ≤ 3 * T := by
    dsimp [T]
    omega
  have hT : 1 ≤ T := by dsimp [T]; omega
  have hcube : T ≤ T ^ 3 := by
    calc
      T ≤ T * T := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right T hT
      _ ≤ T * (T * T) := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (T * T) hT
      _ = T ^ 3 := by ring
  calc
    loopTime left.length 0 right.length +
        ((left.length + 1) + ((right.length + 1) + (left.length + 1)))
        ≤ 20 * T * (T * T + 1) + 3 * T := Nat.add_le_add hloop hpre
    _ ≤ 100 * (left.length + right.length + 2) ^ 3 := by
      change 20 * T * (T * T + 1) + 3 * T ≤ 100 * T ^ 3
      nlinarith

end NatMultiplyMachine

/-- Schoolbook multiplication iterates over binary digits, with every shift,
copy, and addition executed by the concrete finite TM2 program. -/
noncomputable def natMultiplicationComputableInPolyTime :
    TM2ComputableInPolyTime NatAddMachine.pairEncoding finEncodingNatBool
      (fun p : ℕ × ℕ => p.1 * p.2) where
  tm := NatMultiplyMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 100 * (Polynomial.X + 1) ^ 3
  outputsFun p := by
    change TM2OutputsInTime NatMultiplyMachine.computer ((NatAddMachine.encodePair p).map id)
      (some ((encodeNat (p.1 * p.2)).map id))
      ((100 * (Polynomial.X + 1) ^ 3).eval (NatAddMachine.encodePair p).length)
    simpa [NatAddMachine.encodePair, NatMultiplyMachine.multiplyBits_encodeNat,
      Nat.add_assoc] using NatMultiplyMachine.computer_outputs (encodeNat p.1) (encodeNat p.2)

theorem polynomialTime_natMultiplication :
    PolynomialTime NatAddMachine.pairEncoding finEncodingNatBool (fun p : ℕ × ℕ => p.1 * p.2) :=
  ⟨natMultiplicationComputableInPolyTime⟩

end ImpDichotomy.Complexity
