import ImpDichotomy.Complexity.MachineCanonicalNat

/-!
# Binary natural addition on an actual finite TM2 machine

The two little-endian canonical magnitudes are separated by one distinct
symbol. Only Boolean carry and optional finite symbols occur in control;
the operands and result remain on stacks.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace NatAddMachine

def encodePair (p : ℕ × ℕ) : List PairSymbol :=
  (encodeNat p.1).map .bit ++ .separator :: (encodeNat p.2).map .bit

def decodePair (word : List PairSymbol) : Option (ℕ × ℕ) := do
  let (left, right) ← decodePairSymbols word
  if canonicalNatBits left && canonicalNatBits right then some (decodeNat left, decodeNat right)
  else none

@[simp] theorem decodePair_encodePair (p : ℕ × ℕ) : decodePair (encodePair p) = some p := by
  rcases p with ⟨n, m⟩
  simp [decodePair, encodePair, decodePairSymbols_encode, canonicalNatBits_encode]

def pairEncoding : FinEncoding (ℕ × ℕ) where
  Γ := PairSymbol
  encode := encodePair
  decode := decodePair
  decode_encode := decodePair_encodePair
  ΓFin := inferInstance

@[simp] theorem encodePair_length (p : ℕ × ℕ) :
    (encodePair p).length = (encodeNat p.1).length + (encodeNat p.2).length + 1 := by
  simp [encodePair]
  omega

def sumBit (carry left right : Bool) : Bool := Bool.xor carry (Bool.xor left right)

def nextCarry (carry left right : Bool) : Bool :=
  (left && right) || (carry && (left || right))

def addBits : Bool → Bits → Bits → Bits
  | carry, [], right => IncrementMachine.withCarry carry right
  | carry, left, [] => IncrementMachine.withCarry carry left
  | carry, left :: lefts, right :: rights =>
      sumBit carry left right :: addBits (nextCarry carry left right) lefts rights

@[simp] theorem addBits_nil_left (carry : Bool) (right : Bits) :
    addBits carry [] right = IncrementMachine.withCarry carry right := by cases right <;> rfl

@[simp] theorem addBits_nil_right (carry : Bool) (left : Bits) :
    addBits carry left [] = IncrementMachine.withCarry carry left := by cases left <;> rfl

theorem addBits_left_cons (carry left : Bool) (lefts : Bits) :
    addBits carry (left :: lefts) [] =
      sumBit carry left false :: addBits (nextCarry carry left false) lefts [] := by
  rw [addBits_nil_right, addBits_nil_right]
  cases carry <;> cases left <;>
    simp [sumBit, nextCarry, IncrementMachine.withCarry_cons]

theorem addBits_right_cons (carry right : Bool) (rights : Bits) :
    addBits carry [] (right :: rights) =
      sumBit carry false right :: addBits (nextCarry carry false right) [] rights := by
  cases carry <;> cases right <;>
    simp [addBits, sumBit, nextCarry, IncrementMachine.withCarry_cons]

theorem addBits_carry (left right : Bits) :
    addBits true left right = IncrementMachine.increment (addBits false left right) := by
  induction left generalizing right with
  | nil => simp [IncrementMachine.withCarry]
  | cons left lefts ih =>
    cases right with
    | nil => simp [IncrementMachine.withCarry]
    | cons right rights =>
      cases left <;> cases right <;>
        simp [addBits, sumBit, nextCarry, IncrementMachine.increment, ih]

theorem addBits_one_left (right : Bits) :
    addBits false [true] right = IncrementMachine.increment right := by
  cases right with
  | nil => rfl
  | cons bit right => cases bit <;>
      simp [addBits, sumBit, nextCarry, IncrementMachine.withCarry, IncrementMachine.increment]

theorem addBits_one_right (left : Bits) :
    addBits false left [true] = IncrementMachine.increment left := by
  cases left with
  | nil => rfl
  | cons bit left => cases bit <;>
      simp [addBits, sumBit, nextCarry, IncrementMachine.withCarry, IncrementMachine.increment]

theorem addBits_encodePosNum (left right : PosNum) :
    addBits false (encodePosNum left) (encodePosNum right) = encodePosNum (PosNum.add left right) := by
  induction left generalizing right with
  | one =>
    simpa [encodePosNum, PosNum.add] using
      (addBits_one_left (encodePosNum right)).trans (IncrementMachine.increment_encodePosNum right)
  | bit0 left ih =>
    cases right with
    | one =>
      simpa [encodePosNum, PosNum.add] using
        (addBits_one_right (encodePosNum (.bit0 left))).trans
          (IncrementMachine.increment_encodePosNum (.bit0 left))
    | bit0 right => simp [encodePosNum, addBits, sumBit, nextCarry, PosNum.add, ih]
    | bit1 right => simp [encodePosNum, addBits, sumBit, nextCarry, PosNum.add, ih]
  | bit1 left ih =>
    cases right with
    | one =>
      simpa [encodePosNum, PosNum.add] using
        (addBits_one_right (encodePosNum (.bit1 left))).trans
          (IncrementMachine.increment_encodePosNum (.bit1 left))
    | bit0 right => simp [encodePosNum, addBits, sumBit, nextCarry, PosNum.add, ih]
    | bit1 right => simp [encodePosNum, addBits, sumBit, nextCarry, PosNum.add,
        addBits_carry, ih, IncrementMachine.increment_encodePosNum]

theorem addBits_encodeNum (left right : Num) :
    addBits false (encodeNum left) (encodeNum right) = encodeNum (Num.add left right) := by
  cases left <;> cases right
  · rfl
  · simp [encodeNum, Num.add, IncrementMachine.withCarry]
  · simp [encodeNum, Num.add, IncrementMachine.withCarry]
  · exact addBits_encodePosNum _ _

theorem addBits_encodeNat (left right : ℕ) :
    addBits false (encodeNat left) (encodeNat right) = encodeNat (left + right) := by
  change addBits false (encodeNum (left : Num)) (encodeNum (right : Num)) =
    encodeNum ((left + right : ℕ) : Num)
  rw [addBits_encodeNum]
  congr 1
  apply Num.to_nat_inj.mp
  calc
    ((Num.add (left : Num) (right : Num)) : ℕ) =
        ((left : Num) : ℕ) + ((right : Num) : ℕ) := Num.add_to_nat _ _
    _ = (((left + right : ℕ) : Num) : ℕ) := by simp

theorem addBits_length_le (carry : Bool) (left right : Bits) :
    (addBits carry left right).length ≤ left.length + right.length + 1 := by
  induction left generalizing carry right with
  | nil => simpa only [addBits, List.length_nil, Nat.zero_add] using
      IncrementMachine.withCarry_length_le carry right
  | cons bit left ih =>
    cases right with
    | nil => simpa only [addBits, List.length_nil, Nat.add_zero] using
        IncrementMachine.withCarry_length_le carry (bit :: left)
    | cons bit' right =>
      have h := ih (nextCarry carry bit bit') right
      simp only [addBits, List.length_cons]
      omega

inductive Stack
  | input
  | temporary
  | left
  | sum
  | output
  deriving DecidableEq, Fintype

inductive Label
  | collect
  | prepare
  | add
  | reverse
  deriving DecidableEq, Fintype

def alphabet : Stack → Type
  | .input => PairSymbol
  | .temporary | .left | .sum | .output => Bool

structure Control where
  carry : Bool
  left : Option Bool
  right : Option Bool
  token : Option PairSymbol
  deriving DecidableEq, Fintype

def initial : Control := ⟨false, none, none, none⟩

def tokenBit : Option PairSymbol → Option Bool
  | some (.bit b) => some b
  | _ => none

def computer : FinTM2 where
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
          (.load (fun _ => initial) (.goto (fun _ => .add))))
    | .add => .pop .left (fun state head => { state with left := head })
        (.pop .input (fun state token => { state with right := tokenBit token })
          (.branch (fun state => state.left.isSome || state.right.isSome)
            (.push .sum (fun state => sumBit state.carry (state.left.getD false) (state.right.getD false))
              (.load (fun state => ⟨nextCarry state.carry (state.left.getD false)
                  (state.right.getD false), none, none, none⟩)
                (.goto (fun _ => .add))))
            (.branch Control.carry
              (.push .sum (fun _ => true)
                (.load (fun _ => initial) (.goto (fun _ => .reverse))))
              (.load (fun _ => initial) (.goto (fun _ => .reverse))))))
    | .reverse => .pop .sum (fun _ head => { initial with left := head })
        (.branch (fun state => state.left.isSome)
          (.push .output (fun state => state.left.getD false)
            (.load (fun _ => initial) (.goto (fun _ => .reverse))))
          (.load (fun _ => initial) .halt))

def cfg (label : Label) (carry : Bool) (input : List PairSymbol)
    (temporary left sum output : Bits) : computer.Cfg where
  l := some label
  var := ⟨carry, none, none, none⟩
  stk
    | .input => input
    | .temporary => temporary
    | .left => left
    | .sum => sum
    | .output => output

theorem init_eq_cfg (input : List PairSymbol) :
    initList computer input = cfg .collect false input [] [] [] [] := by
  apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem collect_cons_step (bit : Bool) (input : List PairSymbol)
    (temporary left sum output : Bits) :
    computer.step (cfg .collect false (.bit bit :: input) temporary left sum output) =
      some (cfg .collect false input (bit :: temporary) left sum output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem collect_separator_step (input : List PairSymbol) (temporary left sum output : Bits) :
    computer.step (cfg .collect false (.separator :: input) temporary left sum output) =
      some (cfg .prepare false input temporary left sum output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem prepare_cons_step (bit : Bool) (input : List PairSymbol)
    (temporary left sum output : Bits) :
    computer.step (cfg .prepare false input (bit :: temporary) left sum output) =
      some (cfg .prepare false input temporary (bit :: left) sum output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem prepare_nil_step (input : List PairSymbol) (left sum output : Bits) :
    computer.step (cfg .prepare false input [] left sum output) =
      some (cfg .add false input [] left sum output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem add_cons_cons_step (carry a b : Bool) (left right sum output : Bits) :
    computer.step (cfg .add carry (.bit b :: right.map .bit) [] (a :: left) sum output) =
      some (cfg .add (nextCarry carry a b) (right.map .bit) [] left
        (sumBit carry a b :: sum) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem add_left_step (carry a : Bool) (left sum output : Bits) :
    computer.step (cfg .add carry [] [] (a :: left) sum output) =
      some (cfg .add (nextCarry carry a false) [] [] left
        (sumBit carry a false :: sum) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem add_right_step (carry b : Bool) (right sum output : Bits) :
    computer.step (cfg .add carry (.bit b :: right.map .bit) [] [] sum output) =
      some (cfg .add (nextCarry carry false b) (right.map .bit) [] []
        (sumBit carry false b :: sum) output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem add_nil_step (carry : Bool) (sum output : Bits) :
    computer.step (cfg .add carry [] [] [] sum output) =
      some (cfg .reverse false [] [] [] ((addBits carry [] []).reverse ++ sum) output) := by
  cases carry <;>
    (apply congrArg some; apply MachineEmbedding.cfg_ext
     · rfl
     · rfl
     · funext k; cases k <;> rfl)

theorem reverse_cons_step (bit : Bool) (sum output : Bits) :
    computer.step (cfg .reverse false [] [] [] (bit :: sum) output) =
      some (cfg .reverse false [] [] [] sum (bit :: output)) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

theorem reverse_nil_step (output : Bits) :
    computer.step (cfg .reverse false [] [] [] [] output) = some (haltList computer output) := by
  apply congrArg some; apply MachineEmbedding.cfg_ext
  · rfl
  · rfl
  · funext k; cases k <;> rfl

def collect_run (left right temporary saved sum output : Bits) :
    EvalsToInTime computer.step
      (cfg .collect false (left.map .bit ++ .separator :: right.map .bit) temporary saved sum output)
      (some (cfg .prepare false (right.map .bit) (left.reverse ++ temporary) saved sum output))
      (left.length + 1) := by
  induction left generalizing temporary with
  | nil => exact ⟨⟨1, collect_separator_step _ _ _ _ _⟩, le_refl _⟩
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

def prepare_run (input : List PairSymbol) (temporary left sum output : Bits) :
    EvalsToInTime computer.step (cfg .prepare false input temporary left sum output)
      (some (cfg .add false input [] (temporary.reverse ++ left) sum output))
      (temporary.length + 1) := by
  induction temporary generalizing left with
  | nil => exact ⟨⟨1, prepare_nil_step _ _ _ _⟩, le_refl _⟩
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

def add_run (carry : Bool) (left right sum output : Bits) :
    EvalsToInTime computer.step (cfg .add carry (right.map .bit) [] left sum output)
      (some (cfg .reverse false [] [] [] ((addBits carry left right).reverse ++ sum) output))
      (left.length + right.length + 1) := by
  induction left generalizing carry right sum with
  | nil =>
    induction right generalizing carry sum with
    | nil => exact ⟨⟨1, add_nil_step carry sum output⟩, le_refl _⟩
    | cons bit right ih =>
      let htail := ih (nextCarry carry false bit) (sumBit carry false bit :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
        List.map_cons, add_right_step, addBits_right_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using htail.evals_in_steps
  | cons bit left ih =>
    cases right with
    | nil =>
      let htail := ih (nextCarry carry bit false) [] (sumBit carry bit false :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by simpa using Nat.add_le_add_right htail.steps_le_m 1
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
        List.map_nil, add_left_step, addBits_left_cons, List.reverse_cons,
        List.append_assoc, List.singleton_append] using htail.evals_in_steps
    | cons bit' right =>
      let htail := ih (nextCarry carry bit bit') right (sumBit carry bit bit' :: sum)
      refine {
        steps := htail.steps + 1
        evals_in_steps := ?_
        steps_le_m := by have h := htail.steps_le_m; simp only [List.length_cons]; omega
      }
      simpa only [Function.iterate_succ_apply, flip, bind, Option.bind_some,
        List.map_cons, add_cons_cons_step, addBits, List.reverse_cons,
        List.append_assoc, List.singleton_append] using htail.evals_in_steps

def reverse_run (sum output : Bits) :
    EvalsToInTime computer.step (cfg .reverse false [] [] [] sum output)
      (some (haltList computer (sum.reverse ++ output))) (sum.length + 1) := by
  induction sum generalizing output with
  | nil => exact ⟨⟨1, reverse_nil_step output⟩, le_refl _⟩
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

def computer_outputs (left right : Bits) :
    TM2OutputsInTime computer (left.map .bit ++ .separator :: right.map .bit)
      (some (addBits false left right)) (4 * (left.length + right.length + 1) + 1) := by
  have hc : EvalsToInTime computer.step
      (initList computer (left.map .bit ++ .separator :: right.map .bit))
      (some (cfg .prepare false (right.map .bit) left.reverse [] [] [])) (left.length + 1) := by
    simpa only [init_eq_cfg, List.append_nil] using collect_run left right [] [] [] []
  have hp : EvalsToInTime computer.step
      (cfg .prepare false (right.map .bit) left.reverse [] [] [])
      (some (cfg .add false (right.map .bit) [] left [] [])) (left.length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      prepare_run (right.map .bit) left.reverse [] [] []
  let ha := add_run false left right [] []
  have hr : EvalsToInTime computer.step
      (cfg .reverse false [] [] [] (addBits false left right).reverse [])
      (some (haltList computer (addBits false left right))) ((addBits false left right).length + 1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      reverse_run (addBits false left right).reverse []
  have ha' : EvalsToInTime computer.step (cfg .add false (right.map .bit) [] left [] [])
      (some (cfg .reverse false [] [] [] (addBits false left right).reverse []))
      (left.length + right.length + 1) := by
    simpa only [List.append_nil] using ha
  let hcp := EvalsToInTime.trans computer.step _ _ _ _ _ hc hp
  let hcpa := EvalsToInTime.trans computer.step _ _ _ _ _ hcp ha'
  let h := EvalsToInTime.trans computer.step _ _ _ _ _ hcpa hr
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  have hlength := addBits_length_le false left right
  omega

end NatAddMachine

/-- Binary natural addition with a machine execution bound linear in the
length of the explicitly delimited binary input encoding. -/
noncomputable def natAdditionComputableInPolyTime :
    TM2ComputableInPolyTime NatAddMachine.pairEncoding finEncodingNatBool
      (fun p : ℕ × ℕ => p.1 + p.2) where
  tm := NatAddMachine.computer
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := 4 * Polynomial.X + 1
  outputsFun p := by
    change TM2OutputsInTime NatAddMachine.computer ((NatAddMachine.encodePair p).map id)
      (some ((encodeNat (p.1 + p.2)).map id))
      ((4 * Polynomial.X + 1).eval (NatAddMachine.encodePair p).length)
    simpa [NatAddMachine.encodePair, NatAddMachine.addBits_encodeNat] using
      NatAddMachine.computer_outputs (encodeNat p.1) (encodeNat p.2)

theorem polynomialTime_natAddition :
    PolynomialTime NatAddMachine.pairEncoding finEncodingNatBool (fun p : ℕ × ℕ => p.1 + p.2) :=
  ⟨natAdditionComputableInPolyTime⟩

end ImpDichotomy.Complexity
