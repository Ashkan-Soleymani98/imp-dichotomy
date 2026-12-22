import ImpDichotomy.Complexity.MachineListParserBounds

namespace ImpDichotomy.Complexity.ListParserMachine

open Turing Computability MachineComposition PrefixParserMachine

variable {X : Type} (eX : FinEncoding X) (C : PrefixCodec X)
variable (hf : TM2ComputableInPolyTime bitsEncoding (resultEncoding eX) C.parse)

local notation "M" => computer hf.tm hf.inputAlphabet hf.outputAlphabet
local notation "I" => inputCfg hf.tm hf.inputAlphabet hf.outputAlphabet

private def oneStep {start finish : (M).Cfg} (h : (M).step start = some finish) :
    EvalsToInTime (M).step start (some finish) 1 := ⟨⟨1, h⟩, le_refl _⟩

private def within {start : (M).Cfg} {finish : Option (M).Cfg} {m n : ℕ}
    (h : EvalsToInTime (M).step start finish m) (hle : m ≤ n) :
    EvalsToInTime (M).step start finish n := ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

/-- The logical fuel appears only in the proof. Each execution consumes the
outer list marker before invoking the checked source parser. -/
noncomputable def loop_run
    (hsuffix : ∀ input x suffix, C.parse input = some (x, suffix) → suffix.length ≤ input.length)
    (input : Bits) (fuel : ℕ) (hfuel : input.length + 1 ≤ fuel)
    (before : List X) (n : ℕ) (hinput : input.length ≤ n) :
    EvalsToInTime (M).step
      (I (.inr .flag) input (FoldMachine.encodeList eX before).reverse [] [])
      (some (haltList M (encodeResult (FoldMachine.listEncoding eX)
        (prependResult before (PrefixCodec.parseListFuel C fuel input)))))
      ((input.length + 1) * bodyBudget (pushBound hf.tm) hf.time n +
        4 * (FoldMachine.encodeList eX before).length + 10) := by
  induction fuel generalizing input before with
  | zero => omega
  | succ fuel ih =>
    cases input with
    | nil =>
      have h := EvalsToInTime.trans (M).step _ _ _ _ _
        (oneStep eX C hf (flag_nil_step hf.tm hf.inputAlphabet hf.outputAlphabet _))
        (fail_run hf.tm hf.inputAlphabet hf.outputAlphabet (FoldMachine.encodeList eX before).reverse)
      have hb : (FoldMachine.encodeList eX before).reverse.length + 1 + 1 ≤
          (0 + 1) * bodyBudget (pushBound hf.tm) hf.time n +
            4 * (FoldMachine.encodeList eX before).length + 10 := by
        simp only [List.length_reverse]
        omega
      simpa only [List.length_nil, PrefixCodec.parseListFuel, prependResult, Option.map_none,
        encodeResult_none] using within eX C hf h hb
    | cons flag tail =>
      have htail : tail.length ≤ n := by simp only [List.length_cons] at hinput; omega
      cases flag with
      | false =>
        have h := EvalsToInTime.trans (M).step _ _ _ _ _
          (oneStep eX C hf (flag_false_step hf.tm hf.inputAlphabet hf.outputAlphabet tail _))
          (close_run hf.tm hf.inputAlphabet hf.outputAlphabet tail (FoldMachine.encodeList eX before).reverse)
        have ht : 2 * tail.length + (FoldMachine.encodeList eX before).reverse.length + 3 + 1 ≤
            ((false :: tail).length + 1) * bodyBudget (pushBound hf.tm) hf.time n +
              4 * (FoldMachine.encodeList eX before).length + 10 := by
          have hpos : 1 ≤ (false :: tail).length + 1 := by omega
          have hmul := Nat.mul_le_mul_right (bodyBudget (pushBound hf.tm) hf.time n) hpos
          simp only [Nat.one_mul] at hmul
          have hbudget : 2 * tail.length ≤ bodyBudget (pushBound hf.tm) hf.time n := by
            dsimp [bodyBudget]
            omega
          simp only [List.length_reverse]
          omega
        simpa only [PrefixCodec.parseListFuel, prependResult, Option.map_some, List.append_nil,
          encodeResult_some, FoldMachine.listEncoding, List.reverse_reverse] using within eX C hf h ht
      | true =>
        have hs := source_run hf.tm hf.inputAlphabet hf.outputAlphabet tail
          (encodeResult eX (C.parse tail)) (FoldMachine.encodeList eX before).reverse
          (hf.time.eval tail.length) (hf.outputsFun tail)
        have hstart := EvalsToInTime.trans (M).step _ _ _ _ _
          (oneStep eX C hf (flag_true_step hf.tm hf.inputAlphabet hf.outputAlphabet tail _)) hs
        have htime := SerialProgram.natPolynomial_eval_monotone hf.time htail
        change hf.time.eval tail.length ≤ hf.time.eval n at htime
        cases hp : C.parse tail with
        | none =>
          simp only [hp, encodeResult_none] at hstart
          have h := EvalsToInTime.trans (M).step _ _ _ _ _ hstart
            (parsedFailure_run hf.tm hf.inputAlphabet hf.outputAlphabet (FoldMachine.encodeList eX before).reverse)
          have ht : (FoldMachine.encodeList eX before).reverse.length + 2 +
              (hf.time.eval tail.length + 1) ≤
              ((true :: tail).length + 1) * bodyBudget (pushBound hf.tm) hf.time n +
                4 * (FoldMachine.encodeList eX before).length + 10 := by
            have hmul := Nat.mul_le_mul_right (bodyBudget (pushBound hf.tm) hf.time n)
              (show 1 ≤ (true :: tail).length + 1 by omega)
            simp only [Nat.one_mul] at hmul
            have hbudget : hf.time.eval tail.length ≤ bodyBudget (pushBound hf.tm) hf.time n := by
              dsimp [bodyBudget]
              omega
            simp only [List.length_reverse]
            omega
          simpa only [PrefixCodec.parseListFuel, hp, Option.bind_none, prependResult, Option.map_none,
            encodeResult_none] using within eX C hf h ht
        | some pair =>
          rcases pair with ⟨x, rest⟩
          have hrest := hsuffix tail x rest hp
          have hrestN : rest.length ≤ n := hrest.trans htail
          have hfuelRest : rest.length + 1 ≤ fuel := by simp only [List.length_cons] at hfuel; omega
          have hvalue := payload_length_le eX C hf tail x rest n hp htail
          simp only [hp, encodeResult_some] at hstart
          have hparsed := parsedElement_run hf.tm hf.inputAlphabet hf.outputAlphabet
            (eX.encode x) rest (FoldMachine.encodeList eX before).reverse
          have hbody := EvalsToInTime.trans (M).step _ _ _ _ _ hstart hparsed
          rw [← encodeList_snoc_reverse] at hbody
          have hnext := ih rest hfuelRest (before ++ [x]) hrestN
          have h := EvalsToInTime.trans (M).step _ _ _ _ _ hbody hnext
          have hbudget : (eX.encode x).length + 2 * rest.length + 4 +
              (hf.time.eval tail.length + 1) + 4 * ((eX.encode x).length + 1) ≤
              bodyBudget (pushBound hf.tm) hf.time n := by
            dsimp [bodyBudget]
            omega
          have hmul := Nat.mul_le_mul_right (bodyBudget (pushBound hf.tm) hf.time n)
            (Nat.add_le_add_right hrest 1)
          have ht : ((rest.length + 1) * bodyBudget (pushBound hf.tm) hf.time n +
              4 * (FoldMachine.encodeList eX (before ++ [x])).length + 10) +
              ((eX.encode x).length + 2 * rest.length + 4 + (hf.time.eval tail.length + 1)) ≤
              ((true :: tail).length + 1) * bodyBudget (pushBound hf.tm) hf.time n +
                4 * (FoldMachine.encodeList eX before).length + 10 := by
            rw [encodeList_snoc_length]
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hmul ⊢
            omega
          have heq : prependResult before (PrefixCodec.parseListFuel C (fuel + 1) (true :: tail)) =
              prependResult (before ++ [x]) (PrefixCodec.parseListFuel C fuel rest) := by
            cases hr : PrefixCodec.parseListFuel C fuel rest <;>
              simp [PrefixCodec.parseListFuel, hp, hr, prependResult, List.append_assoc]
          rw [heq]
          exact within eX C hf h ht

end ImpDichotomy.Complexity.ListParserMachine
