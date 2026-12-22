import ImpDichotomy.Complexity.MachineListParserLoop

/-!
# Polynomial-time prefix-list parsing

This compiles a checked element-prefix parser into an actual finite TM2
machine. Every iteration consumes the outer cons bit before invoking the
source machine; neither the logical proof fuel nor parsed values occur in
finite control. Provisional output is erased on rejection.
-/

namespace ImpDichotomy.Complexity.ListParserMachine

open Turing Computability MachineComposition PrefixParserMachine

variable {X : Type} (eX : FinEncoding X) (C : PrefixCodec X)
variable (hf : TM2ComputableInPolyTime bitsEncoding (resultEncoding eX) C.parse)

local notation "M" => computer hf.tm hf.inputAlphabet hf.outputAlphabet

noncomputable def computer_outputs
    (hsuffix : ∀ input x suffix, C.parse input = some (x, suffix) → suffix.length ≤ input.length)
    (input : Bits) :
    TM2OutputsInTime M (input.map hf.inputAlphabet.symm)
      (some (encodeResult (FoldMachine.listEncoding eX) ((PrefixCodec.list C).parse input)))
      ((input.length + 1) * bodyBudget (pushBound hf.tm) hf.time input.length + 10) := by
  have h := loop_run eX C hf hsuffix input (input.length + 1) (le_refl _) [] input.length (le_refl _)
  change EvalsToInTime (M).step (initList M (input.map hf.inputAlphabet.symm)) _ _
  have hi : initList M (input.map hf.inputAlphabet.symm) =
      inputCfg hf.tm hf.inputAlphabet hf.outputAlphabet (.inr .flag) input [] [] [] :=
    init_eq_cfg hf.tm hf.inputAlphabet hf.outputAlphabet input
  rw [hi]
  simpa only [init_eq_cfg, FoldMachine.encodeList_nil, List.reverse_nil, prependResult_nil,
    List.length_nil, Nat.mul_zero, Nat.add_zero, PrefixCodec.list] using h

noncomputable def computableInPolyTimeOfSuffix
    (hsuffix : ∀ input x suffix, C.parse input = some (x, suffix) → suffix.length ≤ input.length) :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding (FoldMachine.listEncoding eX))
      (PrefixCodec.list C).parse where
  tm := M
  inputAlphabet := hf.inputAlphabet
  outputAlphabet := Equiv.refl _
  time := (Polynomial.X + 1) * bodyPolynomial (pushBound hf.tm) hf.time + 10
  outputsFun input := by
    change TM2OutputsInTime M (input.map hf.inputAlphabet.symm)
      (some ((encodeResult (FoldMachine.listEncoding eX) ((PrefixCodec.list C).parse input)).map id)) _
    simpa only [List.map_id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, bodyPolynomial_eval] using computer_outputs eX C hf hsuffix input

noncomputable def computableInPolyTime (hC : C.Exact) :
    TM2ComputableInPolyTime bitsEncoding (resultEncoding (FoldMachine.listEncoding eX))
      (PrefixCodec.list C).parse :=
  computableInPolyTimeOfSuffix eX C hf (suffix_length_le_of_exact hC)

include hf in
theorem polynomialTime (hC : C.Exact) :
    PolynomialTime bitsEncoding (resultEncoding (FoldMachine.listEncoding eX)) (PrefixCodec.list C).parse :=
  ⟨computableInPolyTime eX C hf hC⟩

end ImpDichotomy.Complexity.ListParserMachine
