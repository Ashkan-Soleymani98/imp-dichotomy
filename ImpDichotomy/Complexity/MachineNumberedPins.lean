import ImpDichotomy.Algorithm.NumberedSingletons
import ImpDichotomy.Complexity.MachineUnboundedEncoder
import ImpDichotomy.Complexity.MachineFiniteData

/-!
# Actual binary-time construction of singleton-pinned inputs

Original names and polynomial terms are retained; each supplied pin appends
one unary constraint in the explicitly numbered singleton expansion. Runtime
is certified on all raw inputs and natural pin indices, independently of the
semantic boundedness needed to interpret the output as a typed input.
-/

namespace ImpDichotomy.Complexity.NumberedPinMachine

open Turing Computability MachineComposition
open Algorithm.NumberedSingletons

variable {D : Type} [Fintype D] {k : ℕ}

def pinEncoding : FinEncoding (ℕ × D) := ProductMachine.encoding finEncodingNatBool (singletonEncoding D)
def pinsEncoding : FinEncoding (List (ℕ × D)) := FoldMachine.listEncoding (pinEncoding (D := D))
def encoding : FinEncoding (BinaryInput.Unbounded.InputData × List (ℕ × D)) :=
  ProductMachine.encoding UnboundedParserMachine.inputEncoding (pinsEncoding (D := D))

noncomputable def pinComputableInPolyTime (Γ : Language D) (enumeration : D ≃ Fin k) :
    TM2ComputableInPolyTime (pinEncoding (D := D)) UnboundedParserMachine.constraintEncoding
      (rawPin Γ enumeration) := by
  have hi := productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D)
  have ha := productSecondTotalComputableInPolyTime finEncodingNatBool (singletonEncoding D)
  have hname := MachineComposition.comp ha (finiteInputFunctionComputableInPolyTime finEncodingNatBool false
    (fun a : D => Γ.relationCount + (enumeration a).val))
  have hscope := MachineComposition.comp hi (FoldMachine.singletonComputableInPolyTime finEncodingNatBool)
  simpa only [Function.comp_def, rawPin] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hname hscope

noncomputable def computableInPolyTime (Γ : Language D) (enumeration : D ≃ Fin k) :
    TM2ComputableInPolyTime (encoding (D := D)) UnboundedParserMachine.inputEncoding
      (rawPinInput Γ enumeration) := by
  let eP := pinsEncoding (D := D)
  let eDecl := UnboundedParserMachine.declarationEncoding
  let eC := UnboundedParserMachine.constraintListEncoding
  let eT := UnboundedParserMachine.termListEncoding
  let eBody := ProductMachine.encoding eC eT
  have hraw := productFirstTotalComputableInPolyTime UnboundedParserMachine.inputEncoding eP
  have hpins := productSecondTotalComputableInPolyTime UnboundedParserMachine.inputEncoding eP
  have hdecl := MachineComposition.comp hraw (productFirstTotalComputableInPolyTime eDecl eBody)
  have hbody := MachineComposition.comp hraw (productSecondTotalComputableInPolyTime eDecl eBody)
  have hcs := MachineComposition.comp hbody (productFirstTotalComputableInPolyTime eC eT)
  have hts := MachineComposition.comp hbody (productSecondTotalComputableInPolyTime eC eT)
  have hpcs := MachineComposition.comp hpins (encodedListMapComputableInPolyTime
    (pinEncoding (D := D)) UnboundedParserMachine.constraintEncoding
    (rawPin Γ enumeration) (pinComputableInPolyTime Γ enumeration))
  have hallcs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcs hpcs)
    (FoldMachine.appendComputableInPolyTime UnboundedParserMachine.constraintEncoding)
  have hnewbody := fanoutComputableInPolyTime ProductMachine.Symbol.separator hallcs hts
  simpa only [Function.comp_def, rawPinInput] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hdecl hnewbody

noncomputable def encodeComputableInPolyTime (Γ : Language D) (enumeration : D ≃ Fin k) :
    TM2ComputableInPolyTime (encoding (D := D)) bitsEncoding
      (fun pair => BinaryInput.Unbounded.inputCodec.encode (rawPinInput Γ enumeration pair)) := by
  simpa only [Function.comp_def] using MachineComposition.comp
    (computableInPolyTime Γ enumeration) UnboundedEncoderMachine.computableInPolyTime

def pinEncodedInput (Γ : Language D) (enumeration : D ≃ Fin k)
    (pair : Bits × List (ℕ × D)) : Bits :=
  BinaryInput.Unbounded.inputCodec.encode (rawPinInput Γ enumeration
    ((BinaryInput.Unbounded.inputCodec.decode pair.1).getD ([], ([], [])), pair.2))

/-- A complete external parser-to-writer transformation; malformed source
words use the explicit empty raw input, without claiming reduction correctness
for that fallback. Correctness on canonical valid inputs is proved below. -/
noncomputable def pinEncodedInputComputableInPolyTime (Γ : Language D) (enumeration : D ≃ Fin k) :
    TM2ComputableInPolyTime (ProductMachine.encoding bitsEncoding (pinsEncoding (D := D))) bitsEncoding
      (pinEncodedInput Γ enumeration) := by
  have hb := productFirstTotalComputableInPolyTime bitsEncoding (pinsEncoding (D := D))
  have hp := productSecondTotalComputableInPolyTime bitsEncoding (pinsEncoding (D := D))
  have hd := MachineComposition.comp hb UnboundedParserMachine.decodeComputableInPolyTime
  have hg := MachineComposition.comp hd (optionGetDComputableInPolyTime
    UnboundedParserMachine.inputEncoding ([], ([], [])))
  simpa only [Function.comp_def, pinEncodedInput] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg hp)
    (encodeComputableInPolyTime Γ enumeration)

theorem pinEncodedInput_encode (Γ : Language D) (d : ℕ) (enumeration : D ≃ Fin k)
    (q : Input Γ d) (pins : List (Fin q.declarations.length × D)) :
    pinEncodedInput Γ enumeration ((BinaryInput.inputCodec Γ d).encode q,
      pins.map (fun pin => (pin.1.val, pin.2))) =
        (BinaryInput.inputCodec (language Γ enumeration) d).encode (pinInput enumeration q pins) := by
  rw [BinaryInput.Unbounded.input_encode_erase Γ d q]
  simp only [pinEncodedInput, PrefixCodec.decode_encode, Option.getD_some]
  rw [← erase_pinInput]
  exact (BinaryInput.Unbounded.input_encode_erase _ _ _).symm

end ImpDichotomy.Complexity.NumberedPinMachine
