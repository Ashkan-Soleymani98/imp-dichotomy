import ImpDichotomy.Complexity.MachineConstantTags
import ImpDichotomy.Complexity.MachineListFlatten
import ImpDichotomy.Complexity.MachinePinRemoval

/-!
# Actual extraction of original constraints and singleton pins

The source language numbers original relations first and constant names
afterward. Its ordinary binary validity checker supplies the scope arities;
this total extraction program itself accepts arbitrary raw data. A default
domain value is a fixed program parameter used only for unrecognized names.
-/

namespace ImpDichotomy.Complexity.SingletonSplitMachine

open Turing Computability MachineComposition

variable {D : Type} [Fintype D] {b : ℕ}

def isOriginal (offset : ℕ) (c : BinaryInput.Unbounded.ConstraintData) : Bool := decide (c.1 < offset)
def originals (offset : ℕ) (c : BinaryInput.Unbounded.ConstraintData) : List BinaryInput.Unbounded.ConstraintData :=
  if isOriginal offset c then [c] else []

def pin (offset : ℕ) (values : Fin b → D) (default : D) (c : BinaryInput.Unbounded.ConstraintData) : ℕ × D :=
  (c.2[0]?.getD 0, (ConstantTagMachine.lookup offset values c.1).getD default)

def pins (offset : ℕ) (values : Fin b → D) (default : D) (c : BinaryInput.Unbounded.ConstraintData) : List (ℕ × D) :=
  if isOriginal offset c then [] else [pin offset values default c]

noncomputable def isOriginalComputableInPolyTime (offset : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding finEncodingBoolBool (isOriginal offset) := by
  let eC := UnboundedParserMachine.constraintEncoding
  have hn := productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
  have ho := constantEncodedComputableInPolyTime eC finEncodingNatBool offset
  have hlt := MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime
  simpa only [Function.comp_def, isOriginal] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hn ho) hlt

noncomputable def originalsComputableInPolyTime (offset : ℕ) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding UnboundedParserMachine.constraintListEncoding
      (originals offset) := by
  let eC := UnboundedParserMachine.constraintEncoding
  have hs := FoldMachine.singletonComputableInPolyTime eC
  have hn := constantEncodedComputableInPolyTime eC UnboundedParserMachine.constraintListEncoding []
  exact ConditionalMachine.branchComputableInPolyTime eC UnboundedParserMachine.constraintListEncoding .separator
    (isOriginalComputableInPolyTime offset) hs hn

noncomputable def pinComputableInPolyTime (offset : ℕ) (values : Fin b → D) (default : D) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding (NumberedPinMachine.pinEncoding (D := D))
      (pin offset values default) := by
  let eC := UnboundedParserMachine.constraintEncoding
  have hn := productFirstTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
  have hs := productSecondTotalComputableInPolyTime finEncodingNatBool UnboundedParserMachine.natListEncoding
  have hz := constantEncodedComputableInPolyTime eC finEncodingNatBool 0
  have hh := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hz)
    (ListIndexMachine.computableInPolyTime finEncodingNatBool)
  have hx := MachineComposition.comp hh (optionGetDComputableInPolyTime finEncodingNatBool 0)
  have ht := MachineComposition.comp hn (ConstantTagMachine.computableInPolyTime offset values)
  have hv := MachineComposition.comp ht
    (finiteInputFunctionComputableInPolyTime (singletonEncoding D) default (fun o : Option D => o.getD default))
  simpa only [Function.comp_def, pin] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hx hv

noncomputable def pinsComputableInPolyTime (offset : ℕ) (values : Fin b → D) (default : D) :
    TM2ComputableInPolyTime UnboundedParserMachine.constraintEncoding (NumberedPinMachine.pinsEncoding (D := D))
      (pins offset values default) := by
  let eC := UnboundedParserMachine.constraintEncoding
  have hp := MachineComposition.comp (pinComputableInPolyTime offset values default)
    (FoldMachine.singletonComputableInPolyTime (NumberedPinMachine.pinEncoding (D := D)))
  have hz := constantEncodedComputableInPolyTime eC (NumberedPinMachine.pinsEncoding (D := D)) []
  exact ConditionalMachine.branchComputableInPolyTime eC (NumberedPinMachine.pinsEncoding (D := D)) .separator
    (isOriginalComputableInPolyTime offset) hz hp

def extract (offset : ℕ) (values : Fin b → D) (default : D) (raw : BinaryInput.Unbounded.InputData) :
    BinaryInput.Unbounded.InputData × List (ℕ × D) :=
  ((raw.1, (raw.2.1.flatMap (originals offset), [])), raw.2.1.flatMap (pins offset values default))

noncomputable def computableInPolyTime (offset : ℕ) (values : Fin b → D) (default : D) :
    TM2ComputableInPolyTime UnboundedParserMachine.inputEncoding (NumberedPinMachine.encoding (D := D))
      (extract offset values default) := by
  let eIn := UnboundedParserMachine.inputEncoding
  let eDecl := UnboundedParserMachine.declarationEncoding
  let eC := UnboundedParserMachine.constraintListEncoding
  let eT := UnboundedParserMachine.termListEncoding
  let eBody := ProductMachine.encoding eC eT
  have hd := productFirstTotalComputableInPolyTime eDecl eBody
  have hb := productSecondTotalComputableInPolyTime eDecl eBody
  have hc := MachineComposition.comp hb (productFirstTotalComputableInPolyTime eC eT)
  have ho := MachineComposition.comp hc (ListFlattenMachine.flatMapComputableInPolyTime
    UnboundedParserMachine.constraintEncoding UnboundedParserMachine.constraintEncoding
    (originals offset) (originalsComputableInPolyTime offset))
  have hp := MachineComposition.comp hc (ListFlattenMachine.flatMapComputableInPolyTime
    UnboundedParserMachine.constraintEncoding (NumberedPinMachine.pinEncoding (D := D))
    (pins offset values default) (pinsComputableInPolyTime offset values default))
  have hz := constantEncodedComputableInPolyTime eIn eT []
  have hbody := fanoutComputableInPolyTime ProductMachine.Symbol.separator ho hz
  have hraw := fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hbody
  simpa only [Function.comp_def, extract] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hraw hp

end ImpDichotomy.Complexity.SingletonSplitMachine
