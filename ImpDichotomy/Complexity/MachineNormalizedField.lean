import ImpDichotomy.Complexity.BinaryFractionField
import ImpDichotomy.Complexity.MachineRawFractionNormalize
import ImpDichotomy.Complexity.MachineRawFractionZero

/-! # Actual canonical rational negation, reciprocal, subtraction and division

All component arithmetic and zero/sign guards are checked machines. The
safe reciprocal denominator is positive for every input, including zero;
zero maps to zero. Normalization gives the exact canonical Rat.num/den.
-/

namespace ImpDichotomy.Complexity.NormalizedFractionMachine

open Turing Computability MachineComposition

noncomputable def rawNegComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding rawNeg := by
  have hm := constantEncodedComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding (-1 : ℤ)
  have hn := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm RawFractionMachine.numeratorComputableInPolyTime)
    RawFractionMachine.multiplyIntegers
  have h := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn RawFractionMachine.denominatorComputableInPolyTime
  apply RawFractionMachine.fromComponents rawNeg
  simpa only [Function.comp_def, neg_one_mul, rawNeg] using h

noncomputable def negComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding neg := by
  simpa only [Function.comp_def, neg] using MachineComposition.comp rawNegComputableInPolyTime computableInPolyTime

noncomputable def rawInverseComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding rawInverse := by
  have hnonzero := RawFractionZeroMachine.computableInPolyTime
  have hsign := MachineComposition.comp RawFractionMachine.numeratorComputableInPolyTime
    PrefixEncoderMachine.IntEncoder.signComputableInPolyTime
  have hmag := MachineComposition.comp RawFractionMachine.numeratorComputableInPolyTime
    PrefixEncoderMachine.IntEncoder.magnitudeComputableInPolyTime
  have hpositive := MachineComposition.comp RawFractionMachine.denominatorComputableInPolyTime natCastIntComputableInPolyTime
  have hm := constantEncodedComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding (-1 : ℤ)
  have hnegative := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hpositive)
    RawFractionMachine.multiplyIntegers
  have hsigned := ConditionalMachine.branchComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding
    ProductMachine.Symbol.separator hsign hnegative hpositive
  have hz := constantEncodedComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding (0 : ℤ)
  have hnRaw := ConditionalMachine.branchComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding
    ProductMachine.Symbol.separator hnonzero hsigned hz
  have hn : TM2ComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding inverseNumerator := by
    have heq : (fun c : RationalCoefficient => if decide (c.numerator ≠ 0) then
        (if IntMagnitudeMachine.negative c.numerator then -(c.denominator : ℤ) else (c.denominator : ℤ)) else 0) = inverseNumerator := by
      funext c
      by_cases hzero : c.numerator = 0 <;> simp [inverseNumerator, hzero]
    simpa only [Function.comp_def, neg_one_mul, heq] using hnRaw
  have hzeroFlag := MachineComposition.comp hnonzero booleanNotComputableInPolyTime
  have hone := MachineComposition.comp hzeroFlag PrefixEncoderMachine.IntEncoder.boolNatComputableInPolyTime
  have hdRaw := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmag hone)
    NatDivisionMachine.addComputableInPolyTime
  have hd : TM2ComputableInPolyTime RawFractionMachine.encoding finEncodingNatBool inverseDenominator := by
    have heq : (fun c : RationalCoefficient => c.numerator.natAbs + if !decide (c.numerator ≠ 0) then 1 else 0) =
        inverseDenominator := by
      funext c
      by_cases hzero : c.numerator = 0 <;> simp [inverseDenominator, hzero]
    simpa only [Function.comp_def, heq] using hdRaw
  apply RawFractionMachine.fromComponents rawInverse
  simpa only [Function.comp_def, rawInverse] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hn hd

noncomputable def invComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding inv := by
  simpa only [Function.comp_def, inv] using MachineComposition.comp rawInverseComputableInPolyTime computableInPolyTime

noncomputable def subComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.pairEncoding RawFractionMachine.encoding sub := by
  have hl := productFirstTotalComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
  have hr := MachineComposition.comp
    (productSecondTotalComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding) negComputableInPolyTime
  simpa only [Function.comp_def, sub] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr) addComputableInPolyTime

noncomputable def divComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.pairEncoding RawFractionMachine.encoding div := by
  have hl := productFirstTotalComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
  have hr := MachineComposition.comp
    (productSecondTotalComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding) invComputableInPolyTime
  simpa only [Function.comp_def, div] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hr) mulComputableInPolyTime

end ImpDichotomy.Complexity.NormalizedFractionMachine
