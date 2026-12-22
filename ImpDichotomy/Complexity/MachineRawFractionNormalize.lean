import ImpDichotomy.Complexity.BinaryFractionNormalization
import ImpDichotomy.Complexity.MachineNatGcd

/-! # Actual polynomial-time canonical rational normalization

The gcd, both natural quotients, signed cast and conditional are all actual
checked machines. The output is exactly Rat.num/den of the input value and
has no greater encoded length. Postcomposition supplies canonical rational
addition and multiplication without any normalization-runtime premise.
-/

namespace ImpDichotomy.Complexity.NormalizedFractionMachine

open Turing Computability MachineComposition

noncomputable def commonDivisorComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding finEncodingNatBool commonDivisor := by
  have hn := MachineComposition.comp RawFractionMachine.numeratorComputableInPolyTime
    PrefixEncoderMachine.IntEncoder.magnitudeComputableInPolyTime
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn RawFractionMachine.denominatorComputableInPolyTime
  simpa only [Function.comp_def, commonDivisor] using MachineComposition.comp hpair NatGcdMachine.computableInPolyTime

noncomputable def magnitudeComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding finEncodingNatBool magnitude := by
  have hn := MachineComposition.comp RawFractionMachine.numeratorComputableInPolyTime
    PrefixEncoderMachine.IntEncoder.magnitudeComputableInPolyTime
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator hn commonDivisorComputableInPolyTime
  simpa only [Function.comp_def, magnitude] using MachineComposition.comp hpair NatDivisionMachine.quotientComputableInPolyTime

noncomputable def denominatorComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding finEncodingNatBool denominator := by
  have hpair := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    RawFractionMachine.denominatorComputableInPolyTime commonDivisorComputableInPolyTime
  simpa only [Function.comp_def, denominator] using MachineComposition.comp hpair NatDivisionMachine.quotientComputableInPolyTime

noncomputable def numeratorComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding numerator := by
  have hsign := MachineComposition.comp RawFractionMachine.numeratorComputableInPolyTime
    PrefixEncoderMachine.IntEncoder.signComputableInPolyTime
  have hpositive := MachineComposition.comp magnitudeComputableInPolyTime natCastIntComputableInPolyTime
  have hminusOne := constantEncodedComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding (-1 : ℤ)
  have hnegative := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hminusOne hpositive)
    RawFractionMachine.multiplyIntegers
  have h := ConditionalMachine.branchComputableInPolyTime RawFractionMachine.encoding IntMagnitudeMachine.encoding
    ProductMachine.Symbol.separator hsign hnegative hpositive
  simpa only [Function.comp_def, neg_one_mul, numerator] using h

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding normalize := by
  have h := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    numeratorComputableInPolyTime denominatorComputableInPolyTime
  have heq : (fun c : RationalCoefficient => (numerator c, denominator c)) =
      (fun c => ((normalize c).numerator, (normalize c).denominator)) := by
    funext c
    rw [normalize_numerator, normalize_denominator]
  rw [heq] at h
  exact RawFractionMachine.fromComponents normalize h

noncomputable def addComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.pairEncoding RawFractionMachine.encoding add := by
  simpa only [Function.comp_def, add] using MachineComposition.comp RawFractionMachine.rawAddComputableInPolyTime
    computableInPolyTime

noncomputable def mulComputableInPolyTime :
    TM2ComputableInPolyTime RawFractionMachine.pairEncoding RawFractionMachine.encoding mul := by
  simpa only [Function.comp_def, mul] using MachineComposition.comp RawFractionMachine.rawMulComputableInPolyTime
    computableInPolyTime

theorem polynomialTime : PolynomialTime RawFractionMachine.encoding RawFractionMachine.encoding normalize :=
  ⟨computableInPolyTime⟩

end ImpDichotomy.Complexity.NormalizedFractionMachine
