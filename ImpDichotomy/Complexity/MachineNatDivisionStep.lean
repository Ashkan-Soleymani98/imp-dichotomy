import ImpDichotomy.Complexity.BinaryLongDivision
import ImpDichotomy.Complexity.MachineConditional
import ImpDichotomy.Complexity.MachineBooleanLists

/-! # The actual stack-machine step for binary long division

Every arithmetic operation below is an already checked binary machine.
Only the branch flag is finite control; the divisor and both accumulators
remain encoded stack words throughout the composed computation.
-/

namespace ImpDichotomy.Complexity.NatDivisionMachine

open Turing Computability MachineComposition

def stepEncoding : FinEncoding (Bool × State) := ProductMachine.encoding finEncodingBoolBool stateEncoding

noncomputable def addComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) finEncodingNatBool
      (fun pair : ℕ × ℕ => pair.1 + pair.2) := by
  simpa only [Function.comp_def, id_eq] using
    MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime

noncomputable def mulComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) finEncodingNatBool
      (fun pair : ℕ × ℕ => pair.1 * pair.2) := by
  simpa only [Function.comp_def, id_eq] using
    MachineComposition.comp RawFractionMachine.natPairAdapter natMultiplicationComputableInPolyTime

noncomputable def subComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) finEncodingNatBool
      (fun pair : ℕ × ℕ => pair.1 - pair.2) := by
  simpa only [Function.comp_def, id_eq] using
    MachineComposition.comp RawFractionMachine.natPairAdapter natSubtractionComputableInPolyTime

noncomputable def ltComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool finEncodingNatBool) finEncodingBoolBool
      (fun pair : ℕ × ℕ => decide (pair.1 < pair.2)) := by
  simpa only [Function.comp_def, id_eq] using
    MachineComposition.comp RawFractionMachine.natPairAdapter natLessThanComputableInPolyTime

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime stepEncoding stateEncoding step := by
  let eQR := ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  have hb := productFirstTotalComputableInPolyTime finEncodingBoolBool stateEncoding
  have hs := productSecondTotalComputableInPolyTime finEncodingBoolBool stateEncoding
  have hd := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingNatBool eQR)
  have hqr := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingNatBool eQR)
  have hq := MachineComposition.comp hqr (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hr := MachineComposition.comp hqr (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hbit := MachineComposition.comp hb PrefixEncoderMachine.IntEncoder.boolNatComputableInPolyTime
  have htwo := constantEncodedComputableInPolyTime stepEncoding finEncodingNatBool 2
  have hzero := constantEncodedComputableInPolyTime stepEncoding finEncodingNatBool 0
  have hrDouble := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hr)
    mulComputableInPolyTime
  have hrNext := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrDouble hbit)
    addComputableInPolyTime
  have hqDouble := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator htwo hq)
    mulComputableInPolyTime
  have hdPositive := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hzero hd)
    ltComputableInPolyTime
  have hrSmall := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrNext hd)
    ltComputableInPolyTime
  have hrLarge := MachineComposition.comp hrSmall booleanNotComputableInPolyTime
  have hflag := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hdPositive hrLarge)
    BooleanListMachine.andComputableInPolyTime
  have hflagNat := MachineComposition.comp hflag PrefixEncoderMachine.IntEncoder.boolNatComputableInPolyTime
  have hqNext := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hqDouble hflagNat)
    addComputableInPolyTime
  have hsubtract := ConditionalMachine.branchComputableInPolyTime stepEncoding finEncodingNatBool
    ProductMachine.Symbol.separator hflag hd hzero
  have hrOut := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrNext hsubtract)
    subComputableInPolyTime
  have hqrOut := fanoutComputableInPolyTime ProductMachine.Symbol.separator hqNext hrOut
  simpa only [Function.comp_def, stepEncoding, stateEncoding, step, nextR, horner, bitValue, take] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hqrOut

end ImpDichotomy.Complexity.NatDivisionMachine
