import ImpDichotomy.Complexity.BinaryEuclid
import ImpDichotomy.Complexity.MachineNatEquality

/-! # A genuine polynomial-time binary gcd machine

Each separator-bounded tick runs two actual Euclidean steps, each using the
checked binary remainder machine and a finite conditional. The number of
ticks is exactly the sum of input operand bit lengths. The state word never
grows, so the general fold compiler discharges its polynomial runtime bound.
-/

namespace ImpDichotomy.Complexity.NatGcdMachine

open Turing Computability MachineComposition

noncomputable def euclidComputableInPolyTime :
    TM2ComputableInPolyTime stateEncoding stateEncoding euclid := by
  have hb := productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
  have hz := constantEncodedComputableInPolyTime stateEncoding finEncodingNatBool 0
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hz)
    natEqualityComputableInPolyTime
  have hnext := fanoutComputableInPolyTime ProductMachine.Symbol.separator hb NatDivisionMachine.remainderComputableInPolyTime
  have h := ConditionalMachine.branchComputableInPolyTime stateEncoding stateEncoding
    ProductMachine.Symbol.separator htest (idComputableInPolyTime stateEncoding) hnext
  have heq : (fun state : State => if decide (state.2 = 0) then state else (state.2, state.1 % state.2)) = euclid := by
    funext state
    by_cases hzero : state.2 = 0 <;> simp [euclid, hzero]
  simpa only [Function.comp_def, id_eq, heq] using h

noncomputable def stepComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingBoolBool stateEncoding) stateEncoding step := by
  have hs := productSecondTotalComputableInPolyTime finEncodingBoolBool stateEncoding
  simpa only [Function.comp_def, step] using MachineComposition.comp hs
    (MachineComposition.comp euclidComputableInPolyTime euclidComputableInPolyTime)

noncomputable def ticksComputableInPolyTime :
    TM2ComputableInPolyTime stateEncoding NatDivisionMachine.digitsEncoding ticks := by
  let hraw : TM2ComputableInPolyTime stateEncoding bitsEncoding ticks :=
    encodedFilterMapComputableInPolyTime _ _ ticks FoldMachine.mergeLetter false
      (fun state => FoldMachine.merge_encode (encodeNat state.1) (encodeNat state.2))
  let hsource := CertificateListMachine.computableInPolyTime (D := Bool)
  let hrecode : TM2ComputableInPolyTime bitsEncoding NatDivisionMachine.digitsEncoding id := {
    tm := hsource.tm
    inputAlphabet := hsource.inputAlphabet
    outputAlphabet := hsource.outputAlphabet
    time := hsource.time
    outputsFun bits := hsource.outputsFun bits
  }
  simpa only [Function.id_comp] using MachineComposition.comp hraw hrecode

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime stateEncoding finEncodingNatBool (fun state => Nat.gcd state.1 state.2) := by
  have hf := foldComputableInPolyTime finEncodingBoolBool stateEncoding step stepComputableInPolyTime
    Polynomial.X prefixSizeBound
  have hargs := fanoutComputableInPolyTime ProductMachine.Symbol.separator ticksComputableInPolyTime
    (idComputableInPolyTime stateEncoding)
  have hfold := MachineComposition.comp hargs hf
  simpa only [Function.comp_def, id_eq, fold_gcd] using MachineComposition.comp hfold
    (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)

noncomputable def pairComputableInPolyTime :
    TM2ComputableInPolyTime NatAddMachine.pairEncoding finEncodingNatBool
      (fun state : ℕ × ℕ => Nat.gcd state.1 state.2) := by
  simpa only [Function.comp_id] using MachineComposition.comp NatDivisionMachine.pairInputComputableInPolyTime
    computableInPolyTime

theorem polynomialTime : PolynomialTime stateEncoding finEncodingNatBool (fun state => Nat.gcd state.1 state.2) :=
  ⟨computableInPolyTime⟩

end ImpDichotomy.Complexity.NatGcdMachine
