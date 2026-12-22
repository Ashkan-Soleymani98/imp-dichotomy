import ImpDichotomy.Complexity.MachineNatDivisionStep
import ImpDichotomy.Complexity.MachineCertificateListEncoding
import ImpDichotomy.Complexity.MachineVerifierInputs

/-! # Actual polynomial-time binary natural division and remainder

The dividend is reversed into MSB order and converted to a separator-bounded
list. The checked fold runs the actual binary arithmetic step on stack-held
divisor/quotient/remainder words. Its unconditional 3X prefix-size invariant
supplies a polynomial execution bound. Divisor zero has the exact total Nat
convention: quotient zero and remainder equal to the dividend.
-/

namespace ImpDichotomy.Complexity.NatDivisionMachine

open Turing Computability MachineComposition

def inputEncoding : FinEncoding (ℕ × ℕ) := ProductMachine.encoding finEncodingNatBool finEncodingNatBool
def outputEncoding : FinEncoding (ℕ × ℕ) := inputEncoding
def digitsEncoding : FinEncoding Bits := FoldMachine.listEncoding finEncodingBoolBool

noncomputable def rawDigitsComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingNatBool bitsEncoding encodeNat :=
  encodedMapComputableInPolyTime _ _ encodeNat id false (fun n => List.map_id (encodeNat n))

noncomputable def msbDigitsComputableInPolyTime :
    TM2ComputableInPolyTime finEncodingNatBool digitsEncoding (fun n => (encodeNat n).reverse) := by
  let hreverse := MachineComposition.comp rawDigitsComputableInPolyTime (ReverseWordMachine.computableInPolyTime false)
  let hsource := CertificateListMachine.computableInPolyTime (D := Bool)
  let hrecode : TM2ComputableInPolyTime bitsEncoding digitsEncoding id := {
    tm := hsource.tm
    inputAlphabet := hsource.inputAlphabet
    outputAlphabet := hsource.outputAlphabet
    time := hsource.time
    outputsFun bits := hsource.outputsFun bits
  }
  simpa only [Function.comp_def, id_eq] using MachineComposition.comp hreverse hrecode

noncomputable def foldComputable :
    TM2ComputableInPolyTime (FoldMachine.inputEncoding finEncodingBoolBool stateEncoding) stateEncoding
      (fun pair => FoldMachine.fold step pair.1 pair.2) :=
  foldComputableInPolyTime finEncodingBoolBool stateEncoding step stepComputableInPolyTime
    (3 * Polynomial.X) prefixSizeBound

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime inputEncoding outputEncoding (fun pair => (pair.1 / pair.2, pair.1 % pair.2)) := by
  have hn := productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
  have hd := productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool
  have hbits := MachineComposition.comp hn msbDigitsComputableInPolyTime
  have hzeros := constantEncodedComputableInPolyTime inputEncoding outputEncoding (0, 0)
  have hinit := fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hzeros
  have hargs := fanoutComputableInPolyTime ProductMachine.Symbol.separator hbits hinit
  have hfold := MachineComposition.comp hargs foldComputable
  have hout := MachineComposition.comp hfold
    (productSecondTotalComputableInPolyTime finEncodingNatBool outputEncoding)
  simpa only [Function.comp_def, fold_divMod] using hout

noncomputable def quotientComputableInPolyTime :
    TM2ComputableInPolyTime inputEncoding finEncodingNatBool (fun pair => pair.1 / pair.2) := by
  simpa only [Function.comp_def] using MachineComposition.comp computableInPolyTime
    (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)

noncomputable def remainderComputableInPolyTime :
    TM2ComputableInPolyTime inputEncoding finEncodingNatBool (fun pair => pair.1 % pair.2) := by
  simpa only [Function.comp_def] using MachineComposition.comp computableInPolyTime
    (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)

noncomputable def pairInputComputableInPolyTime :
    TM2ComputableInPolyTime NatAddMachine.pairEncoding inputEncoding id :=
  encodedFiniteFilterComputableInPolyTime _ _ id VerifierInputsMachine.filter
    (fun pair => VerifierInputsMachine.run_encode (encodeNat pair.1, encodeNat pair.2))

noncomputable def pairComputableInPolyTime :
    TM2ComputableInPolyTime NatAddMachine.pairEncoding outputEncoding
      (fun pair => (pair.1 / pair.2, pair.1 % pair.2)) := by
  simpa only [Function.comp_id] using MachineComposition.comp pairInputComputableInPolyTime computableInPolyTime

theorem polynomialTime : PolynomialTime inputEncoding outputEncoding (fun pair => (pair.1 / pair.2, pair.1 % pair.2)) :=
  ⟨computableInPolyTime⟩

end ImpDichotomy.Complexity.NatDivisionMachine
