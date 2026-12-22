import ImpDichotomy.Complexity.MachineCertificateListEncoding
import ImpDichotomy.Complexity.MachineListLength
import ImpDichotomy.Complexity.MachineTermValidation

/-!
# Computing fixed polynomial certificate bounds

All input-dependent natural numbers remain binary stack words. Evaluation of
a fixed natural-coefficient polynomial uses the checked addition and
multiplication machines. The raw-bit length counter first inserts the actual
list delimiters; it does not treat the whole input as finite control.
-/

namespace ImpDichotomy.Complexity

open Turing Computability MachineComposition

namespace PolynomialBoundMachine

noncomputable def bitLengthComputableInPolyTime :
    TM2ComputableInPolyTime bitsEncoding finEncodingNatBool List.length := by
  have hc := CertificateListMachine.computableInPolyTime (D := Bool)
  have hl := ListLengthMachine.computableInPolyTime (singletonEncoding Bool)
  exact MachineComposition.comp hc hl

noncomputable def addComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
      finEncodingNatBool (fun p : ℕ × ℕ => p.1 + p.2) :=
  MachineComposition.comp RawFractionMachine.natPairAdapter natAdditionComputableInPolyTime

noncomputable def powerComputableInPolyTime (k : ℕ) :
    TM2ComputableInPolyTime finEncodingNatBool finEncodingNatBool (fun n : ℕ => n ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero] using
      constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool 1
  | succ k ih =>
    have h := RawFractionMachine.natMulFunctions false ih (idComputableInPolyTime finEncodingNatBool)
    simpa only [pow_succ] using h

theorem polynomialTime_eval (p : Polynomial ℕ) :
    PolynomialTime finEncodingNatBool finEncodingNatBool p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨hp⟩ := hp
    obtain ⟨hq⟩ := hq
    have h := MachineComposition.comp
      (fanoutComputableInPolyTime false hp hq)
      addComputableInPolyTime
    exact ⟨by simpa only [Polynomial.eval_add, Function.comp_def] using h⟩
  | monomial k a =>
    have ha := constantEncodedComputableInPolyTime finEncodingNatBool finEncodingNatBool a
    have h := RawFractionMachine.natMulFunctions false ha (powerComputableInPolyTime k)
    exact ⟨by simpa only [Polynomial.eval_monomial] using h⟩

noncomputable def evalComputableInPolyTime (p : Polynomial ℕ) :
    TM2ComputableInPolyTime finEncodingNatBool finEncodingNatBool p.eval :=
  Classical.choice (polynomialTime_eval p)

/-- This guard uses the original bound, even when the enclosing verifier
admits a larger certificate bound after a many-one reduction. -/
def certificateWithin (p : Polynomial ℕ) (pair : Bits × Bits) : Bool :=
  decide (pair.2.length ≤ p.eval pair.1.length)

noncomputable def certificateWithinComputableInPolyTime (p : Polynomial ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding bitsEncoding bitsEncoding)
      finEncodingBoolBool (certificateWithin p) := by
  have hx := productFirstTotalComputableInPolyTime bitsEncoding bitsEncoding
  have hy := productSecondTotalComputableInPolyTime bitsEncoding bitsEncoding
  have hn := MachineComposition.comp hx bitLengthComputableInPolyTime
  have hb := MachineComposition.comp hn (evalComputableInPolyTime p)
  have hl := MachineComposition.comp hy bitLengthComputableInPolyTime
  have h := MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hb)
    TermValidationMachine.natLessEqualComputableInPolyTime
  simpa only [Function.comp_def, certificateWithin] using h

@[simp] theorem certificateWithin_eq_true (p : Polynomial ℕ) (pair : Bits × Bits) :
    certificateWithin p pair = true ↔ pair.2.length ≤ p.eval pair.1.length := by
  simp only [certificateWithin, decide_eq_true_eq]

end PolynomialBoundMachine

end ImpDichotomy.Complexity
