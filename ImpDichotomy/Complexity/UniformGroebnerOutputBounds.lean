import ImpDichotomy.Complexity.MachineUniformGroebner

/-! # Literal output-bit bound for the uniform conversion in Lemma 7.1

Both `n` and `d` are inputs. The measure includes the complete encoded
source and `choose (n+d) d`; in particular it includes the coefficient bit
lengths. A genuine finite TM2 program can push only a fixed number of
symbols per step, so the checked execution bound also bounds the complete
encoded output, not merely its number of polynomial rows.
-/

namespace ImpDichotomy.Complexity.UniformGroebnerMachine

open Turing Computability MachineComposition

noncomputable def outputSizePolynomial : Polynomial ℕ :=
  Polynomial.X+Polynomial.C (pushBound computableWithin.tm)*timePolynomial

theorem output_encoded_length_le (input : (ℕ × ℕ) × List SparseCoefficientMachine.PolynomialData) :
    (SparseCoefficientMachine.polynomialsEncoding.encode (convert input)).length ≤
      outputSizePolynomial.eval (measure input) := by
  have h := outputsInTime_length computableWithin.tm _ _ _ (computableWithin.outputsFun input)
  simp only [List.length_map] at h
  have hin : (encoding.encode input).length ≤ measure input := by
    unfold measure
    omega
  simp only [outputSizePolynomial,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C]
  nlinarith

end ImpDichotomy.Complexity.UniformGroebnerMachine
