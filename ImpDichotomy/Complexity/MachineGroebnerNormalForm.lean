import ImpDichotomy.Complexity.MachinePolynomialMultiples

/-!
# Actual bounded-multiple matrix preparation for a supplied Gröbner truncation

Both loops range over the supplied sparse polynomial and monomial lists.
Repeated coefficients are normalized by the checked sparse coefficient
machine before degree admissibility is decided. The declaration list and
query are retained literally, including zero variables and empty catalogues.
This is the generic actual transformation; ideal/normal-form correctness is
proved separately for a genuine supplied Gröbner truncation.
-/

namespace ImpDichotomy.Complexity.GroebnerNormalFormMachine

open Turing Computability MachineComposition
open MonomialMatrixMachine SparseCoefficientMachine

abbrev Input := List Unit×(PolynomialData×(List PolynomialData×Catalogue))
abbrev Output := (List Unit×MatrixData)×PolynomialData

def encoding : FinEncoding Input := ProductMachine.encoding UnitVectorMachine.columnsEncoding
  (ProductMachine.encoding polynomialEncoding (ProductMachine.encoding polynomialsEncoding catalogueEncoding))

def outputEncoding : FinEncoding Output := ProductMachine.encoding
  (ProductMachine.encoding UnitVectorMachine.columnsEncoding RowReductionMachine.encoding) polynomialEncoding

def prepare (d : ℕ) (input : Input) : Output :=
  ((input.1,SparseCoefficientMachine.matrix (PolynomialMultiplesMachine.multiples d input.2.2,input.2.2.2)),input.2.1)

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding outputEncoding (prepare d) := by
  let eb := ProductMachine.encoding polynomialsEncoding catalogueEncoding
  let et := ProductMachine.encoding polynomialEncoding eb
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding et
  have ht := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding et
  have hq := MachineComposition.comp ht (productFirstTotalComputableInPolyTime polynomialEncoding eb)
  have hsource := MachineComposition.comp ht (productSecondTotalComputableInPolyTime polynomialEncoding eb)
  have hcatalogue := MachineComposition.comp hsource (productSecondTotalComputableInPolyTime polynomialsEncoding catalogueEncoding)
  have hmultiples := MachineComposition.comp hsource (PolynomialMultiplesMachine.computableInPolyTime d)
  have hmatrix := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hmultiples hcatalogue)
    SparseCoefficientMachine.matrixComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hd hmatrix) hq

@[simp] theorem prepare_declarations (d : ℕ) (input : Input) : (prepare d input).1.1=input.1 := rfl
@[simp] theorem prepare_query (d : ℕ) (input : Input) : (prepare d input).2=input.2.1 := rfl
@[simp] theorem prepare_matrix (d : ℕ) (input : Input) :
    (prepare d input).1.2=SparseCoefficientMachine.matrix
      (PolynomialMultiplesMachine.multiples d input.2.2,input.2.2.2) := rfl

noncomputable def outputSizePolynomial (d : ℕ) : Polynomial ℕ :=
  Polynomial.X+(computableInPolyTime d).time*Polynomial.C (MachineComposition.pushBound (computableInPolyTime d).tm)

theorem encoded_output_length_le (d : ℕ) (input : Input) :
    (outputEncoding.encode (prepare d input)).length ≤ (outputSizePolynomial d).eval (encoding.encode input).length := by
  have h := MachineComposition.outputsInTime_length (computableInPolyTime d).tm _ _ _ ((computableInPolyTime d).outputsFun input)
  simpa only [List.length_map,outputSizePolynomial,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
    Polynomial.eval_C] using h

end ImpDichotomy.Complexity.GroebnerNormalFormMachine
