import ImpDichotomy.Complexity.GroebnerCoefficientGroupCorrectness
import ImpDichotomy.Complexity.MachineGroebnerMembership

/-! # Actual binary Gröbner multiplier output

The bounded-multiple matrix is solved by the genuine augmented-kernel witness
machine. Its flat coefficient vector is grouped into one degree-safe sparse
multiplier for every supplied Gröbner polynomial.
-/

namespace ImpDichotomy.Complexity.GroebnerCertificateMachine

open Turing Computability MachineComposition
open MonomialMatrixMachine SparseCoefficientMachine

abbrev encoding := GroebnerMembershipMachine.encoding
def resultEncoding := ProductMachine.encoding finEncodingBoolBool polynomialsEncoding

def rowInput (d : ℕ) (pair : PolynomialData × (List PolynomialData × Catalogue)) :
    List Unit × (MatrixData × RowData) :=
  (pair.2.2.map (fun _ => ()),(SparseCoefficientMachine.matrix (PolynomialMultiplesMachine.multiples d pair.2,pair.2.2),
    SparseCoefficientMachine.row (pair.2.2,pair.1)))

noncomputable def rowInputComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding RowSpanWitnessMachine.encoding (rowInput d) := by
  let ec := ProductMachine.encoding polynomialsEncoding catalogueEncoding
  have hq := productFirstTotalComputableInPolyTime polynomialEncoding ec
  have hc := productSecondTotalComputableInPolyTime polynomialEncoding ec
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime polynomialsEncoding catalogueEncoding)
  have hm := MachineComposition.comp hc (PolynomialMultiplesMachine.computableInPolyTime d)
  have hrows := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hw)
    SparseCoefficientMachine.matrixComputableInPolyTime
  have hrow := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hq)
    SparseCoefficientMachine.rowComputableInPolyTime
  have hcols := MachineComposition.comp hw (encodedListMapComputableInPolyTime wordEncoding (singletonEncoding Unit)
    (fun _ : Word => ()) (constantEncodedComputableInPolyTime wordEncoding (singletonEncoding Unit) ()))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hcols
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hrows hrow)

def coefficients (d : ℕ) (pair : PolynomialData × (List PolynomialData × Catalogue)) : Bool × RowData :=
  RowSpanWitnessMachine.solve (rowInput d pair)

noncomputable def coefficientsComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding RowSpanWitnessMachine.resultEncoding (coefficients d) :=
  MachineComposition.comp (rowInputComputableInPolyTime d) RowSpanWitnessMachine.computableInPolyTime

def certificate (d : ℕ) (pair : PolynomialData × (List PolynomialData × Catalogue)) : Bool × List PolynomialData :=
  let sol:=coefficients d pair
  (sol.1,GroebnerCoefficientGroupMachine.group d (pair.2.1,(pair.2.2,sol.2)))

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime encoding resultEncoding (certificate d) := by
  let ec := ProductMachine.encoding polynomialsEncoding catalogueEncoding
  have hc := productSecondTotalComputableInPolyTime polynomialEncoding ec
  have hg := MachineComposition.comp hc (productFirstTotalComputableInPolyTime polynomialsEncoding catalogueEncoding)
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime polynomialsEncoding catalogueEncoding)
  have hs := coefficientsComputableInPolyTime d
  have hb := MachineComposition.comp hs (productFirstTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding)
  have hv := MachineComposition.comp hs (productSecondTotalComputableInPolyTime finEncodingBoolBool RationalRowMachine.encoding)
  have hgroup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hv)) (GroebnerCoefficientGroupMachine.computableInPolyTime d)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hgroup

end ImpDichotomy.Complexity.GroebnerCertificateMachine
