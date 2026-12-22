import ImpDichotomy.Complexity.MachinePolynomialMultiples
import ImpDichotomy.Complexity.RowSpanWitnessCorrectness

/-! # Actual grouping of bounded-multiple coefficients into multiplier polynomials

The flat order is polynomial-major, then monomial-column order. Inadmissible
candidate rows are zero rows, so their potentially free solver coefficients
must be explicitly zeroed before grouping. The same checked degree guard
performs that step here; all index multiplication and lookup is binary.
-/

namespace ImpDichotomy.Complexity.GroebnerCoefficientGroupMachine

open Turing Computability MachineComposition
open MonomialMatrixMachine SparseCoefficientMachine

abbrev Core := PolynomialData × (Catalogue × RowData)
def coreEncoding : FinEncoding Core := ProductMachine.encoding polynomialEncoding
  (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding)
def entryContextEncoding : FinEncoding (ℕ × Core) := ProductMachine.encoding finEncodingNatBool coreEncoding
def entryEncoding := ProductMachine.encoding wordEncoding (ProductMachine.encoding finEncodingNatBool entryContextEncoding)

def entry (d : ℕ) (pair : Word × (ℕ × (ℕ × Core))) : SparseQueryMachine.TermData :=
  let g:=pair.2.2.2.1
  let words:=pair.2.2.2.2.1
  let weights:=pair.2.2.2.2.2
  let coeff:=IndexedPolynomialMachine.lookupValue (pair.2.2.1+pair.2.1,weights)
  (if PolynomialMultiplesMachine.admissible d (g,(pair.1,words)) then coeff else .rawZero,pair.1)

noncomputable def entryComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime entryEncoding IndexedPolynomialMachine.termEncoding (entry d) := by
  let ei := ProductMachine.encoding finEncodingNatBool entryContextEncoding
  have hw := productFirstTotalComputableInPolyTime wordEncoding ei
  have hc := productSecondTotalComputableInPolyTime wordEncoding ei
  have hj := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool entryContextEncoding)
  have hd := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool entryContextEncoding)
  have hb := MachineComposition.comp hd (productFirstTotalComputableInPolyTime finEncodingNatBool coreEncoding)
  have hcore := MachineComposition.comp hd (productSecondTotalComputableInPolyTime finEncodingNatBool coreEncoding)
  have hg := MachineComposition.comp hcore (productFirstTotalComputableInPolyTime polynomialEncoding
    (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding))
  have htail := MachineComposition.comp hcore (productSecondTotalComputableInPolyTime polynomialEncoding
    (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding))
  have hwords := MachineComposition.comp htail (productFirstTotalComputableInPolyTime catalogueEncoding RationalRowMachine.encoding)
  have hweights := MachineComposition.comp htail (productSecondTotalComputableInPolyTime catalogueEncoding RationalRowMachine.encoding)
  have hindex := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hj)
    NatDivisionMachine.addComputableInPolyTime
  have hcoeff := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hindex hweights)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  have hguard := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hwords)) (PolynomialMultiplesMachine.admissibleComputableInPolyTime d)
  have hsafe := ConditionalMachine.branchComputableInPolyTime entryEncoding RawFractionMachine.encoding .separator hguard hcoeff
    (constantEncodedComputableInPolyTime entryEncoding RawFractionMachine.encoding RationalCoefficient.rawZero)
  simpa only [Function.comp_def,entry,ei] using fanoutComputableInPolyTime ProductMachine.Symbol.separator hsafe hw

def one (d : ℕ) (pair : PolynomialData × (ℕ × (Catalogue × RowData))) : PolynomialData :=
  IndexedContextMapMachine.mapFrom (entry d) (pair.2.1*pair.2.2.1.length,(pair.1,pair.2.2)) 0 pair.2.2.1

noncomputable def oneComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialEncoding
      (ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding))) polynomialEncoding (one d) := by
  let et := ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding
  let ec := ProductMachine.encoding finEncodingNatBool et
  have hg := productFirstTotalComputableInPolyTime polynomialEncoding ec
  have hc := productSecondTotalComputableInPolyTime polynomialEncoding ec
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool et)
  have ht := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool et)
  have hw := MachineComposition.comp ht (productFirstTotalComputableInPolyTime catalogueEncoding RationalRowMachine.encoding)
  have hn := MachineComposition.comp hw (ListLengthMachine.computableInPolyTime wordEncoding)
  have hbase := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hn)
    NatDivisionMachine.mulComputableInPolyTime
  have hcore := fanoutComputableInPolyTime ProductMachine.Symbol.separator hg ht
  have hctx := fanoutComputableInPolyTime ProductMachine.Symbol.separator hbase hcore
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hctx
  simpa only [Function.comp_def,one,ec,et] using MachineComposition.comp harg
    (IndexedContextMapMachine.computableInPolyTime wordEncoding IndexedPolynomialMachine.termEncoding entryContextEncoding
      (entry d) (entryComputableInPolyTime d))

def group (d : ℕ) (pair : List PolynomialData × (Catalogue × RowData)) : List PolynomialData :=
  IndexedContextMapMachine.mapFrom (one d) pair.2 0 pair.1

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialsEncoding
      (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding)) polynomialsEncoding (group d) :=
  IndexedContextMapMachine.computableInPolyTime polynomialEncoding polynomialEncoding
    (ProductMachine.encoding catalogueEncoding RationalRowMachine.encoding) (one d) (oneComputableInPolyTime d)

end ImpDichotomy.Complexity.GroebnerCoefficientGroupMachine
