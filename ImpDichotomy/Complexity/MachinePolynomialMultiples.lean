import ImpDichotomy.Complexity.MachineSparseCoefficients
import ImpDichotomy.Complexity.MachineGroebnerFilter

/-! # Actual degree-admissible monomial multiples of sparse polynomials

The degree guard first extracts and normalizes genuine coefficients, so
cancelling duplicate terms cannot hide the polynomial's actual degree.
Both loops range over explicit polynomial and monomial lists.
-/

namespace ImpDichotomy.Complexity.PolynomialMultiplesMachine

open Turing Computability MachineComposition
open MonomialMatrixMachine SparseCoefficientMachine

def termCheck (d : ℕ) (pair : SparseQueryMachine.TermData × Word) : Bool :=
  if pair.1.1.numerator≠0 then decide (pair.1.2.length+pair.2.length≤d) else true

noncomputable def termCheckComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding IndexedPolynomialMachine.termEncoding wordEncoding) finEncodingBoolBool (termCheck d) := by
  let ein := ProductMachine.encoding IndexedPolynomialMachine.termEncoding wordEncoding
  have ht := productFirstTotalComputableInPolyTime IndexedPolynomialMachine.termEncoding wordEncoding
  have ha := productSecondTotalComputableInPolyTime IndexedPolynomialMachine.termEncoding wordEncoding
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime RawFractionMachine.encoding wordEncoding)
  have hf := MachineComposition.comp ht (productSecondTotalComputableInPolyTime RawFractionMachine.encoding wordEncoding)
  have hnonzero := MachineComposition.comp hc RawFractionZeroMachine.computableInPolyTime
  have hfl := MachineComposition.comp hf (ListLengthMachine.computableInPolyTime Computability.finEncodingNatBool)
  have hal := MachineComposition.comp ha (ListLengthMachine.computableInPolyTime Computability.finEncodingNatBool)
  have hsum := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfl hal)
    NatDivisionMachine.addComputableInPolyTime
  have hle := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hsum
    (constantEncodedComputableInPolyTime ein Computability.finEncodingNatBool d)) TermValidationMachine.natLessEqualComputableInPolyTime
  simpa only [Function.comp_def,termCheck,decide_eq_true_eq,ein] using ConditionalMachine.branchComputableInPolyTime
    ein Computability.finEncodingBoolBool .separator hnonzero hle
    (constantEncodedComputableInPolyTime ein Computability.finEncodingBoolBool true)

def canonicalTerms (pair : Catalogue × PolynomialData) : PolynomialData :=
  polynomial (pair.1,SparseCoefficientMachine.row pair)

noncomputable def canonicalTermsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding catalogueEncoding polynomialEncoding) polynomialEncoding canonicalTerms := by
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productFirstTotalComputableInPolyTime catalogueEncoding polynomialEncoding) SparseCoefficientMachine.rowComputableInPolyTime)
    MonomialMatrixMachine.polynomialComputableInPolyTime

def admissible (d : ℕ) (pair : PolynomialData × (Word × Catalogue)) : Bool :=
  (canonicalTerms (pair.2.2,pair.1)).all (fun t => termCheck d (t,pair.2.1))

noncomputable def admissibleComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialEncoding (ProductMachine.encoding wordEncoding catalogueEncoding))
      Computability.finEncodingBoolBool (admissible d) := by
  let ec := ProductMachine.encoding wordEncoding catalogueEncoding
  have hg := productFirstTotalComputableInPolyTime polynomialEncoding ec
  have hc := productSecondTotalComputableInPolyTime polynomialEncoding ec
  have ha := MachineComposition.comp hc (productFirstTotalComputableInPolyTime wordEncoding catalogueEncoding)
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime wordEncoding catalogueEncoding)
  have ht := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw hg) canonicalTermsComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ht ha)
    (ContextBooleanScanMachine.allComputableInPolyTime IndexedPolynomialMachine.termEncoding wordEncoding
      (termCheck d) (termCheckComputableInPolyTime d))

def multiplyTerm (pair : SparseQueryMachine.TermData × Word) : SparseQueryMachine.TermData :=
  (pair.1.1,pair.2++pair.1.2)

noncomputable def multiplyTermComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding IndexedPolynomialMachine.termEncoding wordEncoding)
      IndexedPolynomialMachine.termEncoding multiplyTerm := by
  have ht := productFirstTotalComputableInPolyTime IndexedPolynomialMachine.termEncoding wordEncoding
  have ha := productSecondTotalComputableInPolyTime IndexedPolynomialMachine.termEncoding wordEncoding
  have hc := MachineComposition.comp ht (productFirstTotalComputableInPolyTime RawFractionMachine.encoding wordEncoding)
  have hf := MachineComposition.comp ht (productSecondTotalComputableInPolyTime RawFractionMachine.encoding wordEncoding)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hf)
    (FoldMachine.appendComputableInPolyTime Computability.finEncodingNatBool)
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hm

def multiply (pair : PolynomialData × Word) : PolynomialData := pair.1.map (fun t => multiplyTerm (t,pair.2))

noncomputable def multiplyComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialEncoding wordEncoding) polynomialEncoding multiply :=
  encodedListMapWithContextComputableInPolyTime IndexedPolynomialMachine.termEncoding IndexedPolynomialMachine.termEncoding
    wordEncoding multiplyTerm multiplyTermComputableInPolyTime

def multiple (d : ℕ) (pair : PolynomialData × (Word × Catalogue)) : PolynomialData :=
  if admissible d pair then multiply (pair.1,pair.2.1) else []

noncomputable def multipleComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialEncoding (ProductMachine.encoding wordEncoding catalogueEncoding))
      polynomialEncoding (multiple d) := by
  let ec := ProductMachine.encoding wordEncoding catalogueEncoding
  let ein := ProductMachine.encoding polynomialEncoding ec
  have hg := productFirstTotalComputableInPolyTime polynomialEncoding ec
  have ha := MachineComposition.comp (productSecondTotalComputableInPolyTime polynomialEncoding ec)
    (productFirstTotalComputableInPolyTime wordEncoding catalogueEncoding)
  have hm := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg ha) multiplyComputableInPolyTime
  exact ConditionalMachine.branchComputableInPolyTime ein polynomialEncoding .separator
    (admissibleComputableInPolyTime d) hm (constantEncodedComputableInPolyTime ein polynomialEncoding [])

def onePolynomialEntry (d : ℕ) (pair : Word × (PolynomialData × Catalogue)) : PolynomialData :=
  multiple d (pair.2.1,(pair.1,pair.2.2))

noncomputable def onePolynomialEntryComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding wordEncoding (ProductMachine.encoding polynomialEncoding catalogueEncoding))
      polynomialEncoding (onePolynomialEntry d) := by
  let ec := ProductMachine.encoding polynomialEncoding catalogueEncoding
  have ha := productFirstTotalComputableInPolyTime wordEncoding ec
  have hc := productSecondTotalComputableInPolyTime wordEncoding ec
  have hg := MachineComposition.comp hc (productFirstTotalComputableInPolyTime polynomialEncoding catalogueEncoding)
  have hw := MachineComposition.comp hc (productSecondTotalComputableInPolyTime polynomialEncoding catalogueEncoding)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hg
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hw)) (multipleComputableInPolyTime d)

def onePolynomial (d : ℕ) (pair : PolynomialData × Catalogue) : List PolynomialData :=
  pair.2.map (fun a => multiple d (pair.1,(a,pair.2)))

noncomputable def onePolynomialComputableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialEncoding catalogueEncoding) polynomialsEncoding (onePolynomial d) := by
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator
    (productSecondTotalComputableInPolyTime polynomialEncoding catalogueEncoding)
    (idComputableInPolyTime (ProductMachine.encoding polynomialEncoding catalogueEncoding))
  exact MachineComposition.comp hs (encodedListMapWithContextComputableInPolyTime wordEncoding polynomialEncoding
    (ProductMachine.encoding polynomialEncoding catalogueEncoding) (onePolynomialEntry d) (onePolynomialEntryComputableInPolyTime d))

def multiples (d : ℕ) (pair : List PolynomialData × Catalogue) : List PolynomialData :=
  pair.1.flatMap (fun g => onePolynomial d (g,pair.2))

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding polynomialsEncoding catalogueEncoding) polynomialsEncoding (multiples d) := by
  have hm := encodedListMapWithContextComputableInPolyTime polynomialEncoding polynomialsEncoding catalogueEncoding
    (onePolynomial d) (onePolynomialComputableInPolyTime d)
  simpa only [Function.comp_def,multiples,List.flatMap_def] using
    MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime polynomialEncoding)

end ImpDichotomy.Complexity.PolynomialMultiplesMachine
