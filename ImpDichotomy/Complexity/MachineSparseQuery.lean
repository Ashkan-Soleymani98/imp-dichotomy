import ImpDichotomy.Complexity.MachineListIndexOf
import ImpDichotomy.Complexity.MachineLabeledPolynomial

/-! # Actual sparse-query evaluation at explicit indicator coordinates

A coordinate contains an explicit support-index list and its local assigned
rational labels. Two-way membership tests compare the support with a term's
factor set; first-index lookup supplies repeated factor values. Every loop is
an actual checked list machine. This module computes on supplied coordinates;
constructing the global degree-bounded coordinate list is a separate stage.
-/

namespace ImpDichotomy.Complexity.SparseQueryMachine

open Turing Computability MachineComposition

abbrev Coordinate := List ℕ × List RationalCoefficient
abbrev TermData := IndexedPolynomialMachine.IndexedTerm

def scopeEncoding : FinEncoding (List ℕ) := FoldMachine.listEncoding finEncodingNatBool
def termsEncoding : FinEncoding (List TermData) := FoldMachine.listEncoding IndexedPolynomialMachine.termEncoding

def coordinateEncoding : FinEncoding Coordinate := ProductMachine.encoding scopeEncoding RationalRowMachine.encoding

def factor (pair : ℕ × Coordinate) : RationalCoefficient :=
  let found := ListIndexOfMachine.indexOf (pair.2.1,pair.1)
  if found.1 then IndexedPolynomialMachine.lookupValue (found.2,pair.2.2) else .rawZero

noncomputable def factorComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding finEncodingNatBool coordinateEncoding) RawFractionMachine.encoding factor := by
  let ein := ProductMachine.encoding finEncodingNatBool coordinateEncoding
  have hi := productFirstTotalComputableInPolyTime finEncodingNatBool coordinateEncoding
  have hc := productSecondTotalComputableInPolyTime finEncodingNatBool coordinateEncoding
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime scopeEncoding RationalRowMachine.encoding)
  have hv := MachineComposition.comp hc (productSecondTotalComputableInPolyTime scopeEncoding RationalRowMachine.encoding)
  have hfind := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi)
    ListIndexOfMachine.natComputableInPolyTime
  have hflag := MachineComposition.comp hfind (productFirstTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hindex := MachineComposition.comp hfind (productSecondTotalComputableInPolyTime finEncodingBoolBool finEncodingNatBool)
  have hval := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hindex hv)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  have hzero := constantEncodedComputableInPolyTime ein RawFractionMachine.encoding RationalCoefficient.rawZero
  simpa only [Function.comp_def, factor, coordinateEncoding, ein] using
    ConditionalMachine.branchComputableInPolyTime ein RawFractionMachine.encoding .separator hflag hval hzero

def factors (pair : List ℕ × Coordinate) : List RationalCoefficient := pair.1.map (fun i => factor (i,pair.2))

noncomputable def factorsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding scopeEncoding coordinateEncoding) RationalRowMachine.encoding factors :=
  encodedListMapWithContextComputableInPolyTime finEncodingNatBool RawFractionMachine.encoding coordinateEncoding factor factorComputableInPolyTime

def termValue (pair : TermData × Coordinate) : RationalCoefficient :=
  if ListMembershipMachine.setEqual (pair.1.2,pair.2.1) then
    pair.1.1.rawMul (rawMonomialValue id (factors (pair.1.2,pair.2))) else .rawZero

noncomputable def termComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding IndexedPolynomialMachine.termEncoding coordinateEncoding)
      RawFractionMachine.encoding termValue := by
  let ein := ProductMachine.encoding IndexedPolynomialMachine.termEncoding coordinateEncoding
  have ht := productFirstTotalComputableInPolyTime IndexedPolynomialMachine.termEncoding coordinateEncoding
  have hc := productSecondTotalComputableInPolyTime IndexedPolynomialMachine.termEncoding coordinateEncoding
  have hcoeff := MachineComposition.comp ht (productFirstTotalComputableInPolyTime RawFractionMachine.encoding scopeEncoding)
  have hfactors := MachineComposition.comp ht (productSecondTotalComputableInPolyTime RawFractionMachine.encoding scopeEncoding)
  have hscope := MachineComposition.comp hc (productFirstTotalComputableInPolyTime scopeEncoding RationalRowMachine.encoding)
  have htest := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfactors hscope)
    ListMembershipMachine.natSetEqualComputableInPolyTime
  have hvalues := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hfactors hc) factorsComputableInPolyTime
  have hprod := MachineComposition.comp hvalues AssignedPolynomialMachine.productComputableInPolyTime
  have hvalue := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcoeff hprod)
    RawFractionMachine.rawMulComputableInPolyTime
  have hzero := constantEncodedComputableInPolyTime ein RawFractionMachine.encoding RationalCoefficient.rawZero
  simpa only [Function.comp_def, termValue, ein] using
    ConditionalMachine.branchComputableInPolyTime ein RawFractionMachine.encoding .separator htest hvalue hzero

def entry (pair : List TermData × Coordinate) : RationalCoefficient :=
  NormalizedFractionMachine.normalize (AssignedPolynomialMachine.sumValues (pair.1.map (fun t => termValue (t,pair.2))))

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding termsEncoding coordinateEncoding) RawFractionMachine.encoding entry := by
  have hm := encodedListMapWithContextComputableInPolyTime IndexedPolynomialMachine.termEncoding RawFractionMachine.encoding
    coordinateEncoding termValue termComputableInPolyTime
  have hs := MachineComposition.comp hm AssignedPolynomialMachine.sumComputableInPolyTime
  simpa only [Function.comp_def, entry, termsEncoding] using MachineComposition.comp hs NormalizedFractionMachine.computableInPolyTime

def rowEncoding : FinEncoding (List Coordinate × List TermData) :=
  ProductMachine.encoding (FoldMachine.listEncoding coordinateEncoding) termsEncoding

def queryRow (pair : List Coordinate × List TermData) : List RationalCoefficient :=
  pair.1.map (fun c => entry (pair.2,c))

noncomputable def computableInPolyTime : TM2ComputableInPolyTime rowEncoding RationalRowMachine.encoding queryRow := by
  have he := MachineComposition.comp (productSwapComputableInPolyTime coordinateEncoding termsEncoding) entryComputableInPolyTime
  exact encodedListMapWithContextComputableInPolyTime coordinateEncoding RawFractionMachine.encoding termsEncoding
    (fun pair : Coordinate × List TermData => entry (pair.2,pair.1)) he

theorem factor_get (scope : List ℕ) (hscope : scope.Nodup) (values : List RationalCoefficient)
    (i : Fin scope.length) (a : RationalCoefficient) (hvalue : values[i.val]? = some a) :
    factor (scope.get i,(scope,values)) = a := by
  rw [factor, ListIndexOfMachine.indexOf_get scope hscope i]
  simp only [↓reduceIte, IndexedPolynomialMachine.lookupValue, hvalue, Option.getD_some]

@[simp] theorem termValue_of_different_support (term : TermData) (coordinate : Coordinate)
    (h : term.2.toFinset ≠ coordinate.1.toFinset) : termValue (term,coordinate) = .rawZero := by
  rw [termValue]
  have hf : ListMembershipMachine.setEqual (term.2,coordinate.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    exact h ((ListMembershipMachine.setEqual_eq_true _ _).mp ht)
  rw [hf]
  rfl

theorem entry_eq_ofRat (terms : List TermData) (coordinate : Coordinate) :
    entry (terms,coordinate) = RationalCoefficient.ofRat ((terms.map (fun t => (termValue (t,coordinate)).value)).sum) := by
  unfold entry NormalizedFractionMachine.normalize
  rw [MatrixVectorMachine.value_sumValues, List.map_map]
  rfl

end ImpDichotomy.Complexity.SparseQueryMachine
