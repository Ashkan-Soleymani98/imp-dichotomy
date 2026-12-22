import ImpDichotomy.Complexity.MachineMonomialCodes
import ImpDichotomy.Complexity.MachineIndexedPolynomial
import ImpDichotomy.Complexity.MachineSparseQuery
import ImpDichotomy.Algorithm.FiniteEvaluationBasis

/-! # Actual sparse polynomial output from a coefficient vector

The binomial monomial catalogue is generated from explicit declarations.
Indexed binary coefficient lookup attaches one coefficient to each word,
including zeros. The resulting sparse polynomial retains degree at most d.
-/

namespace ImpDichotomy.Complexity.CoefficientPolynomialMachine

open Turing Computability MachineComposition Algorithm LinearAlgebra

variable {n d : ℕ}

def entry (pair : List ℕ × (ℕ × List RationalCoefficient)) : SparseQueryMachine.TermData :=
  (IndexedPolynomialMachine.lookupValue pair.2, pair.1)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime
      (ProductMachine.encoding MonomialCodeMachine.wordEncoding
        (ProductMachine.encoding finEncodingNatBool RationalRowMachine.encoding))
      IndexedPolynomialMachine.termEncoding entry := by
  let ec := ProductMachine.encoding finEncodingNatBool RationalRowMachine.encoding
  have hw := productFirstTotalComputableInPolyTime MonomialCodeMachine.wordEncoding ec
  have hc := MachineComposition.comp (productSecondTotalComputableInPolyTime MonomialCodeMachine.wordEncoding ec)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hc hw

def terms (d : ℕ) (pair : List Unit × List RationalCoefficient) : List SparseQueryMachine.TermData :=
  IndexedContextMapMachine.mapFrom entry pair.2 0 (MonomialCodeMachine.codes d pair.1)

noncomputable def computableInPolyTime (d : ℕ) :
    TM2ComputableInPolyTime (ProductMachine.encoding UnitVectorMachine.columnsEncoding RationalRowMachine.encoding)
      SparseQueryMachine.termsEncoding (terms d) := by
  have hd := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding RationalRowMachine.encoding
  have hr := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding RationalRowMachine.encoding
  have hm := MachineComposition.comp hd (MonomialCodeMachine.computableInPolyTime d)
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hm hr)
    (IndexedContextMapMachine.computableInPolyTime MonomialCodeMachine.wordEncoding IndexedPolynomialMachine.termEncoding
      RationalRowMachine.encoding entry entryComputableInPolyTime)

theorem codes_ofFn (n d : ℕ) :
    MonomialCodeMachine.codes d (List.replicate n ()) = List.ofFn (fun i : Fin (finiteMonomials n d).length =>
      monomialData ((finiteMonomialIndex n d).symm i)) := by
  rw [MonomialCodeMachine.codes_replicate]
  change (finiteMonomials n d).map monomialData = List.ofFn (fun i : Fin (finiteMonomials n d).length =>
    monomialData ((finiteMonomials n d).get i))
  simpa only [List.get_eq_getElem] using (List.ofFn_getElem_eq_map (finiteMonomials n d) monomialData).symm

theorem terms_canonical (q : Row (finiteMonomials n d).length) :
    terms d (List.replicate n (), RationalRowMachine.canonicalRow q) =
      (coefficientQuery q).terms.map IndexedPolynomialMachine.prepareTerm := by
  rw [terms, codes_ofFn, RationalRowMachine.mapFrom_ofFn]
  simp only [coefficientQuery, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change (IndexedPolynomialMachine.lookupValue (0+i.val, RationalRowMachine.canonicalRow q),
      monomialData ((finiteMonomialIndex n d).symm i)) = _
  rw [Nat.zero_add, RationalRowMachine.lookup_canonicalRow]
  rfl

end ImpDichotomy.Complexity.CoefficientPolynomialMachine
