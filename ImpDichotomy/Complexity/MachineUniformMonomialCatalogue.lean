import ImpDichotomy.Complexity.MachineSizeGuardedIteration
import ImpDichotomy.Complexity.MachineMonomialCodes
import ImpDichotomy.Complexity.MachineContextFilter
import ImpDichotomy.Complexity.MachineListTake
import ImpDichotomy.Complexity.MachineMonomialMatrix
import ImpDichotomy.Algorithm.UniformMonomialEnumeration

/-! # A genuine output-sensitive bounded-monomial machine

The explicit budget is a unary word of length M. The numbers of variables
and the degree remain binary. Every round retains distinct monomials and
has an actual encoded-size guard. On the honest binomial budget the guard
never fires, as proved separately. No n^d tuple enumeration is used.
-/

namespace ImpDichotomy.Complexity.UniformMonomialCatalogueMachine

open Turing Computability MachineComposition
open MonomialMatrixMachine

abbrev Budget := List Unit
abbrev Context := Budget × (List ℕ × ℕ)
abbrev State := Context × Catalogue

def contextEncoding := ProductMachine.encoding UnitVectorMachine.columnsEncoding
  (ProductMachine.encoding wordEncoding finEncodingNatBool)
def stateEncoding := ProductMachine.encoding contextEncoding catalogueEncoding
def inputEncoding := ProductMachine.encoding UnitVectorMachine.columnsEncoding
  (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)

def extensions (pair : List ℕ × Catalogue) : Catalogue :=
  pair.1.flatMap (fun a => pair.2.map (fun w => (a::w).insertionSort (· ≤ ·)))

noncomputable def extensionsComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding wordEncoding catalogueEncoding)
      catalogueEncoding extensions := by
  have hm := encodedListMapWithContextComputableInPolyTime finEncodingNatBool catalogueEncoding catalogueEncoding
    FixedTupleMachine.extend (FixedTupleMachine.extendComputableInPolyTime finEncodingNatBool)
  have hf := MachineComposition.comp hm (ListFlattenMachine.computableInPolyTime wordEncoding)
  have hs := encodedListMapComputableInPolyTime wordEncoding wordEncoding
    (List.insertionSort (· ≤ ·)) NatSortMachine.computableInPolyTime
  have h := MachineComposition.comp hf hs
  simpa only [Function.comp_def,extensions,FixedTupleMachine.extend,List.flatMap_def,List.map_flatten,
    List.map_map,List.map_map] using h

noncomputable def degreeTestComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding wordEncoding finEncodingNatBool) finEncodingBoolBool
      (fun pair : Word × ℕ => decide (pair.1.length≤pair.2)) := by
  have hl := MachineComposition.comp (productFirstTotalComputableInPolyTime wordEncoding finEncodingNatBool)
    (ListLengthMachine.computableInPolyTime finEncodingNatBool)
  have hd := productSecondTotalComputableInPolyTime wordEncoding finEncodingNatBool
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl hd)
    TermValidationMachine.natLessEqualComputableInPolyTime

def next (state : State) : Catalogue :=
  Algorithm.UniformMonomialEnumeration.next state.1.2.1 state.1.2.2 state.2

noncomputable def nextComputableInPolyTime :
    TM2ComputableInPolyTime stateEncoding catalogueEncoding next := by
  have hc := productFirstTotalComputableInPolyTime contextEncoding catalogueEncoding
  have hw := productSecondTotalComputableInPolyTime contextEncoding catalogueEncoding
  have hctx := MachineComposition.comp hc (productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding
    (ProductMachine.encoding wordEncoding finEncodingNatBool))
  have ha := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime wordEncoding finEncodingNatBool)
  have hd := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime wordEncoding finEncodingNatBool)
  have he := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hw)
    extensionsComputableInPolyTime
  have happ := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hw he)
    (FoldMachine.appendComputableInPolyTime wordEncoding)
  have hfilter := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator happ hd)
    (ContextFilterMachine.computableInPolyTime wordEncoding finEncodingNatBool _ degreeTestComputableInPolyTime)
  have h := MachineComposition.comp hfilter
    (ListDedupMachine.computableInPolyTime wordEncoding NatListEqualityMachine.computableInPolyTime)
  simpa only [Function.comp_def,next,Algorithm.UniformMonomialEnumeration.next,extensions] using h

noncomputable def sizeBound : Polynomial ℕ := (Polynomial.X+1)^6
def step (pair : Unit × State) : State :=
  (pair.2.1,if (catalogueEncoding.encode (next pair.2)).length≤
    ((contextEncoding.encode pair.2.1).length+1)^6 then next pair.2 else [])

theorem step_eq : step=SizeGuardedIterationMachine.step contextEncoding catalogueEncoding sizeBound next [] := by
  funext pair
  simp only [step,SizeGuardedIterationMachine.step,sizeBound,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]

def setup (input : Budget × (ℕ × ℕ)) : Budget × State :=
  (input.1,((input.1,((UnitVectorMachine.indices input.1).take input.2.1,input.2.2)),[[]]))

noncomputable def setupComputableInPolyTime :
    TM2ComputableInPolyTime inputEncoding
      (FoldMachine.inputEncoding (singletonEncoding Unit) stateEncoding) setup := by
  have hb := productFirstTotalComputableInPolyTime UnitVectorMachine.columnsEncoding
    (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  have hnd := productSecondTotalComputableInPolyTime UnitVectorMachine.columnsEncoding
    (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)
  have hn := MachineComposition.comp hnd (productFirstTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hd := MachineComposition.comp hnd (productSecondTotalComputableInPolyTime finEncodingNatBool finEncodingNatBool)
  have hi := MachineComposition.comp hb UnitVectorMachine.indicesComputableInPolyTime
  have ha := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hn)
    (ListTakeMachine.computableInPolyTime finEncodingNatBool)
  have hc := fanoutComputableInPolyTime ProductMachine.Symbol.separator hb
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hd)
  have hs := fanoutComputableInPolyTime ProductMachine.Symbol.separator hc
    (constantEncodedComputableInPolyTime inputEncoding catalogueEncoding [[]])
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hb hs

def codes (input : Budget × (ℕ × ℕ)) : Catalogue :=
  (FoldMachine.fold step (setup input).1 (setup input).2).2

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime inputEncoding catalogueEncoding codes := by
  have hi := SizeGuardedIterationMachine.computableInPolyTime contextEncoding catalogueEncoding sizeBound next []
    nextComputableInPolyTime
  have h := MachineComposition.comp (MachineComposition.comp setupComputableInPolyTime hi)
    (productSecondTotalComputableInPolyTime contextEncoding catalogueEncoding)
  change TM2ComputableInPolyTime inputEncoding catalogueEncoding
    (fun input => (FoldMachine.fold step (setup input).1 (setup input).2).2)
  simpa only [Function.comp_def,step_eq,stateEncoding] using h

end ImpDichotomy.Complexity.UniformMonomialCatalogueMachine
