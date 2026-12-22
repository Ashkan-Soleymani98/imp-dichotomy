import ImpDichotomy.Complexity.MachineIndicatorCoordinates

/-! # Actual scope-and-assignment codes for matrix columns

Each local assignment list receives its binary position by the checked
indexed-map compiler. The resulting column carries its sorted scope and
local positional code. Global order is unchanged, so a component-row entry
can use actual list equality and binary-index lookup directly.
-/

namespace ImpDichotomy.Complexity.IndicatorColumnMachine

open Turing Computability MachineComposition Algorithm Reconstruction

variable {D : Type} [Fintype D] {k n d : ℕ}

abbrev Column := List ℕ × ℕ
abbrev scopeEncoding := FiniteSupportMachine.encoding

def columnEncoding : FinEncoding Column := ProductMachine.encoding scopeEncoding finEncodingNatBool

def outputEncoding : FinEncoding (List Column) := FoldMachine.listEncoding columnEncoding

def entry (pair : SparseQueryMachine.DomainCoordinate D × (ℕ × Unit)) : Column := (pair.1.1,pair.2.1)

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (SparseQueryMachine.domainCoordinateEncoding (D := D))
      (ProductMachine.encoding finEncodingNatBool (singletonEncoding Unit))) columnEncoding entry := by
  let ec := SparseQueryMachine.domainCoordinateEncoding (D := D)
  let et := ProductMachine.encoding finEncodingNatBool (singletonEncoding Unit)
  have hc := productFirstTotalComputableInPolyTime ec et
  have hs := MachineComposition.comp hc (productFirstTotalComputableInPolyTime scopeEncoding
    (LabeledPolynomialMachine.valuesEncoding (D := D)))
  have hi := MachineComposition.comp (productSecondTotalComputableInPolyTime ec et)
    (productFirstTotalComputableInPolyTime finEncodingNatBool (singletonEncoding Unit))
  simpa only [Function.comp_def,entry,ec,et,columnEncoding] using
    fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hi

def localColumns (domain : D ≃ Fin k) (d : ℕ) (scope : List ℕ) : List Column :=
  IndexedContextMapMachine.mapFrom entry () 0 (IndicatorCoordinateMachine.coordinatesForScope domain d scope)

noncomputable def localComputableInPolyTime (domain : D ≃ Fin k) (d : ℕ) :
    TM2ComputableInPolyTime scopeEncoding outputEncoding (localColumns domain d) := by
  have hm := IndexedContextMapMachine.computableInPolyTime (SparseQueryMachine.domainCoordinateEncoding (D := D))
    columnEncoding (singletonEncoding Unit) entry entryComputableInPolyTime
  have hc := IndicatorCoordinateMachine.coordinatesForScopeComputableInPolyTime domain d
  have hu := constantEncodedComputableInPolyTime scopeEncoding (singletonEncoding Unit) ()
  simpa only [Function.comp_def,localColumns] using MachineComposition.comp
    (fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hc hu) hm

def columns (domain : D ≃ Fin k) (d : ℕ) (declarations : List Unit) : List Column :=
  (FiniteSupportMachine.fromDeclarations d declarations).flatMap (localColumns domain d)

noncomputable def computableInPolyTime (domain : D ≃ Fin k) (d : ℕ) :
    TM2ComputableInPolyTime UnitVectorMachine.columnsEncoding outputEncoding (columns domain d) := by
  simpa only [Function.comp_def,columns] using MachineComposition.comp
    (FiniteSupportMachine.fromDeclarationsComputableInPolyTime d)
    (ListFlattenMachine.flatMapComputableInPolyTime scopeEncoding columnEncoding
      (localColumns domain d) (localComputableInPolyTime domain d))

omit [Fintype D] in
theorem localColumns_exact (domain : D ≃ Fin k) (S : SmallSupport (Fin n) d) :
    localColumns domain d (SparseQueryMachine.supportData S.val) =
      List.ofFn (fun i : Fin (k^S.val.card) => (SparseQueryMachine.supportData S.val,i.val)) := by
  unfold localColumns
  rw [IndicatorCoordinateMachine.coordinatesForScope_exact,List.map_ofFn,RationalRowMachine.mapFrom_ofFn]
  simp only [entry,Nat.zero_add,SparseQueryMachine.domainCoordinateData,Function.comp_def]

omit [Fintype D] in
theorem columns_replicate (domain : D ≃ Fin k) (n d : ℕ) :
    columns domain d (List.replicate n ()) =
      (finiteIndicatorCoordinates (n := n) domain d).map (fun c =>
        (SparseQueryMachine.supportData c.1.val,(finiteAssignmentIndex domain c.1.val c.2).val)) := by
  letI := indexedDomainDecidableEq domain
  rw [columns,FiniteSupportMachine.fromDeclarations_replicate,List.flatMap_map]
  unfold finiteIndicatorCoordinates
  rw [List.dedup_eq_self.mpr (IndicatorCoordinateMachine.indicatorCoordinateCandidates_nodup domain d)]
  unfold indicatorCoordinateCandidates
  rw [List.map_flatMap]
  congr 1
  funext S
  rw [localColumns_exact,List.map_ofFn]
  simp only [Function.comp_def,Equiv.apply_symm_apply]

end ImpDichotomy.Complexity.IndicatorColumnMachine
