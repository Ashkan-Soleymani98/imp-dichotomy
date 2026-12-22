import ImpDichotomy.Complexity.MachineKernelProjection

/-! # Actual explicit-coordinate unit-vector enumeration

The dimension is a separator-delimited list of unit declarations. Binary
indices live on stacks and never determine a value-sized loop. Out-of-range
unit indices produce the zero vector. Empty declarations produce no vectors.
-/

namespace ImpDichotomy.Complexity.UnitVectorMachine

open Turing Computability MachineComposition
open LinearAlgebra

def columnsEncoding : FinEncoding (List Unit) := RowReductionMachine.columnsEncoding

def entry (pair : Unit × (ℕ × ℕ)) : RationalCoefficient :=
  if pair.2.1 = pair.2.2 then .rawOne else .rawZero

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding (singletonEncoding Unit)
      (ProductMachine.encoding finEncodingNatBool finEncodingNatBool)) RawFractionMachine.encoding entry := by
  let en := ProductMachine.encoding finEncodingNatBool finEncodingNatBool
  let ein := ProductMachine.encoding (singletonEncoding Unit) en
  have htest := MachineComposition.comp (productSecondTotalComputableInPolyTime (singletonEncoding Unit) en)
    natEqualityComputableInPolyTime
  have hone := constantEncodedComputableInPolyTime ein RawFractionMachine.encoding RationalCoefficient.rawOne
  have hzero := constantEncodedComputableInPolyTime ein RawFractionMachine.encoding RationalCoefficient.rawZero
  simpa only [Function.comp_def, entry, ein, en, decide_eq_true_eq] using
    ConditionalMachine.branchComputableInPolyTime ein RawFractionMachine.encoding .separator htest hone hzero

def unit (pair : List Unit × ℕ) : List RationalCoefficient :=
  IndexedContextMapMachine.mapFrom entry pair.2 0 pair.1

noncomputable def computableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding columnsEncoding finEncodingNatBool) RationalRowMachine.encoding unit :=
  IndexedContextMapMachine.computableInPolyTime (singletonEncoding Unit) RawFractionMachine.encoding finEncodingNatBool
    entry entryComputableInPolyTime

def indexEntry (pair : Unit × (ℕ × Unit)) : ℕ := pair.2.1

def indices (cols : List Unit) : List ℕ := IndexedContextMapMachine.mapFrom indexEntry () 0 cols

noncomputable def indicesComputableInPolyTime :
    TM2ComputableInPolyTime columnsEncoding (FoldMachine.listEncoding finEncodingNatBool) indices := by
  let eu := singletonEncoding Unit
  let ec := ProductMachine.encoding finEncodingNatBool eu
  have hi := MachineComposition.comp (productSecondTotalComputableInPolyTime eu ec)
    (productFirstTotalComputableInPolyTime finEncodingNatBool eu)
  have hm := IndexedContextMapMachine.computableInPolyTime eu finEncodingNatBool eu indexEntry hi
  have hs := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator (idComputableInPolyTime columnsEncoding)
    (constantEncodedComputableInPolyTime columnsEncoding eu ())
  simpa only [Function.comp_def, indices] using MachineComposition.comp hs hm

def units (cols : List Unit) : List (List RationalCoefficient) := (indices cols).map (fun i => unit (cols,i))

noncomputable def unitsComputableInPolyTime :
    TM2ComputableInPolyTime columnsEncoding RowReductionMachine.encoding units := by
  have hi := indicesComputableInPolyTime
  have hc := idComputableInPolyTime columnsEncoding
  have hpair := fanoutComputableInPolyTime FoldMachine.ListSymbol.separator hi hc
  have hunit := MachineComposition.comp (productSwapComputableInPolyTime finEncodingNatBool columnsEncoding)
    computableInPolyTime
  have hm := encodedListMapWithContextComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding columnsEncoding
    (fun pair : ℕ × List Unit => unit (pair.2,pair.1)) hunit
  simpa only [Function.comp_def, units] using MachineComposition.comp hpair hm

theorem unit_canonical {n : ℕ} (p : Fin n) :
    unit (List.replicate n (),p.val) = RationalRowMachine.canonicalRow (Pi.single p 1 : Row n) := by
  rw [unit, ← List.ofFn_const n (), RationalRowMachine.mapFrom_ofFn]
  unfold RationalRowMachine.canonicalRow
  apply congrArg List.ofFn
  funext i
  by_cases hi : i = p
  · subst i
    simp [entry, RationalCoefficient.rawOne, RationalCoefficient.ofRat]
  · have hv : i.val ≠ p.val := fun h => hi (Fin.ext h)
    simp [entry, hi, hv, RationalCoefficient.rawZero, RationalCoefficient.ofRat]

theorem indices_replicate (n : ℕ) : indices (List.replicate n ()) = (List.finRange n).map Fin.val := by
  rw [indices, ← List.ofFn_const n (), RationalRowMachine.mapFrom_ofFn]
  simp only [indexEntry, Nat.zero_add, List.ofFn_eq_map]

theorem units_canonical (n : ℕ) : units (List.replicate n ()) =
    (List.finRange n).map (fun i => RationalRowMachine.canonicalRow (Pi.single i 1 : Row n)) := by
  rw [units, indices_replicate, List.map_map]
  apply List.map_congr_left
  intro i _
  exact unit_canonical i

end ImpDichotomy.Complexity.UnitVectorMachine
