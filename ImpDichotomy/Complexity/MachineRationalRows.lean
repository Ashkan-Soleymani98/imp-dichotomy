import ImpDichotomy.Complexity.MachineListMapIndexedContext
import ImpDichotomy.Complexity.MachineNormalizedField
import ImpDichotomy.Complexity.MachineIndexedPolynomial
import ImpDichotomy.LinearAlgebra.Elimination

/-! # Actual normalized rational row-operation machines

Rows are explicit delimited lists of signed binary fractions. Dynamic
coordinate lookup, indexed mapping and all scalar arithmetic are genuine
finite TM2 programs with polynomial execution proofs. Short basis lists use
a zero fallback, giving a total function on all encoded lists. On equal-width
row inputs the cancellation machine is exactly the existing `cancelPivot`.
-/

namespace ImpDichotomy.Complexity.RationalRowMachine

open Turing Computability MachineComposition

abbrev Coefficient := RationalCoefficient

def encoding : FinEncoding (List Coefficient) := FoldMachine.listEncoding RawFractionMachine.encoding

def scale (pair : List Coefficient × Coefficient) : List Coefficient :=
  pair.1.map (fun a => NormalizedFractionMachine.mul (a, pair.2))

def divide (pair : List Coefficient × Coefficient) : List Coefficient :=
  pair.1.map (fun a => NormalizedFractionMachine.div (a, pair.2))

noncomputable def scaleComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding encoding RawFractionMachine.encoding) encoding scale :=
  encodedListMapWithContextComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
    RawFractionMachine.encoding NormalizedFractionMachine.mul NormalizedFractionMachine.mulComputableInPolyTime

noncomputable def divideComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding encoding RawFractionMachine.encoding) encoding divide :=
  encodedListMapWithContextComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
    RawFractionMachine.encoding NormalizedFractionMachine.div NormalizedFractionMachine.divComputableInPolyTime

noncomputable def negComputableInPolyTime :
    TM2ComputableInPolyTime encoding encoding (List.map NormalizedFractionMachine.neg) :=
  encodedListMapComputableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
    NormalizedFractionMachine.neg NormalizedFractionMachine.negComputableInPolyTime

def cancelEntry (pair : Coefficient × (ℕ × (Coefficient × List Coefficient))) : Coefficient :=
  NormalizedFractionMachine.sub (pair.1, NormalizedFractionMachine.mul
    (pair.2.2.1, IndexedPolynomialMachine.lookupValue (pair.2.1, pair.2.2.2)))

def cancelEntryEncoding : FinEncoding (Coefficient × (ℕ × (Coefficient × List Coefficient))) :=
  ProductMachine.encoding RawFractionMachine.encoding
    (ProductMachine.encoding finEncodingNatBool (ProductMachine.encoding RawFractionMachine.encoding encoding))

noncomputable def cancelEntryComputableInPolyTime :
    TM2ComputableInPolyTime cancelEntryEncoding RawFractionMachine.encoding cancelEntry := by
  let ec := ProductMachine.encoding RawFractionMachine.encoding encoding
  let ei := ProductMachine.encoding finEncodingNatBool ec
  have ha := productFirstTotalComputableInPolyTime RawFractionMachine.encoding ei
  have hctx := productSecondTotalComputableInPolyTime RawFractionMachine.encoding ei
  have hi := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime finEncodingNatBool ec)
  have hdata := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime finEncodingNatBool ec)
  have hs := MachineComposition.comp hdata (productFirstTotalComputableInPolyTime RawFractionMachine.encoding encoding)
  have hb := MachineComposition.comp hdata (productSecondTotalComputableInPolyTime RawFractionMachine.encoding encoding)
  have hlookup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hb)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  have hmul := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hlookup)
    NormalizedFractionMachine.mulComputableInPolyTime
  simpa only [Function.comp_def, cancelEntry, cancelEntryEncoding, ei, ec] using
    MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hmul)
      NormalizedFractionMachine.subComputableInPolyTime

def cancel (pair : List Coefficient × (Coefficient × List Coefficient)) : List Coefficient :=
  IndexedContextMapMachine.mapFrom cancelEntry pair.2 0 pair.1

noncomputable def cancelComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding encoding (ProductMachine.encoding RawFractionMachine.encoding encoding))
      encoding cancel :=
  IndexedContextMapMachine.computableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
    (ProductMachine.encoding RawFractionMachine.encoding encoding) cancelEntry cancelEntryComputableInPolyTime

def cancelAt (pair : List Coefficient × (ℕ × List Coefficient)) : List Coefficient :=
  cancel (pair.1, (IndexedPolynomialMachine.lookupValue (pair.2.1, pair.1), pair.2.2))

noncomputable def cancelAtComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding encoding (ProductMachine.encoding finEncodingNatBool encoding))
      encoding cancelAt := by
  let ec := ProductMachine.encoding finEncodingNatBool encoding
  have hr := productFirstTotalComputableInPolyTime encoding ec
  have hctx := productSecondTotalComputableInPolyTime encoding ec
  have hi := MachineComposition.comp hctx (productFirstTotalComputableInPolyTime finEncodingNatBool encoding)
  have hb := MachineComposition.comp hctx (productSecondTotalComputableInPolyTime finEncodingNatBool encoding)
  have hs := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hr)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  have harg := fanoutComputableInPolyTime ProductMachine.Symbol.separator hr
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hb)
  simpa only [Function.comp_def, cancelAt, ec] using MachineComposition.comp harg cancelComputableInPolyTime

/-- Canonical scalar records representing a mathematical rational row. -/
def canonicalRow {n : ℕ} (r : LinearAlgebra.Row n) : List Coefficient :=
  List.ofFn (fun i => RationalCoefficient.ofRat (r i))

@[simp] theorem lookup_canonicalRow {n : ℕ} (r : LinearAlgebra.Row n) (i : Fin n) :
    IndexedPolynomialMachine.lookupValue (i.val, canonicalRow r) = RationalCoefficient.ofRat (r i) := by
  simp [IndexedPolynomialMachine.lookupValue, canonicalRow, i.isLt]

theorem mapFrom_ofFn {A B C : Type} (f : A × (ℕ × C) → B) (context : C)
    (start n : ℕ) (g : Fin n → A) :
    IndexedContextMapMachine.mapFrom f context start (List.ofFn g) =
      List.ofFn (fun i => f (g i, (start+i.val, context))) := by
  induction n generalizing start with
  | zero => simp only [List.ofFn_zero, IndexedContextMapMachine.mapFrom]
  | succ n ih =>
    rw [List.ofFn_succ, IndexedContextMapMachine.mapFrom, ih, List.ofFn_succ]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp only [Fin.val_succ, Nat.add_comm, Nat.add_left_comm]

theorem cancelAt_canonicalRow {n : ℕ} (b : LinearAlgebra.PivotRow n) (r : LinearAlgebra.Row n) :
    cancelAt (canonicalRow r, (b.pivot.val, canonicalRow b.row)) =
      canonicalRow (LinearAlgebra.cancelPivot b r) := by
  rw [cancelAt, lookup_canonicalRow]
  unfold cancel canonicalRow
  rw [mapFrom_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Nat.zero_add, cancelEntry]
  rw [show IndexedPolynomialMachine.lookupValue (i.val, List.ofFn (fun j => RationalCoefficient.ofRat (b.row j))) =
    RationalCoefficient.ofRat (b.row i) from lookup_canonicalRow b.row i]
  rw [NormalizedFractionMachine.sub_eq_ofRat]
  simp [RationalCoefficient.value_ofRat, LinearAlgebra.cancelPivot]

end ImpDichotomy.Complexity.RationalRowMachine
