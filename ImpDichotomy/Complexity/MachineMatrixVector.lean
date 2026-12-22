import ImpDichotomy.Complexity.MachineKernelTest

/-! # Actual normalized rational dot products and matrix-vector products

Binary dynamic lookup and indexed list mapping form each coordinate product.
The checked raw-add fold is normalized once at the end, with its genuine bit
bound supplied by the existing arithmetic certificate. No rational operation
or array access is a unit-cost machine instruction.
-/

namespace ImpDichotomy.Complexity.MatrixVectorMachine

open Turing Computability MachineComposition
open LinearAlgebra

abbrev Coefficient := RationalCoefficient
abbrev RowData := List Coefficient

def rowEncoding : FinEncoding RowData := RationalRowMachine.encoding
def pairEncoding : FinEncoding (RowData × RowData) := ProductMachine.encoding rowEncoding rowEncoding

def productEntry (pair : Coefficient × (ℕ × RowData)) : Coefficient :=
  NormalizedFractionMachine.mul (pair.1, IndexedPolynomialMachine.lookupValue (pair.2.1,pair.2.2))

noncomputable def productEntryComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RawFractionMachine.encoding
      (ProductMachine.encoding finEncodingNatBool rowEncoding)) RawFractionMachine.encoding productEntry := by
  let ec := ProductMachine.encoding finEncodingNatBool rowEncoding
  have ha := productFirstTotalComputableInPolyTime RawFractionMachine.encoding ec
  have hc := productSecondTotalComputableInPolyTime RawFractionMachine.encoding ec
  have hb := MachineComposition.comp hc IndexedPolynomialMachine.lookupComputableInPolyTime
  simpa only [Function.comp_def, productEntry, ec] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator ha hb) NormalizedFractionMachine.mulComputableInPolyTime

def products (pair : RowData × RowData) : RowData :=
  IndexedContextMapMachine.mapFrom productEntry pair.2 0 pair.1

noncomputable def productsComputableInPolyTime :
    TM2ComputableInPolyTime pairEncoding rowEncoding products :=
  IndexedContextMapMachine.computableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding rowEncoding
    productEntry productEntryComputableInPolyTime

def dot (pair : RowData × RowData) : Coefficient :=
  NormalizedFractionMachine.normalize (AssignedPolynomialMachine.sumValues (products pair))

noncomputable def dotComputableInPolyTime :
    TM2ComputableInPolyTime pairEncoding RawFractionMachine.encoding dot :=
  MachineComposition.comp (MachineComposition.comp productsComputableInPolyTime AssignedPolynomialMachine.sumComputableInPolyTime)
    NormalizedFractionMachine.computableInPolyTime

private theorem value_rawAdd_fold (values : List Coefficient) (initial : Coefficient) :
    (FoldMachine.fold (fun pair : Coefficient × Coefficient => pair.1.rawAdd pair.2) values initial).value =
      (values.map RationalCoefficient.value).sum + initial.value := by
  induction values generalizing initial with
  | nil => simp only [FoldMachine.fold_nil, List.map_nil, List.sum_nil, zero_add]
  | cons a values ih =>
    rw [FoldMachine.fold_cons, ih, List.map_cons, List.sum_cons, RationalCoefficient.value_rawAdd]
    ring

theorem value_sumValues (values : List Coefficient) :
    (AssignedPolynomialMachine.sumValues values).value = (values.map RationalCoefficient.value).sum := by
  rw [AssignedPolynomialMachine.sumValues, value_rawAdd_fold, RationalCoefficient.value_rawZero, add_zero]

theorem dot_eq_ofRat (row vector : RowData) : dot (row,vector) = RationalCoefficient.ofRat
    (∑ i : Fin row.length, (row.get i).value * RationalRowMachine.paddedValues vector row.length i) := by
  unfold dot products NormalizedFractionMachine.normalize
  have hm := RationalRowMachine.mapFrom_ofFn productEntry vector 0 row.length row.get
  rw [List.ofFn_get] at hm
  rw [hm, value_sumValues, List.map_ofFn, List.sum_ofFn]
  apply congrArg RationalCoefficient.ofRat
  apply Finset.sum_congr rfl
  intro i _
  simp only [productEntry, Nat.zero_add, NormalizedFractionMachine.value_mul, Function.comp_apply,
    RationalRowMachine.paddedValues]

@[simp] theorem dot_canonical {n : ℕ} (r v : Row n) :
    dot (RationalRowMachine.canonicalRow r, RationalRowMachine.canonicalRow v) = RationalCoefficient.ofRat (rowDot r v) := by
  unfold dot products NormalizedFractionMachine.normalize RationalRowMachine.canonicalRow
  rw [RationalRowMachine.mapFrom_ofFn, value_sumValues, List.map_ofFn, List.sum_ofFn]
  apply congrArg RationalCoefficient.ofRat
  change (∑ i : Fin n, (productEntry (RationalCoefficient.ofRat (r i),
    (0+i.val, List.ofFn (fun j => RationalCoefficient.ofRat (v j))))).value) = ∑ i : Fin n, r i*v i
  apply Finset.sum_congr rfl
  intro i _
  simp only [productEntry, Nat.zero_add, NormalizedFractionMachine.value_mul, RationalCoefficient.value_ofRat]
  rw [show IndexedPolynomialMachine.lookupValue (i.val, List.ofFn (fun j => RationalCoefficient.ofRat (v j))) =
    RationalCoefficient.ofRat (v i) from RationalRowMachine.lookup_canonicalRow v i]
  rw [RationalCoefficient.value_ofRat]

def encoding : FinEncoding (List RowData × RowData) :=
  ProductMachine.encoding RowReductionMachine.encoding rowEncoding

def multiply (pair : List RowData × RowData) : RowData := pair.1.map (fun row => dot (row,pair.2))

noncomputable def computableInPolyTime : TM2ComputableInPolyTime encoding rowEncoding multiply :=
  encodedListMapWithContextComputableInPolyTime rowEncoding RawFractionMachine.encoding rowEncoding dot dotComputableInPolyTime

theorem multiply_canonical {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (v : Row n) :
    multiply ((List.ofFn A).map RationalRowMachine.canonicalRow, RationalRowMachine.canonicalRow v) =
      RationalRowMachine.canonicalRow (A.mulVec v) := by
  unfold multiply RationalRowMachine.canonicalRow
  simp only [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact dot_canonical (A i) v

end ImpDichotomy.Complexity.MatrixVectorMachine
