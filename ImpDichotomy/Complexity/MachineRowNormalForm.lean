import ImpDichotomy.Complexity.MachineMatrixVector
import ImpDichotomy.LinearAlgebra.RowNormalForm

/-!
# Actual polynomial-time simultaneous rational row residual

Every pivot coefficient is sampled from the ORIGINAL query. At each query
column the machine takes a normalized rational dot product against the
basis column, then subtracts it from the original query entry. There is no
query-leading stop or growing sequential cancellation state. The total raw
function pads missing entries by zero and retains exactly the query width.
-/

namespace ImpDichotomy.Complexity.RowNormalFormMachine

open Turing Computability MachineComposition LinearAlgebra

abbrev BasisData := List RowInsertionMachine.PivotData
abbrev RowData := List RationalCoefficient
abbrev encoding := ProductMachine.encoding RowInsertionMachine.basisEncoding RationalRowMachine.encoding

def weights (input : BasisData×RowData) : RowData :=
  input.1.map (fun b=>IndexedPolynomialMachine.lookupValue (b.1,input.2))

noncomputable def weightsComputableInPolyTime :
    TM2ComputableInPolyTime encoding RationalRowMachine.encoding weights := by
  have hp := MachineComposition.comp
    (productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding RationalRowMachine.encoding)
    (productFirstTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hq := productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding RationalRowMachine.encoding
  have hlookup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hp hq)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  exact encodedListMapWithContextComputableInPolyTime RowInsertionMachine.pivotEncoding RawFractionMachine.encoding
    RationalRowMachine.encoding (fun pair=>IndexedPolynomialMachine.lookupValue (pair.1.1,pair.2)) hlookup

def column (input : BasisData×ℕ) : RowData :=
  input.1.map (fun b=>IndexedPolynomialMachine.lookupValue (input.2,b.2))

noncomputable def columnComputableInPolyTime :
    TM2ComputableInPolyTime (ProductMachine.encoding RowInsertionMachine.basisEncoding finEncodingNatBool)
      RationalRowMachine.encoding column := by
  have hb := productFirstTotalComputableInPolyTime RowInsertionMachine.pivotEncoding finEncodingNatBool
  have hr := MachineComposition.comp hb (productSecondTotalComputableInPolyTime finEncodingNatBool RationalRowMachine.encoding)
  have hi := productSecondTotalComputableInPolyTime RowInsertionMachine.pivotEncoding finEncodingNatBool
  have hlookup := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hi hr)
    IndexedPolynomialMachine.lookupComputableInPolyTime
  exact encodedListMapWithContextComputableInPolyTime RowInsertionMachine.pivotEncoding RawFractionMachine.encoding
    finEncodingNatBool (fun pair=>IndexedPolynomialMachine.lookupValue (pair.2,pair.1.2)) hlookup

abbrev entryEncoding := ProductMachine.encoding RawFractionMachine.encoding
  (ProductMachine.encoding finEncodingNatBool encoding)

def entry (input : RationalCoefficient×(ℕ×(BasisData×RowData))) : RationalCoefficient :=
  NormalizedFractionMachine.sub (input.1,
    MatrixVectorMachine.dot (column (input.2.2.1,input.2.1),weights input.2.2))

noncomputable def entryComputableInPolyTime :
    TM2ComputableInPolyTime entryEncoding RawFractionMachine.encoding entry := by
  let ec := ProductMachine.encoding finEncodingNatBool encoding
  have hv := productFirstTotalComputableInPolyTime RawFractionMachine.encoding ec
  have hc := productSecondTotalComputableInPolyTime RawFractionMachine.encoding ec
  have hi := MachineComposition.comp hc (productFirstTotalComputableInPolyTime finEncodingNatBool encoding)
  have hcontext := MachineComposition.comp hc (productSecondTotalComputableInPolyTime finEncodingNatBool encoding)
  have hbs := MachineComposition.comp hcontext
    (productFirstTotalComputableInPolyTime RowInsertionMachine.basisEncoding RationalRowMachine.encoding)
  have hcolumn := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hbs hi)
    columnComputableInPolyTime
  have hweights := MachineComposition.comp hcontext weightsComputableInPolyTime
  have hdot := MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hcolumn hweights)
    MatrixVectorMachine.dotComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hv hdot)
    NormalizedFractionMachine.subComputableInPolyTime

def normalForm (input : BasisData×RowData) : RowData :=
  IndexedContextMapMachine.mapFrom entry input 0 input.2

noncomputable def computableInPolyTime : TM2ComputableInPolyTime encoding RationalRowMachine.encoding normalForm := by
  have hq := productSecondTotalComputableInPolyTime RowInsertionMachine.basisEncoding RationalRowMachine.encoding
  have hm := IndexedContextMapMachine.computableInPolyTime RawFractionMachine.encoding RawFractionMachine.encoding
    encoding entry entryComputableInPolyTime
  exact MachineComposition.comp (fanoutComputableInPolyTime ProductMachine.Symbol.separator hq (idComputableInPolyTime encoding)) hm

theorem normalForm_length (input : BasisData×RowData) : (normalForm input).length=input.2.length := by
  have hlen {A B C : Type} (f : A×(ℕ×C)→B) (context : C) (xs : List A) (start : ℕ) :
      (IndexedContextMapMachine.mapFrom f context start xs).length=xs.length := by
    induction xs generalizing start with
    | nil => rfl
    | cons a xs ih => exact congrArg Nat.succ (ih (start+1))
  exact hlen entry input input.2 0

/-- A polynomial depending only on the actual source-machine certificate.
It bounds encoded output on EVERY raw input, with no reducedness/width or
arithmetic growth premise. -/
noncomputable def outputSizePolynomial : Polynomial ℕ :=
  Polynomial.X+computableInPolyTime.time*Polynomial.C (MachineComposition.pushBound computableInPolyTime.tm)

theorem encoded_output_length_le (input : BasisData×RowData) :
    (RationalRowMachine.encoding.encode (normalForm input)).length≤
      outputSizePolynomial.eval (encoding.encode input).length := by
  have h := MachineComposition.outputsInTime_length computableInPolyTime.tm _ _ _ (computableInPolyTime.outputsFun input)
  simpa only [List.length_map,outputSizePolynomial,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_mul,
    Polynomial.eval_C] using h

theorem weights_canonical {n : ℕ} (bs : List (PivotRow n)) (q : Row n) :
    weights (RowInsertionMachine.canonicalBasis bs,RationalRowMachine.canonicalRow q)=
      bs.map (fun b=>RationalCoefficient.ofRat (q b.pivot)) := by
  simp only [weights,RowInsertionMachine.canonicalBasis,List.map_map,Function.comp_def,RowInsertionMachine.canonicalPivot]
  apply List.map_congr_left
  intro b _
  exact RationalRowMachine.lookup_canonicalRow q b.pivot

theorem column_canonical {n : ℕ} (bs : List (PivotRow n)) (j : Fin n) :
    column (RowInsertionMachine.canonicalBasis bs,j.val)=
      bs.map (fun b=>RationalCoefficient.ofRat (b.row j)) := by
  simp only [column,RowInsertionMachine.canonicalBasis,List.map_map,Function.comp_def,RowInsertionMachine.canonicalPivot]
  apply List.map_congr_left
  intro b _
  exact RationalRowMachine.lookup_canonicalRow b.row j

private theorem map_ofRat_eq_canonical {A : Type} (xs : List A) (f : A→ℚ) :
    xs.map (fun x=>RationalCoefficient.ofRat (f x))=
      RationalRowMachine.canonicalRow (fun i : Fin xs.length=>f (xs.get i)) := by
  have h := congrArg (List.map (fun x=>RationalCoefficient.ofRat (f x))) (List.ofFn_get xs)
  simpa only [List.map_ofFn,RationalRowMachine.canonicalRow] using h.symm

private theorem sum_of_get {A : Type} (xs : List A) (f : A→ℚ) :
    (∑i : Fin xs.length,f (xs.get i))=(xs.map f).sum := by
  have h := congrArg (fun list=>(list.map f).sum) (List.ofFn_get xs)
  simpa only [List.map_ofFn,List.sum_ofFn] using h

theorem dot_column_weights_canonical {n : ℕ} (bs : List (PivotRow n)) (q : Row n) (j : Fin n) :
    MatrixVectorMachine.dot (column (RowInsertionMachine.canonicalBasis bs,j.val),
      weights (RowInsertionMachine.canonicalBasis bs,RationalRowMachine.canonicalRow q))=
      RationalCoefficient.ofRat ((bs.map (fun b=>q b.pivot*b.row j)).sum) := by
  rw [column_canonical,weights_canonical,map_ofRat_eq_canonical,map_ofRat_eq_canonical,MatrixVectorMachine.dot_canonical]
  apply congrArg RationalCoefficient.ofRat
  change (∑i : Fin bs.length,(bs.get i).row j*q (bs.get i).pivot)=_
  simp_rw [mul_comm]
  exact sum_of_get bs (fun b=>q b.pivot*b.row j)

/-- Canonical agreement for arbitrary pivot lists. Reducedness is needed
only for the mathematical normal-form properties of this simultaneous
residual; it is not needed for exact execution of the formula. -/
theorem normalForm_canonical_formula {n : ℕ} (bs : List (PivotRow n)) (q : Row n) :
    normalForm (RowInsertionMachine.canonicalBasis bs,RationalRowMachine.canonicalRow q)=
      RationalRowMachine.canonicalRow (fun j=>q j-(bs.map (fun b=>q b.pivot*b.row j)).sum) := by
  rw [normalForm,RationalRowMachine.canonicalRow,RationalRowMachine.mapFrom_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Nat.zero_add]
  change entry (RationalCoefficient.ofRat (q j),(j.val,(RowInsertionMachine.canonicalBasis bs,
    RationalRowMachine.canonicalRow q)))=_
  rw [entry,dot_column_weights_canonical,NormalizedFractionMachine.sub_eq_ofRat]
  simp only [RationalCoefficient.value_ofRat,RationalRowMachine.canonicalRow]

theorem normalForm_canonical {n : ℕ} (bs : List (PivotRow n)) (q : Row n) :
    normalForm (RowInsertionMachine.canonicalBasis bs,RationalRowMachine.canonicalRow q)=
      RationalRowMachine.canonicalRow (rowNormalForm bs q) := by
  rw [normalForm_canonical_formula]
  apply congrArg RationalRowMachine.canonicalRow
  funext j
  exact (rowNormalForm_apply bs q j).symm

end ImpDichotomy.Complexity.RowNormalFormMachine
