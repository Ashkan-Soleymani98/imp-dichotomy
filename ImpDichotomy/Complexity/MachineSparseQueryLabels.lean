import ImpDichotomy.Complexity.SparseQueryCoordinateCorrectness

/-! # Actual fixed finite-domain labeling of local query coordinates

Local assignments are input lists of domain symbols. The rational label map
is fixed finite program data, emitted by the checked finite-data compiler.
No local assignment is frozen as a program parameter, and empty domains are
included. Global coordinate-list enumeration remains a separate stage.
-/

namespace ImpDichotomy.Complexity.SparseQueryMachine

open Turing Computability MachineComposition
open Algorithm Reconstruction

variable {D : Type} [Fintype D] {n k d : ℕ}

abbrev DomainCoordinate (D : Type) := List ℕ × List D

def domainCoordinateEncoding : FinEncoding (DomainCoordinate D) :=
  ProductMachine.encoding scopeEncoding (LabeledPolynomialMachine.valuesEncoding (D := D))

def labelCoordinate (label : D → ℚ) (pair : DomainCoordinate D) : Coordinate :=
  (pair.1,pair.2.map (fun a => RationalCoefficient.ofRat (label a)))

noncomputable def labelCoordinateComputableInPolyTime (label : D → ℚ) :
    TM2ComputableInPolyTime (domainCoordinateEncoding (D := D)) coordinateEncoding (labelCoordinate label) := by
  have hs := productFirstTotalComputableInPolyTime scopeEncoding (LabeledPolynomialMachine.valuesEncoding (D := D))
  have hv := productSecondTotalComputableInPolyTime scopeEncoding (LabeledPolynomialMachine.valuesEncoding (D := D))
  have hl := MachineComposition.comp hv (LabeledPolynomialMachine.valuesComputableInPolyTime
    (fun a => RationalCoefficient.ofRat (label a)))
  exact fanoutComputableInPolyTime ProductMachine.Symbol.separator hs hl

def labeledRowEncoding : FinEncoding (List (DomainCoordinate D) × List TermData) :=
  ProductMachine.encoding (FoldMachine.listEncoding (domainCoordinateEncoding (D := D))) termsEncoding

def queryLabeledRow (label : D → ℚ) (pair : List (DomainCoordinate D) × List TermData) : List RationalCoefficient :=
  queryRow (pair.1.map (labelCoordinate label),pair.2)

noncomputable def labeledComputableInPolyTime (label : D → ℚ) :
    TM2ComputableInPolyTime (labeledRowEncoding (D := D)) RationalRowMachine.encoding (queryLabeledRow label) := by
  have hc := productFirstTotalComputableInPolyTime (FoldMachine.listEncoding (domainCoordinateEncoding (D := D))) termsEncoding
  have ht := productSecondTotalComputableInPolyTime (FoldMachine.listEncoding (domainCoordinateEncoding (D := D))) termsEncoding
  have hl := MachineComposition.comp hc (encodedListMapComputableInPolyTime
    (domainCoordinateEncoding (D := D)) coordinateEncoding (labelCoordinate label) (labelCoordinateComputableInPolyTime label))
  simpa only [Function.comp_def, queryLabeledRow, labeledRowEncoding] using MachineComposition.comp
    (fanoutComputableInPolyTime ProductMachine.Symbol.separator hl ht) computableInPolyTime

def domainCoordinateData (S : SmallSupport (Fin n) d) (a : S.val → D) : DomainCoordinate D :=
  (supportData S.val,List.ofFn (fun i : Fin S.val.card => a ((finiteScopeIndex S.val).symm i)))

def domainCoordinateArray (domain : D ≃ Fin k) (d : ℕ) : List (DomainCoordinate D) :=
  (finiteIndicatorCoordinates (n := n) domain d).map (fun c => domainCoordinateData c.1 c.2)

omit [Fintype D] in
@[simp] theorem labelCoordinate_domain (label : D → ℚ) (S : SmallSupport (Fin n) d) (a : S.val → D) :
    labelCoordinate label (domainCoordinateData S a) = coordinateData label S a := by
  unfold labelCoordinate domainCoordinateData coordinateData assignmentData
  rw [List.map_ofFn]
  rfl

omit [Fintype D] in
theorem queryLabeledRow_domainCoordinateArray (domain : D ≃ Fin k) (label : D → ℚ)
    (f : SparsePolynomial (Fin n) d) :
    queryLabeledRow label (domainCoordinateArray (n := n) domain d,f.terms.map IndexedPolynomialMachine.prepareTerm) =
      RationalRowMachine.canonicalRow (finiteSparseQueryRow domain label f) := by
  rw [queryLabeledRow]
  have hl : (domainCoordinateArray (n := n) domain d).map (labelCoordinate label) = coordinateArray (n := n) domain label d := by
    unfold domainCoordinateArray coordinateArray
    simp only [List.map_map, Function.comp_def, labelCoordinate_domain]
  rw [hl, queryRow_coordinateArray]

end ImpDichotomy.Complexity.SparseQueryMachine
