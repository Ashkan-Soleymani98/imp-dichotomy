import ImpDichotomy.Complexity.MachineSparseQuery
import ImpDichotomy.Algorithm.SparseQueryCoefficients

/-! # Exact sparse-query coordinate semantics for binary list data

The support list follows the actual finite scope bijection. Local rational
labels follow the same positions, so dynamic first-index lookup agrees with
the original local assignment. The resulting entry is the actual sparse
indicator query's coefficient.
-/

namespace ImpDichotomy.Complexity.SparseQueryMachine

open Turing Computability
open Algorithm Reconstruction LinearAlgebra

variable {n k d : ℕ} {D : Type}

def supportData (S : Finset (Fin n)) : List ℕ :=
  List.ofFn (fun i : Fin S.card => ((finiteScopeIndex S).symm i).val.val)

def assignmentData (label : D → ℚ) (S : Finset (Fin n)) (a : S → D) : List RationalCoefficient :=
  List.ofFn (fun i : Fin S.card => RationalCoefficient.ofRat (label (a ((finiteScopeIndex S).symm i))))

def coordinateData (label : D → ℚ) (S : SmallSupport (Fin n) d) (a : S.val → D) : Coordinate :=
  (supportData S.val,assignmentData label S.val a)

theorem supportData_nodup (S : Finset (Fin n)) : (supportData S).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j hij
  apply (finiteScopeIndex S).symm.injective
  apply Subtype.ext
  exact Fin.ext hij

theorem supportData_toFinset (S : Finset (Fin n)) : (supportData S).toFinset = S.image Fin.val := by
  apply Finset.ext
  intro x
  simp only [List.mem_toFinset, supportData, List.mem_ofFn, Finset.mem_image]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨((finiteScopeIndex S).symm i).val, ((finiteScopeIndex S).symm i).property,hi⟩
  · rintro ⟨y,hy,hx⟩
    refine ⟨finiteScopeIndex S ⟨y,hy⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hx

theorem prepared_support_eq_iff (t : Term (Fin n) d) (S : SmallSupport (Fin n) d) :
    (IndexedPolynomialMachine.prepareTerm t).2.toFinset = (supportData S.val).toFinset ↔ sparseTermSupport t = S := by
  rw [supportData_toFinset]
  change (t.factors.map Fin.val).toFinset = S.val.image Fin.val ↔ _
  have hm : (t.factors.map Fin.val).toFinset = t.factors.toFinset.image Fin.val := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [hm]
  constructor
  · intro h
    exact Subtype.ext (Finset.image_injective Fin.val_injective h)
  · intro h
    exact congrArg (Finset.image Fin.val) (congrArg Subtype.val h)

theorem factor_coordinateData (label : D → ℚ) (S : SmallSupport (Fin n) d) (a : S.val → D) (x : S.val) :
    factor (x.val.val,coordinateData label S a) = RationalCoefficient.ofRat (label (a x)) := by
  let p := finiteScopeIndex S.val x
  let i : Fin (supportData S.val).length := ⟨p.val, by simpa only [supportData, List.length_ofFn] using p.isLt⟩
  have hscope : (supportData S.val).get i = x.val.val := by
    simp only [supportData, List.get_eq_getElem, List.getElem_ofFn]
    exact congrArg (fun z : S.val => z.val.val) ((finiteScopeIndex S.val).symm_apply_apply x)
  have hvalue : (assignmentData label S.val a)[i.val]? = some (RationalCoefficient.ofRat (label (a x))) := by
    simp only [assignmentData, List.getElem?_ofFn]
    rw [dif_pos p.isLt]
    exact congrArg (fun z : S.val => some (RationalCoefficient.ofRat (label (a z))))
      ((finiteScopeIndex S.val).symm_apply_apply x)
  have h := factor_get (supportData S.val) (supportData_nodup S.val) (assignmentData label S.val a) i _ hvalue
  simpa only [hscope, coordinateData] using h

theorem termValue_coordinate_same (label : D → ℚ) (t : Term (Fin n) d)
    (a : (sparseTermSupport t).val → D) :
    (termValue (IndexedPolynomialMachine.prepareTerm t,coordinateData label (sparseTermSupport t) a)).value =
      t.coefficient.value*sparseTermLocalValue label t a := by
  have hsupport := (prepared_support_eq_iff t (sparseTermSupport t)).mpr rfl
  have hflag := (ListMembershipMachine.setEqual_eq_true _ _).mpr hsupport
  rw [termValue]
  dsimp only [coordinateData]
  rw [hflag]
  simp only [↓reduceIte, RationalCoefficient.value_rawMul, value_rawMonomialValue,
    Algorithm.monomialValue_eq_prod, factors, IndexedPolynomialMachine.prepareTerm, List.map_map, Function.comp_def]
  congr 1
  unfold sparseTermLocalValue
  change (t.factors.map (fun x => (factor (x.val,coordinateData label (sparseTermSupport t) a)).value)).prod = _
  have hm : (t.factors.attach.map (fun x => (factor (x.val.val,coordinateData label (sparseTermSupport t) a)).value)) =
      t.factors.map (fun x => (factor (x.val,coordinateData label (sparseTermSupport t) a)).value) :=
    List.attach_map_val (l := t.factors) (f := fun x : Fin n => (factor (x.val,coordinateData label (sparseTermSupport t) a)).value)
  rw [← hm]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x _
  rw [factor_coordinateData label (sparseTermSupport t) a ⟨x.val,List.mem_toFinset.mpr x.property⟩,
    RationalCoefficient.value_ofRat]

theorem termValue_coordinate (label : D → ℚ) (t : Term (Fin n) d)
    (S : SmallSupport (Fin n) d) (a : S.val → D) :
    (termValue (IndexedPolynomialMachine.prepareTerm t,coordinateData label S a)).value =
      sparseTermCoordinateCoefficient label t S a := by
  by_cases hS : sparseTermSupport t = S
  · subst S
    rw [sparseTermCoordinateCoefficient, dif_pos rfl]
    exact termValue_coordinate_same label t a
  · have hraw : (IndexedPolynomialMachine.prepareTerm t).2.toFinset ≠ (supportData S.val).toFinset :=
      fun h => hS ((prepared_support_eq_iff t S).mp h)
    rw [termValue_of_different_support _ _ hraw, RationalCoefficient.value_rawZero,
      sparseTermCoordinateCoefficient, dif_neg hS]

theorem entry_coordinate (domain : D ≃ Fin k) (label : D → ℚ) (f : SparsePolynomial (Fin n) d)
    (S : SmallSupport (Fin n) d) (a : S.val → D) :
    entry (f.terms.map IndexedPolynomialMachine.prepareTerm,coordinateData label S a) =
      RationalCoefficient.ofRat (finiteSparseQueryRow domain label f (finiteIndicatorCoordinateEquiv domain d ⟨S,a⟩)) := by
  rw [entry_eq_ofRat, finiteSparseQueryRow_coordinate, List.map_map]
  apply congrArg RationalCoefficient.ofRat
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  exact termValue_coordinate label t S a

def coordinateArray (domain : D ≃ Fin k) (label : D → ℚ) (d : ℕ) : List Coordinate :=
  (finiteIndicatorCoordinates (n := n) domain d).map (fun c => coordinateData label c.1 c.2)

theorem queryRow_coordinateArray (domain : D ≃ Fin k) (label : D → ℚ) (f : SparsePolynomial (Fin n) d) :
    queryRow (coordinateArray (n := n) domain label d,f.terms.map IndexedPolynomialMachine.prepareTerm) =
      RationalRowMachine.canonicalRow (finiteSparseQueryRow domain label f) := by
  unfold queryRow coordinateArray RationalRowMachine.canonicalRow
  simp only [List.map_map, Function.comp_def]
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  rw [entry_coordinate]
  apply congrArg RationalCoefficient.ofRat
  congr 1
  have he : (finiteIndicatorCoordinateEquiv (n := n) domain d).symm i =
      (finiteIndicatorCoordinates (n := n) domain d).get i := rfl
  have h := (finiteIndicatorCoordinateEquiv (n := n) domain d).apply_symm_apply i
  rw [he] at h
  simpa only [List.get_eq_getElem, Sigma.eta] using h

end ImpDichotomy.Complexity.SparseQueryMachine
