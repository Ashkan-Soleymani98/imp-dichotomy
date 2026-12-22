import ImpDichotomy.Complexity.MachineComponentRowPlacement
import ImpDichotomy.Algorithm.FiniteIndicatorBasis

/-! # Exact local component coefficients in the actual global columns

The flattened standard basis has a single nonzero local block. The two
recipe sides extract the corresponding left and right component coefficients;
the actual addition agrees with the linear functional even for equal scopes.
-/

namespace ImpDichotomy.Complexity.ComponentPlacementMachine

open Algorithm Reconstruction LinearAlgebra

variable {D : Type} [DecidableEq D] {n k d : ℕ}

def numberedRecipe (domain : D ≃ Fin k) (S T : SmallSupport (Fin n) d)
    (edge : (S.val → D) → (T.val → D) → Bool) (root : Fin (k^S.val.card+k^T.val.card)) : Recipe :=
  ComponentRecipeMachine.recipe (reindexedPairEdge (finiteAssignmentIndex domain S.val)
    (finiteAssignmentIndex domain T.val) edge) root

theorem side_left_exact (domain : D ≃ Fin k) (S T U : SmallSupport (Fin n) d)
    (edge : (S.val → D) → (T.val → D) → Bool) (root : Fin (k^S.val.card+k^T.val.card)) (a : U.val → D) :
    (side ((SparseQueryMachine.supportData U.val,(finiteAssignmentIndex domain U.val a).val),
      (SparseQueryMachine.supportData S.val,(numberedRecipe domain S T edge root).1))).value =
      executableComponentRow (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val) edge root
        (finiteIndicatorBasis domain U a S,0) := by
  letI := indexedDomainFintype domain
  by_cases hUS : U=S
  · subst S
    rw [side,if_pos rfl,finiteIndicatorBasis_same,executableComponentRow_left_single]
    change (IndexedPolynomialMachine.lookupValue ((finiteAssignmentIndex domain U.val a).val,
      RationalRowMachine.canonicalRow (fun i => executableComponentCoefficient (Equiv.refl (Fin (k^U.val.card)))
        (Equiv.refl (Fin (k^T.val.card)))
        (reindexedPairEdge (finiteAssignmentIndex domain U.val) (finiteAssignmentIndex domain T.val) edge)
        root (finSumFinEquiv (.inl i))))).value = _
    rw [RationalRowMachine.lookup_canonicalRow,RationalCoefficient.value_ofRat]
    rw [executableComponentCoefficient_reindex (finiteAssignmentIndex domain U.val) (finiteAssignmentIndex domain T.val) edge]
    rfl
  · have hs : SparseQueryMachine.supportData U.val ≠ SparseQueryMachine.supportData S.val :=
      fun h => hUS (FiniteSupportMachine.supportData_injective h)
    rw [side,if_neg hs,finiteIndicatorBasis_other domain U S a (Ne.symm hUS)]
    simp only [RationalCoefficient.value_rawZero]
    exact (map_zero (executableComponentRow (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val) edge root)).symm

theorem side_right_exact (domain : D ≃ Fin k) (S T U : SmallSupport (Fin n) d)
    (edge : (S.val → D) → (T.val → D) → Bool) (root : Fin (k^S.val.card+k^T.val.card)) (a : U.val → D) :
    (side ((SparseQueryMachine.supportData U.val,(finiteAssignmentIndex domain U.val a).val),
      (SparseQueryMachine.supportData T.val,(numberedRecipe domain S T edge root).2))).value =
      executableComponentRow (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val) edge root
        (0,finiteIndicatorBasis domain U a T) := by
  letI := indexedDomainFintype domain
  by_cases hUT : U=T
  · subst T
    rw [side,if_pos rfl,finiteIndicatorBasis_same,executableComponentRow_right_single]
    change (IndexedPolynomialMachine.lookupValue ((finiteAssignmentIndex domain U.val a).val,
      RationalRowMachine.canonicalRow (fun i => executableComponentCoefficient (Equiv.refl (Fin (k^S.val.card)))
        (Equiv.refl (Fin (k^U.val.card)))
        (reindexedPairEdge (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain U.val) edge)
        root (finSumFinEquiv (.inr i))))).value = _
    rw [RationalRowMachine.lookup_canonicalRow,RationalCoefficient.value_ofRat]
    rw [executableComponentCoefficient_reindex (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain U.val) edge]
    rfl
  · have hs : SparseQueryMachine.supportData U.val ≠ SparseQueryMachine.supportData T.val :=
      fun h => hUT (FiniteSupportMachine.supportData_injective h)
    rw [side,if_neg hs,finiteIndicatorBasis_other domain U T a (Ne.symm hUT)]
    simp only [RationalCoefficient.value_rawZero]
    exact (map_zero (executableComponentRow (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val) edge root)).symm

theorem entry_value_exact (domain : D ≃ Fin k) (S T U : SmallSupport (Fin n) d)
    (edge : (S.val → D) → (T.val → D) → Bool) (root : Fin (k^S.val.card+k^T.val.card)) (a : U.val → D) :
    (entry ((SparseQueryMachine.supportData U.val,(finiteAssignmentIndex domain U.val a).val),
      ((SparseQueryMachine.supportData S.val,SparseQueryMachine.supportData T.val),numberedRecipe domain S T edge root))).value =
      executableComponentRow (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val) edge root
        (finiteIndicatorBasis domain U a S,finiteIndicatorBasis domain U a T) := by
  rw [entry,NormalizedFractionMachine.value_add,side_left_exact,side_right_exact]
  exact (executableComponentRow_split _ _ _ _
    (finiteIndicatorBasis domain U a S,finiteIndicatorBasis domain U a T)).symm

theorem entry_exact (domain : D ≃ Fin k) (S T U : SmallSupport (Fin n) d)
    (edge : (S.val → D) → (T.val → D) → Bool) (root : Fin (k^S.val.card+k^T.val.card)) (a : U.val → D) :
    entry ((SparseQueryMachine.supportData U.val,(finiteAssignmentIndex domain U.val a).val),
      ((SparseQueryMachine.supportData S.val,SparseQueryMachine.supportData T.val),numberedRecipe domain S T edge root)) =
      RationalCoefficient.ofRat (executableComponentRow (finiteAssignmentIndex domain S.val)
        (finiteAssignmentIndex domain T.val) edge root
        (finiteIndicatorBasis domain U a S,finiteIndicatorBasis domain U a T)) := by
  have h := entry_value_exact domain S T U edge root a
  unfold entry NormalizedFractionMachine.add NormalizedFractionMachine.normalize at h ⊢
  simpa only [RationalCoefficient.value_ofRat] using congrArg RationalCoefficient.ofRat h

def componentFunctional (domain : D ≃ Fin k) (S T : SmallSupport (Fin n) d)
    (edge : (S.val → D) → (T.val → D) → Bool) (root : Fin (k^S.val.card+k^T.val.card)) :
    IndicatorSpace (Fin n) D d →ₗ[ℚ] ℚ :=
  (executableComponentRow (finiteAssignmentIndex domain S.val) (finiteAssignmentIndex domain T.val) edge root).comp
    ((LinearMap.proj S).prod (LinearMap.proj T))

def flattenedRow (domain : D ≃ Fin k) (S T : SmallSupport (Fin n) d)
    (edge : (S.val → D) → (T.val → D) → Bool) (root : Fin (k^S.val.card+k^T.val.card)) :
    Row (finiteIndicatorCoordinates (n := n) domain d).length :=
  functionalRow ((componentFunctional domain S T edge root).comp (finiteIndicatorCoordinatesEquiv domain d).toLinearMap)

theorem row_exact (domain : D ≃ Fin k) (S T : SmallSupport (Fin n) d)
    (edge : (S.val → D) → (T.val → D) → Bool) (root : Fin (k^S.val.card+k^T.val.card)) :
    row (IndicatorColumnMachine.columns domain d (List.replicate n ()),
      ((SparseQueryMachine.supportData S.val,SparseQueryMachine.supportData T.val),numberedRecipe domain S T edge root)) =
      RationalRowMachine.canonicalRow (flattenedRow domain S T edge root) := by
  letI := indexedDomainFintype domain
  unfold row
  rw [IndicatorColumnMachine.columns_replicate]
  unfold RationalRowMachine.canonicalRow
  simp only [List.map_map,Function.comp_def]
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  rw [entry_exact]
  apply congrArg RationalCoefficient.ofRat
  have he : (finiteIndicatorCoordinateEquiv (n := n) domain d).symm i =
      (finiteIndicatorCoordinates (n := n) domain d).get i := rfl
  have hc := (finiteIndicatorCoordinateEquiv (n := n) domain d).apply_symm_apply i
  rw [he] at hc
  have hi : finiteIndicatorCoordinateEquiv domain d
      ⟨((finiteIndicatorCoordinates (n := n) domain d)[i.val]).1,
        ((finiteIndicatorCoordinates (n := n) domain d)[i.val]).2⟩=i := by
    simpa only [List.get_eq_getElem,Sigma.eta] using hc
  unfold finiteIndicatorBasis
  rw [hi]
  rfl

end ImpDichotomy.Complexity.ComponentPlacementMachine
