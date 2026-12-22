import ImpDichotomy.CSP.DoubleCopyScan
import ImpDichotomy.CSP.RenamedConstraintAlgebras

/-!
# The literal selected copied constraint

The copied component constraint has index `m + r` in the actual finite
constraint list.  At the first replacement it is the renamed original
critical table; afterwards it is exactly the renamed least compatible
cover.  No additional indexing or criticality certificate is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def copiedPosition (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (r : Fin (F.componentList root).length) :
    Fin (constraints F root hk hcycle tables).length :=
  ⟨m + r.val, by rw [constraints_length]; omega⟩

theorem constraint_copiedPosition (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (r : Fin (F.componentList root).length) :
    (system F root hk hcycle tables).constraint (copiedPosition F root hk hcycle tables r) =
      copiedConstraint F root tables r := by
  change (constraints F root hk hcycle tables)[m + r.val]'(by rw [constraints_length]; omega) = _
  simp only [constraints, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_ofFn]; omega)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by simpa only [List.length_ofFn] using r.isLt)]
  simp only [List.getElem_ofFn, Fin.eta]

theorem copied_selected_original (root : Fin m) (r : Fin (F.componentList root).length) :
    copiedConstraint F root (prefixTables F root r.val) r =
      (P.constraint ((F.componentList root).get r)).renameVariables
        (parent F root) (rename F root 0) (parent_rename F root 0) := by
  unfold copiedConstraint
  rw [prefixTables_selected_original]
  rfl

theorem copied_selected_cover (root : Fin m) (r : Fin (F.componentList root).length) :
    copiedConstraint F root (prefixTables F root (r.val + 1)) r =
      ((P.constraint ((F.componentList root).get r)).withRelation
        (F.constraintCover ((F.componentList root).get r))).renameVariables
          (parent F root) (rename F root 0) (parent_rename F root 0) := by
  unfold copiedConstraint
  rw [prefixTables_selected_cover]

theorem copied_selected_critical (root : Fin m) (r : Fin (F.componentList root).length) :
    IsCritical (fun i => w (parent F root
      ((copiedConstraint F root (prefixTables F root r.val) r).scope i)))
      (copiedConstraint F root (prefixTables F root r.val) r).relation := by
  apply ((P.constraint ((F.componentList root).get r)).withRelation
    (prefixTables F root r.val r)).renamed_isCritical
      (parent F root) (rename F root 0) (parent_rename F root 0) w
  change IsCritical (fun i => w ((P.constraint ((F.componentList root).get r)).scope i))
    (prefixTables F root r.val r)
  rw [prefixTables_selected_original]
  exact F.critical _

theorem copied_selected_cover_strict (root : Fin m) (r : Fin (F.componentList root).length) :
    (copiedConstraint F root (prefixTables F root r.val) r).relation ⊂
      (copiedConstraint F root (prefixTables F root (r.val + 1)) r).relation := by
  change (P.constraint ((F.componentList root).get r)).renameRowEquiv
      (parent F root) (rename F root 0) (parent_rename F root 0) ⁻¹'
        (prefixTables F root r.val r) ⊂
    (P.constraint ((F.componentList root).get r)).renameRowEquiv
      (parent F root) (rename F root 0) (parent_rename F root 0) ⁻¹'
        (prefixTables F root (r.val + 1) r)
  rw [prefixTables_selected_original, prefixTables_selected_cover]
  exact (P.constraint ((F.componentList root).get r)).renamed_cover_strict
    (parent F root) (rename F root 0) (parent_rename F root 0) (F.constraintCover_strict _)

theorem copied_selected_cover_least (root : Fin m) (r : Fin (F.componentList root).length)
    (T : Set (∀ i, A (parent F root
      ((copiedConstraint F root (prefixTables F root r.val) r).scope i))))
    (hT : IsSubuniverse (Relations.productOperation (fun i => w (parent F root
      ((copiedConstraint F root (prefixTables F root r.val) r).scope i)))) T)
    (hstrict : (copiedConstraint F root (prefixTables F root r.val) r).relation ⊂ T) :
    (copiedConstraint F root (prefixTables F root (r.val + 1)) r).relation ⊆ T := by
  change (P.constraint ((F.componentList root).get r)).renameRowEquiv
    (parent F root) (rename F root 0) (parent_rename F root 0) ⁻¹'
      (prefixTables F root r.val r) ⊂ T at hstrict
  rw [prefixTables_selected_original] at hstrict
  change (P.constraint ((F.componentList root).get r)).renameRowEquiv
    (parent F root) (rename F root 0) (parent_rename F root 0) ⁻¹'
      (prefixTables F root (r.val + 1) r) ⊆ T
  rw [prefixTables_selected_cover]
  exact (P.constraint ((F.componentList root).get r)).renamed_cover_least
    (parent F root) (rename F root 0) (parent_rename F root 0) w
    (F.constraintCover_least ((F.componentList root).get r)) hT hstrict

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
