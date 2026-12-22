import ImpDichotomy.CSP.DoubleCopyCrucial
import ImpDichotomy.CSP.RenamedConstraintForks

/-!
# Fork certificates for the actual selected copied constraint

Criticality, subdirectness, and rectangularity are derived from the
literal original table at the selected component index.  The actual
constraint is addressed by its index in the assembled finite system.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [indexDecidable : ∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable def selectedConstraint (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length) :=
  (prefixSystem F root hk hcycle r.val).constraint
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r)

noncomputable instance selectedConstraintIndexDecidableEq (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length) :
    DecidableEq (selectedConstraint F root hk hcycle r).Index := Classical.decEq _

theorem selectedConstraint_eq (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length) :
    selectedConstraint F root hk hcycle r = copiedConstraint F root (prefixTables F root r.val) r :=
  constraint_copiedPosition F root hk hcycle (prefixTables F root r.val) r

theorem selectedConstraint_critical (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length) :
    IsCritical (fun i => w (parent F root ((selectedConstraint F root hk hcycle r).scope i)))
      (selectedConstraint F root hk hcycle r).relation := by
  change @IsCritical _ _ k (Classical.decEq _) _ _
  rw [selectedConstraint_eq]
  rw [Subsingleton.elim (Classical.decEq
    (copiedConstraint F root (prefixTables F root r.val) r).Index)
    (indexDecidable ((F.componentList root).get r))]
  exact copied_selected_critical F root r

theorem selectedConstraint_subdirect (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length) :
    IsSubdirectRelation (selectedConstraint F root hk hcycle r).relation := by
  rw [selectedConstraint_eq]
  apply ((P.constraint ((F.componentList root).get r)).withRelation
    (prefixTables F root r.val r)).renamed_subdirect
      (parent F root) (rename F root 0) (parent_rename F root 0)
  change IsSubdirectRelation (prefixTables F root r.val r)
  rw [prefixTables_selected_original]
  exact F.subdirect _

theorem selectedConstraint_rectangular (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length) :
    IsRectangular (selectedConstraint F root hk hcycle r).relation := by
  change @IsRectangular _ _ (Classical.decEq _) _
  rw [selectedConstraint_eq]
  rw [Subsingleton.elim (Classical.decEq
    (copiedConstraint F root (prefixTables F root r.val) r).Index)
    (indexDecidable ((F.componentList root).get r))]
  apply ((P.constraint ((F.componentList root).get r)).withRelation
    (prefixTables F root r.val r)).renamed_rectangular
      (parent F root) (rename F root 0) (parent_rename F root 0)
  change IsRectangular (prefixTables F root r.val r)
  rw [prefixTables_selected_original]
  exact F.rectangular _

theorem selectedConstraint_scope_injective (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    Function.Injective (selectedConstraint F root hk hcycle r).scope := by
  rw [selectedConstraint_eq]
  intro i j hij
  apply hinj ((F.componentList root).get r)
  have h := congrArg (parent F root) hij
  exact (parent_rename F root 0 _).symm.trans (h.trans (parent_rename F root 0 _))

noncomputable def selectedFork (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :
    OperationCongruence (w (parent F root ((selectedConstraint F root hk hcycle r).scope i))) :=
  coordinateCongruence _ (selectedConstraint_critical F root hk hcycle r).meet_irreducible.closed
    (selectedConstraint_subdirect F root hk hcycle r) i (selectedConstraint_rectangular F root hk hcycle r i)

theorem selectedFork_irreducible (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :
    IsIrreducibleCongruence (selectedFork F root hk hcycle r i) :=
  (selectedConstraint_critical F root hk hcycle r).coordinateCongruence_irreducible
    (selectedConstraint_subdirect F root hk hcycle r) i (selectedConstraint_rectangular F root hk hcycle r i)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
