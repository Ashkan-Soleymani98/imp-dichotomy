import ImpDichotomy.CSP.ExpandedCoverComposition
import ImpDichotomy.CSP.NormalizedSystems

/-!
# Finite actual expanded coverings and unsatisfied reduction indices

The object stores the displayed finite variable type, parent map, actual
finite system, compatibility and the checked source expanded-covering
relation. Families of reductions are arbitrary finite indexed actual
domain sets. A solution in one covering pulls back to every further
covering, so its set of unsatisfied reduction indices can only shrink.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ}

structure FiniteExpandedCover (P : System X A m) (w : ∀ x, (Fin k → A x) → A x) where
  Variables : Type
  finite : Fintype Variables
  parent : Variables → X
  count : ℕ
  system : System Variables (fun y => A (parent y)) count
  covering : ExpandedCovering P parent system
  compatible : ∀ j, (system.constraint j).Compatible (fun y => w (parent y))

attribute [instance] FiniteExpandedCover.finite

namespace FiniteExpandedCover

variable {P : System X A m} {w : ∀ x, (Fin k → A x) → A x}

def comp (C : FiniteExpandedCover P w)
    (R : FiniteExpandedCover C.system (fun y => w (C.parent y))) : FiniteExpandedCover P w where
  Variables := R.Variables
  finite := R.finite
  parent y := C.parent (R.parent y)
  count := R.count
  system := R.system
  covering := C.covering.trans R.covering
  compatible := R.compatible

noncomputable def unsatIndices {I : Type} [Fintype I]
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x)) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => C.system.restrictedSolutions (fun y => D i (C.parent y)) = ∅)

theorem mem_unsatIndices {I : Type} [Fintype I]
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x)) (i : I) :
    i ∈ C.unsatIndices D ↔ C.system.restrictedSolutions (fun y => D i (C.parent y)) = ∅ := by
  classical
  simp only [unsatIndices, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def unsatCount {I : Type} [Fintype I]
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x)) : ℕ := (C.unsatIndices D).card

theorem comp_unsatIndices_subset {I : Type} [Fintype I]
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x))
    (R : FiniteExpandedCover C.system (fun y => w (C.parent y))) :
    (C.comp R).unsatIndices D ⊆ C.unsatIndices D := by
  classical
  intro i hi
  apply (C.mem_unsatIndices D i).mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have hRsol : (fun y => a (R.parent y)) ∈ R.system.restrictedSolutions
      (fun y => D i (C.parent (R.parent y))) :=
    ⟨R.covering.solution_pullback ha.1, fun y => ha.2 (R.parent y)⟩
  have hempty := ((C.comp R).mem_unsatIndices D i).mp hi
  exact (Eq.to_iff (congrArg (fun S => (fun y => a (R.parent y)) ∈ S) hempty)).mp hRsol

theorem comp_unsatCount_le {I : Type} [Fintype I]
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x))
    (R : FiniteExpandedCover C.system (fun y => w (C.parent y))) :
    (C.comp R).unsatCount D ≤ C.unsatCount D :=
  Finset.card_le_card (C.comp_unsatIndices_subset D R)

end FiniteExpandedCover

end ImpDichotomy.CSP.Heterogeneous
