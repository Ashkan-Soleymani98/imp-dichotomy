import ImpDichotomy.CSP.SimultaneousCruciality
import ImpDichotomy.CSP.CrucialNormalization

/-!
# Actual simultaneous crucial covers for finite reduction families

The finite family may be the actual family of all minimal nonlinear
reductions in Zhuk 9.7. First minimize its positive unsatisfied count over
all actual finite expanded covers. The proved normalization/T1 constructor
then gives a concrete normalized cover crucial in one surviving member;
count minimality makes it crucial in every surviving member. Hence each
member has an actual solution or actual cruciality. All systems and parent
maps are constructed, and no simultaneous-crucialization principle is a
premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X I : Type} {A : X → Type} [∀ x, Finite (A x)] [Fintype I] {m k : ℕ}
    {P : System X A m} {w : ∀ x, (Fin k → A x) → A x}

structure NormalizedExpandedCover (P : System X A m) (w : ∀ x, (Fin k → A x) → A x) where
  Variables : Type
  finite : Fintype Variables
  decidableEq : DecidableEq Variables
  parent : Variables → X
  count : ℕ
  normalized : NormalizedSystem Variables (fun y => A (parent y)) count
  covering : ExpandedCovering P parent normalized.system
  compatible : ∀ j, (normalized.system.constraint j).Compatible (fun y => w (parent y))

attribute [instance] NormalizedExpandedCover.finite NormalizedExpandedCover.decidableEq

def NormalizedExpandedCover.system (C : NormalizedExpandedCover P w) := C.normalized.system

instance normalizedExpandedCover_indexDecidableEq (C : NormalizedExpandedCover P w) (j : Fin C.count) :
    DecidableEq (C.system.constraint j).Index := normalizedSystem_indexDecidableEq C.normalized j

def NormalizedExpandedCover.toFinite (C : NormalizedExpandedCover P w) : FiniteExpandedCover P w where
  Variables := C.Variables
  finite := C.finite
  parent := C.parent
  count := C.count
  system := C.system
  covering := C.covering
  compatible := C.compatible

theorem exists_simultaneously_crucial_cover_from_seed
    (D : I → ∀ x, Set (A x)) (hD : ∀ i x, (D i x).Nonempty)
    (seed : FiniteExpandedCover P w) (hseed : 0 < seed.unsatCount D) :
    ∃ C : NormalizedExpandedCover P w, 0 < C.toFinite.unsatCount D ∧
      (∀ F : FiniteExpandedCover P w, 0 < F.unsatCount D → C.toFinite.unsatCount D ≤ F.unsatCount D) ∧
      ∀ i, C.system.restrictedSolutions (fun y => D i (C.parent y)) = ∅ →
        C.system.IsCrucial (fun y => w (C.parent y)) (fun y => D i (C.parent y)) := by
  classical
  obtain ⟨C, hCpos, hCmin⟩ := FiniteExpandedCover.exists_minimal_positive_unsatCount D seed hseed
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hCpos
  have hiEmpty := (C.mem_unsatIndices D i).mp hi
  obtain ⟨l, Q, hcover, hcr, hcompat⟩ := C.system.exists_crucial_expanded
    (fun y => w (C.parent y)) C.compatible (fun y => D i (C.parent y))
    (fun y => hD i (C.parent y)) hiEmpty
  let R : FiniteExpandedCover C.system (fun y => w (C.parent y)) := {
    Variables := C.Variables
    finite := C.finite
    parent := id
    count := l
    system := Q.system
    covering := hcover
    compatible := hcompat
  }
  let E : NormalizedExpandedCover P w := {
    Variables := C.Variables
    finite := C.finite
    decidableEq := inferInstance
    parent := C.parent
    count := l
    normalized := Q
    covering := C.covering.trans hcover
    compatible := hcompat
  }
  letI : ∀ j, DecidableEq (E.toFinite.system.constraint j).Index :=
    fun j => normalizedSystem_indexDecidableEq Q j
  have hEpos : 0 < E.toFinite.unsatCount D := by
    apply Finset.card_pos.mpr
    let j : Fin l := Classical.choice hcr.nonempty
    exact ⟨i, (E.toFinite.mem_unsatIndices D i).mpr (hcr.constraint j).unsatisfiable⟩
  have hEmin : ∀ F : FiniteExpandedCover P w, 0 < F.unsatCount D →
      E.toFinite.unsatCount D ≤ F.unsatCount D := by
    intro F hF
    exact (C.comp_unsatCount_le D R).trans (hCmin F hF)
  refine ⟨E, hEpos, hEmin, ?_⟩
  exact E.toFinite.crucial_all_unsat_of_minimal D (Q.scope_injective) hEmin i hcr

theorem exists_simultaneously_crucial_cover [Fintype X] [DecidableEq X]
    (D : I → ∀ x, Set (A x)) (hD : ∀ i x, (D i x).Nonempty)
    (hP : ∀ j, (P.constraint j).Compatible w)
    (hunsat : ∃ i, P.restrictedSolutions (D i) = ∅) :
    ∃ C : NormalizedExpandedCover P w, 0 < C.toFinite.unsatCount D ∧
      (∀ F : FiniteExpandedCover P w, 0 < F.unsatCount D → C.toFinite.unsatCount D ≤ F.unsatCount D) ∧
      ∀ i, C.system.restrictedSolutions (fun y => D i (C.parent y)) = ∅ →
        C.system.IsCrucial (fun y => w (C.parent y)) (fun y => D i (C.parent y)) := by
  classical
  obtain ⟨i, hi⟩ := hunsat
  obtain ⟨l, Q, hcover, hcr, hcompat⟩ := P.exists_crucial_expanded w hP (D i) (hD i) hi
  let seed : FiniteExpandedCover P w := {
    Variables := X
    finite := inferInstance
    parent := id
    count := l
    system := Q.system
    covering := hcover
    compatible := hcompat
  }
  have hseed : 0 < seed.unsatCount D := by
    apply Finset.card_pos.mpr
    let j : Fin l := Classical.choice hcr.nonempty
    exact ⟨i, (seed.mem_unsatIndices D i).mpr (hcr.constraint j).unsatisfiable⟩
  exact exists_simultaneously_crucial_cover_from_seed D hD seed hseed

end ImpDichotomy.CSP.Heterogeneous
