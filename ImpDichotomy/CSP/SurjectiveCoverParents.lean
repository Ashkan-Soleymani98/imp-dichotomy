import ImpDichotomy.CSP.FiniteExpandedCovers
import ImpDichotomy.CSP.CrucialInstances

/-!
# Retaining every source variable in an actual finite cover

Adjoin an unused copy of each source variable. Nonempty reduction domains
make this operation preserve every family's satisfiability status. The
parent map becomes onto, which later preserves the properness of copied
strategy steps rather than silently allowing them to disappear.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} [Fintype X] {A : X → Type} {m r : ℕ}
    {P : System X A m} {w : ∀ x, (Fin r → A x) → A x}

def FiniteExpandedCover.withAllParents (C : FiniteExpandedCover P w) : FiniteExpandedCover P w where
  Variables := C.Variables ⊕ X
  finite := inferInstance
  parent := Sum.elim C.parent id
  count := C.count
  system := ⟨fun j => {
    Index := (C.system.constraint j).Index
    enumeration := (C.system.constraint j).enumeration
    scope := fun i => .inl ((C.system.constraint j).scope i)
    relation := (C.system.constraint j).relation
  }⟩
  covering := ⟨fun j => C.covering.constraint j⟩
  compatible := C.compatible

theorem FiniteExpandedCover.withAllParents_surjective (C : FiniteExpandedCover P w) :
    Function.Surjective C.withAllParents.parent := fun x => ⟨.inr x, rfl⟩

theorem FiniteExpandedCover.withAllParents_restricted_nonempty_iff
    (C : FiniteExpandedCover P w) (D : ∀ x, Set (A x)) (hD : ∀ x, (D x).Nonempty) :
    (C.withAllParents.system.restrictedSolutions (fun y => D (C.withAllParents.parent y))).Nonempty ↔
      (C.system.restrictedSolutions (fun y => D (C.parent y))).Nonempty := by
  classical
  constructor
  · rintro ⟨a, ha, haD⟩
    exact ⟨fun y => a (.inl y), ha, fun y => haD (.inl y)⟩
  · rintro ⟨a, ha, haD⟩
    let b : ∀ x, A x := fun x => Classical.choose (hD x)
    let g : ∀ y, A (C.withAllParents.parent y) := fun y =>
      match y with | .inl z => a z | .inr x => b x
    refine ⟨g, ha, ?_⟩
    intro y
    cases y with
    | inl y => exact haD y
    | inr x => exact Classical.choose_spec (hD x)

theorem FiniteExpandedCover.withAllParents_unsatIndices {I : Type} [Fintype I]
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x)) (hD : ∀ i x, (D i x).Nonempty) :
    C.withAllParents.unsatIndices D = C.unsatIndices D := by
  classical
  ext i
  rw [C.withAllParents.mem_unsatIndices, C.mem_unsatIndices]
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  exact not_congr (C.withAllParents_restricted_nonempty_iff (D i) (hD i))

theorem FiniteExpandedCover.withAllParents_unsatCount {I : Type} [Fintype I]
    (C : FiniteExpandedCover P w) (D : I → ∀ x, Set (A x)) (hD : ∀ i x, (D i x).Nonempty) :
    C.withAllParents.unsatCount D = C.unsatCount D :=
  congrArg Finset.card (C.withAllParents_unsatIndices D hD)

end ImpDichotomy.CSP.Heterogeneous
