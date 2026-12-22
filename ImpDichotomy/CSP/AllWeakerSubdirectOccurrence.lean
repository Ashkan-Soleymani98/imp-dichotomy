import ImpDichotomy.CSP.CrucialOccurrences

/-! # Original relation occurrences forced by all-weaker subdirectness

The simultaneous weakening in source 9.15 is a literal conjunction over
every original constraint. If all its solutions are subdirect, an actual
expanded cover with nonsubdirect solutions must contain an unchanged
original predicate. Injective scopes and no dummy arguments identify its
whole relation through an actual argument equivalence.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra Relations

variable {X Y : Type} {A : X → Type} {m l k : ℕ}

def System.solutionsAfterAllWeakenings (P : System X A m)
    (w : ∀ x, (Fin k → A x) → A x) : Set (∀ x, A x) :=
  {a | ∀ j, a ∈ (P.constraint j).allWeaker w}

theorem ExpandedCovering.subdirect_of_all_strict
    {P : System X A m} {parent : Y → X}
    {Q : System Y (fun y => A (parent y)) l}
    {w : ∀ x, (Fin k → A x) → A x}
    (hcover : ExpandedCovering P parent Q)
    (hcompat : ∀ j,(Q.constraint j).Compatible (fun y => w (parent y)))
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings w))
    (hstrict : ∀ j r,(Q.constraint j).pushForward parent |>.WeakerOrEquivalent
      (P.constraint r) → ¬((Q.constraint j).pushForward parent).SemanticallyEquivalent
        (P.constraint r)) : IsSubdirectRelation Q.Solutions := by
  intro y b
  obtain ⟨a,ha,hay⟩ := hsub (parent y) b
  refine ⟨fun z => a (parent z),?_,hay⟩
  intro j
  rcases hcover.constraint j with ⟨_,r,hweak⟩ | ⟨_,href⟩
  · apply ha r ((Q.constraint j).pushForward parent)
      ((Q.constraint j).pushForward_compatible parent w (hcompat j))
    refine ⟨hweak,?_⟩
    intro hback
    exact hstrict j r hweak (Set.Subset.antisymm hback hweak.2)
  · exact href a

theorem ExpandedCovering.exists_original_predicate_of_not_subdirect
    {P : System X A m} {parent : Y → X}
    {Q : System Y (fun y => A (parent y)) l}
    {w : ∀ x, (Fin k → A x) → A x}
    (hcover : ExpandedCovering P parent Q)
    (hcompat : ∀ j,(Q.constraint j).Compatible (fun y => w (parent y)))
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings w))
    (hnot : ¬IsSubdirectRelation Q.Solutions) :
    ∃ j r,Function.Injective ((Q.constraint j).pushForward parent).scope ∧
      ((Q.constraint j).pushForward parent).WeakerOrEquivalent (P.constraint r) ∧
      ((Q.constraint j).pushForward parent).SemanticallyEquivalent (P.constraint r) := by
  classical
  by_contra hnone
  apply hnot
  intro y b
  obtain ⟨a,ha,hay⟩ := hsub (parent y) b
  refine ⟨fun z => a (parent z),?_,hay⟩
  intro j
  rcases hcover.constraint j with ⟨hinj,r,hweak⟩ | ⟨_,href⟩
  · apply ha r ((Q.constraint j).pushForward parent)
      ((Q.constraint j).pushForward_compatible parent w (hcompat j))
    refine ⟨hweak,?_⟩
    intro hback
    exact hnone ⟨j,r,hinj,hweak,Set.Subset.antisymm hback hweak.2⟩
  · exact href a

theorem ExpandedCovering.exists_original_relation_of_not_subdirect
    [∀ x,Nonempty (A x)] {P : System X A m}
    [∀ j,DecidableEq (P.constraint j).Index]
    {parent : Y → X} {Q : System Y (fun y => A (parent y)) l}
    {w : ∀ x, (Fin k → A x) → A x}
    (hcover : ExpandedCovering P parent Q)
    (hcompat : ∀ j,(Q.constraint j).Compatible (fun y => w (parent y)))
    (hinj : ∀ r,Function.Injective (P.constraint r).scope)
    (hno : ∀ r,NoDummy (P.constraint r).relation)
    (hsub : IsSubdirectRelation (P.solutionsAfterAllWeakenings w))
    (hnot : ¬IsSubdirectRelation Q.Solutions) :
    ∃ j r,Nonempty ((P.constraint r).EquivalentByArguments
      ((Q.constraint j).pushForward parent)) := by
  obtain ⟨j,r,hinjQ,hweak,heq⟩ :=
    hcover.exists_original_predicate_of_not_subdirect hcompat hsub hnot
  exact ⟨j,r,(P.constraint r).exists_equivalentByArguments
    ((Q.constraint j).pushForward parent) (hinj r) hinjQ (hno r) hweak heq⟩

end ImpDichotomy.CSP.Heterogeneous
