import ImpDichotomy.CSP.CrucialConstraintAntichain
import ImpDichotomy.CSP.RetractedConstraintPredicates
import ImpDichotomy.CSP.SplitCongruenceTables
import ImpDichotomy.CSP.ExpandedCoverComposition

/-!
# T1 after T2 retains every actual renamed original constraint

Actual source8.24 gives an equivalent parent image.  Cruciality excludes
an added reflexive pair table as its source and forces its original index
to be the selected one.  Its actual section of the split parent map then
lifts parent-image equivalence to equivalence of physical predicates.
The crucial predicate antichain also proves that every Q constraint
weaker than an original renamed constraint is already equivalent to it.
Only the newly added binary constraints can be weakened in T1(T2), as
used in source9.12.  No retention or predicate-equivalence premise is given.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra

variable {X : Type} {A : X → Type} {m n k : ℕ} [DecidableEq X]
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]
    {x : X} (p q : OccurrenceAt P x)
    {Q : System (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y)) n}
    [∀ j, DecidableEq (Q.constraint j).Index]

theorem split_original_retained
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (SplitVariable.parent x y)))
    (selected : Fin m) :
    ∃ j : Fin n, (Q.constraint j).SemanticallyEquivalent
      (SplitVariable.renamedConstraint P x (F.splitSide x (F.congruenceAt q)) selected) := by
  classical
  have hQunsat : Q.restrictedSolutions (fun y => D (SplitVariable.parent x y)) = ∅ :=
    (hQ.constraint (Classical.choice hQ.nonempty)).unsatisfiable
  have hcoverP : ExpandedCovering P (SplitVariable.parent x) Q :=
    (F.splitSystem_expanded p q hinj).trans hcover
  obtain ⟨j, _, _, heqParent⟩ :=
    hP.every_constraint_occurs_semantically hcoverP hcompatible hQunsat selected
  obtain ⟨_, r, hweak⟩ := hQ.identity_cover_constraint_weakening hcover j
  revert hweak
  refine Fin.addCases ?_ ?_ r
  · intro i hweak
    rw [splitSystem, SplitVariable.system_constraint_original] at hweak
    have himplies : (P.constraint i).predicate ⊆ (P.constraint selected).predicate := by
      intro a ha
      have hren : (SplitVariable.renamedConstraint P x (F.splitSide x (F.congruenceAt q)) i).Satisfies
          (fun y => a (SplitVariable.parent x y)) :=
        ((P.constraint i).renamed_pullback_satisfies_iff (SplitVariable.parent x)
          (SplitVariable.rename x (F.splitSide x (F.congruenceAt q) i))
          (SplitVariable.parent_rename x _) a).mpr ha
      have hnew : a ∈ ((Q.constraint j).pushForward (SplitVariable.parent x)).predicate :=
        @hweak.2 (fun y => a (SplitVariable.parent x y)) hren
      rwa [heqParent] at hnew
    have hi : i = selected := hP.index_eq_of_predicate_implication himplies
    subst i
    refine ⟨j, ?_⟩
    exact Constraint.equivalent_renamed_of_parent_equivalent (SplitVariable.parent x)
      (SplitVariable.rename x (F.splitSide x (F.congruenceAt q) selected))
      (SplitVariable.parent_rename x _) (Q.constraint j) (P.constraint selected) hweak heqParent
  · intro i hweak
    rw [splitSystem, SplitVariable.system_constraint_pair] at hweak
    apply False.elim
    apply (hP.constraint selected).not_universally_satisfied
    intro a
    have hpair : (SplitVariable.pairConstraint x ((F.splitTables p q).get i)).Satisfies
        (fun y => a (SplitVariable.parent x y)) :=
      F.splitTables_reflexive p q _ (List.get_mem _ i) (a x)
    have hnew : a ∈ ((Q.constraint j).pushForward (SplitVariable.parent x)).predicate :=
      @hweak.2 (fun y => a (SplitVariable.parent x y)) hpair
    rwa [heqParent] at hnew

theorem split_original_weakening_equivalent
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (SplitVariable.parent x y)))
    (i : Fin m) (j : Fin n)
    (hweak : (Q.constraint j).WeakerOrEquivalent
      (SplitVariable.renamedConstraint P x (F.splitSide x (F.congruenceAt q)) i)) :
    (Q.constraint j).SemanticallyEquivalent
      (SplitVariable.renamedConstraint P x (F.splitSide x (F.congruenceAt q)) i) := by
  obtain ⟨retained, hretained⟩ := F.split_original_retained p q hinj D hP hcover hQ hcompatible i
  have himplies : (Q.constraint retained).predicate ⊆ (Q.constraint j).predicate := by
    rw [hretained]
    exact hweak.2
  have heq := hQ.index_eq_of_predicate_implication himplies
  exact heq ▸ hretained

end ImpDichotomy.CSP.Heterogeneous.ForkData
