import ImpDichotomy.CSP.ThirdCopyCongruenceProgress
import ImpDichotomy.CSP.RetractedConstraintPredicates
import ImpDichotomy.CSP.CrucialConstraintAntichain

/-!
# Actual T1(T3) retains every renamed original constraint

Source 8.24 supplies an equivalent parent image of each original crucial
constraint. A copied-cover source is excluded by actual strict cover
weakening; a binary-link source is excluded by its literal reflexivity.
Thus the retained constraint has the actual original source index, and
the exact parent section lifts equivalence back to the physical names.
The actual crucial predicate antichain then proves that every T1
constraint weaker than one renamed original is equivalent to it.
This is the retention step at the start of source 9.14's proof.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra

variable {X : Type} {A : X → Type} {m n k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
  {Q : System (ComponentCopy.Variable (F.componentMinVariables root))
    (fun y => A (ComponentCopy.parent (F.componentMinVariables root) y)) n}
  [∀ j,DecidableEq (Q.constraint j).Index]

theorem third_original_retained
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (selected : Fin m) :
    ∃ j : Fin n,(Q.constraint j).SemanticallyEquivalent
      (ComponentCopy.originalConstraint P (F.componentMinVariables root) (F.componentList root) selected) := by
  classical
  let parent := ComponentCopy.parent (F.componentMinVariables root)
  have hQzero : Q.restrictedSolutions (fun y => D (parent y))=∅ :=
    (hQ.constraint (Classical.choice hQ.nonempty)).unsatisfiable
  have hcoverP : ExpandedCovering P parent Q :=
    (F.thirdCoverSystem_expanded root hk hcycle hinj).trans hcover
  obtain ⟨j,_,_,heqParent⟩ := hP.every_constraint_occurs_semantically hcoverP hcompatible hQzero selected
  obtain ⟨_,s,hweak⟩ := hQ.identity_cover_constraint_weakening hcover j
  revert hweak
  refine Fin.addCases ?_ ?_ s
  · intro s
    refine Fin.addCases ?_ ?_ s
    · intro i hweak
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_original] at hweak
      have himplies : (P.constraint i).predicate⊆(P.constraint selected).predicate := by
        intro a ha
        have hren := ((P.constraint i).renamed_pullback_satisfies_iff parent
          (ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) i)
          (ComponentCopy.parent_renameFor _ _ _) a).mpr ha
        have hnew : a∈((Q.constraint j).pushForward parent).predicate := @hweak.2 (fun y => a (parent y)) hren
        rwa [heqParent] at hnew
      have hi : i=selected := hP.index_eq_of_predicate_implication himplies
      subst i
      refine ⟨j,?_⟩
      exact Constraint.equivalent_renamed_of_parent_equivalent parent
        (ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) selected)
        (ComponentCopy.parent_renameFor _ _ _) (Q.constraint j) (P.constraint selected) hweak heqParent
    · intro i hweak
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_covered] at hweak
      let old := (F.componentList root).get i
      have himplies : (P.constraint old).predicate⊆(P.constraint selected).predicate := by
        intro a ha
        have hcovered : ((P.constraint old).withRelation (F.constraintCover old)).Satisfies a :=
          (F.constraintCover_strict old).le ha
        have hren := (((P.constraint old).withRelation (F.constraintCover old)).renamed_pullback_satisfies_iff
          parent (ComponentCopy.copy (F.componentMinVariables root)) (ComponentCopy.parent_copy _) a).mpr hcovered
        have hnew : a∈((Q.constraint j).pushForward parent).predicate := @hweak.2 (fun y => a (parent y)) hren
        rwa [heqParent] at hnew
      have hold : old=selected := hP.index_eq_of_predicate_implication himplies
      apply False.elim
      apply ((P.constraint old).withRelation_weakerThan_of_strict (hinj old) (F.constraintCover_strict old)).2
      intro a ha
      have hren := (((P.constraint old).withRelation (F.constraintCover old)).renamed_pullback_satisfies_iff
        parent (ComponentCopy.copy (F.componentMinVariables root)) (ComponentCopy.parent_copy _) a).mpr ha
      have hnew : a∈((Q.constraint j).pushForward parent).predicate := @hweak.2 (fun y => a (parent y)) hren
      rw [heqParent,←hold] at hnew
      exact hnew
  · intro i hweak
    rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_link] at hweak
    apply False.elim
    apply (hP.constraint selected).not_universally_satisfied
    intro a
    have hlink : (ComponentCopy.linkConstraint (F.componentMinVariables root)
        ((F.componentLinks root hk hcycle).get i)).Satisfies (fun y => a (parent y)) :=
      (F.componentLinks_valid root hk hcycle _ (List.get_mem _ i)).1 _
    have hnew : a∈((Q.constraint j).pushForward parent).predicate := @hweak.2 (fun y => a (parent y)) hlink
    rwa [heqParent] at hnew

theorem third_original_weakening_equivalent
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (i : Fin m) (j : Fin n)
    (hweak : (Q.constraint j).WeakerOrEquivalent
      (ComponentCopy.originalConstraint P (F.componentMinVariables root) (F.componentList root) i)) :
    (Q.constraint j).SemanticallyEquivalent
      (ComponentCopy.originalConstraint P (F.componentMinVariables root) (F.componentList root) i) := by
  obtain ⟨retained,hretain⟩ := F.third_original_retained root hk hcycle hinj D hP hcover hQ hcompatible i
  have himplies : (Q.constraint retained).predicate⊆(Q.constraint j).predicate := by
    rw [hretain]
    exact hweak.2
  have heq := hQ.index_eq_of_predicate_implication himplies
  exact heq ▸ hretain

end ImpDichotomy.CSP.Heterogeneous.ForkData
