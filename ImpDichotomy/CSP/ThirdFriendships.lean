import ImpDichotomy.CSP.ThirdCharacteristicComparisons
import ImpDichotomy.CSP.ConstraintFriendships

/-!
# Stable old variables cannot befriend both a T3 child and its parent

At a stable selected variable there are no outside occurrences, hence
no binary links; its old name cannot share a table with any fresh name.
A stable unselected variable does not occur in the chosen component,
and therefore cannot share a table with an old selected name. Actual
identity-cover friendship transport carries both exclusions through T1.
This is source 9.14(4), with literal physical names and table scopes.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m n k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
  {Q : System (ComponentCopy.Variable (F.componentMinVariables root))
    (fun y => A (ComponentCopy.parent (F.componentMinVariables root) y)) n}

theorem stable_component_occurrence_implies_minVar
    {y : X} (hstable : F.IsStable y) (p : OccurrenceAt P y)
    (hp : p.val.constraint∈F.componentConstraints root) : y∈F.componentMinVariables root := by
  obtain ⟨c,hc,_⟩ := F.exists_firstCharacteristic_below p
  obtain ⟨q,hqc⟩ := hc.1
  have hqmin : F.congruenceAt q∈F.firstCharacteristic y := hqc.symm ▸ hc
  have hqcomp := F.adjacent_occurrence_in_component p q hp
    (hstable _ ⟨p,rfl⟩ _ ⟨q,rfl⟩)
  exact (F.mem_componentMinVariables root y).mpr ⟨q,hqcomp,hqmin⟩

private theorem third_unselected_old_friend_selected_implies_component
    (y : X) (hy : y∉F.componentMinVariables root) (x : F.componentMinVariables root)
    (hfriend : (F.thirdCoverSystem root hk hcycle).Friends (.inl y) (.inl x.val)) :
    ∃ p : OccurrenceAt P y,p.val.constraint∈F.componentConstraints root := by
  classical
  rcases hfriend with heq | ⟨j,⟨i,hi⟩,⟨i',hi'⟩⟩
  · exact (hy (Sum.inl.inj heq ▸ x.property)).elim
  · revert i i'
    refine Fin.addCases ?_ ?_ j
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro j
        rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_original]
        intro i hi i' hi'
        have hj : j∈F.componentList root := by
          by_contra hj
          change ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j
            ((P.constraint j).scope i')=Sum.inl x.val at hi'
          rw [ComponentCopy.renameFor,if_neg hj] at hi'
          have hparent := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi'
          simp only [ComponentCopy.parent_copy] at hparent
          change (P.constraint j).scope i'=x.val at hparent
          rw [hparent,ComponentCopy.copy_selected _ x] at hi'
          cases hi'
        have hiy : (P.constraint j).scope i=y := by
          have hparent := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi
          simpa only [ComponentCopy.originalConstraint,Constraint.renameVariables,ComponentCopy.parent_renameFor]
            using hparent
        exact ⟨⟨⟨j,i⟩,hiy⟩,(F.mem_componentList root j).mp hj⟩
      · intro j
        rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_covered]
        intro i hi i' hi'
        change ComponentCopy.copy (F.componentMinVariables root)
          ((P.constraint ((F.componentList root).get j)).scope i')=Sum.inl x.val at hi'
        have hparent := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi'
        simp only [ComponentCopy.parent_copy] at hparent
        change (P.constraint ((F.componentList root).get j)).scope i'=x.val at hparent
        rw [hparent,ComponentCopy.copy_selected _ x] at hi'
        cases hi'
    · intro j
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_link]
      intro i hi i' hi'
      let entry := (F.componentLinks root hk hcycle).get j
      change ![Sum.inl entry.1.val,Sum.inr entry.1] i=Sum.inl y at hi
      fin_cases i
      · exact (hy (Sum.inl.inj hi ▸ entry.1.property)).elim
      · cases hi

private theorem third_selected_stable_not_friend_fresh
    (y x : F.componentMinVariables root) (hstable : F.IsStable y.val) :
    ¬(F.thirdCoverSystem root hk hcycle).Friends (.inl y.val) (.inr x) := by
  classical
  rintro (heq | ⟨j,⟨i,hi⟩,⟨i',hi'⟩⟩)
  · cases heq
  · revert i i'
    refine Fin.addCases ?_ ?_ j
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro j
        rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_original]
        intro i hi i' hi'
        by_cases hj : j∈F.componentList root
        · change ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j
            ((P.constraint j).scope i')=Sum.inr x at hi'
          rw [ComponentCopy.renameFor,if_pos hj] at hi'
          cases hi'
        · change ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j
            ((P.constraint j).scope i)=Sum.inl y.val at hi
          rw [ComponentCopy.renameFor,if_neg hj] at hi
          have hparent := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi
          simp only [ComponentCopy.parent_copy] at hparent
          change (P.constraint j).scope i=y.val at hparent
          rw [hparent,ComponentCopy.copy_selected _ y] at hi
          cases hi
      · intro j
        rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_covered]
        intro i hi i' hi'
        change ComponentCopy.copy (F.componentMinVariables root)
          ((P.constraint ((F.componentList root).get j)).scope i)=Sum.inl y.val at hi
        have hparent := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi
        simp only [ComponentCopy.parent_copy] at hparent
        change (P.constraint ((F.componentList root).get j)).scope i=y.val at hparent
        rw [hparent,ComponentCopy.copy_selected _ y] at hi
        cases hi
    · intro j
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_link]
      intro i hi i' hi'
      let entry := (F.componentLinks root hk hcycle).get j
      change ![Sum.inl entry.1.val,Sum.inr entry.1] i=Sum.inl y.val at hi
      have he : entry.1=y := by
        fin_cases i
        · exact Subtype.ext (Sum.inl.inj hi)
        · cases hi
      rcases F.componentLinks_sources root hk hcycle entry (List.get_mem _ j) with
        ⟨z,p,hp,hentry⟩ | ⟨z,p,hp,_,hentry⟩
      all_goals
        have hzy : z=y := (congrArg Sigma.fst hentry).symm.trans he
        subst z
        exact hp (F.adjacent_occurrence_in_component (F.minComponentOccurrence root y) p
          (F.minComponentOccurrence_inside root y) (hstable _ ⟨_,rfl⟩ _ ⟨p,rfl⟩))

theorem third_stable_not_friend_child_and_parent
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (y : X) (hstable : F.IsStable y) (x : F.componentMinVariables root) :
    ¬(Q.Friends (.inl y) (.inr x) ∧ Q.Friends (.inl y) (.inl x.val)) := by
  rintro ⟨hchild,hparent⟩
  have hchild' : (F.thirdCoverSystem root hk hcycle).Friends (.inl y) (.inr x) :=
    hcover.friend_parents hchild
  have hparent' : (F.thirdCoverSystem root hk hcycle).Friends (.inl y) (.inl x.val) :=
    hcover.friend_parents hparent
  by_cases hy : y∈F.componentMinVariables root
  · exact F.third_selected_stable_not_friend_fresh root hk hcycle ⟨y,hy⟩ x hstable hchild'
  · obtain ⟨p,hp⟩ := F.third_unselected_old_friend_selected_implies_component root hk hcycle y hy x hparent'
    exact hy (F.stable_component_occurrence_implies_minVar root hstable p hp)

end ImpDichotomy.CSP.Heterogeneous.ForkData
