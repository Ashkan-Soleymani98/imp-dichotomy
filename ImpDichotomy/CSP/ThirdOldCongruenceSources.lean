import ImpDichotomy.CSP.ThirdOldLinkForks
import ImpDichotomy.CSP.MinimalFamilyRetention

/-!
# Actual congruence sources at the old selected T3 name

An original source at an old selected name must belong to the selected
component, and is retained exactly. Copied covers have no such name.
The only other sources are the actual outside stable-cover links and
the actual common optimal links. No arbitrary coordinate congruence
classification is supplied.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m n k : ℕ} [Fintype X] [DecidableEq X]
  [∀ x,Nonempty (A x)] {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
  {Q : System (ComponentCopy.Variable (F.componentMinVariables root))
    (fun y => A (ComponentCopy.parent (F.componentMinVariables root) y)) n}
  [∀ j,DecidableEq (Q.constraint j).Index]
  (G : ForkData Q (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))

theorem third_old_congruence_sources
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : F.componentMinVariables root) (a : OperationCongruence (w x.val))
    (ha : a∈G.coordinateCongruences (.inl x.val)) :
    (∃ p : OccurrenceAt P x.val,p.val.constraint∈F.componentConstraints root ∧ a=F.congruenceAt p) ∨
    (∃ p : OccurrenceAt P x.val,p.val.constraint∉F.componentConstraints root ∧
      chosenStableCover (F.irreducibleAt p)⊆congruencePairs a) ∨
    (∃ p : OccurrenceAt P x.val,p.val.constraint∉F.componentConstraints root ∧
      ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
        F.congruenceAt p ∧ F.componentOptimalCongruence root x≤a) := by
  classical
  obtain ⟨u,rfl⟩ := ha
  obtain ⟨_,s,hweak⟩ := hQ.identity_cover_constraint_weakening hcover u.val.constraint
  revert hweak
  refine Fin.addCases ?_ ?_ s
  · intro s
    refine Fin.addCases ?_ ?_ s
    · intro j hweak
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_original] at hweak
      obtain ⟨i,hi⟩ := hweak.1 (show Sum.inl x.val∈(Q.constraint u.val.constraint).scopeVariables from
        ⟨u.val.argument,u.property⟩)
      have hj : j∈F.componentList root := by
        by_contra hj
        change ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j
          ((P.constraint j).scope i)=Sum.inl x.val at hi
        rw [ComponentCopy.renameFor,if_neg hj] at hi
        have hparent := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi
        simp only [ComponentCopy.parent_copy] at hparent
        change (P.constraint j).scope i=x.val at hparent
        have hcopy := ComponentCopy.copy_selected (F.componentMinVariables root) x
        rw [hparent,hcopy] at hi
        cases hi
      have hix : (P.constraint j).scope i=x.val := by
        have h := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi
        simpa only [ComponentCopy.originalConstraint,Constraint.renameVariables,ComponentCopy.parent_renameFor] using h
      let p : OccurrenceAt P x.val := ⟨⟨j,i⟩,hix⟩
      have heq := F.third_original_weakening_equivalent root hk hcycle hinjP D hP hcover hQ hcompatible
        j u.val.constraint hweak
      have hrename : ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j=
          Sum.inl := funext (fun _ => if_pos hj)
      have hsem : (Q.constraint u.val.constraint).semanticFork (.inl x.val)=
          (P.constraint j).semanticFork x.val := by
        rw [Constraint.semanticFork_eq_of_predicate_eq heq]
        simpa only [ComponentCopy.originalConstraint,hrename] using
          ComponentCopy.semanticFork_renamed_old (P.constraint j) (F.componentMinVariables root) x.val
      refine Or.inl ⟨p,(F.mem_componentList root j).mp hj,?_⟩
      apply OperationCongruence.ext
      intro a b
      rw [G.congruenceAt_iff_semanticFork u (hinjQ u.val.constraint),
        F.congruenceAt_iff_semanticFork p (hinjP j),hsem]
    · intro j hweak
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_covered] at hweak
      obtain ⟨i,hi⟩ := hweak.1 (show Sum.inl x.val∈(Q.constraint u.val.constraint).scopeVariables from
        ⟨u.val.argument,u.property⟩)
      have hparent := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi
      change ComponentCopy.copy (F.componentMinVariables root)
        ((P.constraint ((F.componentList root).get j)).scope i)=Sum.inl x.val at hi
      simp only [ComponentCopy.coveredConstraint,Constraint.renameVariables,ComponentCopy.parent_copy] at hparent
      change (P.constraint ((F.componentList root).get j)).scope i=x.val at hparent
      rw [hparent,ComponentCopy.copy_selected (F.componentMinVariables root) x] at hi
      cases hi
  · intro j hweak
    rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_link] at hweak
    rcases F.componentLinks_sources root hk hcycle _ (List.get_mem _ j) with
      ⟨y,p,hp,hentry⟩ | ⟨y,p,hp,hbad,hentry⟩
    · rw [hentry] at hweak
      obtain ⟨i,hi⟩ := hweak.1 (show Sum.inl x.val∈(Q.constraint u.val.constraint).scopeVariables from
        ⟨u.val.argument,u.property⟩)
      change ![Sum.inl y.val,Sum.inr y] i=Sum.inl x.val at hi
      fin_cases i
      · have hy : y=x := Subtype.ext (Sum.inl.inj hi)
        subst y
        exact Or.inr (Or.inl ⟨p,hp,G.third_old_link_subset_congruence _ x u (hinjQ u.val.constraint) _
          (chosenStableCover_reflexive (F.irreducibleAt p))
          (fun _ _ h => chosenStableCover_symm (F.irreducibleAt p) h) hweak⟩)
      · cases hi
    · rw [hentry] at hweak
      obtain ⟨i,hi⟩ := hweak.1 (show Sum.inl x.val∈(Q.constraint u.val.constraint).scopeVariables from
        ⟨u.val.argument,u.property⟩)
      change ![Sum.inl y.val,Sum.inr y] i=Sum.inl x.val at hi
      fin_cases i
      · have hy : y=x := Subtype.ext (Sum.inl.inj hi)
        subst y
        have hsub := G.third_old_link_subset_congruence (F.componentMinVariables root) x u
          (hinjQ u.val.constraint) (congruencePairs (F.componentOptimalCongruence root x))
          (fun a => (F.componentOptimalCongruence root x).setoid.refl a)
          (fun _ _ h => (F.componentOptimalCongruence root x).setoid.symm h) hweak
        exact Or.inr (Or.inr ⟨p,hp,hbad,fun a b hab => hsub hab⟩)
      · cases hi

end ImpDichotomy.CSP.Heterogeneous.ForkData
