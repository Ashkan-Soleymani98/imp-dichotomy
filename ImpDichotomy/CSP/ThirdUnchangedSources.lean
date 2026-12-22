import ImpDichotomy.CSP.ThirdUnchangedForks

/-!
# Actual T3 congruence sources at names outside MinVar

An unchanged original gives the exact old congruence. A copied least
cover gives a strict extension of an actual old component congruence,
which is adjacent to no old minimum at this name. The binary links
cannot contain this physical name. This is the literal table-source
classification needed for source 9.14 outside MinVar.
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

theorem third_other_cover_strict
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (x : X) (hx : x∉F.componentMinVariables root) (u : OccurrenceAt Q (.inl x))
    (hinjQ : Function.Injective (Q.constraint u.val.constraint).scope)
    (j : Fin m)
    (hweak : (Q.constraint u.val.constraint).WeakerOrEquivalent
      (ComponentCopy.coveredConstraint P (F.componentMinVariables root) F.constraintCover j)) :
    ∃ p : OccurrenceAt P x,p.val.constraint=j ∧ F.congruenceAt p<G.congruenceAt u := by
  classical
  obtain ⟨i,hi⟩ := hweak.1 (show Sum.inl x∈(Q.constraint u.val.constraint).scopeVariables from
    ⟨u.val.argument,u.property⟩)
  have hix : (P.constraint j).scope i=x := by
    have h := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi
    simpa only [ComponentCopy.coveredConstraint,Constraint.renameVariables,ComponentCopy.parent_copy] using h
  let p : OccurrenceAt P x := ⟨⟨j,i⟩,hix⟩
  have hstrict : (P.constraint j).semanticFork ((P.constraint j).scope i)⊂
      ((P.constraint j).withRelation (F.constraintCover j)).semanticFork ((P.constraint j).scope i) := by
    rw [←(P.constraint j).coordinateFork_eq_semanticFork (hinjP j) i]
    have hcover := ((P.constraint j).withRelation (F.constraintCover j)).coordinateFork_eq_semanticFork (hinjP j) i
    change coordinateFork (F.constraintCover j) i=
      ((P.constraint j).withRelation (F.constraintCover j)).semanticFork ((P.constraint j).scope i) at hcover
    rw [←hcover]
    exact (F.critical j).coordinateFork_ssubset_cover (F.constraintCover_strict j)
      (F.constraintCover_least j) i (F.rectangular j i)
  have hstrictx : (P.constraint j).semanticFork x⊂
      ((P.constraint j).withRelation (F.constraintCover j)).semanticFork x :=
    Eq.mp (congrArg (fun z => (P.constraint j).semanticFork z⊂
      ((P.constraint j).withRelation (F.constraintCover j)).semanticFork z) hix) hstrict
  have heqOld : congruencePairs (F.congruenceAt p)=(P.constraint j).semanticFork x := by
    ext ab
    exact F.congruenceAt_iff_semanticFork p (hinjP j) ab.1 ab.2
  have heqNew : congruencePairs (G.congruenceAt u)=(Q.constraint u.val.constraint).semanticFork (.inl x) := by
    ext ab
    exact G.congruenceAt_iff_semanticFork u hinjQ ab.1 ab.2
  have hstrictPair : congruencePairs (F.congruenceAt p)⊂congruencePairs (G.congruenceAt u) := by
    rw [heqOld,heqNew]
    apply hstrictx.trans_le
    have hsem := Constraint.semanticFork_mono hweak.2 (.inl x)
    rw [ComponentCopy.coveredConstraint,ComponentCopy.semanticFork_renamed_other _ _ x hx] at hsem
    exact hsem
  refine ⟨p,rfl,lt_iff_le_and_ne.mpr ⟨?_,?_⟩⟩
  · intro a b hab
    exact hstrictPair.le (show (a,b)∈congruencePairs (F.congruenceAt p) from hab)
  · intro heq
    exact hstrictPair.ne (congrArg congruencePairs heq)

theorem third_other_congruence_sources
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : X) (hx : x∉F.componentMinVariables root) :
    ∀ a∈G.coordinateCongruences (.inl x),a∈F.coordinateCongruences x ∨
      ∃ b∈F.coordinateCongruences x,b<a ∧ ∀ d∈F.firstCharacteristic x,¬AreAdjacent b d := by
  rintro a ⟨u,rfl⟩
  obtain ⟨_,s,hweak⟩ := hQ.identity_cover_constraint_weakening hcover u.val.constraint
  revert hweak
  refine Fin.addCases ?_ ?_ s
  · intro s
    refine Fin.addCases ?_ ?_ s
    · intro j hweak
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_original] at hweak
      have heq := F.third_original_weakening_equivalent root hk hcycle hinjP D hP hcover hQ hcompatible
        j u.val.constraint hweak
      obtain ⟨i,hi⟩ := hweak.1 (show Sum.inl x∈(Q.constraint u.val.constraint).scopeVariables from
        ⟨u.val.argument,u.property⟩)
      have hix : (P.constraint j).scope i=x := by
        have h := congrArg (ComponentCopy.parent (F.componentMinVariables root)) hi
        simpa only [ComponentCopy.originalConstraint,Constraint.renameVariables,ComponentCopy.parent_renameFor] using h
      let p : OccurrenceAt P x := ⟨⟨j,i⟩,hix⟩
      apply Or.inl
      refine ⟨p,?_⟩
      apply OperationCongruence.ext
      intro a b
      rw [F.congruenceAt_iff_semanticFork p (hinjP j) a b,
        G.congruenceAt_iff_semanticFork u (hinjQ u.val.constraint) a b,
        Constraint.semanticFork_eq_of_predicate_eq heq,F.semanticFork_original_other root j x hx]
    · intro j hweak
      rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_covered] at hweak
      obtain ⟨p,hpj,hstrict⟩ := F.third_other_cover_strict root G hinjP x hx u
        (hinjQ u.val.constraint) _ hweak
      have hp : p.val.constraint∈F.componentConstraints root := by
        rw [hpj]
        exact (F.mem_componentList root _).mp (List.get_mem _ j)
      exact Or.inr ⟨F.congruenceAt p,⟨p,rfl⟩,hstrict,
        F.component_other_congruence_not_adjacent_minimum root hx p hp⟩
  · intro j hweak
    rw [thirdCoverSystem,componentCopySystem,ComponentCopy.system_link] at hweak
    obtain ⟨i,hi⟩ := hweak.1 (show Sum.inl x∈(Q.constraint u.val.constraint).scopeVariables from
      ⟨u.val.argument,u.property⟩)
    let entry := (F.componentLinks root hk hcycle).get j
    change ![Sum.inl entry.1.val,Sum.inr entry.1] i=Sum.inl x at hi
    fin_cases i
    · exact False.elim (hx (Sum.inl.inj hi ▸ entry.1.property))
    · cases hi

end ImpDichotomy.CSP.Heterogeneous.ForkData
