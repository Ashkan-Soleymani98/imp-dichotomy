import ImpDichotomy.CSP.ComponentCopyForkReadback
import ImpDichotomy.CSP.ThirdCoverSystems

/-!
# Actual strict fork growth above a copied T3 cover

For every actual T1 constraint weaker than a copied least cover and
containing a fresh selected name, scope inclusion constructs a concrete
old occurrence at its parent. The checked source-8.10 strict fork growth
of that least cover, exact copied semantic-fork readback, and actual
predicate implication force a strict old-to-new congruence inclusion.
This is the covered-table branch of source 9.14's new-variable progress.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m n k : ℕ} [DecidableEq X] [∀ x,Nonempty (A x)]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  (selected : Finset X)
  {Q : System (ComponentCopy.Variable selected) (fun y => A (ComponentCopy.parent selected y)) n}
  [∀ j,DecidableEq (Q.constraint j).Index]
  (G : ForkData Q (fun y => w (ComponentCopy.parent selected y)))

theorem exists_old_strict_congruence_of_copied_cover_weakening
    (x : selected) (u : OccurrenceAt Q (.inr x))
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (hinjQ : Function.Injective (Q.constraint u.val.constraint).scope)
    (j : Fin m)
    (hweak : (Q.constraint u.val.constraint).WeakerOrEquivalent
      (ComponentCopy.coveredConstraint P selected F.constraintCover j)) :
    ∃ p : OccurrenceAt P x.val,p.val.constraint=j ∧
      congruencePairs (F.congruenceAt p)⊂congruencePairs (G.congruenceAt u) := by
  classical
  obtain ⟨i,hi⟩ := hweak.1 (show Sum.inr x∈(Q.constraint u.val.constraint).scopeVariables from
    ⟨u.val.argument,u.property⟩)
  change ComponentCopy.copy selected ((P.constraint j).scope i)=Sum.inr x at hi
  have hix : (P.constraint j).scope i=x.val := by
    have h := congrArg (ComponentCopy.parent selected) hi
    simpa only [ComponentCopy.parent_copy] using h
  let p : OccurrenceAt P x.val := ⟨⟨j,i⟩,hix⟩
  have hstrict : (P.constraint j).semanticFork ((P.constraint j).scope i)⊂
      ((P.constraint j).withRelation (F.constraintCover j)).semanticFork ((P.constraint j).scope i) := by
    rw [←(P.constraint j).coordinateFork_eq_semanticFork (hinjP j) i]
    have hcover := ((P.constraint j).withRelation (F.constraintCover j)).coordinateFork_eq_semanticFork (hinjP j) i
    change coordinateFork (F.constraintCover j) i=
      ((P.constraint j).withRelation (F.constraintCover j)).semanticFork ((P.constraint j).scope i) at hcover
    rw [←hcover]
    exact (F.critical j).coordinateFork_ssubset_cover (F.constraintCover_strict j)
      (F.constraintCover_least j) i (F.rectangular j i)
  have hstrictx : (P.constraint j).semanticFork x.val⊂
      ((P.constraint j).withRelation (F.constraintCover j)).semanticFork x.val :=
    Eq.mp (congrArg (fun z => (P.constraint j).semanticFork z⊂
      ((P.constraint j).withRelation (F.constraintCover j)).semanticFork z) hix) hstrict
  have heqOld : congruencePairs (F.congruenceAt p)=(P.constraint j).semanticFork x.val := by
    ext ab
    exact F.congruenceAt_iff_semanticFork p (hinjP j) ab.1 ab.2
  have heqNew : congruencePairs (G.congruenceAt u)=(Q.constraint u.val.constraint).semanticFork (.inr x) := by
    ext ab
    exact G.congruenceAt_iff_semanticFork u hinjQ ab.1 ab.2
  refine ⟨p,rfl,?_⟩
  rw [heqOld,heqNew]
  apply hstrictx.trans_le
  have hsem := Constraint.semanticFork_mono hweak.2 (.inr x)
  rw [ComponentCopy.coveredConstraint,ComponentCopy.semanticFork_renamed_copy] at hsem
  exact hsem

end ImpDichotomy.CSP.Heterogeneous.ForkData
