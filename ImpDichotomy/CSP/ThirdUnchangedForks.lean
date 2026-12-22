import ImpDichotomy.CSP.ThirdOriginalRetention
import ImpDichotomy.CSP.ThirdOldForkReadback

/-!
# Retained original congruences at T3 names outside MinVar

At a name not selected for copying, both actual renamings have the same
semantic fork. Exact retention of each original constraint therefore
retains every old coordinate congruence. The physical occurrence is
derived from the proper reflexive fork, rather than supplied separately.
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

theorem semanticFork_original_other (j : Fin m) (x : X)
    (hx : x∉F.componentMinVariables root) :
    (ComponentCopy.originalConstraint P (F.componentMinVariables root) (F.componentList root) j).semanticFork
      (.inl x)=(P.constraint j).semanticFork x := by
  classical
  by_cases hj : j∈F.componentList root
  · have heq : ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j=
        Sum.inl := funext (fun _ => if_pos hj)
    simpa only [ComponentCopy.originalConstraint,heq] using
      (ComponentCopy.semanticFork_renamed_old (P.constraint j) (F.componentMinVariables root) x)
  · have heq : ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root) j=
        ComponentCopy.copy (F.componentMinVariables root) := funext (fun _ => if_neg hj)
    simpa only [ComponentCopy.originalConstraint,heq] using
      (ComponentCopy.semanticFork_renamed_other (P.constraint j) (F.componentMinVariables root) x hx)

theorem third_other_coordinateCongruences_retained
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : X) (hx : x∉F.componentMinVariables root) :
    F.coordinateCongruences x⊆G.coordinateCongruences (.inl x) := by
  rintro c ⟨p,rfl⟩
  obtain ⟨j,heq⟩ := F.third_original_retained root hk hcycle hinjP D hP hcover hQ hcompatible p.val.constraint
  have hsem : (Q.constraint j).semanticFork (.inl x)=congruencePairs (F.congruenceAt p) := by
    rw [Constraint.semanticFork_eq_of_predicate_eq heq,F.semanticFork_original_other root p.val.constraint x hx]
    ext ab
    exact (F.congruenceAt_iff_semanticFork p (hinjP p.val.constraint) ab.1 ab.2).symm
  have hocc : Sum.inl x∈(Q.constraint j).scopeVariables :=
    (Q.constraint j).occurs_of_proper_reflexive_semanticFork (.inl x)
      (fun a => by rw [hsem]; exact (F.congruenceAt p).setoid.refl a)
      (fun h => (F.irreducibleAt p).proper (hsem.symm.trans h))
  obtain ⟨i,hi⟩ := hocc
  let u : OccurrenceAt Q (.inl x) := ⟨⟨j,i⟩,hi⟩
  refine ⟨u,?_⟩
  apply OperationCongruence.ext
  intro a b
  rw [G.congruenceAt_iff_semanticFork u (hinjQ j) a b,hsem]
  rfl

omit [DecidableEq X] [∀ x,Nonempty (A x)] [∀ x,Finite (A x)] in
theorem component_other_congruence_not_adjacent_minimum
    {x : X} (hx : x∉F.componentMinVariables root)
    (p : OccurrenceAt P x) (hp : p.val.constraint∈F.componentConstraints root) :
    ∀ d∈F.firstCharacteristic x,¬AreAdjacent (F.congruenceAt p) d := by
  rintro d ⟨⟨q,hq⟩,hmin⟩ hadj
  apply hx
  apply (F.mem_componentMinVariables root x).mpr
  refine ⟨q,?_,?_⟩
  · exact F.adjacent_occurrence_in_component p q hp (hq ▸ hadj)
  · exact hq.symm ▸ (show d∈F.firstCharacteristic x from ⟨⟨q,hq⟩,hmin⟩)

end ImpDichotomy.CSP.Heterogeneous.ForkData
