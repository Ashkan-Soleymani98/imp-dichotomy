import ImpDichotomy.CSP.ThirdOldCongruenceSources

/-!
# Old selected names retain their first T3 characteristic

Every old minimum has an actual occurrence in the chosen component,
using the actual pairwise adjacency of the old minima. Its renamed
original constraint survives T1 and gives the same congruence at the old
name. Conversely every actual new congruence lies above an old one by
the literal original/stable-cover/optimal source classification.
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

theorem third_component_coordinateCongruence_retained
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    {x : X} (p : OccurrenceAt P x) (hp : p.val.constraint∈F.componentConstraints root) :
    F.congruenceAt p∈G.coordinateCongruences (.inl x) := by
  obtain ⟨j,heq⟩ := F.third_original_retained root hk hcycle hinjP D hP hcover hQ hcompatible p.val.constraint
  have hrename : ComponentCopy.renameFor (F.componentMinVariables root) (F.componentList root)
      p.val.constraint=Sum.inl := funext (fun _ => if_pos ((F.mem_componentList root _).mpr hp))
  have hsem : (Q.constraint j).semanticFork (.inl x)=congruencePairs (F.congruenceAt p) := by
    rw [Constraint.semanticFork_eq_of_predicate_eq heq]
    have hread : (ComponentCopy.originalConstraint P (F.componentMinVariables root) (F.componentList root)
        p.val.constraint).semanticFork (.inl x)=(P.constraint p.val.constraint).semanticFork x := by
      simpa only [ComponentCopy.originalConstraint,hrename] using
        ComponentCopy.semanticFork_renamed_old (P.constraint p.val.constraint) (F.componentMinVariables root) x
    rw [hread]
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
  rw [G.congruenceAt_iff_semanticFork u (hinjQ j),hsem]
  rfl

theorem third_old_firstCharacteristic_eq
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : F.componentMinVariables root)
    (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d) :
    G.firstCharacteristic (.inl x.val)=F.firstCharacteristic x.val := by
  apply minimalMembers_eq_of_minima_retained
  · rintro c hc
    obtain ⟨p,hpc⟩ := hc.1
    have hpmin : F.congruenceAt p∈F.firstCharacteristic x.val := hpc.symm ▸ hc
    have hpcomp := F.firstCharacteristic_occurrence_in_component (F.minComponentOccurrence root x) p
      (F.minComponentOccurrence_inside root x) (F.minComponentOccurrence_minimal root x) hpmin hadj
    exact hpc ▸ F.third_component_coordinateCongruence_retained root hk hcycle G hinjP D hP
      hcover hQ hcompatible hinjQ p hpcomp
  · intro a ha
    rcases F.third_old_congruence_sources root hk hcycle G hinjP D hP hcover hQ hcompatible hinjQ x a ha with
      ⟨p,_,rfl⟩ | ⟨p,_,hcover⟩ | ⟨p,_,_,hopt⟩
    · exact ⟨F.congruenceAt p,⟨p,rfl⟩,le_rfl⟩
    · refine ⟨F.congruenceAt p,⟨p,rfl⟩,?_⟩
      intro b c hbc
      exact hcover ((chosenStableCover_strict (F.irreducibleAt p)).le
        (show (b,c)∈congruencePairs (F.congruenceAt p) from hbc))
    · refine ⟨F.congruenceAt (F.minComponentOccurrence root x),⟨_,rfl⟩,?_⟩
      have hle : F.congruenceAt (F.minComponentOccurrence root x)≤F.componentOptimalCongruence root x :=
        fun a b hab => (F.componentOptimalBridge_optimal root x).contains_congruence hab
      exact hle.trans hopt

end ImpDichotomy.CSP.Heterogeneous.ForkData
