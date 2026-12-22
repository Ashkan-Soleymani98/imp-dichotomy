import ImpDichotomy.CSP.SplitForkReadback

/-!
# Actual unchanged-variable characteristics in T1(T2)

At an unchanged name, a new constraint cannot originate from an added
binary pair table.  Actual predicate retention identifies its original
coordinate congruence.  Conversely every original congruence occurs in a
retained constraint: its proper reflexive semantic fork forces the actual
physical name to remain in the scope.  Thus the full congruence sets,
both characteristic families, and the actual characteristic are equal,
proving source9.12(2) without a supplied scope or congruence correspondence.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m n k : ℕ} [DecidableEq X] [∀ y, Nonempty (A y)]
    {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ y, Finite (A y)]
    {x : X} (p q : OccurrenceAt P x)
    {Q : System (SplitVariable.Variable x) (fun y => A (SplitVariable.parent x y)) n}
    [∀ j, DecidableEq (Q.constraint j).Index]
    (G : ForkData Q (fun y => w (SplitVariable.parent x y)))

theorem split_other_coordinateCongruences_eq
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (SplitVariable.parent x y)))
    (hinjQ : ∀ j, Function.Injective (Q.constraint j).scope)
    (y : X) (hy : y ≠ x) :
    G.coordinateCongruences (.inr ⟨y, hy⟩) = F.coordinateCongruences y := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨_, r, hweak⟩ := hQ.identity_cover_constraint_weakening hcover u.val.constraint
    revert hweak
    refine Fin.addCases ?_ ?_ r
    · intro i hweak
      rw [splitSystem, SplitVariable.system_constraint_original] at hweak
      have hyQ : Sum.inr ⟨y, hy⟩ ∈ (Q.constraint u.val.constraint).scopeVariables := ⟨u.val.argument, u.property⟩
      obtain ⟨j, hj⟩ := hweak.1 hyQ
      have hjy : (P.constraint i).scope j = y := by
        have h := congrArg (SplitVariable.parent x) hj
        change SplitVariable.parent x
          (SplitVariable.rename x (F.splitSide x (F.congruenceAt q) i) ((P.constraint i).scope j)) = y at h
        simpa only [SplitVariable.parent_rename] using h
      let v : OccurrenceAt P y := ⟨⟨i, j⟩, hjy⟩
      have heq := F.split_original_weakening_equivalent p q hinjP D hP hcover hQ hcompatible i u.val.constraint hweak
      have hcong := F.congruence_eq_of_split_other_equivalent G hy v u
        (F.splitSide x (F.congruenceAt q) i) (hinjP i) (hinjQ u.val.constraint) heq
      exact ⟨v, hcong.symm⟩
    · intro i hweak
      rw [splitSystem, SplitVariable.system_constraint_pair] at hweak
      obtain ⟨j, hj⟩ := hweak.1 (show Sum.inr ⟨y, hy⟩ ∈ (Q.constraint u.val.constraint).scopeVariables from
        ⟨u.val.argument, u.property⟩)
      change (Sum.inl j : SplitVariable.Variable x) = Sum.inr ⟨y, hy⟩ at hj
      cases hj
  · rintro ⟨v, rfl⟩
    obtain ⟨j, heq⟩ := F.split_original_retained p q hinjP D hP hcover hQ hcompatible v.val.constraint
    have hsem : (Q.constraint j).semanticFork (.inr ⟨y, hy⟩) = congruencePairs (F.congruenceAt v) := by
      rw [Constraint.semanticFork_eq_of_predicate_eq heq, SplitVariable.renamedConstraint,
        SplitVariable.semanticFork_renamed_other]
      ext a
      exact (F.congruenceAt_iff_semanticFork v (hinjP v.val.constraint) a.1 a.2).symm
    have hocc : Sum.inr ⟨y, hy⟩ ∈ (Q.constraint j).scopeVariables :=
      (Q.constraint j).occurs_of_proper_reflexive_semanticFork (.inr ⟨y, hy⟩)
        (fun a => by rw [hsem]; exact (F.congruenceAt v).setoid.refl a)
        (fun h => (F.irreducibleAt v).proper (hsem.symm.trans h))
    obtain ⟨i, hi⟩ := hocc
    let u : OccurrenceAt Q (.inr ⟨y, hy⟩) := ⟨⟨j, i⟩, hi⟩
    exact ⟨u, F.congruence_eq_of_split_other_equivalent G hy v u
      (F.splitSide x (F.congruenceAt q) v.val.constraint) (hinjP v.val.constraint) (hinjQ j) heq⟩

theorem split_other_characteristic_eq
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcompatible : ∀ j, (Q.constraint j).Compatible (fun y => w (SplitVariable.parent x y)))
    (hinjQ : ∀ j, Function.Injective (Q.constraint j).scope)
    (y : X) (hy : y ≠ x) : G.characteristic (.inr ⟨y, hy⟩) = F.characteristic y := by
  have hsets := F.split_other_coordinateCongruences_eq p q G hinjP D hP hcover hQ hcompatible hinjQ y hy
  simp only [characteristic, firstCharacteristic, secondCharacteristic, nonAdjacentCandidates, hsets]
  rfl

end ImpDichotomy.CSP.Heterogeneous.ForkData
