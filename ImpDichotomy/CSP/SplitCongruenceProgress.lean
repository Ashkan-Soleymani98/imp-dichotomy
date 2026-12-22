import ImpDichotomy.CSP.SplitOriginalForks
import ImpDichotomy.CSP.SplitMerging

/-!
# Actual congruence refinement at the two new T2 variables

Every T1 constraint is classified against its actual T2 source index.
An original source yields a concrete old occurrence on its assigned side.
A stable-cover source yields a strict old-congruence extension, and the
remaining source tables carry congruences distinct from both selected
ones.  The resulting refinement removes the appropriate selected minimal
congruence from each child, giving the strict characteristic decrease of
source9.12(1).  No congruence-list or progress certificate is supplied.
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

private theorem split_refinement_avoiding
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y))
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hinjQ : ∀ j, Function.Injective (Q.constraint j).scope)
    (side : Fin 2) (removed : OperationCongruence (w x))
    (hremoved : removed = F.congruenceAt p ∨ removed = F.congruenceAt q)
    (havoid : ∀ v : OccurrenceAt P x, F.splitSide x (F.congruenceAt q) v.val.constraint = side →
      F.congruenceAt v ≠ removed) :
    ∀ a ∈ G.coordinateCongruences (.inl side), ∃ b ∈ F.coordinateCongruences x,
      b ≤ a ∧ (b = removed → b ≠ a) := by
  rintro a ⟨u, rfl⟩
  obtain ⟨_, r, hweak⟩ := hQ.identity_cover_constraint_weakening hcover u.val.constraint
  revert hweak
  refine Fin.addCases ?_ ?_ r
  · intro j hweak
    rw [splitSystem, SplitVariable.system_constraint_original] at hweak
    obtain ⟨v, hvj, hvside, hvle⟩ := F.exists_old_occurrence_of_split_weakening q G side u
      hinjP (hinjQ u.val.constraint) j hweak
    refine ⟨F.congruenceAt v, ⟨v, rfl⟩, hvle, ?_⟩
    intro hvremoved
    have hs : F.splitSide x (F.congruenceAt q) v.val.constraint = side := hvj.symm ▸ hvside
    exact False.elim (havoid v hs hvremoved)
  · intro j hweak
    rw [splitSystem, SplitVariable.system_constraint_pair] at hweak
    let R := (F.splitTables p q).get j
    have hRmem : R ∈ F.splitTables p q := List.get_mem _ j
    change (Q.constraint u.val.constraint).WeakerOrEquivalent (SplitVariable.pairConstraint x R) at hweak
    change R ∈ [chosenStableCover (F.irreducibleAt p), chosenStableCover (F.irreducibleAt q)] ++
      F.splitOtherPairs x (F.congruenceAt p) (F.congruenceAt q) at hRmem
    rcases List.mem_append.mp hRmem with hfirst | hother
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfirst
      rcases hfirst with hfirst | hsecond
      · rw [hfirst] at hweak
        have hstrict := G.split_stableCover_strict_congruence side u (hinjQ u.val.constraint) (F.irreducibleAt p) hweak
        have hle : F.congruenceAt p ≤ G.congruenceAt u := by
          intro a b hab
          have hm : (a, b) ∈ congruencePairs (G.congruenceAt u) := hstrict.le hab
          exact hm
        refine ⟨F.congruenceAt p, ⟨p, rfl⟩, hle, ?_⟩
        intro _ heq
        exact hstrict.ne (congrArg congruencePairs heq)
      · rw [hsecond] at hweak
        have hstrict := G.split_stableCover_strict_congruence side u (hinjQ u.val.constraint) (F.irreducibleAt q) hweak
        have hle : F.congruenceAt q ≤ G.congruenceAt u := by
          intro a b hab
          have hm : (a, b) ∈ congruencePairs (G.congruenceAt u) := hstrict.le hab
          exact hm
        refine ⟨F.congruenceAt q, ⟨q, rfl⟩, hle, ?_⟩
        intro _ heq
        exact hstrict.ne (congrArg congruencePairs heq)
    · obtain ⟨e, ⟨v, hv⟩, hep, heq, hR⟩ := (F.mem_splitOtherPairs_iff x _ _ R).mp hother
      have hrefl : ∀ a, (a, a) ∈ R := by
        intro a
        rw [← hR]
        exact e.setoid.refl a
      have hsubset := G.split_pair_subset_congruence side u (hinjQ u.val.constraint) R
        hrefl (fun a b hab => by rw [← hR] at hab ⊢; exact e.setoid.symm hab) hweak
      have hle : e ≤ G.congruenceAt u := by
        intro a b hab
        have hmR : (a, b) ∈ R := by rw [← hR]; exact hab
        have hm : (a, b) ∈ congruencePairs (G.congruenceAt u) := hsubset hmR
        exact hm
      refine ⟨e, ⟨v, hv⟩, hle, ?_⟩
      intro heremoved
      rcases hremoved with hp | hq
      · exact False.elim (hep (heremoved.trans hp))
      · exact False.elim (heq (heremoved.trans hq))

theorem split_zero_refines_away_second
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y))
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hinjQ : ∀ j, Function.Injective (Q.constraint j).scope) :
    ∀ a ∈ G.coordinateCongruences (.inl (0 : Fin 2)), ∃ b ∈ F.coordinateCongruences x,
      b ≤ a ∧ (b = F.congruenceAt q → b ≠ a) := by
  apply F.split_refinement_avoiding p q G hinjP D hQ hcover hinjQ 0 (F.congruenceAt q) (Or.inr rfl)
  intro v hvside hvremoved
  have hside : F.splitSide x (F.congruenceAt q) v.val.constraint = 1 :=
    (F.splitSide_at_occurrence v (hinjP v.val.constraint) _).mpr hvremoved
  rw [hvside] at hside
  exact Fin.zero_ne_one hside

theorem split_one_refines_away_first
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y))
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hinjQ : ∀ j, Function.Injective (Q.constraint j).scope)
    (hpq : F.congruenceAt p ≠ F.congruenceAt q) :
    ∀ a ∈ G.coordinateCongruences (.inl (1 : Fin 2)), ∃ b ∈ F.coordinateCongruences x,
      b ≤ a ∧ (b = F.congruenceAt p → b ≠ a) := by
  apply F.split_refinement_avoiding p q G hinjP D hQ hcover hinjQ 1 (F.congruenceAt p) (Or.inl rfl)
  intro v hvside hvremoved
  have heq := (F.splitSide_at_occurrence v (hinjP v.val.constraint) _).mp hvside
  exact hpq (hvremoved.symm.trans heq)

theorem split_zero_characteristic_strict
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y))
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hinjQ : ∀ j, Function.Injective (Q.constraint j).scope)
    (hqmin : F.congruenceAt q ∈ F.firstCharacteristic x) :
    StrictStep optimalUpward (G.characteristic (.inl (0 : Fin 2))) (F.characteristic x) :=
  characteristic_strict_of_removed_minimal optimalUpward hqmin
    (F.split_zero_refines_away_second p q G hinjP D hQ hcover hinjQ)
    (G.secondCharacteristic (.inl (0 : Fin 2))) (F.secondCharacteristic x)

theorem split_one_characteristic_strict
    (hinjP : ∀ j, Function.Injective (P.constraint j).scope)
    (D : ∀ y, Set (A y))
    (hQ : Q.IsCrucial (fun y => w (SplitVariable.parent x y)) (fun y => D (SplitVariable.parent x y)))
    (hcover : ExpandedCovering (F.splitSystem p q) id Q)
    (hinjQ : ∀ j, Function.Injective (Q.constraint j).scope)
    (hpmin : F.congruenceAt p ∈ F.firstCharacteristic x)
    (hpq : F.congruenceAt p ≠ F.congruenceAt q) :
    StrictStep optimalUpward (G.characteristic (.inl (1 : Fin 2))) (F.characteristic x) :=
  characteristic_strict_of_removed_minimal optimalUpward hpmin
    (F.split_one_refines_away_first p q G hinjP D hQ hcover hinjQ hpq)
    (G.secondCharacteristic (.inl (1 : Fin 2))) (F.secondCharacteristic x)

end ImpDichotomy.CSP.Heterogeneous.ForkData
