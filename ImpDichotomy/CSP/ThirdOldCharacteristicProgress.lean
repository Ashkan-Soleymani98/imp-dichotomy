import ImpDichotomy.CSP.ThirdOldSecondarySources
import ImpDichotomy.CSP.SecondaryStrictProgress

/-!
# Actual strict secondary progress at an old nonstable MinVar

If no bad outside record exists, every new secondary congruence lies
strictly above an old secondary minimum. Otherwise choose an actual old
secondary minimum below a bad outside congruence. It is outside the
optimal upward mask and has no new secondary congruence below it; new
optimal-link congruences lie inside that mask. The exact source secondary
comparison therefore decreases strictly in both cases.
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

theorem third_old_characteristic_strict_of_not_stable
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : F.componentMinVariables root)
    (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d)
    (hnot : ¬F.IsStable x.val) :
    StrictStep optimalUpward (G.characteristic (.inl x.val)) (F.characteristic x.val) := by
  classical
  have hfirst := F.third_old_firstCharacteristic_eq root hk hcycle G hinjP D hP hcover hQ
    hcompatible hinjQ x hadj
  have hsource := F.third_old_secondary_sources root hk hcycle G hinjP D hP hcover hQ
    hcompatible hinjQ x hadj
  have hold : F.nonAdjacentCandidates x.val=F.outsideCongruences root x.val :=
    F.nonAdjacentCandidates_eq_outsideCongruences root hcycle x hadj
  have hneOutside : (F.outsideCongruences root x.val).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro heq
    exact hnot ((F.isStable_iff_outsideCongruences_empty root hcycle x hadj).mpr heq)
  have hneSecond : (F.secondCharacteristic x.val).Nonempty := by
    obtain ⟨c,hc⟩ := hneOutside
    obtain ⟨b,hb,_⟩ := exists_minimalMember_below hc
    refine ⟨b,?_⟩
    change b∈minimalMembers (F.nonAdjacentCandidates x.val)
    rwa [hold]
  apply strictStep_of_secondary_strict optimalUpward_closed
    (G.characteristic_valid (.inl x.val)) (F.characteristic_valid x.val) hfirst
  by_cases hbad : ∃ p : OccurrenceAt P x.val,p.val.constraint∉F.componentConstraints root ∧
      ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
        F.congruenceAt p
  · obtain ⟨p,hp,hpbad⟩ := hbad
    obtain ⟨b,hb,hbp⟩ := exists_minimalMember_below
      (show F.congruenceAt p∈F.outsideCongruences root x.val from ⟨p,hp,rfl⟩)
    have hbsecond : b∈F.secondCharacteristic x.val := by
      change b∈minimalMembers (F.nonAdjacentCandidates x.val)
      rwa [hold]
    have hbbad : ¬(F.componentForkData root).linkedCongruence hk
        (F.componentSystem_cycle root hcycle) x.val≤b := fun hle => hpbad (hle.trans hbp)
    have hbmask : b∉optimalUpward (F.firstCharacteristic x.val) := by
      intro hbmask
      exact hbbad ((F.componentLinked_le_optimalCongruence root hk hcycle x).trans
        ((F.mem_optimalUpward_firstCharacteristic_iff root hcycle x hadj b).mp hbmask))
    apply Or.inr
    change FamilyStrict
      (G.secondCharacteristic (.inl x.val)\optimalUpward (G.firstCharacteristic (.inl x.val)))
      (F.secondCharacteristic x.val\optimalUpward (G.firstCharacteristic (.inl x.val)))
    rw [hfirst]
    constructor
    · rintro a ⟨ha,hanot⟩
      rcases hsource a ha.1 with ⟨c,hc,hca⟩ | ⟨q,hq,hqbad,hopt⟩
      · refine ⟨c,⟨hc,?_⟩,hca.le⟩
        intro hcmask
        exact hanot (optimalUpward_closed _ c hcmask a hca.le)
      · exact (hanot ((F.mem_optimalUpward_firstCharacteristic_iff root hcycle x hadj a).mpr hopt)).elim
    · intro hback
      obtain ⟨a,⟨ha,hamask⟩,hab⟩ := hback b ⟨hbsecond,hbmask⟩
      rcases hsource a ha.1 with ⟨c,hc,hca⟩ | ⟨q,hq,hqbad,hopt⟩
      · have hcb := F.secondCharacteristic_antichain x.val c hc b hbsecond (hca.le.trans hab)
        exact (not_lt_of_ge hab) (hcb ▸ hca)
      · exact hbbad (((F.componentLinked_le_optimalCongruence root hk hcycle x).trans hopt).trans hab)
  · apply Or.inl
    apply familyStrict_of_strict_refinement hneSecond (F.secondCharacteristic_antichain x.val)
    intro a ha
    rcases hsource a ha.1 with hstrict | ⟨p,hp,hpbad,_⟩
    · exact hstrict
    · exact (hbad ⟨p,hp,hpbad⟩).elim

theorem third_old_characteristic_eq_of_stable
    (hinjP : ∀ j,Function.Injective (P.constraint j).scope)
    (D : ∀ x,Set (A x)) (hP : P.IsCrucial w D)
    (hcover : ExpandedCovering (F.thirdCoverSystem root hk hcycle) id Q)
    (hQ : Q.IsCrucial (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y))
      (fun y => D (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hcompatible : ∀ j,(Q.constraint j).Compatible
      (fun y => w (ComponentCopy.parent (F.componentMinVariables root) y)))
    (hinjQ : ∀ j,Function.Injective (Q.constraint j).scope)
    (x : F.componentMinVariables root)
    (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d)
    (hstable : F.IsStable x.val) :
    G.characteristic (.inl x.val)=F.characteristic x.val := by
  have hfirst := F.third_old_firstCharacteristic_eq root hk hcycle G hinjP D hP hcover hQ
    hcompatible hinjQ x hadj
  have hsource := F.third_old_secondary_sources root hk hcycle G hinjP D hP hcover hQ
    hcompatible hinjQ x hadj
  have hO := (F.isStable_iff_outsideCongruences_empty root hcycle x hadj).mp hstable
  have hsecond : F.secondCharacteristic x.val=∅ := by
    simp only [secondCharacteristic,F.nonAdjacentCandidates_eq_outsideCongruences root hcycle x hadj,hO,
      minimalMembers,Set.mem_empty_iff_false,false_and,Set.setOf_false]
  have hsecondNew : G.secondCharacteristic (.inl x.val)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    rcases hsource a ha.1 with ⟨b,hb,_⟩ | ⟨p,hp,_,_⟩
    · rw [hsecond] at hb
      exact hb
    · have hpO : F.congruenceAt p∈F.outsideCongruences root x.val := ⟨p,hp,rfl⟩
      rw [hO] at hpO
      exact hpO
  exact Prod.ext hfirst (hsecondNew.trans hsecond.symm)

theorem third_old_characteristic_le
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
    Step optimalUpward (G.characteristic (.inl x.val)) (F.characteristic x.val) := by
  classical
  by_cases hstable : F.IsStable x.val
  · rw [F.third_old_characteristic_eq_of_stable root hk hcycle G hinjP D hP hcover hQ
      hcompatible hinjQ x hadj hstable]
    exact Step.refl _ _
  · exact (F.third_old_characteristic_strict_of_not_stable root hk hcycle G hinjP D hP hcover hQ
      hcompatible hinjQ x hadj hstable).1

end ImpDichotomy.CSP.Heterogeneous.ForkData
