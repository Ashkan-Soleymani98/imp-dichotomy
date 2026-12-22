import ImpDichotomy.CSP.CharacteristicStrengthMonotonicity
import ImpDichotomy.CSP.CrucialStableVariables

/-!
# The least characteristic score detects unused declared variables exactly

The empty characteristic has strength one. An actual coordinate occurrence
has a minimal congruence, so the empty first family is a strict predecessor
and its strength exceeds one. Thus the current population consists exactly
of names with score greater than one, excluding unused declarations while
retaining literal constraint occurrences.
-/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

theorem step_to_empty_iff (mask : Set α → Set α) (p : Characteristic α) :
    Step mask p (∅,∅) ↔ p=(∅,∅) := by
  constructor
  · intro h
    rcases h with h | ⟨hfirst,hsecond⟩
    · exact (h.2 (fun _ ha => ha.elim)).elim
    · apply Prod.ext hfirst
      rcases hsecond with hle | ⟨_,hback,_⟩
      · apply Set.eq_empty_iff_forall_notMem.mpr
        intro a ha
        obtain ⟨b,hb,_⟩ := hle a ha
        exact hb
      · exact (hback (fun _ ha => ha.elim)).elim
  · rintro rfl
    exact Step.refl _ _

theorem strength_empty [Finite α] (mask : Set α → Set α) :
    strength mask (∅,∅)=1 := by
  have hpred : strictPredecessors mask (∅,∅)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have heq := (step_to_empty_iff mask p).mp hp.1
    subst p
    exact hp.2 (Step.refl _ _)
  simp only [strength,hpred,Set.ncard_empty,zero_add]

end ImpDichotomy.CSP.CharacteristicOrder

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w)

theorem characteristic_empty_of_not_occurs {x : X} (hnot : ¬P.Occurs x) :
    F.characteristic x=(∅,∅) := by
  have hcoord : F.coordinateCongruences x=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro c ⟨p,_⟩
    exact hnot ⟨p⟩
  simp only [characteristic,firstCharacteristic,secondCharacteristic,nonAdjacentCandidates,hcoord,
    minimalMembers,Set.mem_empty_iff_false,false_and,Set.setOf_false]

theorem one_lt_characteristic_strength_of_occurs [∀ x,Finite (A x)]
    {x : X} (hocc : P.Occurs x) : 1<strength optimalUpward (F.characteristic x) := by
  obtain ⟨p⟩ := hocc
  obtain ⟨c,hc,_⟩ := F.exists_firstCharacteristic_below p
  have hstrict : StrictStep optimalUpward (∅,∅) (F.characteristic x) := by
    constructor
    · apply Or.inl
      refine ⟨fun _ ha => ha.elim,?_⟩
      intro hback
      obtain ⟨b,hb,_⟩ := hback c hc
      exact hb
    · intro hback
      obtain ⟨b,hb,_⟩ := hback.first_le c hc
      exact hb
  have h := strength_strict_mono optimalUpward_closed hstrict
  rwa [strength_empty] at h

theorem occurs_iff_one_lt_characteristic_strength [∀ x,Finite (A x)] (x : X) :
    P.Occurs x ↔ 1<strength optimalUpward (F.characteristic x) := by
  constructor
  · exact F.one_lt_characteristic_strength_of_occurs
  · intro hs
    by_contra hnot
    rw [F.characteristic_empty_of_not_occurs hnot,strength_empty] at hs
    exact Nat.lt_irrefl _ hs

end ImpDichotomy.CSP.Heterogeneous.ForkData
