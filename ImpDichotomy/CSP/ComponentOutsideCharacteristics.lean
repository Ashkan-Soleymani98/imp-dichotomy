import ImpDichotomy.CSP.ThirdOldFirstCharacteristic
import ImpDichotomy.CSP.CrucialStableVariables

/-!
# The literal outside congruences form the secondary candidate family

At a MinVar whose old minima are pairwise adjacent, a coordinate
congruence is adjacent to no old minimum exactly when its occurrence is
outside the chosen component. Stability is equivalent to this family
being empty. The actual optimal upward region is also the ordinary
upward region of the component's checked common optimal congruence.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]
  (root : Fin m) (hcycle : P.IsPathCycleConsistent) (x : F.componentMinVariables root)
  (hadj : ∀ c∈F.firstCharacteristic x.val,∀ d∈F.firstCharacteristic x.val,AreAdjacent c d)

include hcycle hadj

theorem nonAdjacentCandidates_eq_outsideCongruences :
    F.nonAdjacentCandidates x.val=F.outsideCongruences root x.val := by
  ext c
  constructor
  · rintro ⟨⟨p,rfl⟩,hbad⟩
    refine ⟨p,?_,rfl⟩
    intro hp
    exact hbad _ (F.minComponentOccurrence_minimal root x)
      (F.component_occurrences_adjacent root hcycle p (F.minComponentOccurrence root x)
        hp (F.minComponentOccurrence_inside root x))
  · rintro ⟨p,hp,rfl⟩
    refine ⟨⟨p,rfl⟩,?_⟩
    intro d hd hpq
    obtain ⟨q,hqd⟩ := hd.1
    have hqmin : F.congruenceAt q∈F.firstCharacteristic x.val := hqd.symm ▸ hd
    have hqcomp := F.firstCharacteristic_occurrence_in_component (F.minComponentOccurrence root x) q
      (F.minComponentOccurrence_inside root x) (F.minComponentOccurrence_minimal root x) hqmin hadj
    exact hp (F.adjacent_occurrence_in_component q p hqcomp ((hqd ▸ hpq).symm))

theorem isStable_iff_outsideCongruences_empty :
    F.IsStable x.val ↔ F.outsideCongruences root x.val=∅ := by
  constructor
  · intro hs
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro c ⟨p,hp,rfl⟩
    exact hp (F.adjacent_occurrence_in_component (F.minComponentOccurrence root x) p
      (F.minComponentOccurrence_inside root x)
      (hs _ ⟨_,rfl⟩ _ ⟨p,rfl⟩))
  · intro heq
    rintro c ⟨p,rfl⟩ d ⟨q,rfl⟩
    have inside (p : OccurrenceAt P x.val) : p.val.constraint∈F.componentConstraints root := by
      by_contra hp
      have hmem : F.congruenceAt p∈F.outsideCongruences root x.val := ⟨p,hp,rfl⟩
      rw [heq] at hmem
      exact hmem
    exact F.component_occurrences_adjacent root hcycle p q (inside p) (inside q)

theorem mem_optimalUpward_firstCharacteristic_iff (c : OperationCongruence (w x.val)) :
    c∈optimalUpward (F.firstCharacteristic x.val) ↔ F.componentOptimalCongruence root x≤c := by
  constructor
  · rintro ⟨d,hd,hirr,B,hB,hle⟩
    obtain ⟨q,hqd⟩ := hd.1
    have hqmin : F.congruenceAt q∈F.firstCharacteristic x.val := hqd.symm ▸ hd
    have hqcomp := F.firstCharacteristic_occurrence_in_component (F.minComponentOccurrence root x) q
      (F.minComponentOccurrence_inside root x) (F.minComponentOccurrence_minimal root x) hqmin hadj
    have hBq : IsOptimalBridge (F.congruenceAt q) B := hqd.symm ▸ hB
    have heq := F.componentOptimalCongruence_eq_any_diagonal root hcycle x q hqcomp hBq
    intro a b hab
    apply hle
    change (a,b)∈bridgeDiagonal B
    exact heq ▸ hab
  · intro hle
    exact ⟨F.congruenceAt (F.minComponentOccurrence root x),F.minComponentOccurrence_minimal root x,
      F.irreducibleAt (F.minComponentOccurrence root x),F.componentOptimalBridge root x,
      F.componentOptimalBridge_optimal root x,hle⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData
