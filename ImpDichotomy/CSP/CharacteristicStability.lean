import ImpDichotomy.CSP.OccurrenceCharacteristicStrength

/-!
# Actual variable stability is determined by its two characteristic families

Pairwise adjacency of the first family and an empty second family is
equivalent to pairwise adjacency of all occurring coordinate congruences.
The finite minimum argument supplies an actual adjacent minimum for each
occurrence. Consequently exact characteristic transport preserves
stability even if larger, nonminimal congruences were added or removed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem isStable_iff_minima_adjacent_second_empty (x : X) :
    F.IsStable x ↔
      (∀ c∈F.firstCharacteristic x,∀ d∈F.firstCharacteristic x,AreAdjacent c d) ∧
      F.secondCharacteristic x=∅ := by
  classical
  constructor
  · intro hs
    refine ⟨fun c hc d hd => hs c hc.1 d hd.1,?_⟩
    have hcan : F.nonAdjacentCandidates x=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro c ⟨⟨p,hpc⟩,hbad⟩
      obtain ⟨d,hd,_⟩ := F.exists_firstCharacteristic_below p
      exact hbad d hd (hs c ⟨p,hpc⟩ d hd.1)
    simp only [secondCharacteristic,hcan,minimalMembers,Set.mem_empty_iff_false,false_and,Set.setOf_false]
  · rintro ⟨hmin,hsecond⟩
    have hcan : F.nonAdjacentCandidates x=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨d,hd,_⟩ := exists_minimalMember_below hc
      have hdsecond : d∈F.secondCharacteristic x := hd
      rw [hsecond] at hdsecond
      exact hdsecond
    have adjacent_min (c : OperationCongruence (w x)) (hc : c∈F.coordinateCongruences x) :
        ∃ d∈F.firstCharacteristic x,AreAdjacent c d := by
      by_contra hnone
      have hcand : c∈F.nonAdjacentCandidates x := by
        refine ⟨hc,?_⟩
        intro d hd hcd
        exact hnone ⟨d,hd,hcd⟩
      rw [hcan] at hcand
      exact hcand
    intro c hc d hd
    obtain ⟨a,ha,hca⟩ := adjacent_min c hc
    obtain ⟨b,hb,hdb⟩ := adjacent_min d hd
    exact (hca.trans (hmin a ha b hb) (F.firstCharacteristic_irreducible x ha)).trans hdb.symm
      (F.firstCharacteristic_irreducible x hb)

theorem isStable_of_characteristic_eq
    {l : ℕ} {Q : System X A l} [∀ j,DecidableEq (Q.constraint j).Index]
    (G : ForkData Q w) (x : X) (heq : G.characteristic x=F.characteristic x)
    (hstable : F.IsStable x) : G.IsStable x := by
  have h := (F.isStable_iff_minima_adjacent_second_empty x).mp hstable
  apply (G.isStable_iff_minima_adjacent_second_empty x).mpr
  have hfirst : G.firstCharacteristic x=F.firstCharacteristic x := congrArg Prod.fst heq
  have hsecond : G.secondCharacteristic x=F.secondCharacteristic x := congrArg Prod.snd heq
  exact ⟨hfirst.symm ▸ h.1,hsecond.trans h.2⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData
