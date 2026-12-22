import ImpDichotomy.CSP.IrreducibleForkCongruences

/-!
# The least stable compatible extension of an irreducible congruence

This constructs the actual relation denoted by `sigma*` in Zhuk Section 6.2.
The competitors are compatible binary relations stable in both arguments;
they need not be congruences.  Finite binary meet irreducibility suffices for
the full intersection property, which is proved below.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {t : (Fin k → D) → D}

theorem congruencePairs_compatible (c : OperationCongruence t) :
    CompatibleRelation t t (congruencePairs c) := c.compatible

theorem congruencePairs_stable (c : OperationCongruence t) :
    StableBinary (congruencePairs c) (congruencePairs c) := by
  constructor
  · intro a b a' haa' hab
    exact c.setoid.trans (c.setoid.symm haa') hab
  · intro a b b' hbb' hab
    exact c.setoid.trans hab hbb'

theorem stableBinary_univ (σ : Set (D × D)) : StableBinary σ Set.univ :=
  ⟨fun _ _ _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩

theorem StableBinary.inter {σ δ ε : Set (D × D)}
    (hδ : StableBinary σ δ) (hε : StableBinary σ ε) : StableBinary σ (δ ∩ ε) := by
  constructor
  · intro a b a' haa' hab
    exact ⟨hδ.1 a b a' haa' hab.1, hε.1 a b a' haa' hab.2⟩
  · intro a b b' hbb' hab
    exact ⟨hδ.2 a b b' hbb' hab.1, hε.2 a b b' hbb' hab.2⟩

theorem compatibleRelation_inter {δ ε : Set (D × D)}
    (hδ : CompatibleRelation t t δ) (hε : CompatibleRelation t t ε) :
    CompatibleRelation t t (δ ∩ ε) := by
  intro a b hab
  exact ⟨hδ a b (fun j => (hab j).1), hε a b (fun j => (hab j).2)⟩

theorem IsIrreducibleCongruence.exists_cover [Finite D]
    {c : OperationCongruence t} (hc : IsIrreducibleCongruence c) :
    ∃ δ : Set (D × D), CompatibleRelation t t δ ∧
      StableBinary (congruencePairs c) δ ∧ congruencePairs c ⊂ δ ∧
      ∀ ε : Set (D × D), CompatibleRelation t t ε →
        StableBinary (congruencePairs c) ε → congruencePairs c ⊂ ε → δ ⊆ ε := by
  classical
  let candidates : Set (Set (D × D)) := {δ | CompatibleRelation t t δ ∧
    StableBinary (congruencePairs c) δ ∧ congruencePairs c ⊂ δ}
  have hne : candidates.Nonempty := ⟨Set.univ, fun _ _ _ => Set.mem_univ _,
    stableBinary_univ _, Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, hc.proper⟩⟩
  obtain ⟨δ, hδ, hmin⟩ := Set.exists_min_image candidates Set.ncard (Set.toFinite _) hne
  refine ⟨δ, hδ.1, hδ.2.1, hδ.2.2, ?_⟩
  intro ε hε hstable hstrict
  have hsub : congruencePairs c ⊆ δ ∩ ε := fun p hp => ⟨hδ.2.2.le hp, hstrict.le hp⟩
  have hne' : congruencePairs c ≠ δ ∩ ε := by
    intro heq
    rcases hc.irreducible δ ε hδ.1 hε hδ.2.1 hstable heq with h | h
    · exact hδ.2.2.ne h
    · exact hstrict.ne h
  have hcard : δ.ncard ≤ (δ ∩ ε).ncard :=
    hmin (δ ∩ ε) ⟨compatibleRelation_inter hδ.1 hε, hδ.2.1.inter hstable,
      Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩⟩
  have heq : δ ∩ ε = δ := Set.eq_of_subset_of_ncard_le Set.inter_subset_left hcard
  intro p hp
  exact (heq.symm ▸ hp).2

/-- Binary irreducibility really excludes arbitrary conjunctions of strict
compatible stable extensions on a finite carrier. -/
theorem IsIrreducibleCongruence.ssubset_iInter [Finite D]
    {c : OperationCongruence t} (hc : IsIrreducibleCongruence c)
    {J : Type} (δ : J → Set (D × D))
    (hδ : ∀ j, CompatibleRelation t t (δ j))
    (hstable : ∀ j, StableBinary (congruencePairs c) (δ j))
    (hstrict : ∀ j, congruencePairs c ⊂ δ j) : congruencePairs c ⊂ ⋂ j, δ j := by
  obtain ⟨ε, _, _, hε, hleast⟩ := hc.exists_cover
  have hεsub : ε ⊆ ⋂ j, δ j := by
    intro p hp
    exact Set.mem_iInter.mpr (fun j => hleast _ (hδ j) (hstable j) (hstrict j) hp)
  exact hε.trans_le hεsub

end ImpDichotomy.CSP.Relations
