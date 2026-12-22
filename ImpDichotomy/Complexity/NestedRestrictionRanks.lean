import ImpDichotomy.Complexity.RestrictionRelationRanks

/-! # Further actual coordinate-domain restriction is monotone in relation rank -/

namespace ImpDichotomy.Complexity.FiniteRelationRanks

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

theorem restrictTable_restrict_of_subset (T : Finset (I → D)) (old new : I → Finset D)
    (hsub : ∀ i,new i⊆old i) :
    restrictTable (restrictTable T old) new=restrictTable T new := by
  ext row
  rw [mem_restrictTable,mem_restrictTable,mem_restrictTable]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · intro h
    exact ⟨⟨h.1,fun i => hsub i (h.2 i)⟩,h.2⟩

theorem rank_restrict_mono (R : ℕ) (T : Finset (I → D)) (old new : I → Finset D)
    (hsub : ∀ i,new i⊆old i) : rank R (restrictTable T new)≤rank R (restrictTable T old) := by
  rw [←restrictTable_restrict_of_subset T old new hsub]
  exact restrictTable_rank_le R (restrictTable T old) new

end ImpDichotomy.Complexity.FiniteRelationRanks
