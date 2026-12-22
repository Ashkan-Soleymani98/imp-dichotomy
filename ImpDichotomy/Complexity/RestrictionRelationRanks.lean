import ImpDichotomy.Complexity.FiniteRelationRanks

/-!
# Restricting actual domains never raises the intrinsic relation rank

Removing a tuple by coordinate-domain filtering removes its excluded
coordinate value from the corresponding marginal. Arbitrary table
subsets do not enjoy this property; the actual filter is retained below.
-/

namespace ImpDichotomy.Complexity.FiniteRelationRanks

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

def restrictTable (T : Finset (I → D)) (domains : I → Finset D) : Finset (I → D) :=
  T.filter (fun row => ∀ i,row i∈domains i)

theorem mem_restrictTable (T : Finset (I → D)) (domains : I → Finset D) (row : I → D) :
    row∈restrictTable T domains ↔ row∈T ∧ ∀ i,row i∈domains i := Finset.mem_filter

theorem restrictTable_subset (T : Finset (I → D)) (domains : I → Finset D) :
    restrictTable T domains⊆T := Finset.filter_subset _ _

theorem restricted_marginal_strict (T : Finset (I → D)) (domains : I → Finset D)
    (hne : restrictTable T domains≠T) :
    ∃ i,marginal (restrictTable T domains) i⊂marginal T i := by
  classical
  have hnot : ¬T⊆restrictTable T domains := by
    intro h
    exact hne (Finset.Subset.antisymm (restrictTable_subset T domains) h)
  obtain ⟨row,hrow,hnew⟩ := Finset.not_subset.mp hnot
  have hbad : ¬∀ i,row i∈domains i := by
    intro h
    exact hnew (Finset.mem_filter.mpr ⟨hrow,h⟩)
  obtain ⟨i,hi⟩ := not_forall.mp hbad
  have hold : row i∈marginal T i := Finset.mem_image.mpr ⟨row,hrow,rfl⟩
  have hmiss : row i∉marginal (restrictTable T domains) i := by
    rintro h
    obtain ⟨u,hu,hui⟩ := Finset.mem_image.mp h
    have hmem := (Finset.mem_filter.mp hu).2 i
    rw [hui] at hmem
    exact hi hmem
  refine ⟨i,Finset.ssubset_iff_subset_ne.mpr
    ⟨marginal_mono (restrictTable_subset T domains) i,?_⟩⟩
  intro heq
  exact hmiss (heq.symm ▸ hold)

theorem restrictTable_rank_le (R : ℕ) (T : Finset (I → D)) (domains : I → Finset D) :
    rank R (restrictTable T domains)≤rank R T := by
  by_cases heq : restrictTable T domains=T
  · rw [heq]
  · exact (rank_lt_of_marginalMass_lt R _ _
      (marginalMass_lt (fun i => marginal_mono (restrictTable_subset T domains) i)
        (restricted_marginal_strict T domains heq))).le

theorem restrictTable_rank_lt (R : ℕ) (T : Finset (I → D)) (domains : I → Finset D)
    (hne : restrictTable T domains≠T) :
    rank R (restrictTable T domains)<rank R T :=
  rank_lt_of_marginalMass_lt R _ _
    (marginalMass_lt (fun i => marginal_mono (restrictTable_subset T domains) i)
      (restricted_marginal_strict T domains hne))

end ImpDichotomy.Complexity.FiniteRelationRanks
