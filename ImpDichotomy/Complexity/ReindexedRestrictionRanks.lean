import ImpDichotomy.Complexity.RelationRankEquivalences
import ImpDichotomy.Complexity.RestrictionRelationRanks

/-! # Actual coordinate-domain filtering commutes with a finite coordinate equivalence -/

namespace ImpDichotomy.Complexity.FiniteRelationRanks

variable {D I J : Type} [Fintype D] [DecidableEq D] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]

theorem restrict_reindexTable (e : I≃J) (T : Finset (I → D)) (domains : I → Finset D) :
    restrictTable (reindexTable e T) (fun j => domains (e.symm j))=
      reindexTable e (restrictTable T domains) := by
  ext row
  rw [mem_restrictTable]
  constructor
  · rintro ⟨hrow,hdom⟩
    obtain ⟨u,hu,heq⟩ := Finset.mem_image.mp hrow
    refine Finset.mem_image.mpr ⟨u,(mem_restrictTable T domains u).mpr ⟨hu,?_⟩,heq⟩
    intro i
    have hi := congrFun heq (e i)
    simp only [Equiv.symm_apply_apply] at hi
    rw [hi]
    simpa only [Equiv.symm_apply_apply] using hdom (e i)
  · rintro hrow
    obtain ⟨u,hu,heq⟩ := Finset.mem_image.mp hrow
    obtain ⟨huT,huD⟩ := (mem_restrictTable T domains u).mp hu
    refine ⟨Finset.mem_image.mpr ⟨u,huT,heq⟩,?_⟩
    intro j
    rw [←congrFun heq j]
    exact huD (e.symm j)

theorem rank_restrict_reindexTable (e : I≃J) (R : ℕ) (T : Finset (I → D))
    (domains : I → Finset D) :
    rank R (restrictTable (reindexTable e T) (fun j => domains (e.symm j)))=
      rank R (restrictTable T domains) := by
  rw [restrict_reindexTable,rank_reindexTable]

end ImpDichotomy.Complexity.FiniteRelationRanks
