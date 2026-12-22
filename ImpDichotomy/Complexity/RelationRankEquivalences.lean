import ImpDichotomy.Complexity.FiniteRelationRanks

/-! # Intrinsic relation rank is invariant under the actual finite coordinate equivalence -/

namespace ImpDichotomy.Complexity.FiniteRelationRanks

variable {D I J : Type} [Fintype D] [DecidableEq D] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def reindexTable (e : I≃J) (T : Finset (I → D)) : Finset (J → D) :=
  T.image (fun row j => row (e.symm j))

theorem reindexTable_card (e : I≃J) (T : Finset (I → D)) : (reindexTable e T).card=T.card := by
  classical
  apply Finset.card_image_of_injective
  intro a b hab
  funext i
  have h := congrFun hab (e i)
  simpa only [Equiv.symm_apply_apply] using h

theorem marginal_reindexTable (e : I≃J) (T : Finset (I → D)) (j : J) :
    marginal (reindexTable e T) j=marginal T (e.symm j) := by
  simp only [marginal,reindexTable,Finset.image_image,Function.comp_def]

theorem marginalMass_reindexTable (e : I≃J) (T : Finset (I → D)) :
    marginalMass (reindexTable e T)=marginalMass T := by
  simp only [marginalMass,marginal_reindexTable]
  exact Equiv.sum_comp e.symm (fun i => (marginal T i).card)

theorem rank_reindexTable (e : I≃J) (R : ℕ) (T : Finset (I → D)) :
    rank R (reindexTable e T)=rank R T := by
  unfold rank content
  rw [marginalMass_reindexTable,reindexTable_card,Fintype.card_congr e]

end ImpDichotomy.Complexity.FiniteRelationRanks
