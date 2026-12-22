import ImpDichotomy.Complexity.RelationRankEquivalences
import ImpDichotomy.Complexity.LocalWeakeningCatalogue

/-!
# Strict local weakening decreases the source 5.2 relation rank

The old relation is genuinely subdirect in its current local domains.
This guard is essential: enlarging an arbitrary non-subdirect table may
increase its marginals. Canonical new rows cannot enlarge full current
marginals. A dropped coordinate decreases arity instead.
-/

namespace ImpDichotomy.Complexity.FiniteRelationRanks

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I]

def TableCanonical (domains : I → Finset D) (T : Finset (I → D)) : Prop :=
  ∀ row∈T,∀ i,row i∈domains i

def TableSubdirect (domains : I → Finset D) (T : Finset (I → D)) : Prop :=
  ∀ i a,a∈domains i → a∈marginal T i

theorem marginal_eq_of_full (domains : I → Finset D) (T : Finset (I → D))
    (hcan : TableCanonical domains T) (hsub : TableSubdirect domains T) (i : I) :
    marginal T i=domains i := by
  apply Finset.Subset.antisymm
  · intro a ha
    obtain ⟨row,hrow,rfl⟩ := Finset.mem_image.mp ha
    exact hcan row hrow i
  · exact hsub i

theorem weakening_rank_lt (R : ℕ) (domains : I → Finset D) (S T : Finset (I → D))
    (hn : Fintype.card I≤R) (hcan : TableCanonical domains S)
    (hsub : TableSubdirect domains T) (hstrict : T⊂S) : rank R S<rank R T := by
  have hTcan : TableCanonical domains T := fun row hr i => hcan row (hstrict.1 hr) i
  have hSsub : TableSubdirect domains S := fun i a ha => marginal_mono hstrict.1 i (hsub i a ha)
  apply rank_lt_of_same_marginals R S T hn
    (fun i => (marginal_eq_of_full domains S hcan hSsub i).trans
      (marginal_eq_of_full domains T hTcan hsub i).symm)
  exact Finset.card_lt_card hstrict

end ImpDichotomy.Complexity.FiniteRelationRanks

namespace ImpDichotomy.Complexity.LocalWeakeningCatalogue

open Algebra CSP.Heterogeneous FiniteRelationRanks

variable {D : Type} [Fintype D] [DecidableEq D] {R m : ℕ}

def fullScopeEquiv {n : ℕ} (S : Finset (Fin n)) (hS : S=Finset.univ) : S≃Fin n where
  toFun := Subtype.val
  invFun := fun i => ⟨i,by rw [hS]; exact Finset.mem_univ _⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => rfl

theorem source_subdirect_physical (data : Data D R)
    (hsub : CSP.Relations.IsSubdirectRelation (source data).relation) :
    TableSubdirect data.2.1 data.2.2 := by
  intro i a ha
  obtain ⟨row,hrow,heq⟩ := hsub i ⟨a,ha⟩
  refine Finset.mem_image.mpr ⟨fun j => (row j).val,hrow,?_⟩
  exact congrArg Subtype.val heq

theorem strict_fullScope_rank_lt (w : (Fin m→D)→D) (data : Data D R)
    (recipe : Recipe D data.1.val) (hrecipe : IsStrictWeakening w data recipe)
    (hfull : recipe.1=Finset.univ)
    (hsource : TableCanonical data.2.1 data.2.2)
    (hsub : CSP.Relations.IsSubdirectRelation (source data).relation) :
    rank R recipe.2<rank R data.2.2 := by
  classical
  let e := fullScopeEquiv recipe.1 hfull
  let S := reindexTable e recipe.2
  have hcan : TableCanonical data.2.1 S := by
    intro row hrow i
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hrow
    exact hrecipe.1.1 u hu (e.symm i)
  have hsubset : data.2.2⊆S := by
    intro row hrow
    let typed : ∀ i,(data.2.1 i : Set D) := fun i => ⟨row i,hsource row hrow i⟩
    have hold : typed∈(source data).predicate := hrow
    have hsat : typed∈(constraint data recipe).predicate := hrecipe.2.1.2 hold
    exact Finset.mem_image.mpr ⟨fun i => row i.val,hsat,rfl⟩
  have hproper : data.2.2≠S := by
    intro heq
    apply hrecipe.2.2
    intro typed htyped
    change (fun i => (typed i).val)∈data.2.2
    rw [heq]
    exact Finset.mem_image.mpr ⟨fun i => (typed i.val).val,htyped,rfl⟩
  have hlt := weakening_rank_lt R data.2.1 S data.2.2 (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ data.1.isLt)
    hcan (source_subdirect_physical data hsub) (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset,hproper⟩)
  rw [rank_reindexTable] at hlt
  exact hlt

theorem strict_recipe_rank_lt (w : (Fin m→D)→D) (data : Data D R)
    (recipe : Recipe D data.1.val) (hrecipe : IsStrictWeakening w data recipe)
    (hsource : TableCanonical data.2.1 data.2.2)
    (hsub : CSP.Relations.IsSubdirectRelation (source data).relation) :
    rank R recipe.2<rank R data.2.2 := by
  classical
  by_cases hfull : recipe.1=Finset.univ
  · exact strict_fullScope_rank_lt w data recipe hrecipe hfull hsource hsub
  · apply rank_lt_of_arity_lt R recipe.2 data.2.2 (by simpa only [Fintype.card_fin] using Nat.le_of_lt_succ data.1.isLt)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ recipe.1,hfull⟩)
    simpa using hlt

end ImpDichotomy.Complexity.LocalWeakeningCatalogue
