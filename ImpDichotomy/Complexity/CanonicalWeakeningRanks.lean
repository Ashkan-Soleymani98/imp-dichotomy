import ImpDichotomy.Complexity.WeakeningRelationRanks
import ImpDichotomy.Complexity.RestrictionRelationRanks

/-!
# Ranking current-admissible source tables without a stale-row assumption

Semantic domain restriction may retain raw rows outside the current
profile. Filtering them changes neither the typed source relation nor
any weakening predicate. The recursive language rank therefore uses the
actual admissible source table, with no raw canonicality premise.
-/

namespace ImpDichotomy.Complexity.LocalWeakeningCatalogue

open Algebra CSP.Heterogeneous FiniteRelationRanks

variable {D : Type} [Fintype D] [DecidableEq D] {R m : ℕ}

def canonicalData (data : Data D R) : Data D R :=
  ⟨data.1,(data.2.1,restrictTable data.2.2 data.2.1)⟩

theorem source_canonicalData_relation (data : Data D R) :
    (source (canonicalData data)).relation=(source data).relation := by
  ext row
  change (fun i => (row i).val)∈restrictTable data.2.2 data.2.1 ↔
    (fun i => (row i).val)∈data.2.2
  rw [mem_restrictTable]
  exact and_iff_left (fun i => (row i).property)

theorem source_canonicalData_predicate (data : Data D R) :
    (source (canonicalData data)).predicate=(source data).predicate := by
  ext a
  exact Eq.to_iff (congrArg (fun T => a∈T) (source_canonicalData_relation data))

theorem strict_canonicalData (w : (Fin m→D)→D) (data : Data D R)
    (recipe : Recipe D data.1.val) (hrecipe : IsStrictWeakening w data recipe) :
    IsStrictWeakening w (canonicalData data) recipe := by
  rcases hrecipe.1 with ⟨hcan,hclosed,hcompatible,hnodummy,hscope,hforward⟩
  have hf : (source (canonicalData data)).predicate⊆(constraint data recipe).predicate := by
    rw [source_canonicalData_predicate]
    exact hforward
  refine ⟨⟨hcan,hclosed,hcompatible,hnodummy,hscope,hf⟩,⟨hscope,hf⟩,?_⟩
  intro hback
  apply hrecipe.2.2
  rw [←source_canonicalData_predicate data]
  exact hback

theorem strict_recipe_filtered_rank_lt (w : (Fin m→D)→D) (data : Data D R)
    (recipe : Recipe D data.1.val) (hrecipe : IsStrictWeakening w data recipe)
    (hsub : CSP.Relations.IsSubdirectRelation (source data).relation) :
    rank R recipe.2<rank R (restrictTable data.2.2 data.2.1) := by
  have hcanonical : TableCanonical (canonicalData data).2.1 (canonicalData data).2.2 := by
    intro row hrow
    exact ((mem_restrictTable _ _ _).mp hrow).2
  have hsub' : CSP.Relations.IsSubdirectRelation (source (canonicalData data)).relation := by
    rwa [source_canonicalData_relation]
  exact strict_recipe_rank_lt w (canonicalData data) recipe
    (strict_canonicalData w data recipe hrecipe) hcanonical hsub'

end ImpDichotomy.Complexity.LocalWeakeningCatalogue
