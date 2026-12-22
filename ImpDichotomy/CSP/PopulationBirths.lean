import ImpDichotomy.CSP.PopulationStageConnectivity

/-!
# Concrete finite births for an indefinitely transformed cover

Organisms are their actual birth stage and their finite index at that
stage. Every bounded birth prefix is finite, independently of how many
variables each transformation creates. If births occur after every time
bound, the actual organism type is infinite. These facts discharge the
two counting hypotheses of source 8.29 for a constructed cover trace;
neither is an abstract termination assumption.
-/

namespace ImpDichotomy.CSP.Population.Births

def Organism (count : ℕ → ℕ) := (t : ℕ) × Fin (count t)

def birth {count : ℕ → ℕ} (x : Organism count) : ℕ := x.1

theorem prefix_finite (count : ℕ → ℕ) (cutoff : ℕ) :
    Set.Finite {x : Organism count | birth x≤cutoff} := by
  let prefixType := (t : Fin (cutoff+1)) × Fin (count t.val)
  let embed : prefixType → Organism count := fun x => ⟨x.1.val,x.2⟩
  apply (Set.finite_range embed).subset
  rintro ⟨t,i⟩ ht
  exact ⟨⟨⟨t,by change t≤cutoff at ht; omega⟩,i⟩,rfl⟩

theorem infinite_of_unbounded_births (count : ℕ → ℕ)
    (hbirths : ∀ cutoff,∃ t,cutoff<t ∧ 0<count t) :
    Set.Infinite (Set.univ : Set (Organism count)) := by
  intro hfinite
  obtain ⟨cutoff,hcutoff⟩ := (hfinite.image birth).bddAbove
  obtain ⟨t,ht,hpos⟩ := hbirths cutoff
  have hbound : t≤cutoff := hcutoff ⟨⟨t,⟨0,hpos⟩⟩,Set.mem_univ _,rfl⟩
  omega

theorem infinite_of_positive_births (count : ℕ → ℕ) (hpos : ∀ t,0<count (t+1)) :
    Set.Infinite (Set.univ : Set (Organism count)) :=
  infinite_of_unbounded_births count (fun t => ⟨t+1,by omega,hpos t⟩)

end ImpDichotomy.CSP.Population.Births
