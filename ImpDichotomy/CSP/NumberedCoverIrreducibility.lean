import ImpDichotomy.CSP.NumberedParentLinked
import ImpDichotomy.CSP.ParentProjectedFragments
import ImpDichotomy.CSP.ProjectedFeasibility
import ImpDichotomy.CSP.EmptyIncidenceSolutions

/-!
# Actual irreducibility of numbered expanded covers

This is the irreducibility assertion of Zhuk Lemma 6.1 in the finite
normalized domain-system setting used by the strategy proof. Construct the
literal original projected witness for each projected copied instance and
apply original irreducibility to it. Fragmentation and subdirectness pull
back by checked table arguments; linkedness pulls back through actual
edges and proved parent-copy gluing. If no original witness variable
occurs, actual table and domain feasibility supplies subdirect solutions.
No irreducibility-transport or source-classification premise is added.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem numberedCoverStrategy_irreducible
    (S : ReductionStrategy P w) (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (C : NormalizedExpandedCover (P.domainSystem (S.stages 0)) (P.domainOperations (S.stages 0))) :
    C.numberedSystem.toScoped.IsIrreducible := by
  intro U hproj
  by_cases hfragmented : U.IsFragmented
  · exact Or.inl hfragmented
  let parent := fun y => (C.numberedParent y).val
  have hparent : ∀ y ∈ U.vars, parent y ∈ P.vars := fun y _ => (C.numberedParent y).property
  have hne : ∀ x : P.vars, ((S.stages 0).domains x.val).Nonempty :=
    fun x => S.nonempty 0 x.val x.property
  have hneP : P.NonemptyDomains := by
    intro x hx
    have h := S.nonempty 0 x hx
    rwa [S.initial] at h
  have hdomains : ∀ y ∈ U.vars, U.domains y = (S.stages 0).domains (parent y) := hproj.2.1
  have hcover : ExpandedCovering (P.domainSystem (S.stages 0)) (U.parentOnVars P parent hparent)
      (U.domainSystem ((S.stages 0).copy parent)) := S.numbered_projected_cover C U hproj
  have hRproj := S.projectedOriginalWitness_isProjected C U
  have hpull : (S.projectedOriginalWitness C U).HasSubdirectSolutions → U.HasSubdirectSolutions := by
    intro hsub
    exact P.parentProjectedInstance_subdirect_pullback U (S.stages 0) S.initial parent hparent
      hcover hne hdomains hsub
  rcases hirr _ hRproj with hRfrag | hRlinked | hRsub
  · exact (hfragmented (P.parentProjectedInstance_fragmented_pullback U (S.stages 0)
      parent hparent hcover hRfrag)).elim
  · by_cases hocc : ∃ x, (S.projectedOriginalWitness C U).Occurs x
    · exact Or.inr (Or.inl (S.numbered_projected_linked_of_occurring hcycle C U hproj hfragmented hRlinked hocc))
    · have hno : ∀ x ∈ (S.projectedOriginalWitness C U).vars, ¬(S.projectedOriginalWitness C U).Occurs x :=
        fun x _ hx => hocc ⟨x, hx⟩
      have hsub := (S.projectedOriginalWitness C U).hasSubdirectSolutions_of_no_occurs hno
        (hRproj.nonemptyDomains hneP) (hRproj.tables_nonempty hcycle.oneConsistent hneP S.nullary)
      exact Or.inr (Or.inr (hpull hsub))
  · exact Or.inr (Or.inr (hpull hRsub))

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
