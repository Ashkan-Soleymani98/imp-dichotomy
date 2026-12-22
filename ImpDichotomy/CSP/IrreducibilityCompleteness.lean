import ImpDichotomy.CSP.ProjectedObstructionCoverage
import ImpDichotomy.CSP.ProjectedSolutionExtension
import ImpDichotomy.CSP.ScopedNormalization
import ImpDichotomy.CSP.MaximalPartitionEnumeration
import ImpDichotomy.CSP.IrreducibilityFibers

/-!
# Completeness of the actual maximal-partition irreducibility tests

Every nonfragmented nonlinked projected witness has a proper linked
congruence. Its actual maximal proper extension appears in the computed
root-partition list. Actual cycle transport and saturation cover all occurring
witness variables; checked subdirectness then extends to the witness, including
its unused variables and projected nullary constraints. This proves the
irreducibility implication, rather than assuming a final solver principle.
-/

namespace ImpDichotomy.CSP

open Algebra CongruenceCodes

variable {n k m : ℕ} {D : Type} [DecidableEq D]

theorem irreducible_of_all_maximal_projections_subdirect
    (domain : D ≃ Fin k) (w : (Fin m → D) → D) (P : ScopedInstance (Fin n) D)
    (hclosed : ∀ x, IsSubuniverse w (P.domains x : Set D))
    (htables : ∀ c ∈ P.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table)
    (hcycle : P.IsCycleConsistent) (hfeasible : P.ConstraintsFeasible)
    (hdomains : ∀ x ∈ P.vars, (P.domains x).Nonempty)
    (hchecked : ∀ root : P.vars, ∀ p ∈ maximalRootPartitions domain w (P.domains root.val),
      (propagatedProjection P hcycle.oneConsistent root p.partition).HasSubdirectSolutions) :
    P.IsIrreducible := by
  classical
  intro Q hproj
  by_cases hfragment : Q.IsFragmented
  · exact Or.inl hfragment
  by_cases hlinkedQ : Q.IsLinked
  · exact Or.inr (Or.inl hlinkedQ)
  apply Or.inr
  apply Or.inr
  let Qn := Q.withDomains P.domains
  have hprojN : Qn.IsProjectedSubinstance P := Q.normalized_projectedSubinstance P hproj
  have hcycleN : Qn.IsCycleConsistent := Qn.projectedSubinstance_cycleConsistent P hprojN hcycle
  have hnotN : ¬ Qn.IsLinked := by
    intro h
    exact hlinkedQ ((Q.withDomains_linked_iff P.domains (fun x hx => (hproj.2.1 x hx).symm)).mp h)
  have htablesN : ∀ c ∈ Qn.constraints, ∀ a : Fin m → c.scope → D,
      (∀ i, a i ∈ c.table) → (fun x => w (fun i => a i x)) ∈ c.table := by
    intro c' hc'
    obtain ⟨c, hc, A, rfl⟩ := hprojN.2.2 c' hc'
    exact c.project_closed P.domains A (htables c hc) hclosed
  obtain ⟨root, hroot, congruence, hmax, hcontains⟩ :=
    Qn.exists_maximal_congruence_of_not_linked hclosed htablesN hcycleN hnotN
  obtain ⟨part, hpart, hrelation⟩ := maximalRootPartitions_complete_relations domain w
    (P.domains root.val) (hclosed root.val) congruence hmax
  have hblocks : ∀ i a, a ∈ part.partition.blocks i → ∀ b,
      LinkedByPaths Qn.codedInstance Qn.codedDomains root a b → b ∈ part.partition.blocks i := by
    intro i a ha b hab
    obtain ⟨path, hpath⟩ := hab
    have haP := part.partition.subset i ha
    have hbP : b ∈ P.domains root.val := hpath.endpoints.2
    have hconnected : Qn.ValueConnected (root.val, a) (root.val, b) :=
      (Qn.coded_valueConnected_iff root root a b haP).mpr ⟨path, hpath⟩
    have hrel := hcontains ⟨a, haP⟩ ⟨b, hbP⟩ hconnected
    have hclasses := (hrelation ⟨a, haP⟩ ⟨b, hbP⟩).mp hrel
    have hmem := part.partition.mem_classOf b hbP
    rw [← hclasses, part.partition.classOf_eq haP ha] at hmem
    exact hmem
  let rootP := Q.embeddedVariable P hproj root
  let H := propagatedPartitionState P hcycle.oneConsistent rootP part.partition
  let I := P.assignedVariables H
  have hcover : ∀ y, Q.Occurs y → y ∈ I := by
    intro y hy
    have hyQ : y ∈ Q.vars := by
      obtain ⟨c, hc, hyc⟩ := hy
      exact Q.scopes_subset c hc hyc
    exact propagated_covers_nonfragmented_projection P Q hproj hcycle hfragment
      root ⟨y, hyQ⟩ hroot hy part.partition hblocks
  have hI : (P.vars ∩ I).Nonempty := by
    have hr : H rootP.val = some part.partition :=
      propagatedPartitionState_root P hcycle.oneConsistent rootP part.partition
    exact ⟨rootP.val, Finset.mem_inter.mpr ⟨rootP.property,
      P.mem_assignedVariables H rootP.val rootP.property part.partition hr⟩⟩
  have hsub : (P.project I).HasSubdirectSolutions := hchecked rootP part hpart
  exact P.projected_witness_subdirect_of_covered Q hproj I hcover hfeasible hdomains hI hsub

end ImpDichotomy.CSP
