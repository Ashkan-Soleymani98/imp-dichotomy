import ImpDichotomy.CSP.RefinedTreeFeasibility
import ImpDichotomy.CSP.TreeCenters
import ImpDichotomy.CSP.TreePC

/-!
# Supported central/PC refinements in the original domain algebras

Finite propagation makes an actual one-coordinate refinement supported,
retaining its original central or PC certificates. The existing supported
reduction supplies the different-parent witnesses, while strategy
propagation supplies same-parent witnesses. This is the local refinement
used in the minimality proof of Zhuk Theorem 9.3.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem exists_oneConsistent_refined_central_pc_reduction (S : ReductionStrategy P w)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hconstraints : ∀ c ∈ P.constraints,
      IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent)
    (M : ClosedDomains (X := Fin n) w)
    (hMA : (S.stages (Fin.last S.length)).subset M)
    (hMs : (P.withDomains M.domains).IsOneConsistent)
    {kind : ReductionKind} (B : ClosedDomains (X := Fin n) w)
    (hB : HasReductionType P kind (S.stages (Fin.last S.length)) B)
    (hBne : ∀ x ∈ P.vars, (B.domains x).Nonempty)
    (hMB : M.subset B)
    (habs : kind ≠ .absorbing) (hlin : kind ≠ .linear)
    (selected : Fin n)
    (hfull : ∀ y, y ≠ selected → B.domains y = M.domains y) :
    ∃ G : ClosedDomains (X := Fin n) w,
      (∀ x, G.domains x ⊆ B.domains x) ∧
      HasReductionType P kind (S.stages (Fin.last S.length)) G ∧
      (P.withDomains G.domains).IsOneConsistent ∧ (P.withDomains G.domains).NonemptyDomains := by
  classical
  let A := S.stages (Fin.last S.length)
  obtain ⟨F, hsub, hG, _⟩ := P.exists_greatest_tree_supported_domains B.domains
  let G : ClosedDomains (X := Fin n) w :=
    ⟨F.domains B.domains, fun x => (F x).values_closed B.closed hconstraints⟩
  have haccepted (x : Fin n) (hx : x ∈ P.vars) : ∃ a, (F x).Accepts B.domains a :=
    S.refined_coordinate_tree_accepted hw hr hconstraints hcycle M hMA hMs B hB hBne hMB habs hlin selected hfull (F x) hx
  have hGne : (P.withDomains G.domains).NonemptyDomains := by
    intro x hx
    obtain ⟨a, ha⟩ := haccepted x hx
    exact ⟨a, (PropagationTree.mem_values B.domains (F x) a).mpr ha⟩
  have hGsub : A.subset G := fun x => (hsub x).trans (hB.1 x)
  refine ⟨G, hsub, ?_, hG, hGne⟩
  cases hk : kind with
  | absorbing => exact (habs hk).elim
  | linear => exact (hlin hk).elim
  | central =>
      have hcenters : ∀ x ∈ P.vars, IsCenter (A.operation x) (A.relative B x) := by
        simpa only [hk] using hB.2
      refine ⟨hGsub, ?_⟩
      intro x hx
      have hcenter := (F x).accepts_isCenter_of_nonempty hw A.domains B.domains
        (S.oneConsistent (Fin.last S.length)) A.closed hB.1 hcenters hconstraints hx (haccepted x hx)
      simpa only [G, ClosedDomains.relative, PropagationFamily.domains, PropagationTree.mem_values]
        using hcenter
  | pc =>
      have hpc : ∀ x ∈ P.vars,
          NoProperBinaryAbsorber (A.operation x) ∧ NoProperCenter (A.operation x) ∧
            IsPCSubuniverse (A.operation x) (A.relative B x) := by
        simpa only [hk] using hB.2
      refine ⟨hGsub, ?_⟩
      intro x hx
      refine ⟨(hpc x hx).1, (hpc x hx).2.1, ?_⟩
      have hpcRoot := (F x).accepts_isPC_of_nonempty hw A.domains B.domains
        (S.oneConsistent (Fin.last S.length)) A.closed hB.1
        (fun x hx => (hpc x hx).2.2) (fun x hx => ⟨(hpc x hx).1, (hpc x hx).2.1⟩)
        hconstraints hx (haccepted x hx)
      simpa only [G, ClosedDomains.relative, PropagationFamily.domains, PropagationTree.mem_values]
        using hpcRoot

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
