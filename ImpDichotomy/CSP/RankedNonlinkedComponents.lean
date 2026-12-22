import ImpDichotomy.CSP.LinkedComponentProfileDescent

/-! # The nonlinear nonlinked branch with a proved smaller active instance

Every constructor datum is literal. The additional inequality is the
strict source Section 9 domain-profile descent after retaining only
occurring variable names. No smaller-instance induction hypothesis is
used to obtain these data.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {n r m : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D}

theorem System.IsCrucial.exists_ranked_nonlinear_component
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j,DecidableEq (P.constraint j).Index]
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (hT : B.subset T) (hTne : ∀ x,(T.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    {kind : ReductionKind} (hkind : kind=.absorbing ∨ kind=.central)
    (hfamily : UniformStructuralFamily kind (fun x => B.operation x) (fun x => B.relative T x))
    (hirr : P.toScoped.IsIrreducible) (hnl : ¬P.IsLinked) :
    ∃ C : ClosedDomains (X := Fin n) w,
      B.subset C ∧
      DomainProfile.domainRank P.toScoped.pruneUnused.vars C.domains <
        DomainProfile.domainRank P.toScoped.vars B.domains ∧
      (P.toScoped.withDomains C.domains).HasSubdirectSolutions ∧
      (P.toScoped.pruneUnused.withDomains C.domains).Solutions.Nonempty ∧
      HasReductionType P.toScoped.pruneUnused kind C (T.intersect C) ∧
      (P.toScoped.withDomains (T.intersect C).domains).NonemptyDomains ∧
      (P.toScoped.withDomains (T.intersect C).domains).IsOneConsistent := by
  classical
  have hnot := hnl
  unfold System.IsLinked at hnot
  push_neg at hnot
  obtain ⟨x,hx,a,b,hab⟩ := hnot
  obtain ⟨c,hc⟩ := hTne x
  let c' : (B.domains x : Set D) := ⟨c,hT x hc⟩
  let C := P.activeLinkedClosedDomains B hP (by omega) hcycle hw.1.1 x c'
  have hsub := hcr.activeLinkedFiniteDomains_subdirect P hirr hnl hx c'
  have hrank := P.activeLinkedFiniteDomains_active_rank_lt hcycle
    (fun hy hz => hcr.path_between_occurring hy hz) hx hab c'
  obtain ⟨hred,hne,hone'⟩ := hcr.finite_component_nonlinear_reduction B T P hT hTne hone
    hP hr hcycle hw hkind hfamily hx c' hc
  obtain ⟨v,hv⟩ := hne x (Finset.mem_univ _)
  have hvC : v∈C.domains x := Finset.inter_subset_right hv
  obtain ⟨φ,hφ,_⟩ := hsub ⟨x,Finset.mem_univ _⟩ v hvC
  have hsatActive : (P.toScoped.pruneUnused.withDomains C.domains).Solutions.Nonempty := by
    have h := (P.toScoped.withDomains C.domains).activeAssignment_solution hφ
    exact ⟨_,h⟩
  exact ⟨C,(fun y => P.activeLinkedFiniteDomains_subset x c' y),hrank,hsub,hsatActive,
    hred.pruneUnused,hne,hone'⟩

end ImpDichotomy.CSP.Heterogeneous
