import ImpDichotomy.CSP.RankedNonlinkedComponents
import ImpDichotomy.CSP.RankedNonlinkedPCStrategies
import ImpDichotomy.CSP.SmallerNonlinearStrategyInduction

/-! # Both nonlinked cases of source 9.7 under the exact smaller IH

All recursive calls use proved strict active-domain rank bounds. The
absorbing/central case uses the actual linked-component intersection.
The PC case follows the actual finite nonlinear strategy, retaining
cycle consistency and irreducibility via the checked full Lemma 8.6.
Unused names are extended only with explicit nonempty target domains.
The supplied SmallerNonlinearIH remains the honest unresolved mutual
induction hypothesis; no global solution-preservation rule is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions ScopedInstance

variable {n m r : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {w : (Fin r → D) → D}

theorem System.IsCrucial.false_of_nonlinked_absorbing_or_central_smaller_IH
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j,DecidableEq (P.constraint j).Index]
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    {kind : ReductionKind} (hkind : kind=.absorbing ∨ kind=.central)
    (hred : HasReductionType P.toScoped kind B T) (hTne : ∀ x,(T.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    (hirr : P.toScoped.IsIrreducible) (hnl : ¬P.IsLinked)
    (bound : ℕ) (hbound : DomainProfile.domainRank P.toScoped.vars B.domains ≤ bound)
    (hIH : SmallerNonlinearIH w bound) : False := by
  classical
  have hfamily := hred.coordinate_family (fun x => x) (fun _ => Finset.mem_univ _)
  obtain ⟨C,hBC,hrank,hsub,hsat,hCT,hUne,honeU⟩ :=
    hcr.exists_ranked_nonlinear_component B T P hred.1 hTne hone hP hr hcycle hw hkind hfamily hirr hnl
  let U := T.intersect C
  let Q := P.toScoped.pruneUnused.withDomains C.domains
  have hQsub : Q.HasSubdirectSolutions := hsub.pruneUnused
  have hnonlinear : kind≠.linear := by rcases hkind with rfl | rfl <;> decide
  have hneQ : (Q.withDomains U.domains).NonemptyDomains := fun x _ => hUne x (Finset.mem_univ _)
  have htables := P.toScoped_constraints_closed B.closed hP
  have hsolActive : (Q.withDomains U.domains).Solutions.Nonempty :=
    hIH Q C U kind (hrank.trans_le hbound) hnonlinear hCT rfl htables
      hQsub.cycleConsistent hQsub.irreducible hneQ honeU hsat
  obtain ⟨a,ha⟩ := hsolActive
  obtain ⟨φ,hφ,_⟩ := (P.toScoped.withDomains U.domains).solution_extension_of_pruneUnused hUne ha
  have hUB : ∀ y,U.domains y⊆B.domains y := fun y a ha => hBC y (Finset.inter_subset_right ha)
  obtain ⟨f,hf,hfU⟩ := (P.toScoped_withDomains_solutions_nonempty_iff U.domains hUB).mp ⟨φ,hφ⟩
  have hsolT : f∈P.restrictedSolutions (fun y => B.relative T y) :=
    ⟨hf,fun y => Finset.inter_subset_left (hfU y)⟩
  let selected : Fin m := Classical.choice hcr.nonempty
  have hempty := (hcr.constraint selected).unsatisfiable
  exact (show f∉(∅ : Set (∀ y,(B.domains y : Set D))) from fun h => h) (hempty ▸ hsolT)

theorem System.IsCrucial.false_of_nonlinked_pc_smaller_IH
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j,DecidableEq (P.constraint j).Index]
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    (hred : HasReductionType P.toScoped .pc B T) (hTne : ∀ x,(T.domains x).Nonempty)
    (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    (hirr : P.toScoped.IsIrreducible) (hnl : ¬P.IsLinked)
    (bound : ℕ) (hbound : DomainProfile.domainRank P.toScoped.vars B.domains ≤ bound)
    (hIH : SmallerNonlinearIH w bound) : False := by
  classical
  obtain ⟨C,kind,hkind,hfirst,hproper,hrank,hsub,S,hmin,hnonlinear,hstop⟩ :=
    hcr.exists_ranked_nonlinear_strategy_under_pc_reduction B T P hred hTne hone hP hr hcycle hw hirr hnl
  have hocc : ∃ x,P.Occurs x := by
    by_contra h
    apply hnl
    intro x hx
    exact (h ⟨x,hx⟩).elim
  obtain ⟨x,_⟩ := hocc
  have hboundS : DomainProfile.domainRank
      (P.toScoped.withDomains C.domains).pruneUnused.vars (S.stages 0).domains < bound := by
    rw [S.initial]
    exact hrank.trans_le hbound
  have hsatS : ((P.toScoped.withDomains C.domains).pruneUnused.withDomains (S.stages 0).domains).Solutions.Nonempty := by
    rw [S.initial]
    obtain ⟨a,ha⟩ := S.nonempty 0 x (Finset.mem_univ _)
    have haC : a∈C.domains x := by simpa only [S.initial] using ha
    obtain ⟨φ,hφ,_⟩ := hsub ⟨x,Finset.mem_univ _⟩ a haC
    exact ⟨_,(P.toScoped.withDomains C.domains).activeAssignment_solution hφ⟩
  have hcycleS : ((P.toScoped.withDomains C.domains).pruneUnused.withDomains (S.stages 0).domains).IsCycleConsistent := by
    rw [S.initial]
    exact hsub.pruneUnused.cycleConsistent
  have hirrS : ((P.toScoped.withDomains C.domains).pruneUnused.withDomains (S.stages 0).domains).IsIrreducible := by
    rw [S.initial]
    exact hsub.pruneUnused.irreducible
  have hsolActive := S.active_final_solution_of_smaller_IH hmin hnonlinear hw hr
    (P.toScoped_constraints_closed B.closed hP) bound hboundS hIH hcycleS hirrS hsatS
  obtain ⟨a,ha⟩ := hsolActive
  let F := (S.stages (Fin.last S.length)).domains
  obtain ⟨φ,hφ,_⟩ := (P.toScoped.withDomains F).solution_extension_of_pruneUnused
    (S.nonempty (Fin.last S.length)) ha
  have hφT : φ∈(P.toScoped.withDomains T.domains).Solutions :=
    ⟨fun y => hstop y.val (hφ.1 y),hφ.2⟩
  obtain ⟨f,hf⟩ := (P.toScoped_withDomains_solutions_nonempty_iff T.domains hred.1).mp ⟨φ,hφT⟩
  let selected : Fin m := Classical.choice hcr.nonempty
  have hempty := (hcr.constraint selected).unsatisfiable
  exact (show f∉(∅ : Set (∀ y,(B.domains y : Set D))) from fun h => h) (hempty ▸ hf)

theorem System.IsCrucial.isLinked_of_smaller_IH
    (B T : ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (B.domains x : Set D)) m)
    [∀ j,DecidableEq (P.constraint j).Index]
    (hcr : P.IsCrucial (fun x => B.operation x) (fun x => B.relative T x))
    {kind : ReductionKind} (hkind : kind≠.linear) (hred : HasReductionType P.toScoped kind B T)
    (hTne : ∀ x,(T.domains x).Nonempty) (hone : P.IsOneConsistentOn (fun x => B.relative T x))
    (hP : P.PreservedBy (fun x => B.operation x)) (hr : 2≤r)
    (hcycle : P.IsPathCycleConsistent) (hw : IsSpecialWeakNearUnanimity w)
    (hirr : P.toScoped.IsIrreducible)
    (bound : ℕ) (hbound : DomainProfile.domainRank P.toScoped.vars B.domains ≤ bound)
    (hIH : SmallerNonlinearIH w bound) : P.IsLinked := by
  by_contra hnl
  cases kind with
  | absorbing =>
    exact hcr.false_of_nonlinked_absorbing_or_central_smaller_IH B T P
      (Or.inl rfl) hred hTne hone hP hr hcycle hw hirr hnl bound hbound hIH
  | central =>
    exact hcr.false_of_nonlinked_absorbing_or_central_smaller_IH B T P
      (Or.inr rfl) hred hTne hone hP hr hcycle hw hirr hnl bound hbound hIH
  | pc => exact hcr.false_of_nonlinked_pc_smaller_IH B T P hred hTne hone hP hr hcycle hw hirr hnl bound hbound hIH
  | linear => exact hkind rfl

end ImpDichotomy.CSP.Heterogeneous
