import ImpDichotomy.CSP.SmallerNonlinearCleanup
import ImpDichotomy.CSP.StrategyPrepend
import ImpDichotomy.CSP.StrategyPCIntersections
import ImpDichotomy.CSP.StrategyPCTreeFeasibility
import ImpDichotomy.CSP.PCArcRefinement

/-!
# PC preservation using an actual lower-rank linear refinement

The original PC family is not assumed satisfiable. A satisfiable minimal
linear refinement lies strictly below the displayed induction bound.
Its classes may acquire centers. Actual absorbing/central cleanup below
that bound removes them, while the original PC restriction stays feasible
on every actual propagation tree. Final PC arc refinement and the precise
smaller 9.7 hypothesis then give an original PC-restricted solution.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions ReductionStrategy

variable {D : Type} [Fintype D] [DecidableEq D] {n r bound : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem HasReductionType.pc_preserves_of_lower_linear_refinement
    {A H L : ClosedDomains (X := Fin n) w}
    (hH : HasReductionType P .pc A H) (hA : A.domains=P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hneH : (P.withDomains H.domains).NonemptyDomains)
    (honeH : (P.withDomains H.domains).IsOneConsistent)
    (hL : IsMinimalReductionOfType P .linear A L)
    (hsatL : (P.withDomains L.domains).Solutions.Nonempty)
    (hboundL : DomainProfile.domainRank P.vars L.domains<bound)
    (h97 : SmallerNonlinearIH w bound) : (P.withDomains H.domains).Solutions.Nonempty := by
  classical
  by_cases hproper : IsProperReduction P A L
  · have hconsL := hL.consistency_of_solutions hA hw hr htables hcycle hirr hsatL
    obtain ⟨S,hSmin,hSkinds,hSfacts,hSno⟩ := exists_satisfiable_absorbing_central_cleanup
      (P := P.withDomains L.domains) L rfl hw hr htables hconsL.1 hconsL.2 hsatL hboundL h97
    have hS0 : S.stages 0=L := ClosedDomains.eq_of_domains_eq (S.stages 0) L S.initial
    have hfirst : IsMinimalReductionOfType P .linear A (S.stages 0) := by rw [hS0]; exact hL
    have hfirstProper : IsProperReduction P A (S.stages 0) := by rw [hS0]; exact hproper
    have hinit : P.withDomains A.domains=P := by rw [hA]; rfl
    have honeA : (P.withDomains A.domains).IsOneConsistent := hinit.symm ▸ hcycle.oneConsistent
    have hneA : (P.withDomains A.domains).NonemptyDomains := by
      obtain ⟨φ,hφ⟩ := hsat
      rw [hinit]
      exact fun x hx => ⟨φ ⟨x,hx⟩,hφ.1 _⟩
    let T := S.prepend A hA .linear hfirst.1 hfirstProper honeA hneA
    have hlast : T.stages (Fin.last T.length)=S.stages (Fin.last S.length) :=
      S.prepend_last_stage A hA .linear hfirst.1 hfirstProper honeA hneA
    have hTkinds : ∀ i,T.kinds i≠.pc := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change ReductionKind.linear≠.pc
        decide
      · change S.kinds j≠.pc
        rcases hSkinds j with h | h <;> rw [h] <;> decide
    let F := S.stages (Fin.last S.length)
    have htrees : ∀ x∈P.vars,∀ U : PropagationTree P x,∃ a,U.Accepts (H.inter F).domains a := by
      intro x hx U
      have h := T.pc_tree_accepts_intersection_through_nonPC_history hw hr htables H hH
        hneH honeH hTkinds U hx (Fin.last T.length)
      simpa only [hlast] using h
    have hinter : ∀ x∈P.vars,(H.domains x∩F.domains x).Nonempty := by
      intro x hx
      obtain ⟨a,ha⟩ := htrees x hx (.leaf x)
      exact ⟨a,ha⟩
    have htype : HasReductionType P .pc F (H.inter F) := by
      have ht := T.pc_intersection_reduction_of_final_no_obstructions hw hr H
        (fun x hx => (hH.2 x hx).2.2) (Fin.last T.length)
        (by simpa only [hlast] using hinter) (by simpa only [hlast] using hSno)
      simpa only [hlast] using ht
    obtain ⟨G,hGsub,hGtype,honeG,hneG⟩ := P.exists_pc_arc_refinement_of_tree_feasible F (H.inter F)
      htype.1 hw (S.oneConsistent (Fin.last S.length)) hSno
      (fun x hx => (htype.2 x hx).2.2) htables htrees
    have hrank : ∀ j,S.profileRank j≤DomainProfile.domainRank P.vars L.domains := by
      intro j
      induction j using Fin.induction with
      | zero =>
          change DomainProfile.domainRank P.vars (S.stages 0).domains≤DomainProfile.domainRank P.vars L.domains
          rw [S.initial]
          exact Nat.le_refl _
      | succ j ih => exact (S.profileRank_step_lt hSmin hw hr j).le.trans ih
    have hFbound : DomainProfile.domainRank P.vars F.domains<bound :=
      (hrank (Fin.last S.length)).trans_lt hboundL
    obtain ⟨φ,hφ⟩ := h97 (P.withDomains F.domains) F G .pc hFbound (by decide) hGtype rfl
      htables (hSfacts (Fin.last S.length)).2.1 (hSfacts (Fin.last S.length)).2.2
      hneG honeG (hSfacts (Fin.last S.length)).1
    exact ⟨φ,fun x => (Finset.mem_inter.mp (hGsub x.val (hφ.1 x))).1,hφ.2⟩
  · have heq : ∀ x∈P.vars,A.domains x=L.domains x := by
      intro x hx
      by_contra h
      exact hproper ⟨x,hx,Ne.symm h⟩
    have hrank : DomainProfile.domainRank P.vars A.domains=DomainProfile.domainRank P.vars L.domains := by
      apply congrArg DomainProfile.rank
      exact Finset.image_congr heq
    have hboundA : DomainProfile.domainRank P.vars A.domains<bound := by rw [hrank]; exact hboundL
    exact h97 P A H .pc hboundA (by decide) hH hA htables hcycle hirr hneH honeH hsat

end ImpDichotomy.CSP.ScopedInstance
