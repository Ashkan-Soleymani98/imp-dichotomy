import ImpDichotomy.Complexity.NonlinearDomainStepRepresentation
import ImpDichotomy.Complexity.NonlinearDomainStepSize
import ImpDichotomy.CSP.LocalNonlinearDomainPreservation

/-!
# Actual written nonlinear steps satisfy the literal local source theorem

The machine certificate is unconditional on all raw arrays. The SAT
equivalence here uses exactly the earlier/current nonlinear induction
premise of the checked local mathematical theorem; it is not a complete
CSP solver or a supplied solution-preservation oracle.
-/

namespace ImpDichotomy.Complexity.NonlinearDomainStepMachine

open Algebra CSP.AlgebraicReductions CSP.ScopedInstance NonlinearDomainCatalogue

variable {D : Type} [Fintype D] [DecidableEq D] {r n : ℕ}

theorem run_local_choice (w : (Fin r→D)→D) (P : CSP.ScopedInstance (Fin n) D)
    (raw : ScopedInstanceMachine.Data (D := D)) (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (h : (run w raw).1.1=true) :
    let chosen := (run w raw).1
    ∃x : P.vars,chosen.2.2.1=x.val.val ∧ chosen.2.2.2.Nonempty ∧
      chosen.2.2.2⊂P.domains x.val ∧
      HasLocalNonlinearChoice (P := P) (⟨P.domains,hclosed⟩ : ClosedDomains w)
        (reductionKind chosen.2.1) x.val chosen.2.2.2 ∧
      ScopedInstanceMachine.Represents
        (P.withDomains (ScopedDomainUpdateMachine.updatedDomains P x.val chosen.2.2.2)) (run w raw).2 := by
  obtain ⟨x,hname,hcandidate,hproperty,hBA,hcenter,hout⟩ := run_selected w P raw hraw hclosed h
  refine ⟨x,hname,hcandidate.1,hcandidate.2.1,?_,hout⟩
  unfold reductionKind
  split_ifs with h0 h1
  · simpa only [HasLocalNonlinearChoice,ClosedDomains.operation,Property,relative,if_pos h0] using hproperty
  · simpa only [HasLocalNonlinearChoice,ClosedDomains.operation,Property,relative,if_neg h0,if_pos h1] using hproperty
  · have h2 : (run w raw).1.2.1=2 := by
      apply Fin.ext
      have hb := (run w raw).1.2.1.isLt
      have hn0 : (run w raw).1.2.1.val≠0 := fun he => h0 (Fin.ext he)
      have hn1 : (run w raw).1.2.1.val≠1 := fun he => h1 (Fin.ext he)
      omega
    refine ⟨fun y hy => ⟨hBA h0 y hy,hcenter h2 y hy⟩,?_⟩
    simpa only [ClosedDomains.operation,Property,relative,if_neg h0,if_neg h1] using hproperty

theorem run_satisfiability_step (w : (Fin r→D)→D)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (P : CSP.ScopedInstance (Fin n) D) (raw : ScopedInstanceMachine.Data (D := D))
    (hraw : ScopedInstanceMachine.Represents P raw)
    (hclosed : ∀x,IsSubuniverse w (P.domains x : Set D))
    (htables : ∀c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope→D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (h97 : SmallerNonlinearIH w (CSP.DomainProfile.domainRank P.vars P.domains+1))
    (h : (run w raw).1.1=true) :
    ∃B : CSP.Domains (Fin n) D,
      ScopedInstanceMachine.Represents (P.withDomains B) (run w raw).2 ∧
      (∀x,B x⊆P.domains x) ∧ (∀x,IsSubuniverse w (B x : Set D)) ∧
      CSP.domainMass B<CSP.domainMass P.domains ∧
      ((P.withDomains B).Solutions.Nonempty ↔ P.Solutions.Nonempty) := by
  obtain ⟨x,hname,hne,hproper,hchoice,hout⟩ := run_local_choice w P raw hraw hclosed h
  let values := (run w raw).1.2.2.2
  let B := ScopedDomainUpdateMachine.updatedDomains P x.val values
  have hvalues : IsSubuniverse w (values : Set D) := run_selected_closed w hw.1.1 P raw hraw hclosed h
  refine ⟨B,hout,ScopedDomainUpdateMachine.updatedDomains_subset P x.val values hproper.subset,
    ScopedDomainUpdateMachine.updatedDomains_isSubuniverse P x.val values w hclosed hvalues,
    ScopedDomainUpdateMachine.updatedDomains_mass_lt P x.val values hproper,?_⟩
  have heq : B=Function.update P.domains x.val values := by
    funext y
    by_cases hy : y=x.val
    · subst y
      simp only [B,ScopedDomainUpdateMachine.updatedDomains,if_true,Function.update_self]
    · simp only [B,ScopedDomainUpdateMachine.updatedDomains,hy,if_false,Function.update_of_ne hy]
  rw [heq]
  exact hchoice.single_domain_solutions_iff (⟨P.domains,hclosed⟩ : ClosedDomains w) rfl
    (reductionKind (run w raw).1.2.1) x.val x.property values hproper.subset hne hproper.ne
    hw hr htables hcycle hirr h97

end ImpDichotomy.Complexity.NonlinearDomainStepMachine
