import ImpDichotomy.CSP.LinearNonlinearCentralReduction
import ImpDichotomy.CSP.LinearNonlinearIrreducibility
import ImpDichotomy.CSP.NonlinearInductionHypotheses

/-! # Central preservation from an actual lower-rank linear refinement

A satisfiable algebraic minimal linear family gives a smaller consistent
instance. Its intersection with the original central family is an actual
supported central step. The precise smaller9.7 induction hypothesis then
supplies a solution. Neither the original nor refined algebras are assumed
center-free, and no central-intersection minimality is used.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {n r bound : ℕ} {D : Type} [Fintype D] [DecidableEq D]
    {w : (Fin r → D) → D}

theorem HasReductionType.central_preserves_of_lower_algebraic_linear_refinement
    {P : ScopedInstance (Fin n) D} {A H L : ClosedDomains (X := Fin n) w}
    (hH : HasReductionType P .central A H) (hA : A.domains=P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (hneH : (P.withDomains H.domains).NonemptyDomains)
    (honeH : (P.withDomains H.domains).IsOneConsistent)
    (hL : AlgebraicMinimalLinearReduction P A L)
    (hsatL : (P.withDomains L.domains).Solutions.Nonempty)
    (hboundL : DomainProfile.domainRank P.vars L.domains<bound)
    (h97 : SmallerNonlinearIH w bound) : (P.withDomains H.domains).Solutions.Nonempty := by
  have hconsL:=hL.consistency_of_solutions hA hw.1.1 hr htables hcycle hirr hsatL
  have hinit : P.withDomains A.domains=P := by rw [hA]; rfl
  have honeA : (P.withDomains A.domains).IsOneConsistent:=hinit.symm ▸ hcycle.oneConsistent
  have hLfeasible : ∀ c∈P.constraints,∃ u∈c.table,c.Admissible L.domains u := by
    intro c hc
    obtain ⟨φ,hφ⟩:=hsatL
    exact ⟨_,hφ.2 c hc,fun _ => hφ.1 _⟩
  obtain ⟨htype,hone,hne⟩:=hL.central_commutation hH hw hr htables honeA honeH hneH hLfeasible
  obtain ⟨φ,hφ⟩:=h97 (P.withDomains L.domains) L (H.inter L) .central hboundL
    (by decide) htype rfl htables hconsL.1 hconsL.2 hne hone hsatL
  exact ⟨φ,fun x => (Finset.mem_inter.mp (hφ.1 x)).1,hφ.2⟩

end ImpDichotomy.CSP.ScopedInstance
