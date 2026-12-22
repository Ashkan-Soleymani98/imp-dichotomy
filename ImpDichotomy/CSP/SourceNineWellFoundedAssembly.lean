import ImpDichotomy.CSP.InductionHypothesisBounds

/-! # Well-founded assembly of nonlinear preservation and strategy criticality

The remaining connected-cover construction must use only strict smaller
nonlinear and criticality hypotheses. Given that actual construction,
strong induction proves every nonlinear and criticality bound, including
the equal-rank calls used before the three-copy step. This does not prove
the connected-cover construction or assume it as a project axiom.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra

variable {D : Type} [Fintype D] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

theorem sourceNine_joint_bounds_of_connected_cover_steps
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (connectedStep : ∀ bound,SmallerNonlinearIH w bound → SmallerStrategyCriticalityIH w bound →
      EarlierConnectedCoverIH w bound) :
    ∀ bound,SmallerNonlinearIH w (bound+1) ∧ SmallerStrategyCriticalityIH w (bound+1) := by
  intro bound
  induction bound using Nat.strong_induction_on with
  | h bound ih =>
      have h97 : SmallerNonlinearIH w bound := by
        intro n P A B kind hrank
        exact (ih _ hrank).1 P A B kind (Nat.lt_succ_self _)
      have h98 : SmallerStrategyCriticalityIH w bound := by
        intro n P S hS hrank
        exact (ih _ hrank).2 P S hS (Nat.lt_succ_self _)
      have h96 : EarlierConnectedCoverIH w bound := connectedStep bound h97 h98
      constructor
      · intro n P A B kind hrank hkind hred hA htables hcycle hirr hne hone hsat
        have hle : DomainProfile.domainRank P.vars A.domains≤bound := Nat.le_of_lt_succ hrank
        exact hred.solution_of_strategy_mutual_IH hkind hA hw hr htables hcycle hirr hsat hone hne
          (h97.mono hle) (h98.mono hle) (h96.mono hle)
      · intro n P S hS hrank htables hcycle hirr selected hcr
        have hle : DomainProfile.domainRank P.vars (S.stages (Fin.last S.length)).domains≤bound :=
          Nat.le_of_lt_succ hrank
        exact (S.criticality_of_strategy_mutual_IH hS hw hr htables hcycle hirr selected hcr
          (h97.mono hle) (h98.mono hle) (h96.mono hle)).2

end ImpDichotomy.CSP.ScopedInstance
