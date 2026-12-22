import ImpDichotomy.CSP.InactiveVariablePruning
import ImpDichotomy.CSP.MinimalDomainProfiles

/-! # Source Section 9 ranks on actual occurring-variable domains

Every occurring domain shrinking strictly gives a literal rank decrease
after pruning unused names. Minimal steps are nonincreasing even when
they become improper after this pruning. This handles steps affecting
only unused declared variables without pretending they are proper steps
of the smaller active instance.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]

theorem domainRank_active_lt_of_all_occurring_proper
    (P : ScopedInstance X D) (A B : Domains X D)
    (hsub : ∀ x,B x⊆A x) (hocc : ∃ x,P.Occurs x)
    (hproper : ∀ x,P.Occurs x → B x≠A x) :
    DomainProfile.domainRank P.pruneUnused.vars B < DomainProfile.domainRank P.vars A := by
  obtain ⟨x,hx⟩ := hocc
  have hactive : DomainProfile.domainRank P.activeVariables B <
      DomainProfile.domainRank P.activeVariables A := by
    apply DomainProfile.domainRank_lt_of_uniform_shrinking P.activeVariables A B
      (fun y _ => hsub y)
    · exact ⟨x,(P.mem_activeVariables x).mpr hx,hproper x hx⟩
    · intro y hy z hz _ _
      exact hproper z ((P.mem_activeVariables z).mp hz)
  have hle : DomainProfile.domainRank P.activeVariables A ≤ DomainProfile.domainRank P.vars A := by
    apply DomainProfile.rank_mono
    exact Finset.image_subset_image P.activeVariables_subset
  exact hactive.trans_le hle

variable {r : ℕ} {w : (Fin r → D) → D}

theorem IsMinimalReductionOfType.domainRank_le
    {P : ScopedInstance X D} {kind : ReductionKind} {A B : ClosedDomains (X := X) w}
    (hmin : IsMinimalReductionOfType P kind A B)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) :
    DomainProfile.domainRank P.vars B.domains ≤ DomainProfile.domainRank P.vars A.domains := by
  classical
  by_cases hproper : IsProperReduction P A B
  · exact (hmin.domainRank_lt hproper hw hr).le
  · have heq : ∀ x∈P.vars,B.domains x=A.domains x := by
      intro x hx
      by_contra h
      exact hproper ⟨x,hx,h⟩
    unfold DomainProfile.domainRank DomainProfile.family
    rw [Finset.image_congr heq]

theorem ReductionStrategy.active_profileRank_le_initial
    {P : ScopedInstance X D} (S : ReductionStrategy P w) (hmin : S.IsMinimal)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r) (i : Fin (S.length+1)) :
    DomainProfile.domainRank P.pruneUnused.vars (S.stages i).domains ≤
      DomainProfile.domainRank P.pruneUnused.vars (S.stages 0).domains := by
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ i ih => exact ((hmin i).pruneUnused.domainRank_le hw hr).trans ih

end ImpDichotomy.CSP.ScopedInstance
