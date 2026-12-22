import ImpDichotomy.CSP.AbsorbingCentralStrategies
import ImpDichotomy.CSP.NonlinearInductionHypotheses
import ImpDichotomy.CSP.MinimalDomainProfiles

/-!
# Removing binary absorbers and centers below the actual induction bound

The existing finite next-step construction supplies an actual minimal
absorbing/central saturation strategy. The precise smaller-initial 9.7
hypothesis proves satisfiability at every stage, and the checked 8.6
theorem proves each stage's cycle consistency and irreducibility. Every
induction call has a strict rank bound derived from minimality; no
solution-preservation oracle on equal or larger ranks is assumed.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {n r bound : ℕ}
    {w : (Fin r → D) → D} {P : ScopedInstance (Fin n) D}

theorem solutions_consistency_of_smaller_nonlinear
    (S : ReductionStrategy P w) (hmin : S.IsMinimal)
    (hkinds : ∀ i,S.kinds i≠.linear)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hbound : DomainProfile.domainRank P.vars P.domains<bound)
    (h97 : SmallerNonlinearIH w bound) :
    ∀ i,(P.withDomains (S.stages i).domains).Solutions.Nonempty ∧
      (P.withDomains (S.stages i).domains).IsCycleConsistent ∧
      (P.withDomains (S.stages i).domains).IsIrreducible := by
  have hrank : ∀ i,S.profileRank i≤DomainProfile.domainRank P.vars P.domains := by
    intro i
    induction i using Fin.induction with
    | zero => simp [profileRank,S.initial]
    | succ i ih => exact (S.profileRank_step_lt hmin hw hr i).le.trans ih
  intro i
  induction i using Fin.induction with
  | zero =>
      have heq : P.withDomains (S.stages 0).domains=P := by rw [S.initial]; rfl
      exact ⟨heq.symm ▸ hsat,heq.symm ▸ hcycle,heq.symm ▸ hirr⟩
  | succ i ih =>
      let Q := P.withDomains (S.stages i.castSucc).domains
      have hnext : (Q.withDomains (S.stages i.succ).domains).Solutions.Nonempty :=
        h97 Q (S.stages i.castSucc) (S.stages i.succ) (S.kinds i)
          ((hrank i.castSucc).trans_lt hbound) (hkinds i) (S.step i) rfl
          htables ih.2.1 ih.2.2 (S.nonempty i.succ) (S.oneConsistent i.succ) ih.1
      have hminQ : IsMinimalReductionOfType Q (S.kinds i) (S.stages i.castSucc) (S.stages i.succ) := hmin i
      have hcons := hminQ.consistency_of_solutions rfl hw hr htables ih.2.1 ih.2.2 hnext
      exact ⟨hnext,hcons⟩

theorem exists_satisfiable_absorbing_central_cleanup
    (A : ClosedDomains (X := Fin n) w) (hA : A.domains=P.domains)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (htables : ∀ c∈P.constraints,IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)))
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible) (hsat : P.Solutions.Nonempty)
    (hbound : DomainProfile.domainRank P.vars P.domains<bound)
    (h97 : SmallerNonlinearIH w bound) :
    ∃ S : ReductionStrategy P w,S.IsMinimal ∧
      (∀ i,S.kinds i=.absorbing ∨ S.kinds i=.central) ∧
      (∀ i,(P.withDomains (S.stages i).domains).Solutions.Nonempty ∧
        (P.withDomains (S.stages i).domains).IsCycleConsistent ∧
        (P.withDomains (S.stages i).domains).IsIrreducible) ∧
      ∀ x∈P.vars,NoProperBinaryAbsorber ((S.stages (Fin.last S.length)).operation x) ∧
        NoProperCenter ((S.stages (Fin.last S.length)).operation x) := by
  obtain ⟨φ,hφ⟩ := hsat
  have hne : P.NonemptyDomains := fun x hx => ⟨φ ⟨x,hx⟩,hφ.1 _⟩
  obtain ⟨S,hmin,hkinds,hno⟩ := exists_absorbing_central_saturation A hA hw hr htables hcycle
    hne (nullaryFeasible_of_solution hφ)
  have hnonlinear : ∀ i,S.kinds i≠.linear := by
    intro i
    rcases hkinds i with h | h <;> rw [h] <;> decide
  exact ⟨S,hmin,hkinds,S.solutions_consistency_of_smaller_nonlinear hmin hnonlinear hw hr
    htables hcycle hirr ⟨φ,hφ⟩ hbound h97,hno⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
