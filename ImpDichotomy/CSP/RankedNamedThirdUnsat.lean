import ImpDichotomy.CSP.RankedThirdCoverUnsat
import ImpDichotomy.CSP.DirectCrucialStateChoices

/-!
# Source-9.13 UNSAT in every actual named cover state

All minimal-domain, properness, rank, consistency and cruciality inputs
are copied from the original instance. This discharges the literal
`ThirdUnsatisfiable` input of the checked source-9.6 population assembly.
The only recursive premise is smaller nonlinear induction at the original
initial bound. The operation has source-required arity at least three.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState

open Algebra AlgebraicReductions Relations ScopedInstance

variable {n k bound : ℕ} {D : Type} [Fintype D] [DecidableEq D]
  {v : (Fin k → D) → D} {P : ScopedInstance (Fin n) D}
  {A B : ClosedDomains (X := Fin n) v}
  (S : NamedCrucialCoverState (P.domainSystem A) (P.domainOperations A) (fun x => A.relative B x.val))

set_option maxHeartbeats 2500000 in
theorem thirdUnsatisfiable_of_ranked_earlier_nonlinear
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P kind A B)
    (hproper : IsProperReduction P A B) (hA : A.domains=P.domains)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (hbound : DomainProfile.domainRank P.vars A.domains≤bound)
    (hne : (P.withDomains B.domains).NonemptyDomains)
    (hone : (P.withDomains B.domains).IsOneConsistent)
    (hcycle : P.IsCycleConsistent) (hirr : P.IsIrreducible)
    (F : ForkData (P.domainSystem A) (P.domainOperations A))
    (hcr : (P.domainSystem A).IsCrucial (P.domainOperations A) (fun x => A.relative B x.val))
    (hnot : ¬F.IsConnected) (h97 : SmallerNonlinearIH v bound)
    (hpositive : 0<k) (hc : S.system.IsPathCycleConsistent) :
    S.ThirdUnsatisfiable hpositive hc := by
  classical
  let C := S.state.cover
  let f := fun y => (C.parent y).val
  let Ac := A.copy f
  let Bc := B.copy f
  have hneA : ∀ x : P.vars,(A.domains x.val).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x.val x.property
    exact ⟨a,hmin.1.1 x.val ha⟩
  letI (x : P.vars) : Nonempty (A.domains x.val : Set D) :=
    ⟨⟨(hneA x).choose,(hneA x).choose_spec⟩⟩
  have hneP : P.NonemptyDomains := by
    intro x hx
    simpa only [hA] using hneA ⟨x,hx⟩
  have hnull := nullaryFeasible_of_crucial_forks_not_connected F hcr hnot
  let initial := P.initialStrategy A hA hcycle.oneConsistent hneP hnull
  have hminC : IsMinimalReductionOfType S.system.toScoped kind Ac Bc :=
    hmin.copy f (fun y _ => (C.parent y).property)
  have hproperC : IsProperReduction S.system.toScoped Ac Bc := by
    apply hproper.copy_of_parent_surjective f
    intro x hx
    obtain ⟨y,hy⟩ := S.state.parent_surjective ⟨x,hx⟩
    exact ⟨y,Finset.mem_univ _,congrArg Subtype.val hy⟩
  have hboundC : DomainProfile.domainRank S.system.toScoped.vars Ac.domains≤bound :=
    (DomainProfile.domainRank_reindex_le P.vars Finset.univ f A.domains
      (fun y _ => (C.parent y).property)).trans hbound
  have hBneC : ∀ y,(Bc.domains y).Nonempty := fun y => hne (f y) (C.parent y).property
  have hrelative : ∀ x : P.vars,(A.relative B x.val).Nonempty := by
    intro x
    obtain ⟨a,ha⟩ := hne x.val x.property
    exact ⟨⟨a,hmin.1.1 x.val ha⟩,ha⟩
  have honeC : S.system.IsOneConsistentOn (Ac.relative Bc) :=
    C.covering.oneConsistentOn (P.domainSystem_scope_injective A)
      (fun x => A.relative B x.val) hrelative (P.domainSystem_oneConsistentOn A B hmin.1.1 hone)
  have hirrC : S.system.toScoped.IsIrreducible := initial.directCoverStrategy_irreducible hcycle hirr C
  have hbase : (P.domainSystem A).IsPathCycleConsistent := by
    have heq : P.withDomains A.domains=P := by rw [hA]; rfl
    exact P.domainSystem_pathCycle A (heq.symm ▸ hcycle)
  have hnotC : ¬S.forks.IsConnected := by
    intro hconnected
    have hzero := (S.state.crucial.constraint (Classical.choice S.state.crucial.nonempty)).unsatisfiable
    exact hnot (F.connected_of_unsatisfiable_expanded_cover hcr hbase (P.domainSystem_scope_injective A)
      S.forks C.covering hzero hconnected)
  intro root x _ _ hadj hsub _
  exact ForkData.DoubleCopy.thirdCover_unsatisfiable_of_ranked_earlier_nonlinear S.forks
    hminC hproperC hw hk hboundC hBneC honeC C.normalized.scope_injective hc hirrC
    S.state.crucial hnotC h97 root hsub ⟨x.val,x.property⟩ hadj

end ImpDichotomy.CSP.Heterogeneous.NamedCrucialCoverState
