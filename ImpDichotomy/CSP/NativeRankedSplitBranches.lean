import ImpDichotomy.CSP.NamedStateSplitUnsat
import ImpDichotomy.CSP.NativeRankedThirdBranches

/-!
# Native-to-canonical T2 branches with every source hypothesis proved

The canonical physical system is an actual expanded cover of the native
source. Its copied minimal step, properness, rank, one-consistency, cycle
consistency and irreducibility therefore follow from the original data.
This supplies precisely the named-state split input of source9.6.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations ScopedInstance NamedCrucialCoverState

variable {D : Type} [Fintype D] [DecidableEq D] {n m k bound : ℕ}
  {v : (Fin k → D) → D} {A B : ClosedDomains (X := Fin n) v}
  {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
  [∀ j,DecidableEq (P.constraint j).Index]

set_option maxHeartbeats 2500000 in
theorem named_split_branches_of_ranked_earlier_nonlinear
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 2≤k)
    (hbound : DomainProfile.domainRank P.toScoped.vars A.domains≤bound)
    (hne : ∀ x,(B.domains x).Nonempty) (hone : P.IsOneConsistentOn (A.relative B))
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B))
    (F : ForkData P (fun x => A.operation x)) (hnot : ¬F.IsConnected)
    (h97 : SmallerNonlinearIH v bound) :
    ∀ N : NamedCrucialCoverState (P.toScoped.domainSystem A) (P.toScoped.domainOperations A)
      (fun x => A.relative B x.val),N.SplitUnsatisfiable := by
  classical
  have hAne (x : Fin n) : (A.domains x).Nonempty := by
    obtain ⟨a,ha⟩ := hne x
    exact ⟨a,hmin.1.1 x ha⟩
  letI (x : Fin n) : Nonempty (A.domains x : Set D) := ⟨⟨(hAne x).choose,(hAne x).choose_spec⟩⟩
  let Q := P.toScoped.domainSystem A
  let Ac := A.copy (fun x : P.toScoped.vars => x.val)
  let Bc := B.copy (fun x : P.toScoped.vars => x.val)
  have hminQ : IsMinimalReductionOfType Q.toScoped kind Ac Bc :=
    hmin.copy (fun x : P.toScoped.vars => x.val) (fun x _ => x.property)
  have hproperQ : IsProperReduction Q.toScoped Ac Bc := by
    apply hproper.copy_of_parent_surjective (fun x : P.toScoped.vars => x.val)
    intro x hx
    exact ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩
  have hboundQ : DomainProfile.domainRank Q.toScoped.vars Ac.domains≤bound :=
    (DomainProfile.domainRank_reindex_le P.toScoped.vars Finset.univ
      (fun x : P.toScoped.vars => x.val) A.domains (fun x _ => x.property)).trans hbound
  have honeQ : Q.IsOneConsistentOn (Ac.relative Bc) :=
    P.toScoped.domainSystem_oneConsistentOn A B hmin.1.1
      (P.toScoped_withDomains_oneConsistent B.domains hmin.1.1 hone)
  obtain ⟨source,hsource,_,_,_,_⟩ :=
    exists_oneStep_minimal_strategy_of_crucial_disconnected hmin hproper hne hone hinj hcycle hcr F hnot
  have hcover := P.direct_toScoped_domainSystem_cover A
  have hcons := P.nativeCover_pathCycle_irreducible A source hinj hcycle hirr
    (fun x : P.toScoped.vars => x.val) Q hcover
  have hcanoncr := hcr.toScoped_domainSystem B hinj
  let G := F.toScoped_domainSystem hinj hcr hcycle
  have hnotG : ¬G.IsConnected := by
    intro hconnected
    have hzero := (hcanoncr.constraint (Classical.choice hcanoncr.nonempty)).unsatisfiable
    exact hnot (F.connected_of_unsatisfiable_expanded_cover hcr hcycle hinj G hcover hzero hconnected)
  intro N
  exact splitUnsatisfiable_of_ranked_earlier_nonlinear hminQ hproperQ hboundQ (fun x => hne x.val)
    honeQ (P.toScoped.domainSystem_scope_injective A) hw hk hcons.1 hcons.2 hcanoncr G hnotG h97 N

end ImpDichotomy.CSP.Heterogeneous
