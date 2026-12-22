import ImpDichotomy.CSP.RankedNamedThirdUnsat
import ImpDichotomy.CSP.NativeRankedCoverAssembly

/-!
# The actual native source-9.6 caller has no remaining T3 UNSAT premise

The physical canonical fork data and its disconnectedness are transported
from the literal native instance. Every named state's T3 requirement is
then supplied by the proved ranked nonlinear-induction adapter.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions Relations ScopedInstance NamedCrucialCoverState

variable {D : Type} [Fintype D] [DecidableEq D] {n m k bound : ℕ}
  {v : (Fin k → D) → D} {A B : ClosedDomains (X := Fin n) v}
  {P : System (Fin n) (fun x => (A.domains x : Set D)) m}
  [∀ j,DecidableEq (P.constraint j).Index]

set_option maxHeartbeats 2500000 in
theorem named_third_branches_of_ranked_earlier_nonlinear
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (hbound : DomainProfile.domainRank P.toScoped.vars A.domains≤bound)
    (hne : ∀ x,(B.domains x).Nonempty) (hone : P.IsOneConsistentOn (A.relative B))
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B))
    (F : ForkData P (fun x => A.operation x)) (hnot : ¬F.IsConnected)
    (h97 : SmallerNonlinearIH v bound) :
    ∀ S : NamedCrucialCoverState (P.toScoped.domainSystem A) (P.toScoped.domainOperations A)
        (fun x => A.relative B x.val),∀ hpos hc,S.ThirdUnsatisfiable hpos hc := by
  classical
  have hAne (x : Fin n) : (A.domains x).Nonempty := by
    obtain ⟨a,ha⟩ := hne x
    exact ⟨a,hmin.1.1 x ha⟩
  letI (x : Fin n) : Nonempty (A.domains x : Set D) := ⟨⟨(hAne x).choose,(hAne x).choose_spec⟩⟩
  have hcanoncr := hcr.toScoped_domainSystem B hinj
  let G := F.toScoped_domainSystem hinj hcr hcycle
  have hcover := P.direct_toScoped_domainSystem_cover A
  have hnotG : ¬G.IsConnected := by
    intro hconnected
    have hzero := (hcanoncr.constraint (Classical.choice hcanoncr.nonempty)).unsatisfiable
    exact hnot (F.connected_of_unsatisfiable_expanded_cover hcr hcycle hinj G hcover hzero hconnected)
  intro S hpos hc
  exact S.thirdUnsatisfiable_of_ranked_earlier_nonlinear hmin hproper rfl hw hk hbound
    (fun x _ => hne x)
    (P.toScoped_withDomains_oneConsistent B.domains hmin.1.1 hone)
    (P.toScoped_cycleConsistent hcycle) hirr G hcanoncr hnotG h97 hpos hc

set_option maxHeartbeats 2500000 in
theorem exists_native_terminal_cover_of_ranked_nonlinear_and_split
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    {kind : ReductionKind} (hmin : IsMinimalReductionOfType P.toScoped kind A B)
    (hproper : IsProperReduction P.toScoped A B)
    (hw : IsSpecialWeakNearUnanimity v) (hk : 3≤k)
    (hbound : DomainProfile.domainRank P.toScoped.vars A.domains≤bound)
    (hne : ∀ x,(B.domains x).Nonempty) (hone : P.IsOneConsistentOn (A.relative B))
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (hcr : P.IsCrucial (fun x => A.operation x) (A.relative B))
    (F : ForkData P (fun x => A.operation x)) (hnot : ¬F.IsConnected)
    (h98 : SmallerOneStepCriticalityIH v bound) (h97 : SmallerNonlinearIH v bound)
    (hsplit : ∀ S : NamedCrucialCoverState (P.toScoped.domainSystem A)
      (P.toScoped.domainOperations A) (fun x => A.relative B x.val),S.SplitUnsatisfiable) :
    ∃ C : NormalizedExpandedCover P (fun x => A.operation x),
      Function.Surjective C.parent ∧
      C.system.IsCrucial (fun y => A.operation (C.parent y)) (fun y => A.relative B (C.parent y)) ∧
      Nonempty (NonSubdirectLinkedConnectedSelection C.system (fun y => A.operation (C.parent y))) := by
  apply exists_native_terminal_cover_of_ranked_concrete_unsat hinj hmin hproper hw (by omega)
    hbound hne hone hcycle hirr hcr F hnot h98 hsplit
  exact named_third_branches_of_ranked_earlier_nonlinear hinj hmin hproper hw hk hbound
    hne hone hcycle hirr hcr F hnot h97

end ImpDichotomy.CSP.Heterogeneous
