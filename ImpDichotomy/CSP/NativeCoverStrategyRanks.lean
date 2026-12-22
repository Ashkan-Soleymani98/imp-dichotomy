import ImpDichotomy.CSP.NativeExpandedCoverStrategies
import ImpDichotomy.CSP.MinimalDomainProfiles

/-! # Exact ranks at actual copied native source stages

The onto parent map retains precisely the distinct source domains. This
identifies the copied source-final base rank with the original final rank,
without rebasing the consistency hypothesis to an unsatisfiable instance.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Heterogeneous

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {r m l : ℕ} {w : (Fin r → D) → D}
    {A : X → Finset D} {P : System X (fun x => (A x : Set D)) m}

theorem nativeCoverStrategy_profileRank (S : ReductionStrategy P.toScoped w) (parent : Y → X)
    (Q : System Y (fun y => (A (parent y) : Set D)) l)
    (hcover : ExpandedCovering P parent Q) (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (honto : Function.Surjective parent) (i : Fin (S.length+1)) :
    (S.nativeCoverStrategy parent Q hcover hinj honto).profileRank i=S.profileRank i := by
  apply DomainProfile.domainRank_reindex_eq Finset.univ Finset.univ parent (S.stages i).domains
    (fun _ _ => Finset.mem_univ _)
  intro x _
  obtain ⟨y,hy⟩ := honto x
  exact ⟨y,Finset.mem_univ _,hy⟩

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
