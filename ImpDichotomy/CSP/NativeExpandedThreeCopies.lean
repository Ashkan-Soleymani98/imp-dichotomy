import ImpDichotomy.CSP.ThreeCopyFiniteVariables
import ImpDichotomy.CSP.NativeCoverStrategyRanks
import ImpDichotomy.CSP.NativeCoverIrreducibility

/-!
# Applying source 9.9 on an actual native expanded covering

The source strategy, its minimality and final profile are copied by the
literal onto parent map. Initial target consistency is derived from the
actual cover. The only recursive premise is the exact earlier nonlinear
IH at the original source-final rank plus one.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype D] [DecidableEq D] {r m a b : ℕ} {w : (Fin r → D) → D}
    {A : X → Finset D} {P : System X (fun x => (A x : Set D)) m}

theorem expanded_threeCopyUnsat_of_earlier_nonlinear
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (S : ReductionStrategy P.toScoped w) (hS : S.IsMinimal)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hcycle : P.IsPathCycleConsistent) (hirr : P.toScoped.IsIrreducible)
    (parentMap : Y → X) (honto : Function.Surjective parentMap)
    (U : System Y (fun y => (A (parentMap y) : Set D)) a)
    (V : System Y (fun y => (A (parentMap y) : Set D)) b)
    (hcover : ExpandedCovering P parentMap (whole U V))
    (hU : U.PreservedBy (fun y => restrictedOperation (hA (parentMap y))))
    (hVclosed : V.PreservedBy (fun y => restrictedOperation (hA (parentMap y))))
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (hbody : (U.toScoped.withDomains
      (fun y => (S.stages (Fin.last S.length)).domains (parentMap y))).HasSubdirectSolutions)
    (hunsat : ¬((whole U V).toScoped.withDomains
      (fun y => (S.stages (Fin.last S.length)).domains (parentMap y))).Solutions.Nonempty)
    (free : Finset Y) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2≤r)
    (h97 : SmallerNonlinearIH w (S.profileRank (Fin.last S.length)+1)) :
    ThreeCopyUnsat U V
      (fun y => {v : (A (parentMap y) : Set D) |
        v.val∈(S.stages (Fin.last S.length)).domains (parentMap y)}) free := by
  let T := S.nativeCoverStrategy parentMap (whole U V) hcover hinj honto
  have hT : T.IsMinimal := S.nativeCoverStrategy_minimal hS parentMap (whole U V) hcover hinj honto
  have hc := P.nativeCover_pathCycle_irreducible (⟨A,hA⟩ : ClosedDomains w)
    S hinj hcycle hirr parentMap (whole U V) hcover
  have h97T : SmallerNonlinearIH w (T.profileRank (Fin.last T.length)+1) := by
    rw [S.nativeCoverStrategy_profileRank parentMap (whole U V) hcover hinj honto]
    exact h97
  exact threeCopyUnsat_finite_of_earlier_nonlinear U V (fun y => hA (parentMap y)) hU hVclosed
    hinjU hinjV hc.1 hc.2 T hT hbody hunsat free hV hw hr h97T

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
