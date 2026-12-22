import ImpDichotomy.CSP.ThreeCopyFiniteVariables
import ImpDichotomy.CSP.SourceNineTheorems

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem threeCopyUnsat_finite_unconditional
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (hcycle : (whole U V).IsPathCycleConsistent) (hirr : (whole U V).toScoped.IsIrreducible)
    (source : ReductionStrategy (whole U V).toScoped w) (hsource : source.IsMinimal)
    (hbody : (U.toScoped.withDomains (source.stages (Fin.last source.length)).domains).HasSubdirectSolutions)
    (hunsat : ¬((whole U V).toScoped.withDomains (source.stages (Fin.last source.length)).domains).Solutions.Nonempty)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3≤r)
 :
    ThreeCopyUnsat U V
      (fun x => {a : (A x : Set D) | a.val∈(source.stages (Fin.last source.length)).domains x}) free := by
  exact threeCopyUnsat_finite_of_earlier_nonlinear U V hA hU hVclosed hinjU hinjV hcycle hirr source hsource hbody hunsat free hV hw (by omega)
    (sourceNine_nonlinear_bounds hw hr (source.profileRank (Fin.last source.length)+1))


theorem replacement_unsatisfiable_finite_unconditional
    (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l)
    (hA : ∀ x,IsSubuniverse w (A x : Set D))
    (hU : U.PreservedBy (fun x => restrictedOperation (hA x)))
    (hVclosed : V.PreservedBy (fun x => restrictedOperation (hA x)))
    (hinjU : ∀ j,Function.Injective (U.constraint j).scope)
    (hinjV : ∀ j,Function.Injective (V.constraint j).scope)
    (hcycle : (whole U V).IsPathCycleConsistent) (hirr : (whole U V).toScoped.IsIrreducible)
    (source : ReductionStrategy (whole U V).toScoped w) (hsource : source.IsMinimal)
    (hbody : (U.toScoped.withDomains (source.stages (Fin.last source.length)).domains).HasSubdirectSolutions)
    (hunsat : ¬((whole U V).toScoped.withDomains (source.stages (Fin.last source.length)).domains).Solutions.Nonempty)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (corners : Set free) [DecidablePred (fun i => i∈corners)]
    (hw : IsSpecialWeakNearUnanimity w) (hr : 3≤r)
 :
    ¬((replacement U V free corners).toScoped.withDomains
      ((ReductionStrategy.parallelogramReplacementStrategy U V free corners hinjU hinjV source).stages
        (Fin.last source.length)).domains).Solutions.Nonempty := by
  exact replacement_unsatisfiable_finite_of_earlier_nonlinear U V hA hU hVclosed hinjU hinjV hcycle hirr source hsource hbody hunsat free hV corners hw (by omega)
    (sourceNine_nonlinear_bounds hw hr (source.profileRank (Fin.last source.length)+1))

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
