import ImpDichotomy.CSP.ParallelogramMixedScopedConsistency
import ImpDichotomy.CSP.StrategyExtensions

/-!
# The actual surrounding-strategy linear extension in source 9.9

Constructed body image domains and replacement class domains give a
proper linear step of the literal surrounding instance. Old stages are
retained exactly. The surrounding strategy is not asserted minimal:
minimality belongs to the replacement strategy, while original internal
body image domains can be nonminimal.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

open Algebra AlgebraicReductions Heterogeneous Heterogeneous.NativeParallelogram

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem exists_linear_mixed_extension
    (U : System X (fun x => (A x : Set D)) m) (V : System X (fun x => (A x : Set D)) l)
    (free : Finset X) (hV : ∀ j i,(V.constraint j).scope i∈free)
    (partition : Set free) [DecidablePred (fun i => i∈partition)]
    (S : ReductionStrategy (mixedSystem U V free partition).toScoped w)
    (B₀ B₁ : ClosedDomains (X := X) w) (C₀ C₁ : ClosedDomains (X := Variable free) w)
    (hfinal : S.stages (Fin.last S.length)=ClosedDomains.mixed free B₀ C₀)
    (hB : HasReductionType U.toScoped .linear B₀ B₁)
    (hC : HasReductionType (replacement U V free partition).toScoped .linear C₀ C₁)
    (hproper : IsProperReduction U.toScoped B₀ B₁)
    (hfree : ∀ x : free,B₁.domains x.val=C₁.domains (.inl x))
    (hBsub : ∀ x,B₁.domains x⊆A x) (hCsub : ∀ z,C₁.domains z⊆A (parent free z))
    (hbody : ∀ x,∀ a : (A x : Set D),a.val∈B₁.domains x →
      ∃ u∈U.restrictedSolutions (fun x => {a : (A x : Set D) | a.val∈B₁.domains x}),u x=a)
    (honeC : ((replacement U V free partition).toScoped.withDomains C₁.domains).IsOneConsistent)
    (hneB : (U.toScoped.withDomains B₁.domains).NonemptyDomains)
    (hneC : ((replacement U V free partition).toScoped.withDomains C₁.domains).NonemptyDomains) :
    ∃ T : ReductionStrategy (mixedSystem U V free partition).toScoped w,
      ∃ hlen : T.length=S.length+1,
        T.stages (Fin.last T.length)=ClosedDomains.mixed free B₁ C₁ ∧
        (∀ i : Fin (S.length+1),
          T.stages (Fin.cast (congrArg (fun n => n+1) hlen.symm) i.castSucc)=S.stages i) ∧
        T.kinds (Fin.cast hlen.symm (Fin.last S.length))=.linear := by
  let F := ClosedDomains.mixed free B₁ C₁
  have hstep : HasReductionType (mixedSystem U V free partition).toScoped .linear
      (S.stages (Fin.last S.length)) F := by
    rw [hfinal]
    exact ClosedDomains.mixed_linear_type U V free partition hB hC
  have hp : IsProperReduction (mixedSystem U V free partition).toScoped
      (S.stages (Fin.last S.length)) F := by
    rw [hfinal]
    exact ClosedDomains.mixed_proper_of_body U V free partition hproper
  have hone : ((mixedSystem U V free partition).toScoped.withDomains F.domains).IsOneConsistent :=
    mixed_scoped_oneConsistent U V free hV partition B₁ C₁ hfree hBsub hCsub hbody honeC
  have hne : ((mixedSystem U V free partition).toScoped.withDomains F.domains).NonemptyDomains :=
    ClosedDomains.mixed_nonempty U V free partition B₁ C₁ hneB hneC
  let T := S.extend .linear F hstep hp hone hne
  refine ⟨T,rfl,S.extend_last_stage .linear F hstep hp hone hne,?_,?_⟩
  · intro i
    change Fin.lastCases F S.stages i.castSucc=S.stages i
    exact Fin.lastCases_castSucc _
  · change Fin.lastCases (motive := fun _ : Fin (S.length+1) => ReductionKind)
      ReductionKind.linear S.kinds (Fin.last S.length)=ReductionKind.linear
    exact Fin.lastCases_last

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
