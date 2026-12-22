import ImpDichotomy.CSP.NativeParallelogramMixedDomains
import ImpDichotomy.CSP.ReductionStrategy
import ImpDichotomy.CSP.StrategyInitialIdentities
import ImpDichotomy.CSP.NativeScopedSystems

/-!
# Actual closed-domain assembly for the surrounding three-copy instance

The old body may use nonminimal linear image domains at its original
internal names. The replacement keeps its own actual minimal domains.
Shared boundary equality makes these one literal closed-domain family.
Linearity and nonemptiness transfer coordinate by coordinate to the
actual surrounding scoped instance; internal minimality is not imposed.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ClosedDomains

open Algebra AlgebraicReductions Heterogeneous Heterogeneous.NativeParallelogram

variable {X D : Type} [DecidableEq X] {r : ℕ} {w : (Fin r → D) → D}

def mixed (free : Finset X) (B : ClosedDomains (X := X) w)
    (C : ClosedDomains (X := Variable free) w) : ClosedDomains (X := MixedVariable free) w where
  domains := fun y => match y with
    | .inl x => B.domains x
    | .inr (.inl x) => C.domains (.inr (.inl x))
    | .inr (.inr x) => C.domains (.inr (.inr x))
  closed := by
    intro y
    rcases y with x | (x | ⟨s,x⟩)
    · exact B.closed x
    · exact C.closed (.inr (.inl x))
    · exact C.closed (.inr (.inr (s,x)))

@[simp] theorem mixed_old (free : Finset X) (B : ClosedDomains (X := X) w)
    (C : ClosedDomains (X := Variable free) w) (x : X) :
    (mixed free B C).domains (.inl x)=B.domains x := rfl

@[simp] theorem mixed_new (free : Finset X) (B : ClosedDomains (X := X) w)
    (C : ClosedDomains (X := Variable free) w) (z : free ⊕ (Fin 3 × Internal free)) :
    (mixed free B C).domains (.inr z)=C.domains (.inr z) := by
  rcases z with x | ⟨s,x⟩ <;> rfl

theorem mixed_embedding (free : Finset X) (B : ClosedDomains (X := X) w)
    (C : ClosedDomains (X := Variable free) w)
    (hfree : ∀ x : free,B.domains x.val=C.domains (.inl x)) (z : Variable free) :
    (mixed free B C).domains (replacementEmbedding free z)=C.domains z := by
  rcases z with x | (x | ⟨s,x⟩)
  · exact hfree x
  · rfl
  · rfl

theorem mixed_subset (free : Finset X) {B₀ B₁ : ClosedDomains (X := X) w}
    {C₀ C₁ : ClosedDomains (X := Variable free) w}
    (hB : B₀.subset B₁) (hC : C₀.subset C₁) :
    (mixed free B₀ C₀).subset (mixed free B₁ C₁) := by
  intro y
  rcases y with x | (x | ⟨s,x⟩)
  · exact hB x
  · exact hC (.inr (.inl x))
  · exact hC (.inr (.inr (s,x)))

variable [Fintype X] [Fintype D] [DecidableEq D] {m l : ℕ}
    {A : X → Finset D}

theorem mixed_linear_type (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    {B₀ B₁ : ClosedDomains (X := X) w} {C₀ C₁ : ClosedDomains (X := Variable free) w}
    (hB : HasReductionType U.toScoped .linear B₀ B₁)
    (hC : HasReductionType (replacement U V free S).toScoped .linear C₀ C₁) :
    HasReductionType (mixedSystem U V free S).toScoped .linear
      (mixed free B₀ C₀) (mixed free B₁ C₁) := by
  refine ⟨mixed_subset free hB.1 hC.1,?_⟩
  intro y hy
  rcases y with x | (x | ⟨s,x⟩)
  · exact hB.2 x (Finset.mem_univ _)
  · exact hC.2 (.inr (.inl x)) (Finset.mem_univ _)
  · exact hC.2 (.inr (.inr (s,x))) (Finset.mem_univ _)

theorem mixed_nonempty (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (B : ClosedDomains (X := X) w) (C : ClosedDomains (X := Variable free) w)
    (hB : (U.toScoped.withDomains B.domains).NonemptyDomains)
    (hC : ((replacement U V free S).toScoped.withDomains C.domains).NonemptyDomains) :
    ((mixedSystem U V free S).toScoped.withDomains (mixed free B C).domains).NonemptyDomains := by
  intro y hy
  rcases y with x | (x | ⟨s,x⟩)
  · exact hB x (Finset.mem_univ _)
  · exact hC (.inr (.inl x)) (Finset.mem_univ _)
  · exact hC (.inr (.inr (s,x))) (Finset.mem_univ _)

theorem mixed_proper_of_body (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l) (free : Finset X)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    {B₀ B₁ : ClosedDomains (X := X) w} {C₀ C₁ : ClosedDomains (X := Variable free) w}
    (hproper : IsProperReduction U.toScoped B₀ B₁) :
    IsProperReduction (mixedSystem U V free S).toScoped (mixed free B₀ C₀) (mixed free B₁ C₁) := by
  obtain ⟨x,hx,hne⟩ := hproper
  exact ⟨.inl x,Finset.mem_univ _,hne⟩

end ImpDichotomy.CSP.ScopedInstance.ClosedDomains
