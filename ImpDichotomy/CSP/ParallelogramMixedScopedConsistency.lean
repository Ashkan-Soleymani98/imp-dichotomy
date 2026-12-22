import ImpDichotomy.CSP.ParallelogramMixedClosedDomains
import ImpDichotomy.CSP.NativeParallelogramMixedConsistency
import ImpDichotomy.CSP.NativeScopedSupportReadback
import ImpDichotomy.CSP.ExpandedDomainRows

/-!
# Actual scoped consistency of the assembled mixed domains

The body uses its constructed full subdirect solution relation. Replacement
one-consistency is read back from its literal physical tables, transported
through the actual embedding and written back to the surrounding instance.
No satisfiability of the surrounding instance is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

open Algebra ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {r m l : ℕ} {w : (Fin r → D) → D} {A : X → Finset D}

theorem mixed_relative_replacement (free : Finset X) (B : ClosedDomains (X := X) w)
    (C : ClosedDomains (X := Variable free) w)
    (hfree : ∀ x : free,B.domains x.val=C.domains (.inl x)) :
    replacementDomains (A := fun x => (A x : Set D)) free
      (fun y => {a : (A (mixedParent free y) : Set D) | a.val∈(ClosedDomains.mixed free B C).domains y})=
      (fun z => {a : (A (parent free z) : Set D) | a.val∈C.domains z}) := by
  funext z
  rcases z with x | (x | ⟨s,x⟩)
  · exact congrArg (fun T : Finset D => {a : (A x.val : Set D) | a.val∈T}) (hfree x)
  · rfl
  · rfl

theorem mixed_domains_subset (free : Finset X) (B : ClosedDomains (X := X) w)
    (C : ClosedDomains (X := Variable free) w)
    (hB : ∀ x,B.domains x⊆A x) (hC : ∀ z,C.domains z⊆A (parent free z)) :
    ∀ y,(ClosedDomains.mixed free B C).domains y⊆A (mixedParent free y) := by
  intro y
  rcases y with x | (x | ⟨s,x⟩)
  · exact hB x
  · exact hC (.inr (.inl x))
  · exact hC (.inr (.inr (s,x)))

theorem mixed_scoped_oneConsistent (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l) (free : Finset X)
    (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (B : ClosedDomains (X := X) w) (C : ClosedDomains (X := Variable free) w)
    (hfree : ∀ x : free,B.domains x.val=C.domains (.inl x))
    (hB : ∀ x,B.domains x⊆A x) (hC : ∀ z,C.domains z⊆A (parent free z))
    (hbody : ∀ x,∀ a : (A x : Set D),a.val∈B.domains x →
      ∃ u∈U.restrictedSolutions (fun x => {a : (A x : Set D) | a.val∈B.domains x}),u x=a)
    (hreplace : ((replacement U V free S).toScoped.withDomains C.domains).IsOneConsistent) :
    ((mixedSystem U V free S).toScoped.withDomains (ClosedDomains.mixed free B C).domains).IsOneConsistent := by
  apply System.toScoped_withDomains_oneConsistent _ _ (mixed_domains_subset free B C hB hC)
  apply mixed_oneConsistentOn U V free hV S
  · exact U.oneConsistentOn_of_restricted_subdirect _ hbody
  · rw [mixed_relative_replacement free B C hfree]
    exact (replacement U V free S).oneConsistentOn_of_toScoped_withDomains C.domains hreplace

theorem mixed_scoped_nullaryFeasible (U : System X (fun x => (A x : Set D)) m)
    (V : System X (fun x => (A x : Set D)) l) (free : Finset X)
    (hV : ∀ j i,(V.constraint j).scope i∈free)
    (S : Set free) [DecidablePred (fun i => i∈S)]
    (B : ClosedDomains (X := X) w) (C : ClosedDomains (X := Variable free) w)
    (hfree : ∀ x : free,B.domains x.val=C.domains (.inl x))
    (hbody : (U.restrictedSolutions (fun x => {a : (A x : Set D) | a.val∈B.domains x})).Nonempty)
    (hreplace : ((replacement U V free S).restrictedSolutions
      (fun z => {a : (A (parent free z) : Set D) | a.val∈C.domains z})).Nonempty) :
    (mixedSystem U V free S).toScoped.NullaryFeasible := by
  apply System.toScoped_nullaryFeasible_of_rows
  have hrows := mixed_rows U V free hV S
    (fun y => {a : (A (mixedParent free y) : Set D) | a.val∈(ClosedDomains.mixed free B C).domains y})
    hbody (by rw [mixed_relative_replacement free B C hfree];exact hreplace)
  intro j
  obtain ⟨t,ht,hcoh,_⟩ := hrows j
  exact ⟨t,ht,hcoh⟩

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
