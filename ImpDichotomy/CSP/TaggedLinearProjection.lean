import ImpDichotomy.CSP.LinearKernelReentry
import ImpDichotomy.CSP.CriticalDecomposition

/-!
# Actual linear-kernel tags in a projected solution relation

The free coordinates keep their original values.  Every other original
coordinate receives an external tag in the same actual linear-kernel
class as its existential witness.  This is exactly the Omega formula of
source 8.14 at the relation level.  Its compatibility and restricted
projection semantics are proved, including empty free sets and unused
variables; no tag-realization or restriction-commutation principle is
assumed.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {k : ℕ}

def relationInDomains (R : Set (∀ x, A x)) (D : ∀ x, Set (A x)) : Set (∀ x, A x) :=
  {a | a ∈ R ∧ ∀ x, a x ∈ D x}

def linearTaggedProjection (w : ∀ x, (Fin k → A x) → A x)
    (R : Set (∀ x, A x)) (free : Finset X) : Set (∀ x, A x) :=
  {t | ∃ a ∈ R, (∀ x ∈ free, a x = t x) ∧
    ∀ x ∉ free, (linearKernel (w x)).setoid.r (a x) (t x)}

def linearClassDomains (w : ∀ x, (Fin k → A x) → A x) (base : ∀ x, A x) : ∀ x, Set (A x) :=
  fun x => {a | (linearKernel (w x)).setoid.r (base x) a}

theorem linearTaggedProjection_closed (w : ∀ x, (Fin k → A x) → A x)
    {R : Set (∀ x, A x)} (hR : IsSubuniverse (productOperation w) R) (free : Finset X) :
    IsSubuniverse (productOperation w) (linearTaggedProjection w R free) := by
  classical
  intro t ht
  choose a ha hfree htag using ht
  refine ⟨productOperation w a, hR a ha, ?_, ?_⟩
  · intro x hx
    exact congrArg (w x) (funext (fun j => hfree j x hx))
  · intro x hx
    exact (linearKernel (w x)).compatible (fun j => a j x) (fun j => t j x)
      (fun j => htag j x hx)

/-- Restricting every free value and tag to one actual kernel class forces
all existential old variables into those same classes. -/
theorem linearTaggedProjection_restriction (w : ∀ x, (Fin k → A x) → A x)
    (R : Set (∀ x, A x)) (free : Finset X) (base : ∀ x, A x) :
    relationInDomains (linearTaggedProjection w R free) (linearClassDomains w base) =
      {t | (∀ x, t x ∈ linearClassDomains w base x) ∧
        restrictTuple free t ∈ projectRelation (relationInDomains R (linearClassDomains w base)) free} := by
  ext t
  constructor
  · rintro ⟨⟨a, ha, hfree, htag⟩, ht⟩
    refine ⟨ht, a, ⟨ha, ?_⟩, ?_⟩
    · intro x
      by_cases hx : x ∈ free
      · exact (hfree x hx).symm ▸ ht x
      · exact (linearKernel (w x)).setoid.trans (ht x)
          ((linearKernel (w x)).setoid.symm (htag x hx))
    · funext x
      exact hfree x.val x.property
  · rintro ⟨ht, a, ⟨ha, haD⟩, hfree⟩
    refine ⟨⟨a, ha, ?_, ?_⟩, ht⟩
    · intro x hx
      exact congrFun hfree ⟨x, hx⟩
    · intro x _
      exact (linearKernel (w x)).setoid.trans ((linearKernel (w x)).setoid.symm (haD x)) (ht x)

end ImpDichotomy.CSP.Relations
