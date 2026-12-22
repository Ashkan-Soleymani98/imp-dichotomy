import ImpDichotomy.CSP.LinearTaggedForkReflection
import ImpDichotomy.CSP.KeyRelationCorners

/-!
# Actual reduced-carrier tuples and their full tag lifts

Key relations live on the reduced domain subtypes.  Their values are
embedded into ambient boundary coordinates, and every internal tag is
set to the displayed kernel-class representative.  Membership of these
full tuples in the actual tagged relation is EXACTLY membership in the
reduced boundary relation.  Updates commute with both constructions.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {I X : Type} {A : X → Type} {B : I → Type} {k : ℕ}

def domainValues {D : ∀ i, Set (B i)} (a : ∀ i, D i) : ∀ i, B i := fun i => (a i).val

def typedRestriction (R : Set (∀ i, B i)) (D : ∀ i, Set (B i)) : Set (∀ i, D i) :=
  domainValues ⁻¹' R

theorem domainValues_update [DecidableEq I] (D : ∀ i, Set (B i))
    (a : ∀ i, D i) (i : I) (b : D i) :
    domainValues (Function.update a i b) = Function.update (domainValues a) i b.val := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [domainValues, Function.update_self]
  · simp only [domainValues, Function.update_of_ne hji]

variable [DecidableEq X]

def liftClassBoundary (w : ∀ x, (Fin k → A x) → A x) (base : ∀ x, A x) (free : Finset X)
    (a : ∀ i : free, linearClassDomains w base i.val) : ∀ x, A x :=
  fun x => if hx : x ∈ free then (a ⟨x, hx⟩).val else base x

theorem liftClassBoundary_restrict (w : ∀ x, (Fin k → A x) → A x)
    (base : ∀ x, A x) (free : Finset X) (a : ∀ i : free, linearClassDomains w base i.val) :
    restrictTuple free (liftClassBoundary w base free a) = domainValues a := by
  funext i
  simp only [restrictTuple, liftClassBoundary, dif_pos i.property, domainValues]

theorem liftClassBoundary_domains (w : ∀ x, (Fin k → A x) → A x)
    (base : ∀ x, A x) (free : Finset X) (a : ∀ i : free, linearClassDomains w base i.val) :
    ∀ x, liftClassBoundary w base free a x ∈ linearClassDomains w base x := by
  intro x
  by_cases hx : x ∈ free
  · simpa only [liftClassBoundary, dif_pos hx] using (a ⟨x, hx⟩).property
  · simpa only [liftClassBoundary, dif_neg hx] using (linearKernel (w x)).setoid.refl (base x)

theorem liftClassBoundary_update (w : ∀ x, (Fin k → A x) → A x)
    (base : ∀ x, A x) (free : Finset X) (a : ∀ i : free, linearClassDomains w base i.val)
    (i : free) (b : linearClassDomains w base i.val) :
    liftClassBoundary w base free (Function.update a i b) =
      Function.update (liftClassBoundary w base free a) i.val b.val := by
  funext x
  by_cases hxi : x = i.val
  · subst x
    simp only [liftClassBoundary, dif_pos i.property, Function.update_self]
  · rw [Function.update_of_ne hxi]
    by_cases hx : x ∈ free
    · have hsub : (⟨x, hx⟩ : free) ≠ i := fun h => hxi (congrArg Subtype.val h)
      simp only [liftClassBoundary, dif_pos hx, Function.update_of_ne hsub]
    · simp only [liftClassBoundary, dif_neg hx]

theorem liftClassBoundary_mem_iff (w : ∀ x, (Fin k → A x) → A x)
    (base : ∀ x, A x) (free : Finset X) (R : Set (∀ x, A x))
    (a : ∀ i : free, linearClassDomains w base i.val) :
    liftClassBoundary w base free a ∈ linearTaggedProjection w R free ↔
      a ∈ typedRestriction
        (projectRelation (relationInDomains R (linearClassDomains w base)) free)
        (fun i : free => linearClassDomains w base i.val) := by
  constructor
  · intro ha
    have h : liftClassBoundary w base free a ∈
        relationInDomains (linearTaggedProjection w R free) (linearClassDomains w base) :=
      ⟨ha, liftClassBoundary_domains w base free a⟩
    rw [linearTaggedProjection_restriction] at h
    simpa only [liftClassBoundary_restrict] using h.2
  · intro ha
    have h : liftClassBoundary w base free a ∈
        relationInDomains (linearTaggedProjection w R free) (linearClassDomains w base) := by
      rw [linearTaggedProjection_restriction]
      exact ⟨liftClassBoundary_domains w base free a, by
        simpa only [liftClassBoundary_restrict] using ha⟩
    exact h.1

end ImpDichotomy.CSP.Relations
