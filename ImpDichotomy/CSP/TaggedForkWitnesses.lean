import ImpDichotomy.CSP.TaggedLinearProjection

/-!
# Actual fork witnesses for linear-tagged projections

A fork in the actual tagged pp relation yields original solution witnesses
whose other free coordinates agree and whose INTERNAL linear-kernel
classes agree.  The converse direction constructs actual tags from
restricted fork witnesses.  These are the exact witness properties needed
by the four-row WNU argument in source 8.14.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {k : ℕ} [DecidableEq X]

theorem coordinateFork_of_tuples {R : Set (∀ x, A x)} {i : X} {a b : ∀ x, A x}
    (ha : a ∈ R) (hb : b ∈ R) (hother : ∀ j, j ≠ i → a j = b j) :
    (a i, b i) ∈ coordinateFork R i := by
  refine ⟨a, ha, rfl, ?_⟩
  have heq : Function.update a i (b i) = b := by
    funext j
    by_cases hji : j = i
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hji]
      exact hother j hji
  rwa [heq]

theorem restrictTuple_update (free : Finset X) (a : ∀ x, A x) (i : free) (b : A i.val) :
    restrictTuple free (Function.update a i.val b) = Function.update (restrictTuple free a) i b := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [restrictTuple, Function.update_self]
  · have hval : j.val ≠ i.val := fun h => hji (Subtype.ext h)
    simp only [restrictTuple, Function.update_of_ne hval, Function.update_of_ne hji]

theorem projectedFork_of_tuples {R : Set (∀ x, A x)} {D : ∀ x, Set (A x)}
    (free : Finset X) (i : free) {a b : ∀ x, A x}
    (ha : a ∈ relationInDomains R D) (hb : b ∈ relationInDomains R D)
    (hother : ∀ j ∈ free, j ≠ i.val → a j = b j) :
    (a i.val, b i.val) ∈ coordinateFork (projectRelation (relationInDomains R D) free) i := by
  apply coordinateFork_of_tuples (R := projectRelation (relationInDomains R D) free)
    (a := restrictTuple free a) (b := restrictTuple free b)
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  intro j hji
  exact hother j.val j.property (fun h => hji (Subtype.ext h))

omit [DecidableEq X] in
theorem subset_linearTaggedProjection (w : ∀ x, (Fin k → A x) → A x)
    (R : Set (∀ x, A x)) (free : Finset X) : R ⊆ linearTaggedProjection w R free := by
  intro a ha
  exact ⟨a, ha, fun _ _ => rfl, fun x _ => (linearKernel (w x)).setoid.refl _⟩

/-- The tags prove equality of the INTERNAL quotient classes, precisely
where agreement of free values alone would not suffice. -/
theorem linearTaggedFork_witnesses (w : ∀ x, (Fin k → A x) → A x)
    {R : Set (∀ x, A x)} (free : Finset X) (base : ∀ x, A x) (i : free)
    {a b : A i.val} (ha : a ∈ linearClassDomains w base i.val) (hb : b ∈ linearClassDomains w base i.val)
    (hfork : (a, b) ∈ coordinateFork (linearTaggedProjection w R free) i.val) :
    ∃ u ∈ R, ∃ v ∈ R, u i.val = a ∧ v i.val = b ∧
      (∀ j ∈ free, j ≠ i.val → u j = v j) ∧
      ∀ j, (linearKernel (w j)).setoid.r (u j) (v j) := by
  obtain ⟨t, ⟨u, hu, hufree, hutag⟩, hti, v, hv, hvfree, hvtag⟩ := hfork
  have hui : u i.val = a := (hufree i.val i.property).trans hti
  have hvi : v i.val = b := (hvfree i.val i.property).trans (Function.update_self _ _ _)
  have hfree : ∀ j ∈ free, j ≠ i.val → u j = v j := by
    intro j hj hji
    have h := hvfree j hj
    rw [Function.update_of_ne hji] at h
    exact (hufree j hj).trans h.symm
  refine ⟨u, hu, v, hv, hui, hvi, hfree, ?_⟩
  intro j
  by_cases hji : j = i.val
  · subst j
    rw [hui, hvi]
    exact (linearKernel (w i.val)).setoid.trans ((linearKernel (w i.val)).setoid.symm ha) hb
  · by_cases hj : j ∈ free
    · exact (hfree j hj hji) ▸ (linearKernel (w j)).setoid.refl _
    · have h := hvtag j hj
      rw [Function.update_of_ne hji] at h
      exact (linearKernel (w j)).setoid.trans (hutag j hj) ((linearKernel (w j)).setoid.symm h)

/-- Restricted boundary forks always lift to actual tagged forks by using
one restricted original witness as the fixed tag tuple. -/
theorem linearTaggedFork_of_projectedFork (w : ∀ x, (Fin k → A x) → A x)
    {R : Set (∀ x, A x)} (free : Finset X) (base : ∀ x, A x) (i : free)
    {a b : A i.val}
    (hfork : (a, b) ∈ coordinateFork
      (projectRelation (relationInDomains R (linearClassDomains w base)) free) i) :
    (a, b) ∈ coordinateFork (linearTaggedProjection w R free) i.val := by
  obtain ⟨t, ⟨u, hu, hut⟩, hti, v, hv, hvt⟩ := hfork
  have hui : u i.val = a := (congrFun hut i).trans hti
  refine ⟨u, subset_linearTaggedProjection w R free hu.1, hui, v, hv.1, ?_, ?_⟩
  · intro j hj
    have h := congrFun hvt ⟨j, hj⟩
    have ht : t = restrictTuple free u := hut.symm
    rw [ht, ← restrictTuple_update] at h
    exact h
  · intro j hj
    have hji : j ≠ i.val := fun h => hj (h ▸ i.property)
    rw [Function.update_of_ne hji]
    exact (linearKernel (w j)).setoid.trans ((linearKernel (w j)).setoid.symm (hv.2 j)) (hu.2 j)

end ImpDichotomy.CSP.Relations
