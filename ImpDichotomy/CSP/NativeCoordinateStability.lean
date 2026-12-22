import ImpDichotomy.CSP.CoordinateStability
import ImpDichotomy.CSP.LinearTagSystems

/-! # Stability of actual solution relations and their linear tags -/

namespace ImpDichotomy.CSP.Heterogeneous

open Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]

theorem Constraint.tuple_update_scope (c : Constraint X A)
    (hinj : Function.Injective c.scope) [DecidableEq c.Index]
    (a : ∀ x, A x) (i : c.Index) (b : A (c.scope i)) :
    (fun j => Function.update a (c.scope i) b (c.scope j)) =
      Function.update (fun j => a (c.scope j)) i b := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self]
  · have hscope : c.scope j ≠ c.scope i := fun h => hji (hinj h)
    simp only [Function.update_of_ne hscope, Function.update_of_ne hji]

/-- Literal table stability at every occurrence of the selected physical
variable implies stability of the actual global predicate. -/
theorem Constraint.predicate_stableAt (c : Constraint X A) [DecidableEq c.Index]
    (hinj : Function.Injective c.scope) (x : X) (σ : Set (A x × A x))
    (hc : ∀ i : c.Index, ∀ e : c.scope i = x,
      StableAt c.relation i {p | (castValue e p.1, castValue e p.2) ∈ σ}) :
    StableAt c.predicate x σ := by
  intro a ha b hab
  by_cases hx : ∃ i, c.scope i = x
  · obtain ⟨i, hi⟩ := hx
    subst x
    change (fun j => Function.update a (c.scope i) b (c.scope j)) ∈ c.relation
    rw [c.tuple_update_scope hinj]
    exact hc i rfl _ ha b hab
  · change (fun j => Function.update a x b (c.scope j)) ∈ c.relation
    have heq : (fun j => Function.update a x b (c.scope j)) = fun j => a (c.scope j) := by
      funext j
      exact Function.update_of_ne (fun h => hx ⟨j, h⟩) _ _
    rwa [heq]

theorem System.solutions_stableAt (P : System X A m)
    [∀ j, DecidableEq (P.constraint j).Index]
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (x : X) (σ : Set (A x × A x))
    (hP : ∀ j, ∀ i : (P.constraint j).Index, ∀ e : (P.constraint j).scope i = x,
      StableAt (P.constraint j).relation i {p | (castValue e p.1, castValue e p.2) ∈ σ}) :
    StableAt P.Solutions x σ := by
  intro a ha b hab j
  exact (P.constraint j).predicate_stableAt (hinj j) x σ (hP j) a (ha j) b hab

end ImpDichotomy.CSP.Heterogeneous

namespace ImpDichotomy.CSP.Relations

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {k : ℕ} [DecidableEq X]

omit [DecidableEq X] in
theorem linearTaggedProjection_subdirect (w : ∀ x, (Fin k → A x) → A x)
    {R : Set (∀ x, A x)} (hR : IsSubdirectRelation R) (free : Finset X) :
    IsSubdirectRelation (linearTaggedProjection w R free) := by
  intro x a
  obtain ⟨t, ht, htx⟩ := hR x a
  exact ⟨t, subset_linearTaggedProjection w R free ht, htx⟩

theorem linearTaggedProjection_stableAt (w : ∀ x, (Fin k → A x) → A x)
    {R : Set (∀ x, A x)} (free : Finset X) {x : X} (hx : x ∈ free)
    {σ : Set (A x × A x)} (hR : StableAt R x σ) :
    StableAt (linearTaggedProjection w R free) x σ := by
  rintro t ⟨a, ha, hfree, htag⟩ b htb
  refine ⟨Function.update a x b, hR a ha b ((hfree x hx).symm ▸ htb), ?_, ?_⟩
  · intro y hy
    by_cases hyx : y = x
    · subst y
      simp only [Function.update_self]
    · simpa only [Function.update_of_ne hyx] using hfree y hy
  · intro y hy
    have hyx : y ≠ x := fun h => hy (h ▸ hx)
    simpa only [Function.update_of_ne hyx] using htag y hy

end ImpDichotomy.CSP.Relations
