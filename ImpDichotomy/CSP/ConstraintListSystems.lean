import ImpDichotomy.CSP.ConstraintSemantics

/-! # Native finite systems assembled from literal constraint lists -/

namespace ImpDichotomy.CSP.Heterogeneous.ConstraintList

variable {X : Type} {A : X → Type} {k : ℕ}

def system (constraints : List (Constraint X A)) : System X A constraints.length :=
  ⟨constraints.get⟩

theorem solutions_iff (constraints : List (Constraint X A)) (a : ∀ x, A x) :
    a ∈ (system constraints).Solutions ↔ ∀ c ∈ constraints, c.Satisfies a := by
  constructor
  · intro ha c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    exact ha j
  · intro ha j
    exact ha (constraints.get j) (List.get_mem _ _)

theorem compatible (constraints : List (Constraint X A)) (w : ∀ x, (Fin k → A x) → A x)
    (hc : ∀ c ∈ constraints, c.Compatible w) :
    ∀ j, ((system constraints).constraint j).Compatible w :=
  fun j => hc (constraints.get j) (List.get_mem constraints j)

end ImpDichotomy.CSP.Heterogeneous.ConstraintList
