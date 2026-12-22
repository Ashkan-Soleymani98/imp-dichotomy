import ImpDichotomy.CSP.ScopedCyclePaths

/-! # Subdirect solution sets give actual cycle consistency and irreducibility

These are semantic consequences of actual solutions. Every specified
domain value has a full solution, and each projected subinstance inherits
those solutions. No satisfiability or local-consistency oracle is used.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D] {Γ : Language D}

theorem ConstraintPath.supports_of_solution {P : Instance Γ X} {domains : Domains X D}
    {φ : X → D} (hφ : φ ∈ P.Solutions) (hdom : Respects domains φ)
    {x y : X} (path : ConstraintPath P x y) : path.Supports domains (φ x) (φ y) := by
  induction path with
  | nil x => exact ⟨rfl, hdom x⟩
  | cons link rest ih =>
      refine ⟨_, ?_, ih⟩
      exact ⟨φ ∘ link.constraint.scope, hφ _ link.member,
        assignment_tuple_admissible _ hdom,
        congrArg φ link.first_scope, congrArg φ link.last_scope⟩

namespace ScopedInstance

theorem HasSubdirectSolutions.projected {P Q : ScopedInstance X D}
    (hP : P.HasSubdirectSolutions) (hQ : Q.IsProjectedSubinstance P) :
    Q.HasSubdirectSolutions := by
  intro x a ha
  have haP : a ∈ P.domains x.val := by rwa [← hQ.2.1 x.val x.property]
  obtain ⟨φ, hφ, hx⟩ := hP ⟨x.val, hQ.1 x.property⟩ a haP
  exact ⟨_, Q.projectedSubinstance_preserves_solution P hQ hφ, hx⟩

theorem HasSubdirectSolutions.irreducible {P : ScopedInstance X D}
    (hP : P.HasSubdirectSolutions) : P.IsIrreducible :=
  fun _ hQ => Or.inr (Or.inr (hP.projected hQ))

variable {n : ℕ}

theorem HasSubdirectSolutions.cycleConsistent {P : ScopedInstance (Fin n) D}
    (hP : P.HasSubdirectSolutions) : P.IsCycleConsistent := by
  refine ⟨(P.coded_oneConsistent_iff).mpr ?_, ?_⟩
  · intro c hc x a ha
    obtain ⟨φ, hφ, hx⟩ := hP ⟨x.val, P.scopes_subset c hc x.property⟩ a ha
    exact ⟨_, hφ.2 c hc, fun y => hφ.1 _, hx⟩
  · intro x a ha path
    obtain ⟨φ, hφ, hx⟩ := hP x a ha
    obtain ⟨hsol, hdom⟩ := (P.codedInstance_solution_iff φ).mpr hφ
    simpa only [hx] using path.supports_of_solution hsol hdom

end ScopedInstance
end ImpDichotomy.CSP
