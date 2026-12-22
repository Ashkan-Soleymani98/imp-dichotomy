import ImpDichotomy.CSP.NativeScopedPaths
import ImpDichotomy.CSP.ScopedTablePredicates
import ImpDichotomy.CSP.ScopedDomainSystems

/-!
# The physical native-to-scoped conversion is an actual expanded cover

The new parent is the underlying variable of the full finite variable
subtype. Each physical argument is witnessed by an original native
argument, and actual global assignment semantics proves the required
weakening. No round-trip equivalence or cover certificate is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {n : ℕ} {D : Type} [Fintype D] [DecidableEq D] {r m : ℕ}
    {w : (Fin r → D) → D}

theorem System.toScoped_domainSystem_cover
    (A : ScopedInstance.ClosedDomains (X := Fin n) w)
    (P : System (Fin n) (fun x => (A.domains x : Set D)) m) :
    ExpandedCovering P (fun x : P.toScoped.vars => x.val) (P.toScoped.domainSystem A) := by
  constructor
  intro j
  let source := P.originalConstraintIndex j
  let c := P.toScoped.constraints.get j
  have hget : c = (P.constraint source).toScoped := P.toScoped_get_constraint j
  refine Or.inl ⟨?_, source, ?_, ?_⟩
  · intro i i' h
    exact Subtype.ext h
  · rintro x ⟨i, rfl⟩
    have hi : i.val ∈ (P.constraint source).physicalScope := by
      change i.val ∈ (P.constraint source).toScoped.scope
      rw [← hget]
      exact i.property
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hi
    exact ⟨q, hq⟩
  · intro a ha
    let φ : P.toScoped.vars → D := fun x => (a x.val).val
    have hnative : φ ∈ (P.constraint source).toScoped.predicateOn P.toScoped.vars
        (Finset.subset_univ _) :=
      ((P.constraint source).toScoped_satisfies_assignment_iff a).mpr ha
    have heq := ScopedConstraint.predicateOn_congr hget P.toScoped.vars
      (Finset.subset_univ _) (Finset.subset_univ _)
    change φ ∈ c.predicateOn P.toScoped.vars (Finset.subset_univ _)
    exact (Eq.to_iff (congrArg (fun R => φ ∈ R) heq)).mpr hnative

end ImpDichotomy.CSP.Heterogeneous
