import ImpDichotomy.CSP.ScopedTablePredicates
import ImpDichotomy.CSP.ScopedDomainSystems
import ImpDichotomy.CSP.Irreducibility

/-!
# Actual native covers furnished by projected scoped subinstances

Each projected constraint is an actual weaker parent constraint. The
proof retains the full table projection witness, every current-domain
admissibility condition, and the explicit inclusion of variable subtypes.
This is the projected-cover input needed by the irreducibility argument
in Zhuk 6.1, rather than an irreducibility-transport assumption.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X D : Type} [DecidableEq X] [DecidableEq D] {r : ℕ} {w : (Fin r → D) → D}

def projectedParent (U P : ScopedInstance X D) (h : U.IsProjectedSubinstance P) : U.vars → P.vars :=
  fun x => ⟨x.val, h.1 x.property⟩

theorem projected_domainSystem_cover (U P : ScopedInstance X D) (h : U.IsProjectedSubinstance P)
    (A : ClosedDomains (X := X) w) (hA : A.domains = P.domains) :
    ExpandedCovering (P.domainSystem A) (U.projectedParent P h) (U.domainSystem A) := by
  constructor
  intro j
  let c := U.constraints.get j
  obtain ⟨p, hp, S, hproject⟩ := h.2.2 c (List.get_mem _ j)
  obtain ⟨source, rfl⟩ := List.mem_iff_get.mp hp
  let p := P.constraints.get source
  have hpscope : p.scope ⊆ P.vars := P.scopes_subset _ (List.get_mem _ source)
  have hcscope : c.scope ⊆ P.vars := fun _ hx => h.1 (U.scopes_subset c (List.get_mem _ j) hx)
  refine Or.inl ⟨?_, source, ?_, ?_⟩
  · intro i i' heq
    apply Subtype.ext
    exact congrArg (fun x : P.vars => x.val) heq
  · rintro x ⟨i, rfl⟩
    have hi : i.val ∈ p.scope := by
      have hmem : i.val ∈ (p.project P.domains S).scope := by rw [hproject]; exact i.property
      exact (Finset.mem_inter.mp hmem).1
    exact ⟨⟨i.val, hi⟩, Subtype.ext rfl⟩
  · intro a ha
    let φ : P.vars → D := fun x => (a x).val
    have hsource : φ ∈ p.predicateOn P.vars hpscope := ha
    have hφD : ∀ x : P.vars, φ x ∈ P.domains x.val := by
      intro x
      rw [← hA]
      exact (a x).property
    have hproj := p.project_mem_predicateOn P.vars hpscope P.domains S hφD hsource
    have heq := ScopedConstraint.predicateOn_congr hproject P.vars
      (fun _ hx => hpscope (Finset.mem_inter.mp hx).1) hcscope
    change φ ∈ c.predicateOn P.vars hcscope
    exact (Eq.to_iff (congrArg (fun R => φ ∈ R) heq)).mp hproj

end ImpDichotomy.CSP.ScopedInstance
