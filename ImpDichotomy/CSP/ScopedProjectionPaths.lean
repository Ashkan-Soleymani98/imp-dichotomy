import ImpDichotomy.CSP.ScopedProjectionTables
import ImpDichotomy.CSP.ScopedConstraintLinks

/-!
# Actual path lifting and inherited cycle consistency under projection

Every link of a projected subinstance is the same binary relation as a link
of its source constraint. Consequently every prescribed projected path lifts
to an actual original path with exactly the same endpoint relation.
-/

namespace ImpDichotomy.CSP

def ConstraintLink.changeEndpoints {X D : Type} {Γ : Language D} {P : Instance Γ X}
    {x y x' y' : X} (link : ConstraintLink P x y) (hx : x = x') (hy : y = y') : ConstraintLink P x' y' :=
  ⟨link.constraint, link.member, link.first, link.last, link.first_scope.trans hx, link.last_scope.trans hy⟩

theorem ConstraintLink.supports_changeEndpoints_iff {X D : Type} {Γ : Language D} {P : Instance Γ X}
    {x y x' y' : X} (link : ConstraintLink P x y) (hx : x = x') (hy : y = y')
    (domains : Domains X D) (a b : D) :
    (link.changeEndpoints hx hy).Supports domains a b ↔ link.Supports domains a b := Iff.rfl

end ImpDichotomy.CSP

namespace ImpDichotomy.CSP.ScopedInstance

variable {n : ℕ} {D : Type} [DecidableEq D]

theorem exists_scopedConstraint_of_link (P : ScopedInstance (Fin n) D) {x y : P.vars}
    (link : ConstraintLink P.codedInstance x y) :
    ∃ c ∈ P.constraints, ∃ u v : c.scope, u.val = x.val ∧ v.val = y.val ∧
      ∀ a b, link.Supports P.codedDomains a b ↔ (a, b) ∈ c.binaryProjection P.domains u v := by
  rcases link with ⟨constraint, member, first, last, hx, hy⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
  let u := (Algorithm.finiteScopeIndex (P.constraints.get i).scope).symm first
  let v := (Algorithm.finiteScopeIndex (P.constraints.get i).scope).symm last
  refine ⟨P.constraints.get i, List.get_mem _ i, u, v,
    congrArg (fun q : P.vars => q.val) hx, congrArg (fun q : P.vars => q.val) hy, ?_⟩
  intro a b
  simpa [codedScopeLink, ConstraintLink.Supports, u, v] using P.codedScopeLink_supports_iff i u v a b

def embeddedVariable (Q P : ScopedInstance (Fin n) D) (h : Q.IsProjectedSubinstance P)
    (x : Q.vars) : P.vars := ⟨x.val, h.1 x.property⟩

theorem exists_lifted_link (Q P : ScopedInstance (Fin n) D) (h : Q.IsProjectedSubinstance P)
    {x y : Q.vars} (link : ConstraintLink Q.codedInstance x y) :
    ∃ original : ConstraintLink P.codedInstance (Q.embeddedVariable P h x) (Q.embeddedVariable P h y),
      ∀ a b, link.Supports Q.codedDomains a b ↔ original.Supports P.codedDomains a b := by
  obtain ⟨c', hc', u, v, hux, hvy, hlink⟩ := Q.exists_scopedConstraint_of_link link
  have hdom (q : c'.scope) : Q.domains q.val = P.domains q.val :=
    h.2.1 q.val (Q.scopes_subset c' hc' q.property)
  have hrel := c'.binaryProjection_domains_congr hdom u v
  obtain ⟨c, hc, A, rfl⟩ := h.2.2 c' hc'
  let u' : c.scope := ⟨u.val, (Finset.mem_inter.mp u.property).1⟩
  let v' : c.scope := ⟨v.val, (Finset.mem_inter.mp v.property).1⟩
  obtain ⟨original, horiginal⟩ := P.exists_codedScopeLink c hc u' v'
  have hx : (⟨u'.val, P.scopes_subset c hc u'.property⟩ : P.vars) = Q.embeddedVariable P h x :=
    Subtype.ext hux
  have hy : (⟨v'.val, P.scopes_subset c hc v'.property⟩ : P.vars) = Q.embeddedVariable P h y :=
    Subtype.ext hvy
  refine ⟨original.changeEndpoints hx hy, ?_⟩
  intro a b
  rw [ConstraintLink.supports_changeEndpoints_iff]
  rw [hlink a b, hrel, c.project_binaryProjection P.domains A u v]
  exact (horiginal a b).symm

theorem exists_lifted_path (Q P : ScopedInstance (Fin n) D) (h : Q.IsProjectedSubinstance P)
    {x y : Q.vars} (path : ConstraintPath Q.codedInstance x y) :
    ∃ original : ConstraintPath P.codedInstance (Q.embeddedVariable P h x) (Q.embeddedVariable P h y),
      ∀ a b, path.Supports Q.codedDomains a b ↔ original.Supports P.codedDomains a b := by
  induction path with
  | nil x =>
      refine ⟨.nil _, ?_⟩
      intro a b
      change (a = b ∧ a ∈ Q.domains x.val) ↔ (a = b ∧ a ∈ P.domains x.val)
      rw [h.2.1 x.val x.property]
  | cons link rest ih =>
      obtain ⟨first, hfirst⟩ := Q.exists_lifted_link P h link
      obtain ⟨remaining, hremaining⟩ := ih
      refine ⟨.cons first remaining, ?_⟩
      intro a b
      change (∃ c, link.Supports Q.codedDomains a c ∧ rest.Supports Q.codedDomains c b) ↔
        ∃ c, first.Supports P.codedDomains a c ∧ remaining.Supports P.codedDomains c b
      simp only [hfirst, hremaining]

theorem projectedSubinstance_cycleConsistent (Q P : ScopedInstance (Fin n) D)
    (h : Q.IsProjectedSubinstance P) (hcycle : P.IsCycleConsistent) : Q.IsCycleConsistent := by
  constructor
  · exact Q.coded_oneConsistent_iff.mpr (Q.projectedSubinstance_oneConsistent P h hcycle.oneConsistent)
  · intro x a ha path
    obtain ⟨original, horiginal⟩ := Q.exists_lifted_path P h path
    apply (horiginal a a).mpr
    apply hcycle.2 (Q.embeddedVariable P h x) a
    simpa only [codedDomains, h.2.1 x.val x.property] using ha

end ImpDichotomy.CSP.ScopedInstance
