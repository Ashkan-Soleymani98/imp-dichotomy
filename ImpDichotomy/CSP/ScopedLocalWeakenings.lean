import ImpDichotomy.CSP.SameScopeTableEnlargements

/-!
# Actual domain-filtered row inclusion for local weakenings

Raw original rows outside the current domains are never used. Projecting
a weakened constraint preserves the local weakening relation provided
the two domain families agree on that weakened scope.
-/

namespace ImpDichotomy.CSP

variable {X D : Type} [DecidableEq X] [DecidableEq D]

namespace ScopedConstraint

structure IsLocalWeakening (c d : ScopedConstraint X D) (domains : Domains X D) : Prop where
  scope_subset : d.scope⊆c.scope
  rows : ∀ a∈c.table,c.Admissible domains a →
    (fun x : d.scope => a ⟨x.val,scope_subset x.property⟩)∈d.table

theorem IsLocalWeakening.project_table_enlargement {c d : ScopedConstraint X D}
    {domains : Domains X D} (h : c.IsLocalWeakening d domains) :
    (c.project domains d.scope).TableEnlargement d := by
  have hscope : (c.project domains d.scope).scope=d.scope :=
    Finset.inter_eq_right.mpr h.scope_subset
  apply TableEnlargement.of_scope_eq hscope
  intro b hb
  obtain ⟨a,ha,hadm,heq⟩ := (c.mem_project_table domains d.scope b).mp hb
  refine ⟨_,h.rows a ha hadm,?_⟩
  intro x
  exact (heq x).symm

theorem IsLocalWeakening.project_right {c d : ScopedConstraint X D}
    {domains other : Domains X D} (h : c.IsLocalWeakening d domains)
    (hdom : ∀ x∈d.scope,domains x=other x) (S : Finset X) :
    c.IsLocalWeakening (d.project other S) domains := by
  refine ⟨fun _ hx => h.scope_subset (Finset.mem_inter.mp hx).1,?_⟩
  intro a ha hadm
  let b : d.scope→D := fun x => a ⟨x.val,h.scope_subset x.property⟩
  have hb : d.Admissible other b := by
    intro x
    rw [←hdom x.val x.property]
    exact hadm ⟨x.val,h.scope_subset x.property⟩
  exact (d.mem_project_table other S _).mpr ⟨b,h.rows a ha hadm,hb,fun _ => rfl⟩

end ScopedConstraint

namespace ScopedInstance

structure IsWeakeningFamily (Q P : ScopedInstance X D) : Prop where
  vars_subset : Q.vars⊆P.vars
  domains_eq : ∀ x∈Q.vars,P.domains x=Q.domains x
  constraint : ∀ d∈Q.constraints,∃ c∈P.constraints,c.IsLocalWeakening d P.domains

theorem IsWeakeningFamily.projected {P Q R : ScopedInstance X D} (h : Q.IsWeakeningFamily P)
    (hR : R.IsProjectedSubinstance Q) : R.IsWeakeningFamily P := by
  refine ⟨hR.1.trans h.vars_subset,?_,?_⟩
  · intro x hx
    exact (h.domains_eq x (hR.1 hx)).trans (hR.2.1 x hx).symm
  · intro d hd
    obtain ⟨c,hc,S,rfl⟩ := hR.2.2 d hd
    obtain ⟨original,horiginal,hweak⟩ := h.constraint c hc
    exact ⟨original,horiginal,hweak.project_right
      (fun x hx => h.domains_eq x (Q.scopes_subset c hc hx)) S⟩

end ScopedInstance
end ImpDichotomy.CSP
