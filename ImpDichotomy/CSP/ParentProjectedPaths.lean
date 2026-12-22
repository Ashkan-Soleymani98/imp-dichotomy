import ImpDichotomy.CSP.ParentProjectedEdges

/-!
# Lifting actual projected-witness value paths through parent-copy gluing

Each edge is constructed by the literal table theorem. The only separate
path input is the displayed equal-parent gluing property, already proved
for numbered projected covers in NumberedParentGluing.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem valueStep_values_mem (U : ScopedInstance Y D) {s t : Y × D} (h : U.ValueStep s t) :
    s.2 ∈ U.domains s.1 ∧ t.2 ∈ U.domains t.1 := by
  obtain ⟨c, _, x, y, hx, hy, hxy⟩ := h
  have hdom := c.binaryProjection_contained U.domains x y _ hxy
  exact ⟨hx ▸ hdom.1, hy ▸ hdom.2⟩

theorem parentProjectedInstance_lift_valueConnected
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (hA : A.domains = P.domains) (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (hne : ∀ x : P.vars, (A.domains x.val).Nonempty)
    (hdomains : ∀ y ∈ U.vars, U.domains y = A.domains (parent y))
    (hglue : ∀ u v : U.vars, U.Occurs u.val → U.Occurs v.val → parent u.val = parent v.val →
      ∀ a ∈ U.domains u.val, U.ValueConnected (u.val, a) (v.val, a))
    {s t : X × D} (hpath : (P.parentProjectedInstance U A parent hparent).ValueConnected s t) :
    ∀ u v : U.vars, U.Occurs u.val → U.Occurs v.val → parent u.val = s.1 → parent v.val = t.1 →
      s.2 ∈ U.domains u.val → U.ValueConnected (u.val, s.2) (v.val, t.2) := by
  induction hpath with
  | refl =>
      intro u v hu hv hpu hpv ha
      exact hglue u v hu hv (hpu.trans hpv.symm) _ ha
  | @tail z z' hpath hedge ih =>
      intro u v hu hv hpu hpv ha
      obtain ⟨u', v', hu', hv', hpu', hpv', hedge'⟩ :=
        P.parentProjectedInstance_lift_valueStep U A hA parent hparent hne hdomains hedge
      have hleft := ih u u' hu hu' hpu hpu' ha
      have hright := hglue v' v hv' hv (hpv'.trans hpv.symm) z'.2 (U.valueStep_values_mem hedge').2
      exact (hleft.tail hedge').trans hright

end ImpDichotomy.CSP.ScopedInstance
