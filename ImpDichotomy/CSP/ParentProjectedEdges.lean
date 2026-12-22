import ImpDichotomy.CSP.ParentProjectedPullback

/-!
# Actual copied edges for each original projected-witness edge

Unpack the original projection row and extend that row inside the original
current domains. The checked weakening supplies a literal copied table
row, whose selected values and actual parent names agree with the original
edge. No path-lifting or edge-realization principle is supplied.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem parentProjectedInstance_lift_valueStep
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (hA : A.domains = P.domains) (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (hne : ∀ x : P.vars, (A.domains x.val).Nonempty)
    (hdomains : ∀ y ∈ U.vars, U.domains y = A.domains (parent y))
    {s t : X × D}
    (hedge : (P.parentProjectedInstance U A parent hparent).ValueStep s t) :
    ∃ u v : U.vars, U.Occurs u.val ∧ U.Occurs v.val ∧ parent u.val = s.1 ∧ parent v.val = t.1 ∧
      U.ValueStep (u.val, s.2) (v.val, t.2) := by
  classical
  obtain ⟨cR, hcR, x, y, hxs, hyt, hxy⟩ := hedge
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hcR
  have hpair := (P.mem_parentProjectionPairs U A parent hparent q).mp (Finset.mem_toList.mp hq)
  let p := P.constraints.get q.2
  let c := U.constraints.get q.1
  have hscope : (p.project P.domains (c.parentScope parent)).scope ⊆ P.vars :=
    fun _ h => P.scopes_subset _ (List.get_mem _ q.2) (Finset.mem_inter.mp h).1
  have hxparent : x.val ∈ c.parentScope parent := (Finset.mem_inter.mp x.property).2
  have hyparent : y.val ∈ c.parentScope parent := (Finset.mem_inter.mp y.property).2
  obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hxparent
  obtain ⟨v, hv, hvy⟩ := Finset.mem_image.mp hyparent
  obtain ⟨f, hf, hfd, hfx, hfy⟩ := (ScopedConstraint.mem_binaryProjection _ P.domains x y s.2 t.2).mp hxy
  have hfdA : ∀ z, f z ∈ A.domains z.val := by intro z; rw [hA]; exact hfd z
  obtain ⟨g, hg⟩ := exists_domain_assignment_extension hscope A.domains hne f hfdA
  have hgproj : (fun z : P.vars => (g z).val) ∈
      (p.project P.domains (c.parentScope parent)).predicateOn P.vars hscope := by
    change (fun z => (g ⟨z.val, hscope z.property⟩).val) ∈ (p.project P.domains (c.parentScope parent)).table
    rwa [funext hg]
  have hgWeak := P.parent_projection_satisfies_native_weaker U A hA parent hparent q.1 q.2 hpair.2 g hgproj
  let row : c.scope → D := fun z => (g (U.parentOnVars P parent hparent
    (((U.domainSystem (A.copy parent)).constraint q.1).scope z))).val
  have hrow : row ∈ c.table := hgWeak
  let u' : U.vars := ⟨u, U.scopes_subset _ (List.get_mem _ q.1) hu⟩
  let v' : U.vars := ⟨v, U.scopes_subset _ (List.get_mem _ q.1) hv⟩
  refine ⟨u', v', ⟨c, List.get_mem _ q.1, hu⟩, ⟨c, List.get_mem _ q.1, hv⟩,
    hux.trans hxs, hvy.trans hyt, c, List.get_mem _ q.1, ⟨u, hu⟩, ⟨v, hv⟩, rfl, rfl, ?_⟩
  apply (ScopedConstraint.mem_binaryProjection c U.domains _ _ s.2 t.2).mpr
  refine ⟨row, hrow, ?_, ?_, ?_⟩
  · intro z
    rw [hdomains z.val (U.scopes_subset _ (List.get_mem _ q.1) z.property)]
    exact (g _).property
  · have heq : U.parentOnVars P parent hparent (((U.domainSystem (A.copy parent)).constraint q.1).scope ⟨u, hu⟩) =
        ⟨x.val, hscope x.property⟩ := Subtype.ext hux
    change (g _).val = s.2
    rw [heq]
    exact (hg x).trans hfx
  · have heq : U.parentOnVars P parent hparent (((U.domainSystem (A.copy parent)).constraint q.1).scope ⟨v, hv⟩) =
        ⟨y.val, hscope y.property⟩ := Subtype.ext hvy
    change (g _).val = t.2
    rw [heq]
    exact (hg y).trans hfy

end ImpDichotomy.CSP.ScopedInstance
