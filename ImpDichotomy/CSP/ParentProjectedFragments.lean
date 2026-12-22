import ImpDichotomy.CSP.ParentProjectedOccurrences

/-!
# Actual fragmentation pulls back from the original projected witness

Take the literal parent preimage of the witness's fragment. Listed
original projection scopes split each distinct-parent copied constraint;
the actual constant-parent alternative splits every remaining reflexive
constraint. Occurring variables on both sides have actual copied witnesses.
-/

namespace ImpDichotomy.CSP.ScopedInstance

open Algebra AlgebraicReductions Heterogeneous

variable {X Y D : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    {r : ℕ} {w : (Fin r → D) → D}

theorem parentProjectedInstance_fragmented_pullback
    (P : ScopedInstance X D) (U : ScopedInstance Y D) (A : ClosedDomains (X := X) w)
    (parent : Y → X) (hparent : ∀ y ∈ U.vars, parent y ∈ P.vars)
    (hcover : ExpandedCovering (P.domainSystem A) (U.parentOnVars P parent hparent)
      (U.domainSystem (A.copy parent)))
    (hfrag : (P.parentProjectedInstance U A parent hparent).IsFragmented) : U.IsFragmented := by
  classical
  obtain ⟨region, _, ⟨x, hx, hxOcc⟩, ⟨y, hy, hyOcc⟩, hsplit⟩ := hfrag
  obtain ⟨u, huOcc, hux⟩ := P.parentProjectedInstance_occurs_parent U A parent hparent hxOcc
  obtain ⟨v, hvOcc, hvy⟩ := P.parentProjectedInstance_occurs_parent U A parent hparent hyOcc
  have huVars : u ∈ U.vars := by obtain ⟨c, hc, huc⟩ := huOcc; exact U.scopes_subset c hc huc
  have hvVars : v ∈ U.vars := by obtain ⟨c, hc, hvc⟩ := hvOcc; exact U.scopes_subset c hc hvc
  let preimage := U.vars.filter (fun z => parent z ∈ region)
  refine ⟨preimage, Finset.filter_subset _ _,
    ⟨u, Finset.mem_filter.mpr ⟨huVars, hux.symm ▸ hx⟩, huOcc⟩,
    ⟨v, Finset.mem_sdiff.mpr ⟨hvVars, ?_⟩, hvOcc⟩, ?_⟩
  · intro hv
    exact (Finset.mem_sdiff.mp hy).2 (hvy ▸ (Finset.mem_filter.mp hv).2)
  · intro c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
    rcases hcover.constraint j with ⟨hinj, source, hweak⟩ | ⟨hsame, _⟩
    · have hpair := (P.mem_parentProjectionPairs U A parent hparent (j, source)).mpr ⟨hinj, hweak⟩
      have hmem : (P.constraints.get source).project P.domains ((U.constraints.get j).parentScope parent) ∈
          (P.parentProjectedInstance U A parent hparent).constraints :=
        List.mem_map.mpr ⟨(j, source), Finset.mem_toList.mpr hpair, rfl⟩
      have hsplit' := hsplit _ hmem
      rw [P.original_parent_projection_scope U A parent hparent j source hweak] at hsplit'
      rcases hsplit' with hleft | hright
      · left
        intro z hz
        exact Finset.mem_filter.mpr ⟨U.scopes_subset _ (List.get_mem _ j) hz,
          hleft (Finset.mem_image.mpr ⟨z, hz, rfl⟩)⟩
      · right
        intro z hz
        have hzright := hright (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
        exact Finset.mem_sdiff.mpr ⟨U.scopes_subset _ (List.get_mem _ j) hz,
          fun hzin => (Finset.mem_sdiff.mp hzright).2 (Finset.mem_filter.mp hzin).2⟩
    · by_cases hhit : ∃ z ∈ (U.constraints.get j).scope, parent z ∈ region
      · obtain ⟨z, hz, hzreg⟩ := hhit
        left
        intro q hq
        have heq : parent z = parent q := congrArg (fun x : P.vars => x.val) (hsame ⟨z, hz⟩ ⟨q, hq⟩)
        exact Finset.mem_filter.mpr ⟨U.scopes_subset _ (List.get_mem _ j) hq, heq ▸ hzreg⟩
      · right
        intro q hq
        exact Finset.mem_sdiff.mpr ⟨U.scopes_subset _ (List.get_mem _ j) hq,
          fun hin => hhit ⟨q, hq, (Finset.mem_filter.mp hin).2⟩⟩

end ImpDichotomy.CSP.ScopedInstance
