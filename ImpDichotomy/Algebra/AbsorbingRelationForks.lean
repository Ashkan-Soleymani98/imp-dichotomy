import ImpDichotomy.Algebra.MinimalRelationPaths

/-!
# Forks in absorbing subrelations

The path-to-fork step in Barto--Kozik Claim 4.11. Minimal absorbers of the
original factors remain minimal in absorbing projection carriers, so the
proved Proposition 2.15(v) applies on those carriers.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

theorem exists_minimal_fork_in_absorbing_subrelation [Fintype D] [Fintype E]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (hk : 0 < k) (htD : IsTaylor tD) (htE : IsIdempotent tE)
    {F S : Set (D × E)} (hFsub : IsSubdirect F) (hFlinked : IsLinked F)
    (hS : Absorbs (productOperation tD tE) F S)
    {U V : Set E} (hU : IsMinimalAbsorbing tE Set.univ U)
    (hV : IsMinimalAbsorbing tE Set.univ V) (hUV : U ≠ V)
    {b c : E} (hb : b ∈ U) (hc : c ∈ V)
    (hbproj : b ∈ rightNeighbors S Set.univ) (hcproj : c ∈ rightNeighbors S Set.univ) :
    ∃ (W : Set D) (U' V' : Set E), IsMinimalAbsorbing tD Set.univ W ∧
      IsMinimalAbsorbing tE Set.univ U' ∧ IsMinimalAbsorbing tE Set.univ V' ∧
      U' ≠ V' ∧ ∃ w ∈ W, ∃ u ∈ U', ∃ v ∈ V', (w, u) ∈ S ∧ (w, v) ∈ S := by
  classical
  let B : Set D := leftNeighbors S Set.univ
  let C : Set E := rightNeighbors S Set.univ
  have hBabs : Absorbs tD Set.univ B := hS.left_projection hFsub
  have hCabs : Absorbs tE Set.univ C := hS.right_projection hFsub
  have hSprod : S ⊆ B ×ˢ C := by
    intro ab hab
    exact ⟨⟨ab.2, Set.mem_univ _, hab⟩, ⟨ab.1, Set.mem_univ _, hab⟩⟩
  have hsub : IsSubdirect (restrictedRelation S B C) := by
    constructor
    · intro a
      obtain ⟨b, hb, hab⟩ := a.property
      exact ⟨⟨b, a.val, Set.mem_univ _, hab⟩, hab⟩
    · intro b
      obtain ⟨a, ha, hab⟩ := b.property
      exact ⟨⟨a, b.val, Set.mem_univ _, hab⟩, hab⟩
  have hlinked := isLinked_restrictedRelation_of_absorbs htD.1 hFlinked hS hSprod hsub
  have hUin : U ⊆ C := by
    have heq : U ∩ C = U := hU.minimal _ ⟨b, hb, hbproj⟩
      (hU.absorbs.inter hCabs) Set.inter_subset_left
    intro u hu
    have hmem : u ∈ U ∩ C := heq.symm ▸ hu
    exact hmem.2
  have hVin : V ⊆ C := by
    have heq : V ∩ C = V := hV.minimal _ ⟨c, hc, hcproj⟩
      (hV.absorbs.inter hCabs) Set.inter_subset_left
    intro v hv
    have hmem : v ∈ V ∩ C := heq.symm ▸ hv
    exact hmem.2
  have hUrestricted := IsMinimalAbsorbing.subtype hCabs.closed
    (IsMinimalAbsorbing.restrict_ambient hCabs hU hUin)
  have hVrestricted := IsMinimalAbsorbing.subtype hCabs.closed
    (IsMinimalAbsorbing.restrict_ambient hCabs hV hVin)
  have hbtaylor := isTaylor_restrictedOperation hBabs.closed htD
  have hctayloridem := restrictedOperation_idempotent hCabs.closed htE
  have hScompatible := (compatibleRelation_iff_isSubuniverse tD tE S).mpr hS.closed
  have hpath := minimalConnected_of_minimal_vertices hbtaylor.1 hctayloridem
    (AlgebraTerm.node (fun i => AlgebraTerm.var i)) hk hbtaylor
    (hScompatible.restrict hBabs.closed hCabs.closed) hsub hlinked
    (x := .inr ⟨b, hbproj⟩) (y := .inr ⟨c, hcproj⟩)
    ⟨subtypeSubset C U, hUrestricted, hb⟩ ⟨subtypeSubset C V, hVrestricted, hc⟩
  have hpath' : MinimalConnected tD tE S (.inr b) (.inr c) :=
    minimalConnected_lift_subtypes hBabs hCabs hpath
  exact exists_minimal_fork_of_minimalConnected hU hV hUV hb hc hpath'

end ImpDichotomy.Algebra
