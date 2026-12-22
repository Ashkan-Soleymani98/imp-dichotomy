import ImpDichotomy.Algebra.MinimalRelationPaths

/-!
# Minimal paths inside absorbing relations
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

theorem minimalConnected_left_right_in_absorbing_subrelation [Fintype D] [Fintype E]
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (hk : 0 < k) (htD : IsTaylor tD) (htE : IsIdempotent tE)
    {F S : Set (D × E)} (hFsub : IsSubdirect F) (hFlinked : IsLinked F)
    (hS : Absorbs (productOperation tD tE) F S)
    {U : Set D} {V : Set E} (hU : IsMinimalAbsorbing tD Set.univ U)
    (hV : IsMinimalAbsorbing tE Set.univ V)
    {a : D} {b : E} (ha : a ∈ U) (hb : b ∈ V)
    (haproj : a ∈ leftNeighbors S Set.univ) (hbproj : b ∈ rightNeighbors S Set.univ) :
    MinimalConnected tD tE S (.inl a) (.inr b) := by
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
    · intro x
      obtain ⟨y, hy, hxy⟩ := x.property
      exact ⟨⟨y, x.val, Set.mem_univ _, hxy⟩, hxy⟩
    · intro y
      obtain ⟨x, hx, hxy⟩ := y.property
      exact ⟨⟨x, y.val, Set.mem_univ _, hxy⟩, hxy⟩
  have hlinked := isLinked_restrictedRelation_of_absorbs htD.1 hFlinked hS hSprod hsub
  have hUin : U ⊆ B := by
    have heq : U ∩ B = U := hU.minimal _ ⟨a, ha, haproj⟩
      (hU.absorbs.inter hBabs) Set.inter_subset_left
    intro u hu
    have hmem : u ∈ U ∩ B := heq.symm ▸ hu
    exact hmem.2
  have hVin : V ⊆ C := by
    have heq : V ∩ C = V := hV.minimal _ ⟨b, hb, hbproj⟩
      (hV.absorbs.inter hCabs) Set.inter_subset_left
    intro v hv
    have hmem : v ∈ V ∩ C := heq.symm ▸ hv
    exact hmem.2
  have hUrestricted := IsMinimalAbsorbing.subtype hBabs.closed
    (IsMinimalAbsorbing.restrict_ambient hBabs hU hUin)
  have hVrestricted := IsMinimalAbsorbing.subtype hCabs.closed
    (IsMinimalAbsorbing.restrict_ambient hCabs hV hVin)
  have htB := isTaylor_restrictedOperation hBabs.closed htD
  have htC := restrictedOperation_idempotent hCabs.closed htE
  have hScompatible := (compatibleRelation_iff_isSubuniverse tD tE S).mpr hS.closed
  have hpath := minimalConnected_of_minimal_vertices htB.1 htC
    (AlgebraTerm.node (fun i => AlgebraTerm.var i)) hk htB
    (hScompatible.restrict hBabs.closed hCabs.closed) hsub hlinked
    (x := .inl ⟨a, haproj⟩) (y := .inr ⟨b, hbproj⟩)
    ⟨subtypeSubset B U, hUrestricted, ha⟩ ⟨subtypeSubset C V, hVrestricted, hb⟩
  exact minimalConnected_lift_subtypes hBabs hCabs hpath

end ImpDichotomy.Algebra
