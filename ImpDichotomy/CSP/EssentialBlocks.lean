import ImpDichotomy.CSP.CenterSeparation
import Mathlib.Data.Set.Card

/-!
# Minimal essential relations with one distinguished coordinate

This separates the finite minimization in Zhuk Lemma 7.10 from its center
argument. `H` is the product of all specified first-block restrictions;
`T i` omits only the `i`th restriction. The last coordinate is restricted
to `C`. Inclusion minimality is obtained by actual finite minimization.
It implies that adjoining any exceptional last value to `C` generates the
entire last-coordinate projection of the relation.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {U D I : Type} {r : ℕ}

structure BlockEssential (H : Set U) (T : I → Set U) (C : Set D)
    (R : Set (U × D)) : Prop where
  no_full : ∀ u ∈ H, ∀ d ∈ C, (u, d) ∉ R
  last_witness : ∃ u ∈ H, ∃ d, (u, d) ∈ R
  other_witness : ∀ i, ∃ u ∈ T i, ∃ d ∈ C, (u, d) ∈ R

structure MinimalBlockEssential (wU : (Fin r → U) → U) (wD : (Fin r → D) → D)
    (H : Set U) (T : I → Set U) (C : Set D) (R : Set (U × D)) : Prop where
  essential : BlockEssential H T C R
  compatible : CompatibleRelation wU wD R
  minimal : ∀ S : Set (U × D), S ⊆ R → CompatibleRelation wU wD S →
    BlockEssential H T C S → S = R

theorem exists_minimal_blockEssential [Finite U] [Finite D]
    {wU : (Fin r → U) → U} {wD : (Fin r → D) → D}
    {H : Set U} {T : I → Set U} {C : Set D} {R : Set (U × D)}
    (hR : CompatibleRelation wU wD R) (hE : BlockEssential H T C R) :
    ∃ S ⊆ R, MinimalBlockEssential wU wD H T C S := by
  classical
  let candidates : Set (Set (U × D)) := {S | S ⊆ R ∧
    CompatibleRelation wU wD S ∧ BlockEssential H T C S}
  obtain ⟨S, hS, hmin⟩ := Set.exists_min_image candidates Set.ncard (Set.toFinite _)
    ⟨R, Set.Subset.rfl, hR, hE⟩
  refine ⟨S, hS.1, hS.2.2, hS.2.1, ?_⟩
  intro Q hQS hQ hQE
  exact Set.eq_of_subset_of_ncard_le hQS
    (hmin Q ⟨hQS.trans hS.1, hQ, hQE⟩)

def exceptionalLastValues (H : Set U) (R : Set (U × D)) : Set D :=
  {d | ∃ u ∈ H, (u, d) ∈ R}

theorem BlockEssential.exceptional_nonempty {H : Set U} {T : I → Set U}
    {C : Set D} {R : Set (U × D)} (hE : BlockEssential H T C R) :
    (exceptionalLastValues H R).Nonempty := by
  obtain ⟨u, hu, d, hud⟩ := hE.last_witness
  exact ⟨d, u, hu, hud⟩

theorem BlockEssential.exceptional_not_mem {H : Set U} {T : I → Set U}
    {C : Set D} {R : Set (U × D)} (hE : BlockEssential H T C R)
    {d : D} (hd : d ∈ exceptionalLastValues H R) : d ∉ C := by
  obtain ⟨u, hu, hud⟩ := hd
  exact fun hdC => hE.no_full u hu d hdC hud

/-- Every exceptional value, together with the central last-coordinate
restriction, generates the full original last-coordinate projection. -/
theorem MinimalBlockEssential.last_projection_generated
    {wU : (Fin r → U) → U} {wD : (Fin r → D) → D}
    {H : Set U} {T : I → Set U} {C : Set D} {R : Set (U × D)}
    (hR : MinimalBlockEssential wU wD H T C R)
    {b : D} (hb : b ∈ exceptionalLastValues H R)
    {u : U} {d : D} (hud : (u, d) ∈ R) : d ∈ generated wD ({b} ∪ C) := by
  let G := generated wD ({b} ∪ C)
  let S : Set (U × D) := {p | p ∈ R ∧ p.2 ∈ G}
  have hS : CompatibleRelation wU wD S := by
    intro a d had
    exact ⟨hR.compatible a d (fun i => (had i).1),
      isSubuniverse_generated wD ({b} ∪ C) d (fun i => (had i).2)⟩
  have hSE : BlockEssential H T C S := by
    constructor
    · intro u hu d hd hS
      exact hR.essential.no_full u hu d hd hS.1
    · obtain ⟨u, hu, hub⟩ := hb
      exact ⟨u, hu, b, hub, subset_generated wD ({b} ∪ C) (Or.inl (Set.mem_singleton b))⟩
    · intro i
      obtain ⟨u, hu, d, hd, hud⟩ := hR.essential.other_witness i
      exact ⟨u, hu, d, hd, hud, subset_generated wD ({b} ∪ C) (Or.inr hd)⟩
  have heq : S = R := hR.minimal S (fun _ h => h.1) hS hSE
  have hmem : (u, d) ∈ S := heq.symm ▸ hud
  exact hmem.2

end ImpDichotomy.CSP.AlgebraicReductions
