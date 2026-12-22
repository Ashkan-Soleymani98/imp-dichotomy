import ImpDichotomy.CSP.EssentialBlocks

/-!
# The essential-block doubling construction for centers

This is the finite minimal-relation construction in Zhuk Lemma 7.10.
The resulting relation is defined by two actual copies of the original
relation and the generated exceptional-pair relation. Its two blocks
cannot simultaneously meet all prescribed restrictions. Every omitted
restriction in either block has an actual witness. Finite minimization
is proved, rather than assumed as an external reduction principle.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {U D I : Type} {r : ℕ}

theorem compatible_leftFiber_closed {w : (Fin r → D) → D}
    (hid : IsIdempotent w) {R : Set (D × D)} (hR : CompatibleRelation w w R) (b : D) :
    IsSubuniverse w {a | (a, b) ∈ R} := by
  intro a ha
  have h := hR a (fun _ => b) ha
  simpa only [hid b] using h

theorem compatible_rightFiber_closed {w : (Fin r → D) → D}
    (hid : IsIdempotent w) {R : Set (D × D)} (hR : CompatibleRelation w w R) (b : D) :
    IsSubuniverse w {a | (b, a) ∈ R} := by
  intro a ha
  have h := hR (fun _ => b) a ha
  simpa only [hid b] using h

def centralPairClosure (w : (Fin r → D) → D) (C : Set D) (b : D) : Set (D × D) :=
  generated (productOperation w w) (centralPairGenerators C b)

theorem centralPairClosure_compatible (w : (Fin r → D) → D) (C : Set D) (b : D) :
    CompatibleRelation w w (centralPairClosure w C b) :=
  (compatibleRelation_iff_isSubuniverse _ _ _).mpr (isSubuniverse_generated _ _)

theorem centralPairClosure_left {w : (Fin r → D) → D} (hid : IsIdempotent w)
    {C : Set D} {b d c : D} (hd : d ∈ generated w ({b} ∪ C)) (hc : c ∈ C) :
    (d, c) ∈ centralPairClosure w C b := by
  apply generated_le (compatible_leftFiber_closed hid (centralPairClosure_compatible w C b) c) ?_ hd
  intro a ha
  apply subset_generated (productOperation w w) (centralPairGenerators C b)
  rcases ha with ha | ha
  · have hab : a = b := ha
    exact ⟨Or.inl hab, Or.inr hc, Or.inr hc⟩
  · exact ⟨Or.inr ha, Or.inr hc, Or.inl ha⟩

theorem centralPairClosure_right {w : (Fin r → D) → D} (hid : IsIdempotent w)
    {C : Set D} {b d c : D} (hd : d ∈ generated w ({b} ∪ C)) (hc : c ∈ C) :
    (c, d) ∈ centralPairClosure w C b := by
  apply generated_le (compatible_rightFiber_closed hid (centralPairClosure_compatible w C b) c) ?_ hd
  intro a ha
  apply subset_generated (productOperation w w) (centralPairGenerators C b)
  rcases ha with ha | ha
  · have hab : a = b := ha
    exact ⟨Or.inr hc, Or.inl hab, Or.inl hc⟩
  · exact ⟨Or.inr hc, Or.inr ha, Or.inl hc⟩

def centerDouble (R : Set (U × D)) (σ : Set (D × D)) : Set (U × U) :=
  {p | ∃ d e, (p.1, d) ∈ R ∧ (p.2, e) ∈ R ∧ (d, e) ∈ σ}

structure DoubledBlockEssential (H : Set U) (T : I → Set U) (R : Set (U × U)) : Prop where
  no_full : ∀ u ∈ H, ∀ v ∈ H, (u, v) ∉ R
  left_witness : ∀ i, ∃ u ∈ T i, ∃ v ∈ H, (u, v) ∈ R
  right_witness : ∀ i, ∃ u ∈ H, ∃ v ∈ T i, (u, v) ∈ R

theorem centerDouble_compatible
    {wU : (Fin r → U) → U} {wD : (Fin r → D) → D}
    {R : Set (U × D)} {σ : Set (D × D)}
    (hR : CompatibleRelation wU wD R) (hσ : CompatibleRelation wD wD σ) :
    CompatibleRelation wU wU (centerDouble R σ) := by
  classical
  intro a b hab
  choose d e had hbe hde using hab
  exact ⟨wD d, wD e, hR a d had, hR b e hbe, hσ d e hde⟩

theorem MinimalBlockEssential.centerDouble_essential
    {wU : (Fin r → U) → U} {wD : (Fin r → D) → D}
    {H : Set U} {T : I → Set U} {C : Set D} {R : Set (U × D)}
    (hR : MinimalBlockEssential wU wD H T C R) (hC : IsCenter wD C)
    {b : D} (hb : b ∈ exceptionalLastValues H R) :
    DoubledBlockEssential H T (centerDouble R (centralPairClosure wD C b)) := by
  have hid : IsIdempotent wD := hC.1.1.1
  obtain ⟨u₀, hu₀H, hu₀b⟩ := hb
  have hσ := centralPairClosure_compatible wD C b
  have hleft {u : U} {d c : D} (hud : (u, d) ∈ R) (hc : c ∈ C) :
      (d, c) ∈ centralPairClosure wD C b :=
    centralPairClosure_left hid (hR.last_projection_generated ⟨u₀, hu₀H, hu₀b⟩ hud) hc
  have hright {u : U} {d c : D} (hud : (u, d) ∈ R) (hc : c ∈ C) :
      (c, d) ∈ centralPairClosure wD C b :=
    centralPairClosure_right hid (hR.last_projection_generated ⟨u₀, hu₀H, hu₀b⟩ hud) hc
  constructor
  · intro u hu v hv hdouble
    obtain ⟨d, e, hud, hve, hde⟩ := hdouble
    have hd : d ∈ exceptionalLastValues H R := ⟨u, hu, hud⟩
    have he : e ∈ exceptionalLastValues H R := ⟨v, hv, hve⟩
    have hbe : (b, e) ∈ centralPairClosure wD C b := by
      apply generated_le (compatible_leftFiber_closed hid hσ e) ?_
        (hR.last_projection_generated hd hu₀b)
      intro a ha
      rcases ha with ha | ha
      · have had : a = d := ha
        exact had.symm ▸ hde
      · exact hright hve ha
    have hbb : (b, b) ∈ centralPairClosure wD C b := by
      apply generated_le (compatible_rightFiber_closed hid hσ b) ?_
        (hR.last_projection_generated he hu₀b)
      intro a ha
      rcases ha with ha | ha
      · have hae : a = e := ha
        exact hae.symm ▸ hbe
      · exact hleft hu₀b ha
    exact hC.not_mem_generated_exceptional_diagonal b
      (hR.essential.exceptional_not_mem ⟨u₀, hu₀H, hu₀b⟩) hbb
  · intro i
    obtain ⟨u, hu, d, hd, hud⟩ := hR.essential.other_witness i
    refine ⟨u, hu, u₀, hu₀H, d, b, hud, hu₀b, ?_⟩
    exact subset_generated (productOperation wD wD) (centralPairGenerators C b)
      ⟨Or.inr hd, Or.inl rfl, Or.inl hd⟩
  · intro i
    obtain ⟨u, hu, d, hd, hud⟩ := hR.essential.other_witness i
    refine ⟨u₀, hu₀H, u, hu, b, d, hu₀b, hud, ?_⟩
    exact subset_generated (productOperation wD wD) (centralPairGenerators C b)
      ⟨Or.inl rfl, Or.inr hd, Or.inr hd⟩

/-- The minimal relation and exceptional value required by the construction
are obtained from the actual input relation. -/
theorem exists_essential_center_double [Finite U] [Finite D]
    {wU : (Fin r → U) → U} {wD : (Fin r → D) → D}
    {H : Set U} {T : I → Set U} {C : Set D} {R : Set (U × D)}
    (hR : CompatibleRelation wU wD R) (hE : BlockEssential H T C R)
    (hC : IsCenter wD C) :
    ∃ S ⊆ R, ∃ b ∈ exceptionalLastValues H S,
      CompatibleRelation wU wU (centerDouble S (centralPairClosure wD C b)) ∧
      DoubledBlockEssential H T (centerDouble S (centralPairClosure wD C b)) := by
  obtain ⟨S, hSR, hS⟩ := exists_minimal_blockEssential hR hE
  obtain ⟨b, hb⟩ := hS.essential.exceptional_nonempty
  exact ⟨S, hSR, b, hb, centerDouble_compatible hS.compatible
    (centralPairClosure_compatible wD C b), hS.centerDouble_essential hC hb⟩

end ImpDichotomy.CSP.AlgebraicReductions
