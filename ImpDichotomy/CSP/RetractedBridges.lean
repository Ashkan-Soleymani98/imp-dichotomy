import ImpDichotomy.CSP.MinimalPolynomialRetracts

/-!
# A genuine bridge on a polynomial retract

The retract's basic operation is `h ∘ w`, rather than a restriction of
`w`.  Syntactic polynomial preservation proves compatibility with this
operation.  One actual right-projection off-diagonal pair inside the
retract suffices for both strict projections.  This discharges the
retracted-bridge assertion used in Zhuk Lemma 8.18.
-/

namespace ImpDichotomy.CSP.Relations

open Algebra

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D}

def retractBridge (B : Set ((D × D) × (D × D))) (h : D → D) :
    Set (((Set.range h) × (Set.range h)) × ((Set.range h) × (Set.range h))) :=
  {p | (((p.1.1).val, (p.1.2).val), ((p.2.1).val, (p.2.2).val)) ∈ B}

theorem retractBridge_reflexive {B : Set ((D × D) × (D × D))}
    (href : BridgeReflexive B) (h : D → D) : BridgeReflexive (retractBridge B h) :=
  fun a => href a.val

theorem IsBridge.retract {c d : OperationCongruence w}
    {B : Set ((D × D) × (D × D))} (hB : IsBridge c d B) (href : BridgeReflexive B)
    {h : D → D} (hpoly : IsUnaryPolynomial w h) (hid : (∀ a, h (h a) = h a))
    (hdifference : CarriesDifference (congruencePairs d) (Prod.snd '' B) h) :
    IsBridge (polynomialRetractCongruence hpoly c) (polynomialRetractCongruence hpoly d)
      (retractBridge B h) := by
  obtain ⟨b₁, b₂, hb₁, hb₂, hproj, hnotd⟩ := hdifference
  obtain ⟨⟨a₁, a₂⟩, hab⟩ := mem_rightProjection_iff.mp hproj
  have hmem : ((h a₁, h a₂), (b₁, b₂)) ∈ B := by
    have hm := hpoly.bridge_mem hB href hab
    rwa [fixed_of_mem_range hid hb₁, fixed_of_mem_range hid hb₂] at hm
  let a₁' : Set.range h := ⟨h a₁, ⟨a₁, rfl⟩⟩
  let a₂' : Set.range h := ⟨h a₂, ⟨a₂, rfl⟩⟩
  let b₁' : Set.range h := ⟨b₁, hb₁⟩
  let b₂' : Set.range h := ⟨b₂, hb₂⟩
  have hmem' : ((a₁', a₂'), (b₁', b₂')) ∈ retractBridge B h := hmem
  have hnotc : ¬c.setoid.r (h a₁) (h a₂) := fun hc =>
    hnotd ((hB.matching _ _ _ _ hmem).mp hc)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact hpoly.bridge_mem hB href (hB.compatible
      (fun j => ((a j).1.val, (a j).2.val))
      (fun j => ((b j).1.val, (b j).2.val)) hab)
  · intro x₁ x₂ x₁' x₂' y₁ y₂ hx₁ hx₂ hxy
    exact hB.left_stable _ _ _ _ _ _ hx₁ hx₂ hxy
  · intro x₁ x₂ y₁ y₂ y₁' y₂' hy₁ hy₂ hxy
    exact hB.right_stable _ _ _ _ _ _ hy₁ hy₂ hxy
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b⟩ hc
      exact ⟨((a, b), (a, a)),
        hB.left_stable _ _ _ _ _ _ (c.setoid.refl a.val) hc (href a.val), rfl⟩
    · intro heq
      have hm : (a₁', a₂') ∈ Prod.fst '' retractBridge B h := ⟨_, hmem', rfl⟩
      exact hnotc ((Eq.to_iff (congrArg (fun R => (a₁', a₂') ∈ R) heq)).mpr hm)
  · apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b⟩ hd
      exact ⟨((a, a), (a, b)),
        hB.right_stable _ _ _ _ _ _ (d.setoid.refl a.val) hd (href a.val), rfl⟩
    · intro heq
      have hm : (b₁', b₂') ∈ Prod.snd '' retractBridge B h := ⟨_, hmem', rfl⟩
      exact hnotd ((Eq.to_iff (congrArg (fun R => (b₁', b₂') ∈ R) heq)).mpr hm)
  · intro x₁ x₂ y₁ y₂ hxy
    exact hB.matching _ _ _ _ hxy

@[simp]
theorem retractBridge_diagonal (B : Set ((D × D) × (D × D))) (h : D → D)
    (a b : Set.range h) :
    (a, b) ∈ bridgeDiagonal (retractBridge B h) ↔ (a.val, b.val) ∈ bridgeDiagonal B := Iff.rfl

end ImpDichotomy.CSP.Relations
