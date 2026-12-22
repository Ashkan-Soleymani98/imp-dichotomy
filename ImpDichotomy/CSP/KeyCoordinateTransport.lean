import ImpDichotomy.CSP.OrbitInclusionMaximality

/-! # Key tuples under actual coordinate and carrier equivalences -/

namespace ImpDichotomy.CSP.Relations

variable {I J : Type} {A : I → Type} {B : J → Type}

/-- Conjugate each actual coordinate map and reindex its coordinate. -/
theorem IsKeyTuple.preimage_piCongr (e : I ≃ J) (φ : ∀ i, A i ≃ B (e i))
    {R : Set (∀ j, B j)} {a : ∀ i, A i}
    (hkey : IsKeyTuple R (e.piCongr φ a)) :
    IsKeyTuple ((e.piCongr φ) ⁻¹' R) a := by
  refine ⟨hkey.1, ?_⟩
  intro b hb
  obtain ⟨f, hf, hfa⟩ := hkey.2 (e.piCongr φ b) hb
  let g : UnaryVector A := fun i x => (φ i).symm (f (e i) (φ i x))
  have hintertwine (x : ∀ i, A i) :
      e.piCongr φ (applyVector g x) = applyVector f (e.piCongr φ x) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [Equiv.piCongr_apply_apply]
    change φ i ((φ i).symm (f (e i) (φ i (x i)))) = f (e i) (e.piCongr φ x (e i))
    rw [Equiv.apply_symm_apply, Equiv.piCongr_apply_apply]
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    change e.piCongr φ (applyVector g x) ∈ R
    rw [hintertwine]
    exact hf _ hx
  · apply (e.piCongr φ).injective
    rw [hintertwine]
    exact hfa

end ImpDichotomy.CSP.Relations
