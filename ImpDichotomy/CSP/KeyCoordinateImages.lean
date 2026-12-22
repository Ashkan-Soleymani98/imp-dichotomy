import ImpDichotomy.CSP.KeyCoordinateTransport
import ImpDichotomy.CSP.ParallelogramExtension

/-! # Key tuples in the image of explicit coordinate equivalences -/

namespace ImpDichotomy.CSP.Relations

variable {I J : Type} {A : I → Type} {B : J → Type}

theorem IsKeyTuple.image_piCongr (e : I ≃ J) (φ : ∀ i, A i ≃ B (e i))
    {R : Set (∀ i, A i)} {a : ∀ i, A i} (hkey : IsKeyTuple R a) :
    IsKeyTuple ((e.piCongr φ) '' R) (e.piCongr φ a) := by
  let F := e.piCongr φ
  have hnot : F a ∉ F '' R := by
    rintro ⟨b, hb, hba⟩
    exact hkey.1 (F.injective hba ▸ hb)
  refine ⟨hnot, ?_⟩
  intro b hb
  have hb' : F.symm b ∉ R := by
    intro h
    exact hb ⟨F.symm b, h, F.apply_symm_apply b⟩
  obtain ⟨f, hf, hfa⟩ := hkey.2 (F.symm b) hb'
  let g : UnaryVector B := e.piCongr (fun i => Equiv.arrowCongr (φ i) (φ i)) f
  have hintertwine (x : ∀ i, A i) : applyVector g (F x) = F (applyVector f x) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (e.piCongr (Z := fun j => B j → B j) (fun i => Equiv.arrowCongr (φ i) (φ i)) f) (e i)
      ((e.piCongr φ x) (e i)) = (e.piCongr φ (applyVector f x)) (e i)
    rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]
    change φ i (f i ((φ i).symm (φ i (x i)))) = φ i (f i (x i))
    rw [Equiv.symm_apply_apply]
  refine ⟨g, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    rw [hintertwine]
    exact ⟨applyVector f x, hf x hx, rfl⟩
  · have h := hintertwine (F.symm b)
    rw [F.apply_symm_apply, hfa] at h
    exact h

theorem HasParallelogramProperty.image_piCongr (e : I ≃ J) (φ : ∀ i, A i ≃ B (e i))
    {R : Set (∀ i, A i)} (hR : HasParallelogramProperty R) :
    HasParallelogramProperty ((e.piCongr φ) '' R) := by
  classical
  let F := e.piCongr φ
  have hmem (z : ∀ j, B j) : z ∈ F '' R ↔ F.symm z ∈ R := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [F.symm_apply_apply] using hx
    · intro hz
      exact ⟨F.symm z, hz, F.apply_symm_apply z⟩
  have hsplice (S : Set J) [DecidablePred (fun j => j ∈ S)] (x y : ∀ i, A i) :
      F (splice (e ⁻¹' S) x y) = splice S (F x) (F y) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (e.piCongr φ (splice (e ⁻¹' S) x y)) (e i) =
      splice S (e.piCongr φ x) (e.piCongr φ y) (e i)
    simp only [Equiv.piCongr_apply_apply, splice, Set.mem_preimage]
    split_ifs <;> rfl
  intro S _ a b hab hba hb
  apply (hmem a).mpr
  apply hR (e ⁻¹' S) (F.symm a) (F.symm b)
  · have h := (hmem (splice S a b)).mp hab
    have heq := hsplice S (F.symm a) (F.symm b)
    rw [F.apply_symm_apply, F.apply_symm_apply] at heq
    rw [← heq, F.symm_apply_apply] at h
    exact h
  · have h := (hmem (splice S b a)).mp hba
    have heq := hsplice S (F.symm b) (F.symm a)
    rw [F.apply_symm_apply, F.apply_symm_apply] at heq
    rw [← heq, F.symm_apply_apply] at h
    exact h
  · exact (hmem b).mp hb

end ImpDichotomy.CSP.Relations
