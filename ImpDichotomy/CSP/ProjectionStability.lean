import ImpDichotomy.CSP.NativeCoordinateStability

/-! # Actual coordinate stability, support, and endpoint projections -/

namespace ImpDichotomy.CSP.Relations

variable {X : Type} {A : X → Type} [DecidableEq X]

theorem projectRelation_stableAt {R : Set (∀ x, A x)} (free : Finset X) (i : free)
    {σ : Set (A i.val × A i.val)} (hR : StableAt R i.val σ) :
    StableAt (projectRelation R free) i σ := by
  rintro a ⟨s, hs, hsa⟩ b hab
  have hsi : s i.val = a i := congrFun hsa i
  refine ⟨Function.update s i.val b, hR s hs b (hsi.symm ▸ hab), ?_⟩
  rw [restrictTuple_update, hsa]

omit [DecidableEq X] in
theorem projectRelation_subdirect {R : Set (∀ x, A x)} (hR : IsSubdirectRelation R)
    (free : Finset X) : IsSubdirectRelation (projectRelation R free) := by
  intro i a
  obtain ⟨s, hs, hsi⟩ := hR i.val a
  exact ⟨restrictTuple free s, ⟨s, hs, rfl⟩, hsi⟩

omit [DecidableEq X] in
theorem binaryProjection_projectRelation (R : Set (∀ x, A x)) (free : Finset X) (i j : free) :
    binaryProjection (projectRelation R free) i j = binaryProjection R i.val j.val := by
  ext p
  constructor
  · rintro ⟨a, ⟨s, hs, hsa⟩, hai, haj⟩
    exact ⟨s, hs, (congrFun hsa i).trans hai, (congrFun hsa j).trans haj⟩
  · rintro ⟨s, hs, hsi, hsj⟩
    exact ⟨restrictTuple free s, ⟨s, hs, rfl⟩, hsi, hsj⟩

end ImpDichotomy.CSP.Relations
