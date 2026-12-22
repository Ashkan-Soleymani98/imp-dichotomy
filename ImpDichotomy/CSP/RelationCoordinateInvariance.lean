import ImpDichotomy.CSP.KeyCoordinateImages

/-! # Literal coordinate equivalences preserve relation properties

Both directions of parallelogram transport and actual no-dummy witnesses
are proved for arbitrary dependent coordinate carriers. These let native
argument positions and their physical scoped coordinates be compared
without replacing one typed relation by an unrestricted raw table.
-/

namespace ImpDichotomy.CSP.Relations

variable {I J : Type} {A : I → Type} {B : J → Type}

theorem piCongr_splice_image (e : I≃J) (φ : ∀ i, A i≃B (e i))
    (S : Set I) [DecidablePred (fun i => i∈S)] (a b : ∀ i, A i)
    [DecidablePred (fun j => j∈e.symm ⁻¹' S)] :
    e.piCongr φ (splice S a b)=splice (e.symm ⁻¹' S) (e.piCongr φ a) (e.piCongr φ b) := by
  funext j
  obtain ⟨i,rfl⟩ := e.surjective j
  simp only [Equiv.piCongr_apply_apply,splice,Set.mem_preimage,e.symm_apply_apply]
  split_ifs <;> rfl

theorem HasParallelogramProperty.of_image_piCongr
    (e : I≃J) (φ : ∀ i, A i≃B (e i)) {R : Set (∀ i, A i)}
    (hR : HasParallelogramProperty ((e.piCongr φ) '' R)) : HasParallelogramProperty R := by
  classical
  let F := e.piCongr φ
  intro S _ a b hab hba hb
  have hab' : splice (e.symm ⁻¹' S) (F a) (F b)∈F '' R := by
    rw [← piCongr_splice_image e φ S a b]
    exact ⟨_,hab,rfl⟩
  have hba' : splice (e.symm ⁻¹' S) (F b) (F a)∈F '' R := by
    rw [← piCongr_splice_image e φ S b a]
    exact ⟨_,hba,rfl⟩
  obtain ⟨c,hc,hca⟩ := hR (e.symm ⁻¹' S) (F a) (F b) hab' hba' ⟨b,hb,rfl⟩
  exact F.injective hca ▸ hc

theorem piCongr_update [DecidableEq I] [DecidableEq J]
    (e : I≃J) (φ : ∀ i, A i≃B (e i)) (a : ∀ i, A i) (i : I) (b : A i) :
    e.piCongr φ (Function.update a i b)=Function.update (e.piCongr φ a) (e i) (φ i b) := by
  funext j
  obtain ⟨q,rfl⟩ := e.surjective j
  by_cases hqi : q=i
  · subst q
    simp only [Equiv.piCongr_apply_apply,Function.update_self]
  · have hne : e q≠e i := fun h => hqi (e.injective h)
    simp only [Equiv.piCongr_apply_apply,Function.update_of_ne hqi,Function.update_of_ne hne]

theorem NoDummy.image_piCongr [DecidableEq I] [DecidableEq J]
    (e : I≃J) (φ : ∀ i, A i≃B (e i)) {R : Set (∀ i, A i)} (hR : NoDummy R) :
    NoDummy ((e.piCongr φ) '' R) := by
  classical
  let F := e.piCongr φ
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  obtain ⟨a,ha,b,hab⟩ := hR i
  refine ⟨F a,?_,φ i b,?_⟩
  · rintro ⟨c,hc,hca⟩
    exact ha (F.injective hca ▸ hc)
  · rw [← piCongr_update e φ a i b]
    exact ⟨_,hab,rfl⟩

end ImpDichotomy.CSP.Relations
