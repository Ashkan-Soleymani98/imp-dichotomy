import ImpDichotomy.Algebra.AbsorptionImages

/-!
# Transport of minimal absorbers

Minimal absorbers pass through homomorphic images, and minimality relative
to an absorbing ambient subalgebra agrees with minimality in the original
algebra. These are the carrier changes used in Section 4 of Barto--Kozik.
-/

namespace ImpDichotomy.Algebra

variable {D E : Type} {k : ℕ}

theorem OperationHom.absorbs_preimage
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) {A B : Set E} (hB : Absorbs tE A B) :
    Absorbs tD (h ⁻¹' A) (h ⁻¹' B) := by
  obtain ⟨n, hn, term, hterm⟩ := hB.witness
  have hclosed (C : Set E) (hC : IsSubuniverse tE C) : IsSubuniverse tD (h ⁻¹' C) := by
    intro a ha
    change h (tD a) ∈ C
    rw [h.map_operation]
    exact hC _ ha
  refine ⟨fun a ha => hB.subset ha, hclosed A hB.ambient_closed,
    hclosed B hB.closed, n, hn, term, ?_⟩
  intro a ha j hj
  change h (term.eval tD a) ∈ B
  rw [h.map_term]
  exact hterm _ ha j hj

theorem OperationHom.minimalAbsorbing_image
    {tD : (Fin k → D) → D} {tE : (Fin k → E) → E}
    (h : OperationHom tD tE) {A B : Set D} (hB : IsMinimalAbsorbing tD A B) :
    IsMinimalAbsorbing tE (h '' A) (h '' B) := by
  classical
  refine ⟨hB.nonempty.image h, h.absorbs_image hB.absorbs, ?_⟩
  intro C hCne hC hCB
  let P : Set D := h ⁻¹' C
  have hBin : B ⊆ h ⁻¹' (h '' A) := by
    intro b hb
    exact ⟨b, hB.absorbs.subset hb, rfl⟩
  have hPabs : Absorbs tD A (P ∩ B) :=
    hB.absorbs.trans ((h.absorbs_preimage hC).restrict_ambient hBin hB.absorbs.closed)
  have hPne : (P ∩ B).Nonempty := by
    obtain ⟨c, hc⟩ := hCne
    obtain ⟨b, hb, hbc⟩ := hCB hc
    refine ⟨b, ?_, hb⟩
    change h b ∈ C
    exact hbc.symm ▸ hc
  have heq : P ∩ B = B := hB.minimal _ hPne hPabs Set.inter_subset_right
  apply Set.Subset.antisymm hCB
  rintro c ⟨b, hb, hbc⟩
  have hbP : b ∈ P ∩ B := heq.symm ▸ hb
  exact hbc ▸ hbP.1

theorem IsMinimalAbsorbing.trans
    {t : (Fin k → D) → D} {A B C : Set D}
    (hB : Absorbs t A B) (hC : IsMinimalAbsorbing t B C) :
    IsMinimalAbsorbing t A C := by
  refine ⟨hC.nonempty, hB.trans hC.absorbs, ?_⟩
  intro F hFne hF hFC
  have hFB : F ⊆ B := hFC.trans hC.absorbs.subset
  have hF' : Absorbs t B F := by
    have h := hF.restrict_ambient hB.subset hB.closed
    rwa [Set.inter_eq_left.mpr hFB] at h
  exact hC.minimal F hFne hF' hFC

theorem IsMinimalAbsorbing.restrict_ambient
    {t : (Fin k → D) → D} {A B C : Set D}
    (hB : Absorbs t A B) (hC : IsMinimalAbsorbing t A C) (hCB : C ⊆ B) :
    IsMinimalAbsorbing t B C := by
  have hCabs : Absorbs t B C := by
    have h := hC.absorbs.restrict_ambient hB.subset hB.closed
    rwa [Set.inter_eq_left.mpr hCB] at h
  refine ⟨hC.nonempty, hCabs, ?_⟩
  intro F hFne hF hFC
  exact hC.minimal F hFne (hB.trans hF) hFC

def inclusionHom {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B) :
    OperationHom (restrictedOperation hB) t := ⟨Subtype.val, fun _ => rfl⟩

theorem inclusionHom_image_univ {t : (Fin k → D) → D} {B : Set D}
    (hB : IsSubuniverse t B) : inclusionHom hB '' Set.univ = B := by
  ext b
  exact ⟨fun ⟨x, hx, hxb⟩ => hxb ▸ x.property,
    fun hb => ⟨⟨b, hb⟩, Set.mem_univ _, rfl⟩⟩

def subtypeSubset (B C : Set D) : Set B := {b | b.val ∈ C}

theorem Absorbs.subtype
    {t : (Fin k → D) → D} {B C : Set D} (hB : IsSubuniverse t B)
    (hC : Absorbs t B C) :
    Absorbs (restrictedOperation hB) Set.univ (subtypeSubset B C) := by
  have h := (inclusionHom hB).absorbs_preimage hC
  have heq : inclusionHom hB ⁻¹' B = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  rwa [heq] at h

theorem IsMinimalAbsorbing.subtype
    {t : (Fin k → D) → D} {B C : Set D} (hB : IsSubuniverse t B)
    (hC : IsMinimalAbsorbing t B C) :
    IsMinimalAbsorbing (restrictedOperation hB) Set.univ (subtypeSubset B C) := by
  classical
  refine ⟨?_, hC.absorbs.subtype hB, ?_⟩
  · obtain ⟨c, hc⟩ := hC.nonempty
    exact ⟨⟨c, hC.absorbs.subset hc⟩, hc⟩
  · intro F hFne hF hFC
    have himage : Subtype.val '' F = C := by
      apply hC.minimal _ (hFne.image Subtype.val) (hF.image_val hB)
      rintro c ⟨b, hb, hbc⟩
      exact hbc ▸ hFC hb
    apply Set.Subset.antisymm hFC
    intro c hc
    have hval : c.val ∈ Subtype.val '' F := himage.symm ▸ hc
    obtain ⟨f, hf, hfc⟩ := hval
    exact Subtype.ext hfc ▸ hf

theorem IsMinimalAbsorbing.image_val
    {t : (Fin k → D) → D} {B : Set D} (hB : IsSubuniverse t B)
    {C : Set B} (hC : IsMinimalAbsorbing (restrictedOperation hB) Set.univ C) :
    IsMinimalAbsorbing t B (Subtype.val '' C) := by
  have h := (inclusionHom hB).minimalAbsorbing_image hC
  rwa [inclusionHom_image_univ] at h

end ImpDichotomy.Algebra
