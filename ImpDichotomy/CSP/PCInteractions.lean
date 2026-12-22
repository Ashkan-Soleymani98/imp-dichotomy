import ImpDichotomy.CSP.PCFiberPresentations

/-!
# A PC subuniverse meets nonempty absorbers and centers

These are cases 4 and 5 of Zhuk Lemma 7.29. The nonempty PC subuniverse
is an actual fiber of the proved finite obstruction-free image algebra.
The image of a nonempty binary absorber or center is therefore full;
one of its actual preimages lies in the required PC fiber.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D}

theorem IsPCSubuniverse.inter_binary_nonempty
    {C B : Set D} (hC : IsPCSubuniverse w C) (hCne : C.Nonempty)
    (hw : IsSpecialWeakNearUnanimity w) (hB : BinaryAbsorbs w Set.univ B) (hBne : B.Nonempty) :
    (C ∩ B).Nonempty := by
  obtain ⟨witness⟩ := hC.exists_obstructionFree_fiber hw hCne
  have himage := hB.image witness.hom
  rw [Set.image_univ_of_surjective witness.surjective] at himage
  have hfull : witness.hom '' B = Set.univ := witness.no_binary _ (hBne.image _) himage
  have hvalue : witness.value ∈ witness.hom '' B := hfull.symm ▸ Set.mem_univ witness.value
  obtain ⟨b, hb, hvalue⟩ := hvalue
  exact ⟨b, (witness.mem_iff b).mpr hvalue, hb⟩

theorem IsPCSubuniverse.inter_center_nonempty
    {C B : Set D} (hC : IsPCSubuniverse w C) (hCne : C.Nonempty)
    (hw : IsSpecialWeakNearUnanimity w) (hB : IsCenter w B) (hBne : B.Nonempty) :
    (C ∩ B).Nonempty := by
  obtain ⟨witness⟩ := hC.exists_obstructionFree_fiber hw hCne
  have himage := hB.image_of_nonempty witness.hom witness.surjective hBne
  have hfull : witness.hom '' B = Set.univ := witness.no_center _ (hBne.image _) himage
  have hvalue : witness.value ∈ witness.hom '' B := hfull.symm ▸ Set.mem_univ witness.value
  obtain ⟨b, hb, hvalue⟩ := hvalue
  exact ⟨b, (witness.mem_iff b).mpr hvalue, hb⟩

end ImpDichotomy.CSP.AlgebraicReductions
