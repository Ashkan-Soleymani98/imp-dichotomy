import ImpDichotomy.CSP.PCImages
import ImpDichotomy.CSP.PCRestrictions

/-!
# Nonempty PC intersections in their actual restricted algebra

This is the PC/PC case of Zhuk Theorem 7.30, with the necessary nonempty
case explicit. The image of a PC subuniverse in a PC quotient is a
nonempty PC subuniverse of a simple algebra, hence full or a singleton.
In the full case the restricted quotient map is onto and its fibers are
PC classes. In the singleton case any nonempty requested fiber is the
whole restricted algebra. Finite intersections give the result.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D}

theorem pc_class_restrict_to_pc_of_nonempty
    (hw : IsSpecialWeakNearUnanimity w) {A : Set D} (hA : IsPCSubuniverse w A)
    (c : OperationCongruence w) (hc : IsPCCongruence c) (a : D)
    (hne : (A ∩ {d | c.setoid.r a d}).Nonempty) :
    IsPCSubuniverse (restrictedOperation (hA.closed hw.1.1)) {d : A | c.setoid.r a d.val} := by
  classical
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  obtain ⟨d₀, hd₀A, hd₀c⟩ := hne
  have hAne : A.Nonempty := ⟨d₀, hd₀A⟩
  have himage := hA.image_of_surjective_into_noObstructions c.quotientHom c.quotientHom_surjective
    hw hc.2.1 hc.2.2 hAne
  have himageNe : (c.quotientHom '' A).Nonempty := hAne.image _
  rcases himage.eq_univ_or_singleton_of_simple hc.1.isSimple himageNe with hfull | hsingleton
  · let g := c.quotientHom.comp (inclusionHom (hA.closed hw.1.1))
    have hsurj : Function.Surjective g := by
      intro q
      have hq : q ∈ c.quotientHom '' A := hfull.symm ▸ Set.mem_univ q
      obtain ⟨d, hdA, hdq⟩ := hq
      exact ⟨⟨d, hdA⟩, hdq⟩
    have hfiber := hom_fiber_isPCSubuniverse g hsurj
      (restrictedOperation_isSpecialWeakNearUnanimity (hA.closed hw.1.1) hw)
      hc.1 hc.2.1 hc.2.2 (Quotient.mk c.setoid a)
    have heq : {d : A | g d = Quotient.mk c.setoid a} = {d : A | c.setoid.r a d.val} := by
      ext d
      change Quotient.mk c.setoid d.val = Quotient.mk c.setoid a ↔ c.setoid.r a d.val
      exact ⟨fun h => c.setoid.symm (Quotient.exact h), fun h => Quotient.sound (c.setoid.symm h)⟩
    rw [← heq]
    exact hfiber
  · obtain ⟨q₀, hq₀⟩ := hsingleton
    have hd₀Image : c.quotientHom d₀ ∈ c.quotientHom '' A := ⟨d₀, hd₀A, rfl⟩
    have hd₀q : c.quotientHom d₀ = q₀ := Set.mem_singleton_iff.mp (hq₀ ▸ hd₀Image)
    have haq : Quotient.mk c.setoid a = q₀ := (Quotient.sound hd₀c).trans hd₀q
    have hsetFull : {d : A | c.setoid.r a d.val} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro d
      have hdImage : c.quotientHom d.val ∈ c.quotientHom '' A := ⟨d.val, d.property, rfl⟩
      have hdq : c.quotientHom d.val = q₀ := Set.mem_singleton_iff.mp (hq₀ ▸ hdImage)
      exact c.setoid.symm (Quotient.exact (hdq.trans haq.symm))
    rw [hsetFull]
    exact .univ

theorem IsPCSubuniverse.restrict_to_pc_of_nonempty
    (hw : IsSpecialWeakNearUnanimity w) {A C : Set D}
    (hA : IsPCSubuniverse w A) (hC : IsPCSubuniverse w C) (hne : (A ∩ C).Nonempty) :
    IsPCSubuniverse (restrictedOperation (hA.closed hw.1.1)) {d : A | d.val ∈ C} := by
  obtain ⟨d₀, hd₀A, hd₀C⟩ := hne
  obtain ⟨n, c, a, hc, hmem⟩ := hC.exists_congruence_presentation
  have hclasses (i : Fin n) : IsPCSubuniverse (restrictedOperation (hA.closed hw.1.1))
      {d : A | (c i).setoid.r (a i) d.val} :=
    pc_class_restrict_to_pc_of_nonempty hw hA (c i) (hc i) (a i)
      ⟨d₀, hd₀A, (hmem d₀).mp hd₀C i⟩
  have heq : {d : A | d.val ∈ C} = {d : A | ∀ i, (c i).setoid.r (a i) d.val} := by
    ext d
    exact hmem d.val
  rw [heq]
  exact IsPCSubuniverse.finite_intersection _ hclasses

theorem IsPCSubuniverse.restrict_to_pc_or_empty
    (hw : IsSpecialWeakNearUnanimity w) {A C : Set D}
    (hA : IsPCSubuniverse w A) (hC : IsPCSubuniverse w C) :
    {d : A | d.val ∈ C} = ∅ ∨
      IsPCSubuniverse (restrictedOperation (hA.closed hw.1.1)) {d : A | d.val ∈ C} := by
  classical
  by_cases hne : (A ∩ C).Nonempty
  · exact Or.inr (hA.restrict_to_pc_of_nonempty hw hC hne)
  · left
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨d, hd⟩
    exact hne ⟨d.val, d.property, hd⟩

end ImpDichotomy.CSP.AlgebraicReductions
