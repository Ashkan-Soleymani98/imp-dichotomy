import ImpDichotomy.CSP.LinearTransport

/-!
# Actual quotient presentations and minimal linear subuniverses

Kernel saturation is exactly inverse image from the actual linear quotient.
For an idempotent finite algebra, every minimal nonempty linear subuniverse
is one actual class of that same kernel, with an actual representative.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} {r : ℕ} {w : (Fin r → D) → D}

theorem IsLinearSubuniverse.mem_iff_quotient_image {B : Set D}
    (hB : IsLinearSubuniverse w B) (a : D) :
    a ∈ B ↔ (linearKernel w).quotientHom a ∈ (linearKernel w).quotientHom '' B := by
  constructor
  · exact fun ha => ⟨a, ha, rfl⟩
  · rintro ⟨b, hb, hba⟩
    exact hB.2 b hb a (Quotient.exact hba)

theorem IsLinearSubuniverse.exists_quotient_presentation [Finite D] [Nonempty D]
    {B : Set D} (hB : IsLinearSubuniverse w B) (hr : 2 ≤ r) :
    ∃ C : Set (Quotient (linearKernel w).setoid),
      IsLinear (linearKernel w).quotientOperation ∧
      IsSubuniverse (linearKernel w).quotientOperation C ∧
      B = (linearKernel w).quotientHom ⁻¹' C := by
  refine ⟨(linearKernel w).quotientHom '' B, linearKernel_quotient_isLinear hr,
    (linearKernel w).quotientHom.image_isSubuniverse hB.1, ?_⟩
  ext a
  exact hB.mem_iff_quotient_image a

theorem minimal_nonempty_linear_is_kernel_class [Finite D]
    (hid : IsIdempotent w) (hr : 2 ≤ r) {B : Set D}
    (hB : IsMinimalNonemptySubuniverseOf (IsLinearSubuniverse w) B) :
    ∃ a ∈ B, B = {b | (linearKernel w).setoid.r a b} := by
  obtain ⟨a, ha⟩ := hB.1
  letI : Nonempty D := ⟨a⟩
  let c := linearKernel w
  let C := {b | c.setoid.r a b}
  have hCne : C.Nonempty := ⟨a, c.setoid.refl a⟩
  have hCsubset : C ⊆ B := fun b hb => hB.2.1.2 a ha b hb
  have hClin : IsLinearSubuniverse w C :=
    linear_class_isLinearSubuniverse hid c (linearKernel_quotient_isLinear hr) a
  exact ⟨a, ha, (hB.2.2 C hCne hCsubset hClin).symm⟩

end ImpDichotomy.CSP.AlgebraicReductions
