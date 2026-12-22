import ImpDichotomy.CSP.SaturatedPCImages
import ImpDichotomy.CSP.StructuralTransport

/-!
# Four-type descent of saturated subuniverses

This proves the actual onto-map form of Zhuk 7.26. The linear proof uses
the quotient by the concrete join with the actual linear kernel; it does
not assume an image preserves linear subuniverses without saturation.
Nonempty centers and PC sets retain their literal witness definitions.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} {r : ℕ}

theorem IsLinear.subuniverse_isLinearSubuniverse [Finite D]
    {w : (Fin r → D) → D} (hw : IsLinear w) (hr : 2 ≤ r)
    {B : Set D} (hB : IsSubuniverse w B) : IsLinearSubuniverse w B := by
  refine ⟨hB, ?_⟩
  intro a ha b hab
  have heq : a = b := linearKernel_le OperationCongruence.equality
    (hw.quotient OperationCongruence.equality hr) a b hab
  exact heq ▸ ha

theorem IsLinearSubuniverse.image_of_saturated_surjective [Finite D] [Finite E]
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}
    (f : OperationHom w u) (hf : Function.Surjective f) (hr : 2 ≤ r)
    {B : Set D} (hB : IsLinearSubuniverse w B) (hBne : B.Nonempty)
    (hsat : ∀ a ∈ B, ∀ b, f a = f b → b ∈ B) :
    IsLinearSubuniverse u (f '' B) := by
  classical
  letI : Nonempty D := ⟨hBne.choose⟩
  let c := linearKernel w
  let J := f.kernelCongruence.join c
  let g := J.quotientHom
  have hsaturate : ∀ a ∈ B, ∀ b, J.setoid.r a b → b ∈ B :=
    OperationCongruence.join_preserves_saturated hsat hB.2
  have hkerf : f.kernelCongruence ≤ g.kernelCongruence := by
    intro a b hab
    exact Quotient.sound (f.kernelCongruence.le_join_left c a b hab)
  have hkerc : c.quotientHom.kernelCongruence ≤ g.kernelCongruence := by
    intro a b hab
    exact Quotient.sound (f.kernelCongruence.le_join_right c a b (Quotient.exact hab))
  let q := c.quotientHom.factorOfKernel c.quotientHom_surjective g hkerc
  have hq : Function.Surjective q := c.quotientHom.factorOfKernel_surjective
    c.quotientHom_surjective g hkerc J.quotientHom_surjective
  have hlin : IsLinear J.quotientOperation :=
    (linearKernel_quotient_isLinear (w := w) hr).homomorphic_image q hq hr
  have himage : IsLinearSubuniverse J.quotientOperation (g '' B) :=
    IsLinear.subuniverse_isLinearSubuniverse hlin hr (g.image_isSubuniverse hB.1)
  let e := f.factorOfKernel hf g hkerf
  have heq : f '' B = e ⁻¹' (g '' B) := by
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, (f.factorOfKernel_apply hf g hkerf a).symm⟩
    · rintro ⟨a, ha, hab⟩
      obtain ⟨d, hd⟩ := hf b
      have heqd : g a = g d := hab.trans (hd ▸ f.factorOfKernel_apply hf g hkerf d)
      exact ⟨d, hsaturate a ha d (Quotient.exact heqd), hd⟩
  rw [heq]
  exact himage.preimage e hr

theorem HasStructuralType.image_of_saturated_surjective [Fintype D] [Fintype E]
    {kind : ReductionKind} {w : (Fin r → D) → D} {u : (Fin r → E) → E}
    (f : OperationHom w u) (hf : Function.Surjective f)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {B : Set D} (hB : HasStructuralType kind w B) (hBne : B.Nonempty)
    (hsat : ∀ a ∈ B, ∀ b, f a = f b → b ∈ B) :
    HasStructuralType kind u (f '' B) := by
  cases kind with
  | absorbing =>
      have h := hB.image f
      rw [Set.image_univ_of_surjective hf] at h
      exact h
  | central => exact hB.image_of_nonempty f hf hBne
  | pc => exact IsPCSubuniverse.image_of_saturated_surjective f hf hw hB hBne hsat
  | linear => exact IsLinearSubuniverse.image_of_saturated_surjective f hf hr hB hBne hsat

end ImpDichotomy.CSP.AlgebraicReductions
