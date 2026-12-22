import ImpDichotomy.Algebra.CongruenceJoins
import ImpDichotomy.CSP.PCImages
import ImpDichotomy.CSP.PCRestrictions

/-!
# Saturated PC images through arbitrary onto homomorphisms

This is the PC case of Zhuk 7.26, with nonemptiness explicit. A nonempty
PC set is an actual fiber of a finite obstruction-free algebra. Join its
equality kernel with the supplied homomorphism kernel. Saturation holds
on the concrete join paths. The join quotient is an onto image of the
obstruction-free algebra, so the already proved PC image theorem applies
there. Its inverse image in the requested target is exactly the original
saturated image. No congruence lattice classification is assumed.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {r : ℕ}

theorem NoProperBinaryAbsorber.image_of_surjective
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}
    (hno : NoProperBinaryAbsorber w) (f : OperationHom w u) (hf : Function.Surjective f) :
    NoProperBinaryAbsorber u := by
  intro B hBne hB
  have hpre := hB.preimage f
  have hpne : (f ⁻¹' B).Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    obtain ⟨a, ha⟩ := hf b
    exact ⟨a, by change f a ∈ B; rw [ha]; exact hb⟩
  have hfull : f ⁻¹' B = Set.univ := hno _ hpne hpre
  apply Set.eq_univ_of_forall
  intro b
  obtain ⟨a, rfl⟩ := hf b
  have ha : a ∈ f ⁻¹' B := hfull.symm ▸ Set.mem_univ a
  exact ha

theorem NoProperCenter.image_of_surjective [Finite D] [Finite E]
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}
    (hno : NoProperCenter w) (hw : IsSpecialWeakNearUnanimity w)
    (f : OperationHom w u) (hf : Function.Surjective f) : NoProperCenter u := by
  intro B hBne hB
  have hpre := hB.preimage f hf hw
  have hpne : (f ⁻¹' B).Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    obtain ⟨a, ha⟩ := hf b
    exact ⟨a, by change f a ∈ B; rw [ha]; exact hb⟩
  have hfull : f ⁻¹' B = Set.univ := hno _ hpne hpre
  apply Set.eq_univ_of_forall
  intro b
  obtain ⟨a, rfl⟩ := hf b
  have ha : a ∈ f ⁻¹' B := hfull.symm ▸ Set.mem_univ a
  exact ha

theorem IsPCSubuniverse.image_of_saturated_surjective [Fintype D] [Fintype E]
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}
    (f : OperationHom w u) (hf : Function.Surjective f)
    (hw : IsSpecialWeakNearUnanimity w) {B : Set D}
    (hB : IsPCSubuniverse w B) (hBne : B.Nonempty)
    (hsat : ∀ a ∈ B, ∀ b, f a = f b → b ∈ B) :
    IsPCSubuniverse u (f '' B) := by
  classical
  obtain ⟨Q⟩ := hB.exists_obstructionFree_fiber hw hBne
  letI : Fintype Q.carrier := Q.finite
  let J := f.kernelCongruence.join Q.hom.kernelCongruence
  let g := J.quotientHom
  letI : Fintype (Quotient J.setoid) := Fintype.ofFinite _
  have hsaturate : ∀ a ∈ B, ∀ b, J.setoid.r a b → b ∈ B := by
    apply OperationCongruence.join_preserves_saturated hsat
    intro a ha b hab
    exact (Q.mem_iff b).mpr (hab.symm.trans ((Q.mem_iff a).mp ha))
  have hkerf : f.kernelCongruence ≤ g.kernelCongruence := by
    intro a b hab
    exact Quotient.sound (f.kernelCongruence.le_join_left Q.hom.kernelCongruence a b hab)
  have hkerQ : Q.hom.kernelCongruence ≤ g.kernelCongruence := by
    intro a b hab
    exact Quotient.sound (f.kernelCongruence.le_join_right Q.hom.kernelCongruence a b hab)
  let q := Q.hom.factorOfKernel Q.surjective g hkerQ
  have hq : Function.Surjective q := Q.hom.factorOfKernel_surjective Q.surjective g hkerQ
    J.quotientHom_surjective
  have hno : NoProperBinaryAbsorber J.quotientOperation :=
    Q.no_binary.image_of_surjective q hq
  have hQspecial := Q.hom.specialWnu_of_surjective Q.surjective hw
  have hnc : NoProperCenter J.quotientOperation :=
    Q.no_center.image_of_surjective hQspecial q hq
  have hPCimage : IsPCSubuniverse J.quotientOperation (g '' B) :=
    hB.image_of_surjective_into_noObstructions g J.quotientHom_surjective hw hno hnc hBne
  let e := f.factorOfKernel hf g hkerf
  have he : Function.Surjective e := f.factorOfKernel_surjective hf g hkerf
    J.quotientHom_surjective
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
  exact hPCimage.preimage_of_surjective e he (f.specialWnu_of_surjective hf hw)

end ImpDichotomy.CSP.AlgebraicReductions
