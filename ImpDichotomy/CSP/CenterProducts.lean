import ImpDichotomy.CSP.CenterTransport
import ImpDichotomy.CSP.CenterFreeRelations

/-!
# Products of algebras without proper centers

This is the binary-product case of Zhuk Lemma 7.7. The first projection
of a nonempty center must be full. Every vertical fiber is then a
nonempty center in the second algebra, by the proved actual restriction
and image constructions, so every fiber is full as well.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {r : ℕ}

theorem NoProperCenter.product
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (hwD : IsSpecialWeakNearUnanimity wD)
    (hD : NoProperCenter wD) (hE : NoProperCenter wE) :
    NoProperCenter (productOperation wD wE) := by
  classical
  intro C hCne hC
  obtain ⟨p₀, hp₀⟩ := hCne
  have hfstSurj : Function.Surjective (productFstHom wD wE) :=
    fun a => ⟨(a, p₀.2), rfl⟩
  have hfstCenter := hC.image_of_nonempty (productFstHom wD wE) hfstSurj ⟨p₀, hp₀⟩
  have hfstFull : (productFstHom wD wE) '' C = Set.univ :=
    hD _ ⟨p₀.1, p₀, hp₀, rfl⟩ hfstCenter
  apply Set.eq_univ_of_forall
  rintro ⟨a, b⟩
  have ha : a ∈ (productFstHom wD wE) '' C := hfstFull.symm ▸ Set.mem_univ a
  obtain ⟨p, hpC, hpa⟩ := ha
  let V : Set (D × E) := {p | p.1 = a}
  have hV : IsSubuniverse (productOperation wD wE) V := by
    intro u hu
    change wD (fun i => (u i).1) = a
    have heq : (fun i => (u i).1) = fun _ => a := funext hu
    rw [heq, hwD.1.1 a]
  have hpV : p ∈ V := hpa
  have hVC : (V ∩ C).Nonempty := ⟨p, hpV, hpC⟩
  have hrestricted : IsCenter (restrictedOperation hV) {v : V | v.val ∈ C} :=
    hC.restrict_of_nonempty hV hVC
  let sndHom : OperationHom (restrictedOperation hV) wE :=
    ⟨fun v => v.val.2, fun _ => rfl⟩
  have hsurj : Function.Surjective sndHom := fun e => ⟨⟨(a, e), rfl⟩, rfl⟩
  have himage := hrestricted.image_of_nonempty sndHom hsurj ⟨⟨p, hpV⟩, hpC⟩
  have himageFull : sndHom '' {v : V | v.val ∈ C} = Set.univ :=
    hE _ ⟨p.2, ⟨p, hpV⟩, hpC, rfl⟩ himage
  have hb : b ∈ sndHom '' {v : V | v.val ∈ C} := himageFull.symm ▸ Set.mem_univ b
  obtain ⟨v, hvC, hvb⟩ := hb
  have heq : v.val = (a, b) := Prod.ext v.property hvb
  exact heq ▸ hvC

end ImpDichotomy.CSP.AlgebraicReductions
