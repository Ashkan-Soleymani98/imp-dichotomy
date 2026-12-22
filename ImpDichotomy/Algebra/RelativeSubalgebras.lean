import ImpDichotomy.Algebra.WNUTransport
import ImpDichotomy.Algebra.HomomorphismKernels

/-! # Explicitly flattening nested subalgebra carriers -/

namespace ImpDichotomy.Algebra

variable {D : Type} {r : ℕ} {w : (Fin r → D) → D} {A : Set D}

@[simp] theorem mem_relativeLift (C : Set A) (a : A) :
    a.val ∈ (Subtype.val '' C : Set D) ↔ a ∈ C := by
  constructor
  · rintro ⟨b, hb, hba⟩
    exact (Subtype.ext hba) ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem relativeLift_closed (hA : IsSubuniverse w A) {C : Set A}
    (hC : IsSubuniverse (restrictedOperation hA) C) :
    IsSubuniverse w (Subtype.val '' C : Set D) :=
  (restrictedInclusionHom hA).image_isSubuniverse hC

def relativeLiftHom (hA : IsSubuniverse w A) {C : Set A}
    (hC : IsSubuniverse (restrictedOperation hA) C) :
    OperationHom (restrictedOperation (relativeLift_closed hA hC)) (restrictedOperation hC) where
  toFun d :=
    let ha : d.val ∈ A := by obtain ⟨a, _, had⟩ := d.property; exact had ▸ a.property
    ⟨⟨d.val, ha⟩, (mem_relativeLift C ⟨d.val, ha⟩).mp d.property⟩
  map_operation := fun _ => Subtype.ext (Subtype.ext rfl)

theorem relativeLiftHom_surjective (hA : IsSubuniverse w A) {C : Set A}
    (hC : IsSubuniverse (restrictedOperation hA) C) : Function.Surjective (relativeLiftHom hA hC) := by
  intro d
  exact ⟨⟨d.val.val, d.val, d.property, rfl⟩, Subtype.ext (Subtype.ext rfl)⟩

@[simp] theorem relativeLiftHom_val (hA : IsSubuniverse w A) {C : Set A}
    (hC : IsSubuniverse (restrictedOperation hA) C) (d : Subtype.val '' C) :
    (relativeLiftHom hA hC d).val.val = d.val := rfl

end ImpDichotomy.Algebra
