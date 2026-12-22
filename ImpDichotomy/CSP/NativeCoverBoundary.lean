import ImpDichotomy.CSP.NativeCopiedCoverDomains
import ImpDichotomy.CSP.LinearKeyInstanceBridges
import ImpDichotomy.CSP.KeyCoordinateImages

/-!
# Exact reduced boundary coordinates of a native copied cover

A key presentation uses values in the new finite domains. The native
bridge theorems use those same values as subtypes of the old domain
carriers and index coordinates by the actual image of the free names.
The equivalence below makes both changes explicit and proves equality
of the actual projected solution relations.
-/

namespace ImpDichotomy.CSP.OrbitCover.Presentation

open Algebra Relations Heterogeneous

variable {D X I : Type} {Γ : Language D} {P : Instance Γ X} {boundary : I → X}

def nestedDomainEquiv (U V : Finset D) (hVU : V ⊆ U) :
    (V : Set D) ≃ {a : (U : Set D) | a.val ∈ V} where
  toFun a := ⟨⟨a.val, hVU a.property⟩, a.property⟩
  invFun a := ⟨a.val.val, a.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

namespace FreeCoordinates

variable {C : Presentation P boundary}

noncomputable def nestedValuesEquiv (E : FreeCoordinates C) (A B : Domains X D)
    (hBA : ∀ x, B x ⊆ A x) :
    (∀ i, (B (boundary i) : Set D)) ≃
      (∀ z : E.image, {a : (A (C.parent z.val) : Set D) | a.val ∈ B (C.parent z.val)}) :=
  E.indices.piCongr (fun i => (E.fiberEquiv B i).trans
    (nestedDomainEquiv _ _ (hBA (C.parent (E.indices i).val))))

@[simp] theorem nestedValuesEquiv_val (E : FreeCoordinates C) (A B : Domains X D)
    (hBA : ∀ x, B x ⊆ A x) (a : ∀ i, (B (boundary i) : Set D)) (i : I) :
    (E.nestedValuesEquiv A B hBA a (E.indices i)).val.val = (a i).val := by
  rw [nestedValuesEquiv, Equiv.piCongr_apply_apply]
  rfl

theorem relation_eq_nativeBoundary (E : FreeCoordinates C) (A B : Domains X D)
    (hBA : ∀ x, B x ⊆ A x) :
    C.relation B = (E.nestedValuesEquiv A B hBA) ⁻¹'
      (LinearTags.reducedBoundary (C.domainSystem A)
        (fun z => {a : (A (C.parent z) : Set D) | a.val ∈ B (C.parent z)}) E.image) := by
  ext a
  constructor
  · rintro ⟨ψ, hψ, hψB, hfree⟩
    let φ : ∀ y, (A (C.parent y) : Set D) := fun y => ⟨ψ y, hBA _ (hψB y)⟩
    change ∃ s, (s ∈ (C.domainSystem A).Solutions ∧ ∀ y, (s y).val ∈ B (C.parent y)) ∧
      restrictTuple E.image s = domainValues (E.nestedValuesEquiv A B hBA a)
    refine ⟨φ, ⟨(C.domainSystem_solution_iff A φ).mpr hψ, hψB⟩, ?_⟩
    funext z
    obtain ⟨i, rfl⟩ := E.indices.surjective z
    apply Subtype.ext
    change ψ (E.indices i).val = (E.nestedValuesEquiv A B hBA a (E.indices i)).val.val
    rw [E.nestedValuesEquiv_val, E.value_eq]
    exact hfree i
  · change (∃ s, (s ∈ (C.domainSystem A).Solutions ∧ ∀ y, (s y).val ∈ B (C.parent y)) ∧
      restrictTuple E.image s = domainValues (E.nestedValuesEquiv A B hBA a)) → _
    rintro ⟨φ, ⟨hφ, hφB⟩, hfree⟩
    refine ⟨fun y => (φ y).val, (C.domainSystem_solution_iff A φ).mp hφ, hφB, ?_⟩
    intro i
    have h := congrArg Subtype.val (congrFun hfree (E.indices i))
    change (φ (E.indices i).val).val = (E.nestedValuesEquiv A B hBA a (E.indices i)).val.val at h
    rw [E.nestedValuesEquiv_val, E.value_eq] at h
    exact h

theorem nativeBoundary_eq_image (E : FreeCoordinates C) (A B : Domains X D)
    (hBA : ∀ x, B x ⊆ A x) :
    LinearTags.reducedBoundary (C.domainSystem A)
      (fun z => {a : (A (C.parent z) : Set D) | a.val ∈ B (C.parent z)}) E.image =
      (E.nestedValuesEquiv A B hBA) '' C.relation B := by
  rw [E.relation_eq_nativeBoundary A B hBA]
  exact (Set.image_preimage_eq _ (E.nestedValuesEquiv A B hBA).surjective).symm

set_option maxHeartbeats 800000 in
theorem keyTuple_nativeBoundary (E : FreeCoordinates C) (A B : Domains X D)
    (hBA : ∀ x, B x ⊆ A x) {a : ∀ i, (B (boundary i) : Set D)}
    (hkey : IsKeyTuple (C.relation B) a) :
    IsKeyTuple (LinearTags.reducedBoundary (C.domainSystem A)
      (fun z => {a : (A (C.parent z) : Set D) | a.val ∈ B (C.parent z)}) E.image)
      (E.nestedValuesEquiv A B hBA a) := by
  rw [E.nativeBoundary_eq_image A B hBA]
  exact hkey.image_piCongr (B := fun z : E.image =>
    {a : (A (C.parent z.val) : Set D) | a.val ∈ B (C.parent z.val)}) E.indices
    (fun i => (E.fiberEquiv B i).trans
    (nestedDomainEquiv _ _ (hBA (C.parent (E.indices i).val))))

set_option maxHeartbeats 800000 in
theorem parallelogram_nativeBoundary (E : FreeCoordinates C) (A B : Domains X D)
    (hBA : ∀ x, B x ⊆ A x) (hrect : HasParallelogramProperty (C.relation B)) :
    HasParallelogramProperty (LinearTags.reducedBoundary (C.domainSystem A)
      (fun z => {a : (A (C.parent z) : Set D) | a.val ∈ B (C.parent z)}) E.image) := by
  rw [E.nativeBoundary_eq_image A B hBA]
  exact hrect.image_piCongr (B := fun z : E.image =>
    {a : (A (C.parent z.val) : Set D) | a.val ∈ B (C.parent z.val)}) E.indices
    (fun i => (E.fiberEquiv B i).trans
    (nestedDomainEquiv _ _ (hBA (C.parent (E.indices i).val))))

end FreeCoordinates
end ImpDichotomy.CSP.OrbitCover.Presentation
