import ImpDichotomy.CSP.StructuralChainImages

/-!
# Entire projected chains after one structural restriction

This is the chain form of Zhuk 7.32. The new initial carrier is the
actual image of the restricting subalgebra. Each later stage is exactly
its intersection with the corresponding old stage. The source chain is
constructed by the checked grid theorem and descended through the actual
saturated coordinate map.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} [Fintype D] [Fintype E] {r n : ℕ}
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}

theorem exists_structural_projected_chain
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (f : OperationHom w u) (hf : Function.Surjective f)
    {kind : ReductionKind} {A : Set D} (hA : HasStructuralType kind w A)
    (S : StructuralChain u n) (hne : (A ∩ f ⁻¹' S.stages (Fin.last n)).Nonempty) :
    ∃ T : StructuralChain (restrictedOperation (f.image_isSubuniverse (hA.closed hw))) n,
      (∀ i, T.stages i = {a : f '' A | a.val ∈ S.stages i}) ∧
      (∀ i, T.kinds i = S.kinds i) := by
  classical
  let U := StructuralChain.single hw hr hA
  let V := S.preimage f hf hw hr
  let R := U.intersectionChain V hw hr (1 : Fin 2) hne
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype (f '' A) := Fintype.ofFinite _
  let g : OperationHom (restrictedOperation (hA.closed hw))
      (restrictedOperation (f.image_isSubuniverse (hA.closed hw))) := {
    toFun := fun a => ⟨f a.val, a.val, a.property, rfl⟩
    map_operation := fun _ => Subtype.ext (f.map_operation _)
  }
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨d, hd, hda⟩ := a.property
    exact ⟨⟨d, hd⟩, Subtype.ext hda⟩
  have hRne : (R.stages (Fin.last n)).Nonempty := by
    obtain ⟨d, hdA, hdS⟩ := hne
    exact ⟨⟨d, hdA⟩, hdS⟩
  have hsat : ∀ i, ∀ a ∈ R.stages i, ∀ b, g a = g b → b ∈ R.stages i := by
    intro i a ha b hab
    have heq : f a.val = f b.val := congrArg Subtype.val hab
    change f b.val ∈ S.stages i
    rw [← heq]
    exact ha
  let T := R.image (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr g hg hRne hsat
  refine ⟨T, ?_, fun _ => rfl⟩
  intro i
  ext a
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact hd
  · intro ha
    obtain ⟨d, hdA, hda⟩ := a.property
    refine ⟨⟨d, hdA⟩, ?_, Subtype.ext hda⟩
    change f d ∈ S.stages i
    rw [hda]
    exact ha

end ImpDichotomy.CSP.AlgebraicReductions
