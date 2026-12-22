import ImpDichotomy.CSP.StructuralChainMaps
import ImpDichotomy.CSP.SaturatedStructuralImages

/-!
# Projecting a chain after one structural restriction

This is the onto-homomorphism form of Zhuk 7.32. The original relation
case uses its actual second-coordinate homomorphism and its actual first
coordinate restriction. The image fiber is saturated because membership
depends only on that second coordinate. Nonemptiness is checked before
descending its literal center or PC witness.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} [Fintype D] [Fintype E] {r n : ℕ}
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}

def chainProjectionDomain (f : OperationHom w u) (A : Set D)
    (S : StructuralChain u n) (i : Fin (n + 1)) : Set E :=
  f '' ((f ⁻¹' S.stages i) ∩ A)

theorem chainProjectionDomain_closed (f : OperationHom w u) (A : Set D)
    (hA : IsSubuniverse w A) (S : StructuralChain u n) (i : Fin (n + 1)) :
    IsSubuniverse u (chainProjectionDomain f A S i) := by
  apply f.image_isSubuniverse
  refine IsSubuniverse.inter ?_ hA
  intro args hargs
  change f (w args) ∈ S.stages i
  rw [f.map_operation]
  exact S.closed i _ hargs

theorem structural_chain_projected_step_of_nonempty
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (f : OperationHom w u) (hf : Function.Surjective f)
    {kind : ReductionKind} {A : Set D} (hA : HasStructuralType kind w A)
    (S : StructuralChain u n) (i : Fin n)
    (hne : ((f ⁻¹' S.stages i.succ) ∩ A).Nonempty) :
    HasStructuralType (S.kinds i)
      (restrictedOperation (chainProjectionDomain_closed f A (hA.closed hw) S i.castSucc))
      {e : chainProjectionDomain f A S i.castSucc | e.val ∈ S.stages i.succ} := by
  classical
  let T := S.preimage f hf hw hr
  let U := StructuralChain.single hw hr hA
  have hsource := structural_chain_step_restrict_of_nonempty hw hr T U i (1 : Fin 2) hne
  let P := (f ⁻¹' S.stages i.castSucc) ∩ A
  let hP : IsSubuniverse w P := (T.closed i.castSucc).inter (hA.closed hw)
  let C := {d : P | d.val ∈ f ⁻¹' S.stages i.succ}
  have hC : HasStructuralType (S.kinds i) (restrictedOperation hP) C := hsource
  have hCne : C.Nonempty := by
    obtain ⟨d, hdS, hdA⟩ := hne
    exact ⟨⟨d, S.subset i hdS, hdA⟩, hdS⟩
  let hproj := chainProjectionDomain_closed f A (hA.closed hw) S i.castSucc
  let g : OperationHom (restrictedOperation hP) (restrictedOperation hproj) := {
    toFun := fun d => ⟨f d.val, d.val, d.property, rfl⟩
    map_operation := fun _ => Subtype.ext (f.map_operation _)
  }
  have hg : Function.Surjective g := by
    intro e
    obtain ⟨d, hd, hde⟩ := e.property
    exact ⟨⟨d, hd⟩, Subtype.ext hde⟩
  have hsat : ∀ a ∈ C, ∀ b, g a = g b → b ∈ C := by
    intro a ha b hab
    have heq : f a.val = f b.val := congrArg Subtype.val hab
    change f b.val ∈ S.stages i.succ
    rw [← heq]
    exact ha
  have himage := hC.image_of_saturated_surjective g hg
    (restrictedOperation_isSpecialWeakNearUnanimity hP hw) hr hCne hsat
  have heq : g '' C =
      {e : chainProjectionDomain f A S i.castSucc | e.val ∈ S.stages i.succ} := by
    ext e
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact hd
    · intro he
      obtain ⟨d, hd, hde⟩ := e.property
      refine ⟨⟨d, hd⟩, ?_, Subtype.ext hde⟩
      change f d ∈ S.stages i.succ
      rw [hde]
      exact he
  exact heq ▸ himage

end ImpDichotomy.CSP.AlgebraicReductions
