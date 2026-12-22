import ImpDichotomy.CSP.StructuralChainRestrictions
import ImpDichotomy.CSP.StructuralChainProjections

/-! # Actual saturated images of entire structural chains -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} [Fintype D] [Fintype E] {r n : ℕ}
    {w : (Fin r → D) → D} {u : (Fin r → E) → E}

def StructuralChain.image
    (S : StructuralChain w n) (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (f : OperationHom w u) (hf : Function.Surjective f)
    (hne : (S.stages (Fin.last n)).Nonempty)
    (hsat : ∀ i, ∀ a ∈ S.stages i, ∀ b, f a = f b → b ∈ S.stages i) :
    StructuralChain u n where
  stages i := f '' S.stages i
  closed i := f.image_isSubuniverse (S.closed i)
  initial := by rw [S.initial, Set.image_univ_of_surjective hf]
  kinds := S.kinds
  subset i := Set.image_mono (S.subset i)
  step i := by
    letI : Fintype (S.stages i.castSucc) := Fintype.ofFinite _
    letI : Fintype (f '' S.stages i.castSucc) := Fintype.ofFinite _
    let g : OperationHom (restrictedOperation (S.closed i.castSucc))
        (restrictedOperation (f.image_isSubuniverse (S.closed i.castSucc))) := {
      toFun := fun d => ⟨f d.val, d.val, d.property, rfl⟩
      map_operation := fun _ => Subtype.ext (f.map_operation _)
    }
    have hg : Function.Surjective g := by
      intro e
      obtain ⟨d, hd, hde⟩ := e.property
      exact ⟨⟨d, hd⟩, Subtype.ext hde⟩
    let C := {d : S.stages i.castSucc | d.val ∈ S.stages i.succ}
    have hCne : C.Nonempty := by
      obtain ⟨d, hd⟩ := hne
      have hd' : d ∈ S.stages i.succ := S.antitone (Fin.le_last _) hd
      exact ⟨⟨d, S.subset i hd'⟩, hd'⟩
    have hC := (S.step i).image_of_saturated_surjective g hg
      (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr hCne
      (fun a ha b hab => hsat i.succ a.val ha b.val (congrArg Subtype.val hab))
    have heq : g '' C = {e : f '' S.stages i.castSucc | e.val ∈ f '' S.stages i.succ} := by
      ext e
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a.val, ha, rfl⟩
      · rintro ⟨a, ha, hae⟩
        obtain ⟨b, hb, hbe⟩ := e.property
        exact ⟨⟨b, hb⟩, hsat i.succ a ha b (hae.trans hbe.symm), Subtype.ext hbe⟩
    exact heq ▸ hC

end ImpDichotomy.CSP.AlgebraicReductions
