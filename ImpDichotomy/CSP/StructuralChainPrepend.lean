import ImpDichotomy.Algebra.RelativeSubalgebras
import ImpDichotomy.CSP.StructuralChainTails

/-! # Prepending an actual structural restriction to a chain -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} [Fintype D] {r n : ℕ} {w : (Fin r → D) → D}

def StructuralChain.prepend
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind : ReductionKind} {A : Set D} (hA : HasStructuralType kind w A)
    (S : StructuralChain (restrictedOperation (hA.closed hw)) n) : StructuralChain w (n + 1) where
  stages := Fin.cases Set.univ (fun i => Subtype.val '' S.stages i)
  closed := Fin.cases (isSubuniverse_univ w) (fun i => relativeLift_closed (hA.closed hw) (S.closed i))
  initial := rfl
  kinds := Fin.cases kind S.kinds
  subset i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Set.subset_univ _
    · exact Set.image_mono (S.subset j)
  step i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have hlift : (Subtype.val '' S.stages 0 : Set D) = A := by
        rw [S.initial]
        ext d
        exact ⟨fun ⟨a, _, had⟩ => had ▸ a.property, fun hd => ⟨⟨d, hd⟩, trivial, rfl⟩⟩
      let f : OperationHom (restrictedOperation (isSubuniverse_univ w)) w :=
        ⟨Subtype.val, fun _ => rfl⟩
      have hf : Function.Surjective f := fun d => ⟨⟨d, trivial⟩, rfl⟩
      change HasStructuralType kind (restrictedOperation (isSubuniverse_univ w))
        {d : (Set.univ : Set D) | d.val ∈ Subtype.val '' S.stages 0}
      rw [hlift]
      exact hA.preimage_of_surjective f hf
        (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr
    · let g := relativeLiftHom (hA.closed hw) (S.closed j.castSucc)
      have hg := relativeLiftHom_surjective (hA.closed hw) (S.closed j.castSucc)
      have hpre := (S.step j).preimage_of_surjective g hg
        (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr
      have heq : g ⁻¹' {a : S.stages j.castSucc | a.val ∈ S.stages j.succ} =
          {d : (Subtype.val '' S.stages j.castSucc : Set D) |
            d.val ∈ (Subtype.val '' S.stages j.succ : Set D)} := by
        ext d
        exact (mem_relativeLift (S.stages j.succ) (g d).val).symm
      exact heq ▸ hpre

end ImpDichotomy.CSP.AlgebraicReductions
