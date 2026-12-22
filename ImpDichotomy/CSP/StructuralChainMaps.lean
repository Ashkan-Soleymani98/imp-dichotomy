import ImpDichotomy.CSP.StructuralChainGrid

/-! # Actual inverse-image chains and one-step chains -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E : Type} {r n : ℕ} {w : (Fin r → D) → D} {u : (Fin r → E) → E}

def StructuralChain.preimage [Fintype D] [Fintype E]
    (S : StructuralChain u n) (f : OperationHom w u) (hf : Function.Surjective f)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) : StructuralChain w n where
  stages i := f ⁻¹' S.stages i
  closed i := by
    intro args hargs
    change f (w args) ∈ S.stages i
    rw [f.map_operation]
    exact S.closed i _ hargs
  initial := by rw [S.initial]; rfl
  kinds := S.kinds
  subset i := fun _ hd => S.subset i hd
  step i := by
    let hpre : IsSubuniverse w (f ⁻¹' S.stages i.castSucc) := by
      intro args hargs
      change f (w args) ∈ S.stages i.castSucc
      rw [f.map_operation]
      exact S.closed i.castSucc _ hargs
    let g : OperationHom (restrictedOperation hpre) (restrictedOperation (S.closed i.castSucc)) := {
      toFun := fun d => ⟨f d.val, d.property⟩
      map_operation := fun _ => Subtype.ext (f.map_operation _)
    }
    have hg : Function.Surjective g := by
      intro b
      obtain ⟨a, ha⟩ := hf b.val
      exact ⟨⟨a, by change f a ∈ S.stages i.castSucc; rw [ha]; exact b.property⟩,
        Subtype.ext ha⟩
    exact (S.step i).preimage_of_surjective g hg
      (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr

def StructuralChain.single [Fintype D]
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind : ReductionKind} {A : Set D} (hA : HasStructuralType kind w A) :
    StructuralChain w 1 where
  stages := Fin.cases Set.univ (fun _ => A)
  closed := Fin.cases (isSubuniverse_univ w) (fun _ => hA.closed hw)
  initial := rfl
  kinds := fun _ => kind
  subset i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Set.subset_univ _
  step i := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    let f : OperationHom (restrictedOperation (isSubuniverse_univ w)) w :=
      ⟨Subtype.val, fun _ => rfl⟩
    have hf : Function.Surjective f := fun d => ⟨⟨d, Set.mem_univ _⟩, rfl⟩
    exact hA.preimage_of_surjective f hf
      (restrictedOperation_isSpecialWeakNearUnanimity _ hw) hr

end ImpDichotomy.CSP.AlgebraicReductions
