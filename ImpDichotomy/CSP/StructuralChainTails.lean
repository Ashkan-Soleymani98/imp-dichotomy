import ImpDichotomy.CSP.StructuralChainRestrictions

/-! # Removing the first step of an actual structural chain -/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D : Type} [Fintype D] {r n : ℕ} {w : (Fin r → D) → D}

def StructuralChain.tail (S : StructuralChain w (n + 1))
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r) :
    StructuralChain (restrictedOperation (S.closed 1)) n where
  stages i := {d : S.stages 1 | d.val ∈ S.stages i.succ}
  closed i := fun args hargs => S.closed i.succ (fun q => (args q).val) hargs
  initial := by ext d; exact ⟨fun _ => Set.mem_univ _, fun _ => d.property⟩
  kinds i := S.kinds i.succ
  subset i := fun _ hd => S.subset i.succ hd
  step i := by
    let H := {d : S.stages 1 | d.val ∈ S.stages i.castSucc.succ}
    let hH : IsSubuniverse (restrictedOperation (S.closed 1)) H :=
      fun args hargs => S.closed i.castSucc.succ (fun q => (args q).val) hargs
    let f : OperationHom (restrictedOperation hH)
        (restrictedOperation (S.closed i.succ.castSucc)) := {
      toFun := fun d => ⟨d.val.val, d.property⟩
      map_operation := fun _ => Subtype.ext rfl
    }
    have hf : Function.Surjective f := by
      intro d
      have hd₁ : d.val ∈ S.stages 1 :=
        S.antitone (show (1 : Fin (n + 2)) ≤ i.succ.castSucc from by change 1 ≤ i.val + 1; omega)
          d.property
      exact ⟨⟨⟨d.val, hd₁⟩, d.property⟩, Subtype.ext rfl⟩
    exact (S.step i.succ).preimage_of_surjective f hf
      (restrictedOperation_isSpecialWeakNearUnanimity hH
        (restrictedOperation_isSpecialWeakNearUnanimity (S.closed 1) hw)) hr

end ImpDichotomy.CSP.AlgebraicReductions
