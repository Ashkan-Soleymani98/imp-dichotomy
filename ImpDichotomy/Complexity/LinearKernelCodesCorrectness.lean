import ImpDichotomy.Complexity.MachineLinearKernelCodes

/-! # Literal quotient equivalence and linearity of the fixed finite codes -/

namespace ImpDichotomy.Complexity.LinearKernelCodeMachine

open Algebra CSP.AlgebraicReductions

variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem exists_quotient_equiv (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D)) :
    ∃e : Quotient (linearKernel (restrictedOperation hS)).setoid ≃ quotientDomain w S,
      ∀a : ↥(S : Set D),(e (Quotient.mk _ a)).val=block w S a.val := by
  rw [quotientDomain_closed w S hS]
  refine ⟨(linearKernel (restrictedOperation hS)).quotientCodeEquiv (embedding S),?_⟩
  intro a
  rw [OperationCongruence.quotientCodeEquiv_mk,block_closed w S hS]
  rfl

theorem quotientDomain_card_le (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D)) :
    (quotientDomain w S).card≤S.card := by
  classical
  rw [quotientDomain_closed w S hS,OperationCongruence.classCodes]
  exact Finset.card_image_le.trans (by simp)

theorem exists_quotient_operation_equiv (w : (Fin m → D) → D) (S : Finset D) (hS : IsSubuniverse w (S : Set D)) :
    ∃e : Quotient (linearKernel (restrictedOperation hS)).setoid ≃ quotientDomain w S,
      (∀a : ↥(S : Set D),(e (Quotient.mk _ a)).val=block w S a.val) ∧
      ∀a : Fin m → Quotient (linearKernel (restrictedOperation hS)).setoid,
        (e ((linearKernel (restrictedOperation hS)).quotientOperation a)).val=
          operation w S (fun i => (e (a i)).val) := by
  classical
  obtain ⟨e,he⟩:=exists_quotient_equiv w S hS
  refine ⟨e,he,?_⟩
  intro a
  let c := linearKernel (restrictedOperation hS)
  let u : Fin m → ↥(S : Set D) := fun i => (a i).out
  have ha : (fun i => Quotient.mk c.setoid (u i))=a := funext (fun i => Quotient.out_eq (a i))
  rw [←ha,c.quotientOperation_mk,he]
  have hcodes : (fun i => (e (Quotient.mk c.setoid (u i))).val)=(fun i => block w S (u i).val) := funext (fun i => he (u i))
  rw [hcodes]
  exact (operation_block w S hS u).symm

theorem classOperation_isLinear (w : (Fin m → D) → D) (hr : 2 ≤ m) (S : Finset D)
    (hS : IsSubuniverse w (S : Set D)) (hne : S.Nonempty) :
    IsLinear ((linearKernel (restrictedOperation hS)).classOperation (embedding S)) := by
  classical
  letI : Nonempty (S : Set D) := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let c := linearKernel (restrictedOperation hS)
  letI : Nonempty (c.classCodes (embedding S)) := ⟨c.codeValue (embedding S) ⟨hne.choose,hne.choose_spec⟩⟩
  have hlinear : IsLinear c.quotientOperation := linearKernel_quotient_isLinear hr
  exact hlinear.of_injective_hom (c.quotientFromClassHom (embedding S)) (c.quotientCodeEquiv (embedding S)).symm.injective hr

end ImpDichotomy.Complexity.LinearKernelCodeMachine
