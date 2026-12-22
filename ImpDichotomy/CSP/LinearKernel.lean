import ImpDichotomy.CSP.StructuralSubuniverses
import ImpDichotomy.Algebra.LinearProducts

/-!
# The actual intersection of all linear congruences has linear quotient

All congruences of the original finite algebra form a finite type. Map each
element into every actual linear quotient. Its equality kernel is exactly
the original `linearKernel` definition, and its quotient embeds into the
finite product of those quotients. Finite-product and nonempty-subalgebra
closure supply the literal prime-field-product linear witness.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D : Type} [Finite D] [Nonempty D] {r : ℕ} {w : (Fin r → D) → D}

theorem linearKernel_quotient_isLinear (hr : 2 ≤ r) :
    IsLinear (linearKernel w).quotientOperation := by
  classical
  let I := {c : OperationCongruence w // IsLinear c.quotientOperation}
  letI : Fintype I := Fintype.ofFinite I
  let A (c : I) := Quotient c.val.setoid
  let v (c : I) : (Fin r → A c) → A c := c.val.quotientOperation
  let h : OperationHom w (fun (args : Fin r → ∀ c, A c) c => v c (fun q => args q c)) := {
    toFun := fun d c => c.val.quotientHom d
    map_operation := fun args => funext (fun c => c.val.quotientHom.map_operation args)
  }
  have hker : h.kernelCongruence = linearKernel w := by
    apply OperationCongruence.ext
    intro a b
    change (fun c : I => c.val.quotientHom a) = (fun c : I => c.val.quotientHom b) ↔
      ∀ c : OperationCongruence w, IsLinear c.quotientOperation → c.setoid.r a b
    constructor
    · intro hab c hc
      exact Quotient.exact (congrFun hab ⟨c, hc⟩)
    · intro hab
      funext c
      exact Quotient.sound (hab c.val c.property)
  have hlinear : IsLinear (fun (args : Fin r → ∀ c, A c) c => v c (fun q => args q c)) :=
    IsLinear.finite_product v (fun c => c.property)
  letI : Nonempty (Quotient h.kernelCongruence.setoid) :=
    ⟨Quotient.mk h.kernelCongruence.setoid (Classical.choice (inferInstance : Nonempty D))⟩
  have hresult : IsLinear h.kernelCongruence.quotientOperation :=
    hlinear.of_injective_hom h.kernelQuotientHom h.kernelQuotientHom_injective hr
  exact hker ▸ hresult

end ImpDichotomy.CSP.AlgebraicReductions
