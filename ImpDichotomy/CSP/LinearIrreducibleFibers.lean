import ImpDichotomy.CSP.LinearBinaryProjections
import ImpDichotomy.CSP.SaturatedPCImages

/-!
# Linear-class repairs when the actual fork quotient is nonlinear

The literal simultaneous image in the fork quotient and the linear-kernel
quotient is rectangular. Its left fork pulls back to an actual linear
congruence above the original fork. A nonlinear fork quotient makes that
inclusion strict, so its chosen stable cover lies in the pullback. This
finds the requested reduced repair even when the fork and the linear
kernel are incomparable. The genuinely linear-quotient case is excluded
explicitly; no generic fixed-tuple extension is claimed there.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Relations

theorem chosenStableCover_fiber_meets_linear_of_nonlinear_quotient
    {D : Type} [Finite D] {k : ℕ} {w : (Fin k → D) → D}
    (hk : 2 ≤ k) (hno : NoProperBinaryAbsorber w)
    (c : OperationCongruence w) (hc : IsIrreducibleCongruence c)
    (hnotlinear : ¬IsLinear c.quotientOperation)
    {B : Set D} (hB : IsLinearSubuniverse w B)
    (a base : D) (ha : a∈B) (hpair : (a,base)∈chosenStableCover hc) :
    ∃ b∈B,c.setoid.r base b := by
  classical
  letI : Nonempty D := ⟨a⟩
  letI : Fintype D := Fintype.ofFinite _
  let L := linearKernel w
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  letI : Fintype (Quotient L.setoid) := Fintype.ofFinite _
  let T : Set (Quotient c.setoid × Quotient L.setoid) :=
    {p | ∃ b : D,c.quotientHom b=p.1 ∧ L.quotientHom b=p.2}
  have hT : CompatibleRelation c.quotientOperation L.quotientOperation T := by
    intro x y hxy
    choose b hbC hbL using hxy
    refine ⟨w b,?_,?_⟩
    · rw [c.quotientHom.map_operation]
      exact congrArg c.quotientOperation (funext hbC)
    · rw [L.quotientHom.map_operation]
      exact congrArg L.quotientOperation (funext hbL)
  have hsub : IsSubdirect T := by
    constructor
    · intro x
      obtain ⟨b,hb⟩ := c.quotientHom_surjective x
      exact ⟨L.quotientHom b,b,hb,rfl⟩
    · intro x
      obtain ⟨b,hb⟩ := L.quotientHom_surjective x
      exact ⟨c.quotientHom b,b,rfl,hb⟩
  have hlinearL : IsLinear L.quotientOperation := linearKernel_quotient_isLinear hk
  have hnoC : NoProperBinaryAbsorber c.quotientOperation :=
    hno.image_of_surjective c.quotientHom c.quotientHom_surjective
  have hrect := linear_binary_pairRectangular hk hlinearL hnoC hT hsub.1
  let dC := binaryLeftCongruence hT hsub hrect
  have hdC : IsLinear dC.quotientOperation := binaryLeftCongruence_quotient_isLinear
    hk hlinearL hT hsub hrect
  let f := dC.quotientHom.comp c.quotientHom
  let d := f.kernelCongruence
  letI : Nonempty (Quotient d.setoid) := ⟨Quotient.mk d.setoid a⟩
  have hcd : c ≤ d := by
    intro x y hxy
    exact congrArg dC.quotientHom (Quotient.sound hxy)
  have hd : IsLinear d.quotientOperation :=
    hdC.of_injective_hom f.kernelQuotientHom f.kernelQuotientHom_injective hk
  have hne : c ≠ d := by
    intro heq
    exact hnotlinear (heq ▸ hd)
  have hpairD := chosenStableCover_subset_congruence hc
    (lt_iff_le_and_ne.mpr ⟨hcd,hne⟩) hpair
  have hcommon : dC.setoid.r (c.quotientHom a) (c.quotientHom base) := Quotient.exact hpairD
  obtain ⟨z,haz,hbasez⟩ := hcommon
  have haa : (c.quotientHom a,L.quotientHom a)∈T := ⟨a,rfl,rfl⟩
  have hdesired : (c.quotientHom base,L.quotientHom a)∈T := hrect hbasez haz haa
  obtain ⟨b,hbC,hbL⟩ := hdesired
  exact ⟨b,hB.2 a ha b (Quotient.exact hbL.symm),Quotient.exact hbC.symm⟩

end ImpDichotomy.CSP.AlgebraicReductions
