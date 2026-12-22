import ImpDichotomy.CSP.LinearKernel
import ImpDichotomy.CSP.LinearCenters
import ImpDichotomy.CSP.PCImages
import ImpDichotomy.CSP.PCRestrictions

/-!
# Linear-kernel transport and mixed intersections

The original intersection-of-linear-congruences definition is preserved.
Actual homomorphisms map that kernel into the target kernel. This gives
preimages and restriction to any subalgebra. Linear quotients have no
proper nonempty absorber, center or PC subuniverse; lifting one point of
the linear subuniverse gives the three mixed intersection cases of 7.29.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {r : ℕ}

theorem _root_.ImpDichotomy.Algebra.OperationHom.map_linearKernel [Finite D] [Finite E]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f : OperationHom wD wE) (hr : 2 ≤ r) (a b : D)
    (hab : (linearKernel wD).setoid.r a b) : (linearKernel wE).setoid.r (f a) (f b) := by
  letI : Nonempty D := ⟨a⟩
  intro c hc
  let g := c.quotientHom.comp f
  letI : Nonempty (Quotient g.kernelCongruence.setoid) := ⟨Quotient.mk _ a⟩
  have hlinear := hc.of_injective_hom g.kernelQuotientHom g.kernelQuotientHom_injective hr
  have hkernel := linearKernel_le g.kernelCongruence hlinear a b hab
  exact Quotient.exact hkernel

theorem IsLinearSubuniverse.preimage [Finite D] [Finite E]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    {B : Set E} (hB : IsLinearSubuniverse wE B) (f : OperationHom wD wE) (hr : 2 ≤ r) :
    IsLinearSubuniverse wD (f ⁻¹' B) := by
  constructor
  · intro args hargs
    change f (wD args) ∈ B
    rw [f.map_operation]
    exact hB.1 _ hargs
  · intro a ha b hab
    exact hB.2 (f a) ha (f b) (f.map_linearKernel hr a b hab)

theorem IsLinearSubuniverse.restrict_subalgebra [Finite D]
    {w : (Fin r → D) → D} {B A : Set D} (hB : IsLinearSubuniverse w B)
    (hA : IsSubuniverse w A) (hr : 2 ≤ r) :
    IsLinearSubuniverse (restrictedOperation hA) {a : A | a.val ∈ B} :=
  hB.preimage (inclusionHom hA) hr

theorem IsPCSubuniverse.eq_univ_of_linear [Finite D] {w : (Fin r → D) → D}
    (hlinear : IsLinear w) (hr : 2 ≤ r) {B : Set D} (hB : IsPCSubuniverse w B) :
    B = Set.univ := by
  induction hB with
  | univ => rfl
  | inter_class hB c hc a ih =>
    have hclass : {b | c.setoid.r a b} = Set.univ := by
      rcases subsingleton_or_nontrivial (Quotient c.setoid) with hsub | hnontriv
      · letI := hsub
        exact Set.eq_univ_of_forall (fun b => Quotient.exact (Subsingleton.elim
          (Quotient.mk c.setoid a) (Quotient.mk c.setoid b)))
      · letI := hnontriv
        exact (hlinear.not_polynomiallyComplete_image c.quotientHom c.quotientHom_surjective hr hc.1).elim
    rw [ih, hclass, Set.inter_self]

theorem IsLinearSubuniverse.inter_binary_nonempty [Finite D]
    {w : (Fin r → D) → D} (hr : 2 ≤ r)
    {L B : Set D} (hL : IsLinearSubuniverse w L) (hLne : L.Nonempty)
    (hB : BinaryAbsorbs w Set.univ B) (hBne : B.Nonempty) : (L ∩ B).Nonempty := by
  obtain ⟨a, ha⟩ := hLne
  letI : Nonempty D := ⟨a⟩
  let c := linearKernel w
  have hlinear : IsLinear c.quotientOperation := linearKernel_quotient_isLinear hr
  have himage := hB.image c.quotientHom
  rw [Set.image_univ_of_surjective c.quotientHom_surjective] at himage
  have hfull : c.quotientHom '' B = Set.univ :=
    hlinear.absorber_eq_univ (hBne.image c.quotientHom) himage.toAbsorbs
  obtain ⟨b, hb, hba⟩ := hfull.symm ▸ Set.mem_univ (c.quotientHom a)
  exact ⟨b, hL.2 a ha b (c.setoid.symm (Quotient.exact hba)), hb⟩

theorem IsLinearSubuniverse.inter_center_nonempty [Finite D]
    {w : (Fin r → D) → D} (hr : 2 ≤ r)
    {L B : Set D} (hL : IsLinearSubuniverse w L) (hLne : L.Nonempty)
    (hB : IsCenter w B) (hBne : B.Nonempty) : (L ∩ B).Nonempty := by
  obtain ⟨a, ha⟩ := hLne
  letI : Nonempty D := ⟨a⟩
  let c := linearKernel w
  have hlinear : IsLinear c.quotientOperation := linearKernel_quotient_isLinear hr
  have himage := hB.image_of_nonempty c.quotientHom c.quotientHom_surjective hBne
  have hfull : c.quotientHom '' B = Set.univ := himage.eq_univ_of_linear hr hlinear (hBne.image _)
  obtain ⟨b, hb, hba⟩ := hfull.symm ▸ Set.mem_univ (c.quotientHom a)
  exact ⟨b, hL.2 a ha b (c.setoid.symm (Quotient.exact hba)), hb⟩

theorem IsLinearSubuniverse.inter_pc_nonempty [Finite D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {L B : Set D} (hL : IsLinearSubuniverse w L) (hLne : L.Nonempty)
    (hB : IsPCSubuniverse w B) (hBne : B.Nonempty) : (L ∩ B).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := hLne
  letI : Nonempty D := ⟨a⟩
  letI : Fintype D := Fintype.ofFinite D
  let c := linearKernel w
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  have hlinear : IsLinear c.quotientOperation := linearKernel_quotient_isLinear hr
  have hno : NoProperBinaryAbsorber c.quotientOperation :=
    fun C hC hclosed => hlinear.absorber_eq_univ hC hclosed.toAbsorbs
  have himage := hB.image_of_surjective_into_noObstructions c.quotientHom c.quotientHom_surjective
    hw hno (IsLinear.noProperCenter hlinear hr) hBne
  have hfull : c.quotientHom '' B = Set.univ := himage.eq_univ_of_linear hlinear hr
  obtain ⟨b, hb, hba⟩ := hfull.symm ▸ Set.mem_univ (c.quotientHom a)
  exact ⟨b, hL.2 a ha b (c.setoid.symm (Quotient.exact hba)), hb⟩

theorem IsPCSubuniverse.restrict_to_linear [Finite D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {A C : Set D} (hA : IsLinearSubuniverse w A) (hAne : A.Nonempty)
    (hC : IsPCSubuniverse w C) :
    IsPCSubuniverse (restrictedOperation hA.1) {d : A | d.val ∈ C} := by
  apply hC.restrict_of_pc_quotients_surjective hw hA.1
  intro c hc b
  have hclass : IsPCSubuniverse w {d | c.setoid.r b.out d} := hc.class_isPCSubuniverse b.out
  have hclassne : ({d | c.setoid.r b.out d} : Set D).Nonempty := ⟨b.out, c.setoid.refl _⟩
  obtain ⟨d, hdA, hdClass⟩ := hA.inter_pc_nonempty hw hr hAne hclass hclassne
  exact ⟨⟨d, hdA⟩, (Quotient.sound (c.setoid.symm hdClass)).trans (Quotient.out_eq b)⟩

end ImpDichotomy.CSP.AlgebraicReductions
