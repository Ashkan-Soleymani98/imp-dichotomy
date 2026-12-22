import ImpDichotomy.CSP.PCHomFibers
import ImpDichotomy.CSP.PCInteractions
import ImpDichotomy.Algebra.MinimalTransfer

/-!
# PC subuniverses under onto maps and nonlinear restrictions

Actual PC fibers pull back through surjective operation homomorphisms.
More generally, restriction to a subalgebra preserves a PC presentation
when each of its PC quotient maps remains onto. The checked nonempty
mixed-type intersection theorems establish precisely this surjectivity
for a nonempty binary absorber or center. This is the corresponding
nonlinear part of Zhuk Theorem 7.30, with all maps explicit.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {r : ℕ}

theorem IsPCSubuniverse.preimage_of_surjective
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h)
    (hw : IsSpecialWeakNearUnanimity wD) {C : Set E} (hC : IsPCSubuniverse wE C) :
    IsPCSubuniverse wD (h ⁻¹' C) := by
  induction hC with
  | univ => exact .univ
  | @inter_class B hB c hc a ih =>
      let g := c.quotientHom.comp h
      have hgsurj : Function.Surjective g := c.quotientHom_surjective.comp hsurj
      have hfiber := hom_fiber_isPCSubuniverse g hgsurj hw hc.1 hc.2.1 hc.2.2
        (Quotient.mk c.setoid a)
      have heq : {d : D | g d = Quotient.mk c.setoid a} =
          {d : D | c.setoid.r a (h d)} := by
        ext d
        change Quotient.mk c.setoid (h d) = Quotient.mk c.setoid a ↔ c.setoid.r a (h d)
        exact ⟨fun heq => c.setoid.symm (Quotient.exact heq),
          fun hrel => Quotient.sound (c.setoid.symm hrel)⟩
      have hclass : IsPCSubuniverse wD {d : D | c.setoid.r a (h d)} := by
        rw [← heq]
        exact hfiber
      exact ih.inter hclass

theorem IsPCSubuniverse.restrict_of_pc_quotients_surjective
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    {A C : Set D} (hA : IsSubuniverse w A)
    (hsurj : ∀ c : OperationCongruence w, IsPCCongruence c →
      Function.Surjective (c.quotientHom.comp (inclusionHom hA)))
    (hC : IsPCSubuniverse w C) :
    IsPCSubuniverse (restrictedOperation hA) {d : A | d.val ∈ C} := by
  induction hC with
  | univ => exact .univ
  | @inter_class B hB c hc a ih =>
      let g := c.quotientHom.comp (inclusionHom hA)
      have hfiber := hom_fiber_isPCSubuniverse g (hsurj c hc)
        (restrictedOperation_isSpecialWeakNearUnanimity hA hw) hc.1 hc.2.1 hc.2.2
        (Quotient.mk c.setoid a)
      have heq : {d : A | g d = Quotient.mk c.setoid a} =
          {d : A | c.setoid.r a d.val} := by
        ext d
        change Quotient.mk c.setoid d.val = Quotient.mk c.setoid a ↔ c.setoid.r a d.val
        exact ⟨fun heq => c.setoid.symm (Quotient.exact heq),
          fun hrel => Quotient.sound (c.setoid.symm hrel)⟩
      have hclass : IsPCSubuniverse (restrictedOperation hA) {d : A | c.setoid.r a d.val} := by
        rw [← heq]
        exact hfiber
      exact ih.inter hclass

theorem IsPCSubuniverse.restrict_to_binary [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    {A C : Set D} (hA : BinaryAbsorbs w Set.univ A) (hAne : A.Nonempty)
    (hC : IsPCSubuniverse w C) :
    IsPCSubuniverse (restrictedOperation hA.closed) {d : A | d.val ∈ C} := by
  apply hC.restrict_of_pc_quotients_surjective hw hA.closed
  intro c hc b
  have hclass : IsPCSubuniverse w {d | c.setoid.r b.out d} := hc.class_isPCSubuniverse b.out
  have hclassne : ({d | c.setoid.r b.out d} : Set D).Nonempty := ⟨b.out, c.setoid.refl _⟩
  obtain ⟨d, hdClass, hdA⟩ := hclass.inter_binary_nonempty hclassne hw hA hAne
  refine ⟨⟨d, hdA⟩, ?_⟩
  exact (Quotient.sound (c.setoid.symm hdClass)).trans (Quotient.out_eq b)

theorem IsPCSubuniverse.restrict_to_center [Fintype D]
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w)
    {A C : Set D} (hA : IsCenter w A) (hAne : A.Nonempty)
    (hC : IsPCSubuniverse w C) :
    IsPCSubuniverse (restrictedOperation hA.closed) {d : A | d.val ∈ C} := by
  apply hC.restrict_of_pc_quotients_surjective hw hA.closed
  intro c hc b
  have hclass : IsPCSubuniverse w {d | c.setoid.r b.out d} := hc.class_isPCSubuniverse b.out
  have hclassne : ({d | c.setoid.r b.out d} : Set D).Nonempty := ⟨b.out, c.setoid.refl _⟩
  obtain ⟨d, hdClass, hdA⟩ := hclass.inter_center_nonempty hclassne hw hA hAne
  refine ⟨⟨d, hdA⟩, ?_⟩
  exact (Quotient.sound (c.setoid.symm hdClass)).trans (Quotient.out_eq b)

end ImpDichotomy.CSP.AlgebraicReductions
