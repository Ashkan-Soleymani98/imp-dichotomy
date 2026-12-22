import ImpDichotomy.CSP.CongruenceLinkedDomains
import ImpDichotomy.CSP.PCHomFibers
import ImpDichotomy.CSP.LinearTransport

/-! # The actual PC or linear class domains of Zhuk 9.4

The already proved simple special-WNU classification applies to the
actual maximal root quotient. Its actual transported label homomorphisms
then give literal PC congruence fibers or literal linear congruence
classes at every reachable variable.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {r : ℕ}

theorem hom_fiber_isLinearSubuniverse [Finite E]
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (f : OperationHom wD wE) (honto : Function.Surjective f) (hr : 2 ≤ r)
    (hid : IsIdempotent wD) (hlin : IsLinear wE) (b : E) :
    IsLinearSubuniverse wD {a | f a = b} := by
  classical
  let q := f.kernelQuotientHom
  have hbij : Function.Bijective q :=
    ⟨f.kernelQuotientHom_injective, f.kernelQuotientHom_surjective honto⟩
  have hlinq := hlin.homomorphic_image (q.inverseOfBijective hbij)
    (q.inverseOfBijective_surjective hbij) hr
  obtain ⟨a, ha⟩ := honto b
  have hclass := linear_class_isLinearSubuniverse hid f.kernelCongruence hlinq a
  have heq : {d | f d = b} = {d | f.kernelCongruence.setoid.r a d} := by
    ext d
    change f d = b ↔ f a = f d
    rw [ha]
    exact eq_comm
  exact heq.symm ▸ hclass

theorem OperationCongruence.IsMaximalProper.quotient_pc_or_linear
    [Finite D] {w : (Fin r → D) → D}
    {c : OperationCongruence w} (hc : c.IsMaximalProper)
    (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    (hno : NoProperBinaryAbsorber w) (hnc : NoProperCenter w) :
    PolynomiallyComplete c.quotientOperation ∨ IsLinear c.quotientOperation := by
  letI : Fintype (Quotient c.setoid) := Fintype.ofFinite _
  letI : Nontrivial (Quotient c.setoid) := c.quotient_nontrivial hc.1
  exact simple_special_wnu_pc_or_linear_of_no_center
    (c.quotientOperation_isSpecialWeakNearUnanimity hw) hr hc.quotient_isSimple
    (hno.of_surjective c.quotientHom c.quotientHom_surjective)
    (hnc.of_surjective c.quotientHom c.quotientHom_surjective hw)

end ImpDichotomy.CSP.AlgebraicReductions

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra AlgebraicReductions

variable {X : Type} {A : X → Type} {m r : ℕ} {P : System X A m}
    {w : ∀ x, (Fin r → A x) → A x}

theorem System.congruenceLinkedDomain_isPC
    (hP : P.PreservedBy w) (hr : 0 < r) (hcycle : P.IsPathCycleConsistent)
    {x y : X} [Finite (A x)] [Finite (A y)]
    (path : ConstraintPath P x y) (c : OperationCongruence (w x))
    (hc : ∀ b b', (b,b') ∈ P.LinkedPairs x x → c.setoid.r b b')
    (hwx : IsSpecialWeakNearUnanimity (w x)) (hwy : IsSpecialWeakNearUnanimity (w y))
    (hpc : PolynomiallyComplete c.quotientOperation)
    (hno : NoProperBinaryAbsorber (w x)) (hnc : NoProperCenter (w x)) (a : A x) :
    IsPCSubuniverse (w y) (P.congruenceLinkedDomain c a y) := by
  have h := hom_fiber_isPCSubuniverse
    (P.linkedQuotientLabelHom hP hr hcycle path c hc)
    (P.linkedQuotientLabelHom_surjective hP hr hcycle path c hc) hwy hpc
    (hno.of_surjective c.quotientHom c.quotientHom_surjective)
    (hnc.of_surjective c.quotientHom c.quotientHom_surjective hwx) (c.quotientHom a)
  have heq : {b | P.linkedQuotientLabelHom hP hr hcycle path c hc b = c.quotientHom a} =
      P.congruenceLinkedDomain c a y := by
    ext b
    exact P.linkedQuotientLabelHom_fiber_iff hP hr hcycle path c hc a b
  exact heq ▸ h

theorem System.congruenceLinkedDomain_isLinear
    (hP : P.PreservedBy w) (hr : 2 ≤ r) (hcycle : P.IsPathCycleConsistent)
    {x y : X} [Finite (A x)] [Finite (A y)]
    (path : ConstraintPath P x y) (c : OperationCongruence (w x))
    (hc : ∀ b b', (b,b') ∈ P.LinkedPairs x x → c.setoid.r b b')
    (hid : IsIdempotent (w y)) (hlin : IsLinear c.quotientOperation) (a : A x) :
    IsLinearSubuniverse (w y) (P.congruenceLinkedDomain c a y) := by
  have h := hom_fiber_isLinearSubuniverse
    (P.linkedQuotientLabelHom hP (by omega) hcycle path c hc)
    (P.linkedQuotientLabelHom_surjective hP (by omega) hcycle path c hc) hr hid hlin (c.quotientHom a)
  have heq : {b | P.linkedQuotientLabelHom hP (by omega) hcycle path c hc b = c.quotientHom a} =
      P.congruenceLinkedDomain c a y := by
    ext b
    exact P.linkedQuotientLabelHom_fiber_iff hP (by omega) hcycle path c hc a b
  exact heq ▸ h

end ImpDichotomy.CSP.Heterogeneous
