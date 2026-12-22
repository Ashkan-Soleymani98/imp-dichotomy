import ImpDichotomy.Algebra.HomomorphismKernels
import ImpDichotomy.CSP.StructuralSubuniverses

/-!
# Surjective homomorphisms onto PC algebras give PC congruences

The actual equality kernel has a quotient isomorphic, by concrete
operation homomorphisms, to the target. Polynomial completeness and the
two obstruction exclusions transfer through its inverse map. Its fibers
are therefore literal equivalence classes of actual PC congruences.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra

variable {D E : Type} {r : ℕ}

theorem kernel_isPCCongruence
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h)
    (hw : IsSpecialWeakNearUnanimity wD) (hpc : PolynomiallyComplete wE)
    (hno : NoProperBinaryAbsorber wE) (hnc : NoProperCenter wE) :
    IsPCCongruence h.kernelCongruence := by
  let q := h.kernelQuotientHom
  have hbij : Function.Bijective q :=
    ⟨h.kernelQuotientHom_injective, h.kernelQuotientHom_surjective hsurj⟩
  let inv := q.inverseOfBijective hbij
  have hInvSurj : Function.Surjective inv := q.inverseOfBijective_surjective hbij
  exact ⟨PolynomiallyComplete.of_surjective inv hInvSurj hpc,
    hno.of_surjective inv hInvSurj,
    NoProperCenter.of_surjective inv hInvSurj (h.specialWnu_of_surjective hsurj hw) hnc⟩

theorem hom_fiber_isPCSubuniverse
    {wD : (Fin r → D) → D} {wE : (Fin r → E) → E}
    (h : OperationHom wD wE) (hsurj : Function.Surjective h)
    (hw : IsSpecialWeakNearUnanimity wD) (hpc : PolynomiallyComplete wE)
    (hno : NoProperBinaryAbsorber wE) (hnc : NoProperCenter wE) (b : E) :
    IsPCSubuniverse wD {a | h a = b} := by
  classical
  obtain ⟨a, ha⟩ := hsurj b
  have hkernel := kernel_isPCCongruence h hsurj hw hpc hno hnc
  have hclass := hkernel.class_isPCSubuniverse a
  have heq : {d | h d = b} = {d | h.kernelCongruence.setoid.r a d} := by
    ext d
    change h d = b ↔ h a = h d
    rw [ha]
    exact eq_comm
  exact heq.symm ▸ hclass

end ImpDichotomy.CSP.AlgebraicReductions
