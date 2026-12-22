import ImpDichotomy.CSP.StructuralFamilyPullbacks
import ImpDichotomy.Algebra.PrimeSumLinearity

/-!
# The final nonlinear/linear fiber intersection in Zhuk 9.7

An actual nonempty nonlinear coordinate restriction of a finite algebra
meets every fiber of an onto homomorphism to a linear algebra. The fiber
is a genuine linear congruence class, obtained by embedding the equality
kernel quotient into the linear target. This supplies the last algebraic
contradiction in 9.7; the construction of the crucial covering and prime
extension is a separate instance-level argument.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra ScopedInstance

variable {D E I : Type} [Fintype D] [Fintype E] [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] {r : ℕ}

theorem nonlinear_hom_family_meets_linear_fiber
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind : ReductionKind} (hkind : kind ≠ .linear)
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (hf : ∀ i, Function.Surjective (f i)) (C : ∀ i, Set (A i))
    (hC : UniformStructuralFamily kind v C) (hCne : ∃ d, ∀ i, f i d ∈ C i)
    {u : (Fin r → E) → E} (hu : IsLinear u)
    (q : OperationHom w u) (hq : Function.Surjective q) (e : E) :
    ∃ d, (∀ i, f i d ∈ C i) ∧ q d = e := by
  classical
  obtain ⟨d₀, hd₀⟩ := hq e
  letI : Nonempty D := ⟨d₀⟩
  letI : Nonempty (Quotient q.kernelCongruence.setoid) := ⟨Quotient.mk _ d₀⟩
  have hquotient : IsLinear q.kernelCongruence.quotientOperation :=
    hu.of_injective_hom q.kernelQuotientHom q.kernelQuotientHom_injective hr
  have hfiber : IsLinearSubuniverse w {d | q.kernelCongruence.setoid.r d₀ d} :=
    linear_class_isLinearSubuniverse hw.1.1 q.kernelCongruence hquotient d₀
  have hrestriction := hC.preimage_of_nonempty hw hr v f hf C hCne
  obtain ⟨d, hdC, hdFiber⟩ := structural_different_types_intersect hw hr hrestriction hCne
    (kindB := .linear) hfiber ⟨d₀, q.kernelCongruence.setoid.refl d₀⟩ hkind
  exact ⟨d, hdC, hdFiber.symm.trans hd₀⟩

theorem nonlinear_hom_family_meets_prime_sum_zero
    {w : (Fin r → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hr : 2 ≤ r)
    {kind : ReductionKind} (hkind : kind ≠ .linear)
    (v : ∀ i, (Fin r → A i) → A i) (f : ∀ i, OperationHom w (v i))
    (hf : ∀ i, Function.Surjective (f i)) (C : ∀ i, Set (A i))
    (hC : UniformStructuralFamily kind v C) (hCne : ∃ d, ∀ i, f i d ∈ C i)
    {p : ℕ} (hp : p.Prime)
    (q : OperationHom w (sumOperation (G := ZMod p) (k := r))) (hq : Function.Surjective q) :
    ∃ d, (∀ i, f i d ∈ C i) ∧ q d = 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hid := q.idempotent_of_surjective hq hw.1.1
  have hlinear : IsLinear (sumOperation (G := ZMod p) (k := r)) :=
    isLinear_of_prime_sum_equiv hid hp (Equiv.refl _) (fun _ => rfl)
  exact nonlinear_hom_family_meets_linear_fiber hw hr hkind v f hf C hC hCne hlinear q hq 0

end ImpDichotomy.CSP.AlgebraicReductions
