import ImpDichotomy.Algebra.SimpleHomogeneousRelations
import ImpDichotomy.Algebra.PolynomialInvariants
import ImpDichotomy.Algebra.NonpowerCardinality
import ImpDichotomy.CSP.CenterCertificates

/-!
# Actual center certificates from higher-arity bad invariants

On a finite simple special-WNU algebra with no proper binary absorber,
every proper totally reflexive symmetric invariant of arity at least three
produces a proper nonempty center in Zhuk's exact same-signature definition.
Consequently the least non-power branch reduces to arities two and three.
No clone-classification assertion is used.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem exists_proper_center_of_reflexive_symmetric
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w)
    {n : ℕ} (hn : 3 ≤ n) {R : Set (Fin n → D)}
    (hR : IsSubuniverse (powerOperation w) R) (hrefl : TotallyReflexive R)
    (hsym : TotallySymmetric R) (hproper : R ≠ Set.univ) :
    ∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsCenter w C := by
  let clone := OperationClone.polynomial w
  have hstart : ∃ m : ℕ, 2 ≤ m ∧ ∃ S : Set (Fin m → D),
      clone.Invariant S ∧ TotallyReflexive S ∧ TotallySymmetric S ∧ S ≠ Set.univ :=
    ⟨n, by omega, R, hrefl.polynomial_invariant (by omega) hR, hrefl, hsym, hproper⟩
  obtain ⟨m, hm, S, hmax⟩ := clone.exists_maximal_reflexive_invariant hstart
  have hm3 : 3 ≤ m := by
    by_contra hsmall
    have hlt : m < n := by omega
    exact hproper (hmax.maximal_arity n hlt R (hrefl.polynomial_invariant (by omega) hR) hrefl hsym)
  cases m with
  | zero => omega
  | succ m =>
    have hclosed : IsSubuniverse (powerOperation w) S :=
      (polynomial_invariant_iff w S).mp hmax.invariant |>.1
    obtain ⟨hne, hneuniv⟩ := hmax.center_of_simple_wnu hw.1 hk hsimple hclosed hm3
    refine ⟨fullRowCenter S, hne, hneuniv, ?_⟩
    exact full_row_isCenter hw hno S hclosed (hmax.reflexive.constant_mem (by omega)) hne

theorem nonpower_binary_or_ternary_or_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w)
    (hbad : ∃ n : ℕ, ∃ R : Set (Fin n → D),
      (OperationClone.polynomial w).Invariant R ∧
        ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) :
    (∃ R : Set (Fin 2 → D), (OperationClone.polynomial w).Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∨
    (∃ R : Set (Fin 3 → D), (OperationClone.polynomial w).Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∨
    (∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsCenter w C) := by
  let clone := OperationClone.polynomial w
  obtain ⟨m, R, hR, hnot, hminimal, _, _, _⟩ :=
    clone.exists_least_nonpower_full_projection (polynomial_containsConstants w) hbad
  cases m with
  | zero => exact Or.inl ⟨R, hR, hnot⟩
  | succ m =>
    cases m with
    | zero => exact Or.inr (Or.inl ⟨R, hR, hnot⟩)
    | succ m =>
      right
      right
      obtain ⟨S, hS, hrefl, hsym, hproper⟩ :=
        exists_symmetric_reflexive_proper_of_nonpower clone (polynomial_containsConstants w) hR hnot hminimal
      exact exists_proper_center_of_reflexive_symmetric hw hk hsimple hno (by omega)
        ((polynomial_invariant_iff w S).mp hS).1 hrefl hsym hproper

end ImpDichotomy.CSP.AlgebraicReductions
