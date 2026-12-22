import ImpDichotomy.Algebra.InvariantSymmetrization
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Selecting maximal symmetric reflexive invariants

The two finite maxima at the start of Pinsker math/0211420, the totally
reflexive/symmetric case: first maximize arity, then inclusion at that
arity. These are constructed from an actual invariant, without a supplied
classification hypothesis.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n : ℕ}

theorem TotallyReflexive.arity_le_of_proper [Fintype D]
    {R : Set (Fin n → D)} (hR : TotallyReflexive R) (hproper : R ≠ Set.univ) :
    n ≤ Fintype.card D := by
  classical
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem R).mp hproper
  have hinj : Function.Injective a := by
    by_contra hnot
    exact ha (hR a hnot)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a hinj

structure IsMaximalReflexiveInvariant (C : OperationClone D) (R : Set (Fin n → D)) : Prop where
  invariant : C.Invariant R
  reflexive : TotallyReflexive R
  symmetric : TotallySymmetric R
  proper : R ≠ Set.univ
  maximal_arity : ∀ m, n < m → ∀ S : Set (Fin m → D),
    C.Invariant S → TotallyReflexive S → TotallySymmetric S → S = Set.univ
  maximal : ∀ S : Set (Fin n → D), C.Invariant S → TotallyReflexive S →
    TotallySymmetric S → R ⊆ S → S ≠ Set.univ → S = R

theorem exists_maximal_reflexive_invariant [Fintype D]
    (C : OperationClone D)
    (hstart : ∃ n : ℕ, 2 ≤ n ∧ ∃ R : Set (Fin n → D),
      C.Invariant R ∧ TotallyReflexive R ∧ TotallySymmetric R ∧ R ≠ Set.univ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ R : Set (Fin n → D), C.IsMaximalReflexiveInvariant R := by
  classical
  let P (m : ℕ) := ∃ R : Set (Fin m → D),
    C.Invariant R ∧ TotallyReflexive R ∧ TotallySymmetric R ∧ R ≠ Set.univ
  obtain ⟨n₀, hn₀, R₀, hR₀, hrefl₀, hsym₀, hproper₀⟩ := hstart
  have hP₀ : P n₀ := ⟨R₀, hR₀, hrefl₀, hsym₀, hproper₀⟩
  have hbound : ∀ m, P m → m ≤ Fintype.card D := by
    rintro m ⟨R, _, hrefl, _, hproper⟩
    exact hrefl.arity_le_of_proper hproper
  let n := Nat.findGreatest P (Fintype.card D)
  have hn : 2 ≤ n := hn₀.trans (Nat.le_findGreatest (hbound n₀ hP₀) hP₀)
  have hPn : P n := Nat.findGreatest_spec (hbound n₀ hP₀) hP₀
  let family : Set (Set (Fin n → D)) := {R |
    C.Invariant R ∧ TotallyReflexive R ∧ TotallySymmetric R ∧ R ≠ Set.univ}
  have hne : family.Nonempty := hPn
  obtain ⟨R, hR, hmax⟩ := Set.exists_max_image family Set.ncard (Set.toFinite _) hne
  refine ⟨n, hn, R, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, ?_, ?_⟩
  · intro m hnm S hS hrefl hsym
    by_contra hproper
    have hPm : P m := ⟨S, hS, hrefl, hsym, hproper⟩
    exact Nat.findGreatest_is_greatest hnm (hbound m hPm) hPm
  · intro S hS hrefl hsym hRS hproper
    have hcard := hmax S ⟨hS, hrefl, hsym, hproper⟩
    exact (Set.eq_of_subset_of_ncard_le hRS hcard).symm

theorem IsMaximalReflexiveInvariant.commonExtension_eq_or_full
    {C : OperationClone D} {R : Set (Fin (n + 1) → D)}
    (hR : C.IsMaximalReflexiveInvariant R) :
    commonExtension R (Fin (n + 1)) = R ∨
      commonExtension R (Fin (n + 1)) = Set.univ := by
  by_cases hfull : commonExtension R (Fin (n + 1)) = Set.univ
  · exact Or.inr hfull
  · apply Or.inl
    have hsubset := subset_commonExtension hR.reflexive hR.symmetric
    exact hR.maximal _ (commonExtension_invariant C hR.invariant _)
      (fun a ha => hsubset (hR.reflexive a ha))
      (commonExtension_symmetric R _) hsubset hfull

end ImpDichotomy.Algebra.OperationClone
