import ImpDichotomy.CSP.PairedRichness
import ImpDichotomy.CSP.CenterFreeRichAlgebras
import ImpDichotomy.Algebra.PrimeSumLinearity

/-!
# Four cases for finite simple special-WNU algebras

This WNU-specific proof of the simple classification combines the actual
non-power/rich split, the center proofs for higher arities and the binary
case, the normalized ternary paired-generated relation, and the checked
rich abelian-group construction. Finite simple abelian-group classification
then gives the actual one-dimensional prime-field linear witness.

No Rosenberg maximal-clone, Lau projectivity, or general CSP dichotomy
theorem is assumed. This is the simple-algebra endpoint; passage from a
general algebra to maximal proper congruence quotients is separate.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem simple_special_wnu_abelian_sum_of_no_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    (hnotpc : ¬ PolynomiallyComplete w) :
    ∃ group : AddCommGroup D, letI := group; w = sumOperation := by
  rcases nonpower_or_abelian_sum w hw hnotpc with hbad | hgroup
  · obtain ⟨n, R, hclosed, hconstant, hnot⟩ := hbad
    have hbad' : ∃ n : ℕ, ∃ R : Set (Fin n → D),
        (OperationClone.polynomial w).Invariant R ∧
          ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e :=
      ⟨n, R, (polynomial_invariant_iff w R).mpr ⟨hclosed, hconstant⟩, hnot⟩
    rcases nonpower_ternary_or_center hw hk hsimple hno hbad' with hternary | hcenter
    · obtain ⟨T, hT, hbadT⟩ := hternary
      obtain ⟨S, hS, hbadS, h01, h02, hs12⟩ :=
        exists_bad_ternary_two_full_slices hw hk hsimple hno hnocenter hT hbadT
      have hrich := pairedGenerated_stronglyRich_of_normalized_ternary hw hk hsimple hno hnocenter
        hS hbadS h01 h02 hs12
      exact exists_abelian_sum_of_rich_no_center hw hk hsimple hno hnocenter (by decide)
        ((polynomial_invariant_iff w (pairedGenerated w)).mp (pairedGenerated_invariant w)).1 hrich
    · obtain ⟨C, hne, hproperC, hC⟩ := hcenter
      exact False.elim (hproperC (hnocenter C hne hC))
  · exact hgroup

theorem simple_special_wnu_pc_or_linear_of_no_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w) :
    PolynomiallyComplete w ∨ IsLinear w := by
  classical
  by_cases hpc : PolynomiallyComplete w
  · exact Or.inl hpc
  · right
    obtain ⟨group, heq⟩ := simple_special_wnu_abelian_sum_of_no_center hw hk hsimple hno hnocenter hpc
    letI := group
    have hsum : IsSimple (sumOperation (G := D) (k := k)) := heq ▸ hsimple
    obtain ⟨p, hp, e, he⟩ := simple_sum_exists_prime_equiv hsum
    exact isLinear_of_prime_sum_equiv hw.1.1 hp e (fun a => by rw [heq]; exact he a)

theorem simple_special_wnu_four_cases
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) :
    (∃ B : Set D, B.Nonempty ∧ B ≠ Set.univ ∧ BinaryAbsorbs w Set.univ B) ∨
    (∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsCenter w C) ∨
    PolynomiallyComplete w ∨ IsLinear w := by
  classical
  by_cases hno : NoProperBinaryAbsorber w
  · right
    by_cases hnocenter : NoProperCenter w
    · exact Or.inr (simple_special_wnu_pc_or_linear_of_no_center hw hk hsimple hno hnocenter)
    · left
      unfold NoProperCenter at hnocenter
      push_neg at hnocenter
      obtain ⟨C, hne, hC, hproper⟩ := hnocenter
      exact ⟨C, hne, hproper, hC⟩
  · left
    unfold NoProperBinaryAbsorber at hno
    push_neg at hno
    obtain ⟨B, hne, hB, hproper⟩ := hno
    exact ⟨B, hne, hproper, hB⟩

end ImpDichotomy.CSP.AlgebraicReductions
