import ImpDichotomy.CSP.BinaryReflexiveCenters

/-!
# Only the ternary non-power case remains without a proper center

Constants make every binary polynomial invariant reflexive. The proved
common-successor argument gives a proper center unless that relation is
equality or full. In particular every binary invariant has power size.
-/

namespace ImpDichotomy.CSP.AlgebraicReductions

open Algebra Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {k : ℕ}

theorem binary_polynomial_invariant_trivial_of_no_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 2 → D)} (hR : (OperationClone.polynomial w).Invariant R) :
    R = coordinateHyperplane 0 1 ∨ R = Set.univ := by
  obtain ⟨hclosed, hconst⟩ := (polynomial_invariant_iff w R).mp hR
  have hdiag (d : D) : ![d, d] ∈ R := by
    have heq : ![d, d] = fun _ : Fin 2 => d := by funext q; fin_cases q <;> rfl
    exact heq.symm ▸ hconst d
  by_cases hfull : R = Set.univ
  · exact Or.inr hfull
  by_cases heq : R = coordinateHyperplane 0 1
  · exact Or.inl heq
  obtain ⟨C, hne, hproperC, hC⟩ :=
    exists_proper_center_of_binary_reflexive hw hk hsimple hno hclosed hdiag hfull heq
  exact False.elim (hproperC (hnocenter C hne hC))

theorem binary_polynomial_invariant_card_power_of_no_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w) (hnocenter : NoProperCenter w)
    {R : Set (Fin 2 → D)} (hR : (OperationClone.polynomial w).Invariant R) :
    ∃ e : ℕ, R.ncard = Fintype.card D ^ e := by
  rcases binary_polynomial_invariant_trivial_of_no_center hw hk hsimple hno hnocenter hR with heq | hfull
  · refine ⟨1, ?_⟩
    rw [heq, coordinateHyperplane_ncard 0 1 (by decide)]
  · refine ⟨2, ?_⟩
    rw [hfull, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

theorem nonpower_ternary_or_center
    {w : (Fin k → D) → D} (hw : IsSpecialWeakNearUnanimity w) (hk : 2 ≤ k)
    (hsimple : IsSimple w) (hno : NoProperBinaryAbsorber w)
    (hbad : ∃ n : ℕ, ∃ R : Set (Fin n → D),
      (OperationClone.polynomial w).Invariant R ∧
        ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) :
    (∃ R : Set (Fin 3 → D), (OperationClone.polynomial w).Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∨
    (∃ C : Set D, C.Nonempty ∧ C ≠ Set.univ ∧ IsCenter w C) := by
  rcases nonpower_binary_or_ternary_or_center hw hk hsimple hno hbad with hbinary | hternary | hcenter
  · obtain ⟨R, hR, hnot⟩ := hbinary
    right
    obtain ⟨hclosed, hconst⟩ := (polynomial_invariant_iff w R).mp hR
    apply exists_proper_center_of_binary_reflexive hw hk hsimple hno hclosed
    · intro d
      have heq : ![d, d] = fun _ : Fin 2 => d := by funext q; fin_cases q <;> rfl
      exact heq.symm ▸ hconst d
    · intro hfull
      apply hnot
      refine ⟨2, ?_⟩
      rw [hfull, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
    · intro heq
      exact hnot ⟨1, heq ▸ coordinateHyperplane_ncard 0 1 (by decide)⟩
  · exact Or.inl hternary
  · exact Or.inr hcenter

end ImpDichotomy.CSP.AlgebraicReductions
