import ImpDichotomy.Algebra.CoordinateHyperplanes

/-! A proper relation of power size containing a full equality slice is that slice. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {n : ℕ}

theorem eq_hyperplane_of_power_and_full_slice
    {R : Set (Fin (n + 1) → D)} (hproper : R ≠ Set.univ)
    (hpower : ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (i j : Fin (n + 1)) (hij : i ≠ j) (hsubset : coordinateHyperplane i j ⊆ R) :
    R = coordinateHyperplane i j := by
  have hbase : 1 < Fintype.card D := Fintype.one_lt_card
  have hlower : Fintype.card D ^ n ≤ R.ncard := by
    rw [← coordinateHyperplane_ncard (D := D) i j hij]
    exact Set.ncard_le_ncard hsubset
  have hupper : R.ncard < Fintype.card D ^ (n + 1) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      Set.ncard_lt_card hproper
  obtain ⟨e, he⟩ := hpower
  rw [he] at hlower hupper
  have hne : n ≤ e := (Nat.pow_le_pow_iff_right hbase).mp hlower
  have hen : e < n + 1 := (Nat.pow_lt_pow_iff_right hbase).mp hupper
  have hen' : e = n := by omega
  have hcard : R.ncard = (coordinateHyperplane (D := D) i j).ncard := by
    rw [he, hen', coordinateHyperplane_ncard i j hij]
  exact (Set.eq_of_subset_of_ncard_le hsubset hcard.le).symm

end ImpDichotomy.Algebra.OperationClone
