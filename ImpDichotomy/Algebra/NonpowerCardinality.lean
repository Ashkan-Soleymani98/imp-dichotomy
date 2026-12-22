import ImpDichotomy.Algebra.NonpowerMinimalRelations

/-!
# The least non-power invariant lies between consecutive powers

The least bad arity is at least two because constants make the smaller
relations full. Its proper projections are full, and its size lies strictly
between |D|^(n-1) and |D|^n, as in Pinsker math/0211420, Corollary 2.1.7.
These facts are derived from an actual bad invariant, not a classifier.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] [Nontrivial D] {m : ℕ}

omit [Nontrivial D] in
theorem nonpower_card_interval
    {R : Set (Fin (m + 1) → D)}
    (hnot : ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e)
    (hproj : ((fun a : Fin (m + 1) → D => fun i => a ((0 : Fin (m + 1)).succAbove i)) '' R) =
      Set.univ) :
    Fintype.card D ^ m < R.ncard ∧ R.ncard < Fintype.card D ^ (m + 1) := by
  classical
  letI : Fintype R := Fintype.ofFinite R
  let project : R → Fin m → D := fun a i => a.val ((0 : Fin (m + 1)).succAbove i)
  have hsurj : Function.Surjective project := by
    intro tail
    have hmem : tail ∈ (fun a : Fin (m + 1) → D =>
        fun i => a ((0 : Fin (m + 1)).succAbove i)) '' R := hproj.symm ▸ Set.mem_univ _
    obtain ⟨a, ha, hat⟩ := hmem
    exact ⟨⟨a, ha⟩, hat⟩
  have hle : Fintype.card D ^ m ≤ R.ncard := by
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_surjective project hsurj
  have hne : R.ncard ≠ Fintype.card D ^ m := fun heq => hnot ⟨m, heq⟩
  have hproper : R ≠ Set.univ := by
    intro heq
    apply hnot
    refine ⟨m + 1, ?_⟩
    rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  exact ⟨lt_of_le_of_ne hle hne.symm, by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
      Set.ncard_lt_card hproper⟩

theorem exists_least_nonpower_full_projection (C : OperationClone D)
    (hc : C.ContainsConstants)
    (hbad : ∃ n : ℕ, ∃ R : Set (Fin n → D), C.Invariant R ∧
      ¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) :
    ∃ m : ℕ, ∃ R : Set (Fin (m + 2) → D), C.Invariant R ∧
      (¬ ∃ e : ℕ, R.ncard = Fintype.card D ^ e) ∧
      (∀ s < m + 2, ∀ S : Set (Fin s → D), C.Invariant S →
        ∃ e : ℕ, S.ncard = Fintype.card D ^ e) ∧
      (∀ s < m + 2, ∀ e : Fin s → Fin (m + 2), Function.Injective e →
        ((fun a : Fin (m + 2) → D => fun i => a (e i)) '' R) = Set.univ) ∧
      Fintype.card D ^ (m + 1) < R.ncard ∧ R.ncard < Fintype.card D ^ (m + 2) := by
  obtain ⟨n, R, hR, hnot, hminimal⟩ := C.exists_least_nonpower_invariant hbad
  have hn : 2 ≤ n := by
    by_contra hsmall
    have hle : n ≤ 1 := by omega
    letI : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hle
    have hdiag := isDiagonal_of_constants_subsingleton (hR.constant_mem C hc)
    have hirr : Irredundant R := fun i j _ => Subsingleton.elim i j
    have hfull := hirr.eq_univ_of_diagonal hdiag
    apply hnot
    refine ⟨n, ?_⟩
    rw [hfull, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hnm : n = m + 2 := by omega
  clear hm
  subst n
  have hprojections := nonpower_proper_projection_full C hc hR hnot hminimal
  have hdelete := hprojections (m + 1) (by omega) (0 : Fin (m + 2)).succAbove
    (Fin.succAbove_right_injective (p := (0 : Fin (m + 2))))
  obtain ⟨hlower, hupper⟩ := nonpower_card_interval hnot hdelete
  exact ⟨m, R, hR, hnot, hminimal, hprojections, hlower, hupper⟩

end ImpDichotomy.Algebra.OperationClone
