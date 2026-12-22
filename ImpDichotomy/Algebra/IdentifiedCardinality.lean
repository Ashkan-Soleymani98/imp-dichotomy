import ImpDichotomy.Algebra.CoordinateHyperplanes

/-!
# Sizes after identifying two coordinates

In the least non-power arity, a coordinate identification has one of the
two adjacent power cardinalities. The lower bound uses a full deletion
projection and the upper bound uses the full equality hyperplane. This is
the counting input of Pinsker math/0211420, Lemma 2.1.8.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] {n : ℕ}

omit [Fintype D] in
theorem identified_projection_surjective
    {R : Set (Fin (n + 2) → D)} (i j k : Fin (n + 2))
    (i₀ j₀ : Fin (n + 1)) (hi₀ : k.succAbove i₀ = i) (hj₀ : k.succAbove j₀ = j)
    (hproj : ((fun a : Fin (n + 2) → D => fun q => a (k.succAbove q)) '' R) =
      Set.univ) :
    Function.Surjective (fun a : ↥(R ∩ coordinateHyperplane i j) =>
        (⟨fun q => a.val (k.succAbove q), by
          change a.val (k.succAbove i₀) = a.val (k.succAbove j₀)
          rw [hi₀, hj₀]
          exact a.property.2⟩ :
          coordinateHyperplane (D := D) i₀ j₀)) := by
  classical
  intro a
  have hamem : a.val ∈ (fun b : Fin (n + 2) → D => fun q => b (k.succAbove q)) '' R :=
    hproj.symm ▸ Set.mem_univ _
  obtain ⟨b, hb, hba⟩ := hamem
  have hbij : b i = b j := by
    rw [← hi₀, ← hj₀]
    exact (congrFun hba i₀).trans (a.property.trans (congrFun hba j₀).symm)
  refine ⟨⟨b, hb, hbij⟩, ?_⟩
  exact Subtype.ext hba

theorem identified_card_lower_bound
    {R : Set (Fin (n + 2) → D)} (i j k : Fin (n + 2))
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hproj : ((fun a : Fin (n + 2) → D => fun q => a (k.succAbove q)) '' R) =
      Set.univ) :
    Fintype.card D ^ n ≤ (R ∩ coordinateHyperplane i j).ncard := by
  classical
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hki.symm
  obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq hkj.symm
  have hsurj := identified_projection_surjective i j k i₀ j₀ hi₀ hj₀ hproj
  have hij₀ : i₀ ≠ j₀ := by
    intro heq
    exact hij (hi₀.symm.trans ((congrArg k.succAbove heq).trans hj₀))
  letI : Fintype ↥(R ∩ coordinateHyperplane i j) := Fintype.ofFinite _
  letI : Fintype (coordinateHyperplane (D := D) i₀ j₀) := Fintype.ofFinite _
  have hle := Fintype.card_le_of_surjective _ hsurj
  have hcard := coordinateHyperplane_ncard (D := D) i₀ j₀ hij₀
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcard
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hcard] using hle

theorem identified_card_two_values [Nontrivial D]
    (C : OperationClone D) {R : Set (Fin (n + 2) → D)} (hR : C.Invariant R)
    (hminimal : ∀ m < n + 2, ∀ S : Set (Fin m → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e)
    (i j k : Fin (n + 2)) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hproj : ((fun a : Fin (n + 2) → D => fun q => a (k.succAbove q)) '' R) =
      Set.univ) :
    (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ n ∨
      (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ (n + 1) := by
  have hbase : 1 < Fintype.card D := Fintype.one_lt_card
  have hlower := identified_card_lower_bound i j k hij hki hkj hproj
  have hupper : (R ∩ coordinateHyperplane i j).ncard ≤ Fintype.card D ^ (n + 1) := by
    rw [← coordinateHyperplane_ncard i j hij]
    exact Set.ncard_le_ncard Set.inter_subset_right
  obtain ⟨e, he⟩ := identified_nonpower_invariant_card_power C hR hminimal i j hij
  rw [he] at hlower hupper
  have hne : n ≤ e := (Nat.pow_le_pow_iff_right hbase).mp hlower
  have hen : e ≤ n + 1 := (Nat.pow_le_pow_iff_right hbase).mp hupper
  have hor : e = n ∨ e = n + 1 := by omega
  rcases hor with h | h
  · left
    simpa only [h] using he
  · right
    simpa only [h] using he

end ImpDichotomy.Algebra.OperationClone
