import ImpDichotomy.Algebra.IdentifiedCardinality

/-!
# Propagating full coordinate-identification slices

Pinsker math/0211420, Lemma 2.1.8: a full equality hyperplane forces the
other equality hyperplanes to be full once all three-coordinate projections
are full. The local argument below isolates the exact distinguishing tuple
needed, rather than hiding any relation-type classification hypothesis.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} [Fintype D] {n : ℕ}

theorem identified_eq_hyperplane_of_max_card
    {R : Set (Fin (n + 1) → D)} {i j : Fin (n + 1)} (hij : i ≠ j)
    (hcard : (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ n) :
    R ∩ coordinateHyperplane i j = coordinateHyperplane i j := by
  apply Set.eq_of_subset_of_ncard_le Set.inter_subset_right
  rw [hcard, coordinateHyperplane_ncard i j hij]

theorem identified_card_max_of_witness
    {R : Set (Fin (n + 2) → D)} (i j k : Fin (n + 2))
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (hijmax : (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ (n + 1))
    (hikvalues : (R ∩ coordinateHyperplane i k).ncard = Fintype.card D ^ n ∨
      (R ∩ coordinateHyperplane i k).ncard = Fintype.card D ^ (n + 1))
    (hwitness : ∃ a ∈ R, a i = a k ∧ a i ≠ a j) :
    (R ∩ coordinateHyperplane i k).ncard = Fintype.card D ^ (n + 1) := by
  rcases hikvalues with hsmall | hlarge
  · exfalso
    have hfull := identified_eq_hyperplane_of_max_card hij hijmax
    let T : Set (Fin (n + 2) → D) := {a | a i = a j ∧ a i = a k}
    have hsubset : T ⊆ R ∩ coordinateHyperplane i k := by
      intro a ha
      refine ⟨?_, ha.2⟩
      have ha' : a ∈ R ∩ coordinateHyperplane i j := hfull.symm ▸ ha.1
      exact ha'.1
    have hTcard : T.ncard = Fintype.card D ^ n := tripleHyperplane_ncard i j k hij hik hkj
    have heq : T = R ∩ coordinateHyperplane i k :=
      Set.eq_of_subset_of_ncard_le hsubset (by rw [hsmall, hTcard])
    obtain ⟨a, ha, hak, haj⟩ := hwitness
    have haT : a ∈ T := heq.symm ▸ (show a ∈ R ∩ coordinateHyperplane i k from ⟨ha, hak⟩)
    exact haj haT.1
  · exact hlarge

omit [Fintype D] in
theorem triple_projection_distinguishing_tuple [Nontrivial D]
    {R : Set (Fin (n + 1) → D)} (i j k : Fin (n + 1))
    (hfull : ((fun a : Fin (n + 1) → D => ![a i, a j, a k]) '' R) = Set.univ) :
    ∃ a ∈ R, a i = a k ∧ a i ≠ a j := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  have hmem : ![x, y, x] ∈ (fun a : Fin (n + 1) → D => ![a i, a j, a k]) '' R :=
    hfull.symm ▸ Set.mem_univ _
  obtain ⟨a, ha, heq⟩ := hmem
  have hi := congrFun heq 0
  have hj := congrFun heq 1
  have hk := congrFun heq 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hi hj hk
  exact ⟨a, ha, hi.trans hk.symm, by simpa only [hi, hj] using hxy⟩

omit [Fintype D] in
theorem coordinateHyperplane_comm (i j : Fin (n + 1)) :
    coordinateHyperplane (D := D) i j = coordinateHyperplane j i := by
  ext a
  exact eq_comm

theorem identified_max_propagates [Nontrivial D]
    (C : OperationClone D) {R : Set (Fin (n + 4) → D)} (hR : C.Invariant R)
    (hminimal : ∀ m < n + 4, ∀ S : Set (Fin m → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e)
    (hproj : ∀ m < n + 4, ∀ e : Fin m → Fin (n + 4), Function.Injective e →
      ((fun a : Fin (n + 4) → D => fun q => a (e q)) '' R) = Set.univ)
    (i j k : Fin (n + 4)) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
    (hmax : (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ (n + 3)) :
    (R ∩ coordinateHyperplane i k).ncard = Fintype.card D ^ (n + 3) := by
  have htripleinj : Function.Injective (![i, j, k] : Fin 3 → Fin (n + 4)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have htriple := hproj 3 (by omega) ![i, j, k] htripleinj
  have htriple' : ((fun a : Fin (n + 4) → D => ![a i, a j, a k]) '' R) = Set.univ := by
    convert htriple using 1
    congr 1
    funext a q
    fin_cases q <;> rfl
  have hvalues := identified_card_two_values C hR hminimal i k j hik hij.symm hkj.symm
    (hproj (n + 3) (by omega) j.succAbove (Fin.succAbove_right_injective (p := j)))
  exact identified_card_max_of_witness i j k hij hik hkj hmax hvalues
    (triple_projection_distinguishing_tuple i j k htriple')

theorem identified_all_max_of_one [Nontrivial D]
    (C : OperationClone D) {R : Set (Fin (n + 4) → D)} (hR : C.Invariant R)
    (hminimal : ∀ m < n + 4, ∀ S : Set (Fin m → D), C.Invariant S →
      ∃ e : ℕ, S.ncard = Fintype.card D ^ e)
    (hproj : ∀ m < n + 4, ∀ e : Fin m → Fin (n + 4), Function.Injective e →
      ((fun a : Fin (n + 4) → D => fun q => a (e q)) '' R) = Set.univ)
    (i j : Fin (n + 4)) (hij : i ≠ j)
    (hmax : (R ∩ coordinateHyperplane i j).ncard = Fintype.card D ^ (n + 3)) :
    ∀ a b : Fin (n + 4), a ≠ b →
      (R ∩ coordinateHyperplane a b).ncard = Fintype.card D ^ (n + 3) := by
  have hstar (a : Fin (n + 4)) (hia : i ≠ a) :
      (R ∩ coordinateHyperplane i a).ncard = Fintype.card D ^ (n + 3) := by
    by_cases haj : a = j
    · exact haj.symm ▸ hmax
    · exact identified_max_propagates C hR hminimal hproj i j a hij hia haj hmax
  intro a b hab
  by_cases hai : a = i
  · subst a
    exact hstar b hab
  have hamax : (R ∩ coordinateHyperplane a i).ncard = Fintype.card D ^ (n + 3) := by
    rw [coordinateHyperplane_comm a i]
    exact hstar a (Ne.symm hai)
  by_cases hbi : b = i
  · exact hbi.symm ▸ hamax
  · exact identified_max_propagates C hR hminimal hproj a i b hai hab hbi hamax

end ImpDichotomy.Algebra.OperationClone
