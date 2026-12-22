import ImpDichotomy.Algebra.MaximalReflexiveCenters

/-!
# Replacement-element form of homogeneity

The common-extension definition is equivalent to the usual replacement
criterion used in Pinsker math/0211420 after Lemma 2.1.15. A map from n
positions into n+1 positions misses a coordinate, so arbitrary selections
reduce to the coordinate-update criterion.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n : ℕ}

theorem exists_coordinate_not_in_range (e : Fin n → Fin (n + 1)) :
    ∃ j, ∀ q, e q ≠ j := by
  classical
  have hnot : ¬ Function.Surjective e := by
    intro hsurj
    have hle := Fintype.card_le_of_surjective e hsurj
    simp only [Fintype.card_fin] at hle
    omega
  unfold Function.Surjective at hnot
  push_neg at hnot
  exact hnot

theorem mem_commonExtension_of_replacements
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    {a : Fin (n + 1) → D} {z : D}
    (hreplace : ∀ j, Function.update a j z ∈ R) :
    a ∈ commonExtension R (Fin (n + 1)) := by
  classical
  refine ⟨z, ?_⟩
  intro e
  obtain ⟨j, hj⟩ := exists_coordinate_not_in_range e
  have hmem := hrefl.coordinate_map hsym (hreplace j) (Fin.cons j e)
  have heq : (fun q => Function.update a j z ((Fin.cons j e : Fin (n + 1) → Fin (n + 1)) q)) =
      Fin.cons z (fun q => a (e q)) := by
    funext q
    refine Fin.cases ?_ (fun q => ?_) q
    · exact Function.update_self _ _ _
    · exact Function.update_of_ne (hj q) _ _
  exact heq ▸ hmem

theorem homogeneous_mem_of_replacements
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    {a : Fin (n + 1) → D} {z : D}
    (hreplace : ∀ j, Function.update a j z ∈ R) : a ∈ R :=
  hhomo ▸ mem_commonExtension_of_replacements hrefl hsym hreplace

theorem noninjective_tuple_factor {a : Fin (n + 1) → D} (ha : ¬ Function.Injective a) :
    ∃ b : Fin n → D, ∃ e : Fin (n + 1) → Fin n, a = fun q => b (e q) := by
  classical
  unfold Function.Injective at ha
  push_neg at ha
  obtain ⟨i, j, heq, hij⟩ := ha
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hij
  let b : Fin n → D := fun q => a (j.succAbove q)
  let e : Fin (n + 1) → Fin n := Fin.insertNth j i₀ id
  refine ⟨b, e, ?_⟩
  funext q
  by_cases hq : q = j
  · subst q
    simpa only [e, b, Fin.insertNth_apply_same, hi₀] using heq.symm
  · obtain ⟨q₀, hq₀⟩ := Fin.exists_succAbove_eq hq
    subst q
    simp only [e, b, Fin.insertNth_apply_succAbove, id_eq]

end ImpDichotomy.Algebra.OperationClone
