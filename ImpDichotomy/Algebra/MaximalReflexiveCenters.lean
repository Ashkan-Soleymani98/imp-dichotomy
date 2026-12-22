import ImpDichotomy.Algebra.MaximalReflexiveRelations

/-!
# A maximal symmetric reflexive invariant is central or homogeneous

Pinsker math/0211420, Lemmas 2.1.14--2.1.15. Full common-extension relations
in one arity make the next arity totally reflexive by factoring out a
repeated coordinate. Maximality then propagates fullness to the carrier.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {r m : ℕ}

theorem commonExtension_reflexive_of_previous_full
    {R : Set (Fin (r + 1) → D)}
    (hfull : commonExtension R (Fin m) = Set.univ) :
    TotallyReflexive (commonExtension R (Fin (m + 1))) := by
  classical
  intro a hnoninj
  unfold Function.Injective at hnoninj
  push_neg at hnoninj
  obtain ⟨i, j, heq, hij⟩ := hnoninj
  obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hij
  let b : Fin m → D := fun q => a (j.succAbove q)
  let e : Fin (m + 1) → Fin m := Fin.insertNth j i₀ id
  have hb : b ∈ commonExtension R (Fin m) := hfull.symm ▸ Set.mem_univ _
  have hout := commonExtension_coordinate_map hb e
  have hequal : (fun q => b (e q)) = a := by
    funext q
    by_cases hq : q = j
    · subst q
      simpa only [e, b, Fin.insertNth_apply_same, hi₀] using heq
    · obtain ⟨q₀, hq₀⟩ := Fin.exists_succAbove_eq hq
      subst q
      simp only [e, b, Fin.insertNth_apply_succAbove, id_eq]
  exact hequal ▸ hout

theorem IsMaximalReflexiveInvariant.commonExtension_full_of_ge
    {C : OperationClone D} {R : Set (Fin (r + 1) → D)}
    (hR : C.IsMaximalReflexiveInvariant R)
    (hfull : commonExtension R (Fin (r + 1)) = Set.univ) :
    ∀ m, r + 1 ≤ m → commonExtension R (Fin m) = Set.univ := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hfull
  | succ m hm ih =>
    exact hR.maximal_arity (m + 1) (by omega) _ (commonExtension_invariant C hR.invariant _)
      (commonExtension_reflexive_of_previous_full ih) (commonExtension_symmetric R _)

theorem IsMaximalReflexiveInvariant.center_nonempty_of_extension_full [Fintype D]
    {C : OperationClone D} {R : Set (Fin (r + 1) → D)}
    (hR : C.IsMaximalReflexiveInvariant R)
    (hfull : commonExtension R (Fin (r + 1)) = Set.univ) :
    (fullRowCenter R).Nonempty := by
  have hbound := hR.reflexive.arity_le_of_proper hR.proper
  have hcardfull := hR.commonExtension_full_of_ge hfull (Fintype.card D) hbound
  have hcarrier := commonExtension_reindex_full (Fintype.equivFin D).symm hcardfull
  exact center_nonempty_of_commonExtension_full hcarrier

theorem IsMaximalReflexiveInvariant.homogeneous_or_center [Fintype D]
    {C : OperationClone D} {R : Set (Fin (r + 1) → D)}
    (hR : C.IsMaximalReflexiveInvariant R) :
    commonExtension R (Fin (r + 1)) = R ∨
      ((fullRowCenter R).Nonempty ∧ fullRowCenter R ≠ Set.univ) := by
  rcases hR.commonExtension_eq_or_full with heq | hfull
  · exact Or.inl heq
  · exact Or.inr ⟨hR.center_nonempty_of_extension_full hfull,
      fullRowCenter_ne_univ_of_proper hR.proper⟩

end ImpDichotomy.Algebra.OperationClone
