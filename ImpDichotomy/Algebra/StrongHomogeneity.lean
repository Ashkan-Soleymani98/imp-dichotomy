import ImpDichotomy.Algebra.PairedExtensions

/-!
# Strong homogeneity of a maximal homogeneous invariant

Pinsker math/0211420, Lemmas 2.1.16--2.1.19. The paired-extension relation
is used directly. If it were full, its witness on the identity tuple would
permit replacement of every coordinate and force the original relation
to be full. Thus its fixed point gives the actual strong-homogeneity rule.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n : ℕ}

def StronglyHomogeneous (R : Set (Fin (n + 1) → D)) : Prop :=
  ∀ a v : Fin (n + 1) → D, v ∈ R →
    (∀ i j, i ≠ j → Function.update a i (v j) ∈ R) → a ∈ R

theorem stronglyHomogeneous_of_pairedExtension_eq
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hfixed : pairedExtension R (Fin (n + 1)) = R) : StronglyHomogeneous R := by
  classical
  intro a v hv hreplace
  rw [← hfixed]
  refine ⟨v, fun e => hrefl.coordinate_map hsym hv e, ?_⟩
  intro e p q hpq
  obtain ⟨j, hj⟩ := exists_coordinate_not_in_range (fun r => e (q.succAbove r))
  have hoff (r : Fin (n + 1)) (hrq : r ≠ q) : e r ≠ j := by
    obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hrq
    exact hr₀ ▸ hj r₀
  have hmem := hrefl.coordinate_map hsym (hreplace j (e p) (Ne.symm (hoff p hpq)))
    (Function.update e q j)
  have heq : (fun r => Function.update a j (v (e p)) (Function.update e q j r)) =
      Function.update (fun r => a (e r)) q (v (e p)) := by
    funext r
    by_cases hrq : r = q
    · subst r
      rw [Function.update_self q j e, Function.update_self j (v (e p)) a, Function.update_self]
    · rw [Function.update_of_ne hrq j e,
        Function.update_of_ne (hoff r hrq) (v (e p)) a, Function.update_of_ne hrq]
  exact heq ▸ hmem

theorem full_of_identity_mem_pairedExtension
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    (hid : (fun x : D => x) ∈ pairedExtension R D) : R = Set.univ := by
  classical
  obtain ⟨b, hb, hpair⟩ := hid
  apply Set.Subset.antisymm (Set.subset_univ _)
  intro a _
  let mix (S : Finset (Fin (n + 1))) : Fin (n + 1) → D :=
    fun i => if i ∈ S then a i else b (a i)
  have hmixed : ∀ S : Finset (Fin (n + 1)), mix S ∈ R := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact hb a
    | @insert j S hj ih =>
      apply homogeneous_mem_of_replacements hrefl hsym hhomo (z := b (a j))
      intro q
      by_cases hqj : q = j
      · subst q
        have heq : Function.update (mix (insert j S)) j (b (a j)) = mix S := by
          funext i
          by_cases hij : i = j
          · subst i
            simp only [Function.update_self, mix, if_neg hj]
          · simp only [Function.update_of_ne hij, mix, Finset.mem_insert, hij, false_or]
        exact heq.symm ▸ ih
      · have hmem := hpair (mix (insert j S)) j q (Ne.symm hqj)
        simpa only [mix, Finset.mem_insert_self, if_pos] using hmem
  have hfinal := hmixed Finset.univ
  simpa only [mix, Finset.mem_univ, if_pos] using hfinal

theorem IsMaximalReflexiveInvariant.stronglyHomogeneous_of_homogeneous [Fintype D]
    {C : OperationClone D} {R : Set (Fin (n + 1) → D)}
    (hR : C.IsMaximalReflexiveInvariant R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) : StronglyHomogeneous R := by
  rcases hR.pairedExtension_eq_or_full with hfixed | hfull
  · exact stronglyHomogeneous_of_pairedExtension_eq hR.reflexive hR.symmetric hfixed
  · exfalso
    have hbound := hR.reflexive.arity_le_of_proper hR.proper
    have hcardfull := hR.pairedExtension_full_of_ge hfull (Fintype.card D) hbound
    have hmem : (fun q : Fin (Fintype.card D) => (Fintype.equivFin D).symm q) ∈
        pairedExtension R (Fin (Fintype.card D)) := hcardfull.symm ▸ Set.mem_univ _
    have hid : (fun x : D => x) ∈ pairedExtension R D := by
      have hout := pairedExtension_coordinate_map hmem (Fintype.equivFin D)
      simpa only [Equiv.symm_apply_apply] using hout
    exact hR.proper (full_of_identity_mem_pairedExtension hR.reflexive hR.symmetric hhomo hid)

end ImpDichotomy.Algebra.OperationClone
