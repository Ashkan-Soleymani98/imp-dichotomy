import ImpDichotomy.Algebra.IndistinguishablePairs

/-!
# Saturation by indistinguishability

Pinsker math/0211420, Lemmas 2.1.20--2.1.21. A homogeneous relation is
unchanged when any coordinate is replaced by an indistinguishable element.
Finite replacement gives exact saturation by the actual congruence, which
allows the regular-relation argument to pass to its quotient without any
simplicity hypothesis.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D : Type} {n : ℕ}

theorem Indistinguishable.update_mem
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    {row : Fin (n + 1) → D} (hrow : row ∈ R) (j : Fin (n + 1)) {b : D}
    (hab : Indistinguishable R (row j) b) : Function.update row j b ∈ R := by
  classical
  apply homogeneous_mem_of_replacements hrefl hsym hhomo (z := row j)
  intro q
  by_cases hqj : q = j
  · subst q
    simpa only [Function.update_idem, Function.update_eq_self] using hrow
  · apply hab.symm _ j q (Ne.symm hqj)
    · rw [Function.update_of_ne (Ne.symm hqj), Function.update_self]
    · exact Function.update_self _ _ _

theorem indistinguishable_saturation
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    {row row' : Fin (n + 1) → D}
    (hrel : ∀ j, Indistinguishable R (row j) (row' j)) : row ∈ R ↔ row' ∈ R := by
  classical
  have forward : ∀ a b : Fin (n + 1) → D,
      (∀ j, Indistinguishable R (a j) (b j)) → a ∈ R → b ∈ R := by
    intro a b hab ha
    let mix (S : Finset (Fin (n + 1))) : Fin (n + 1) → D :=
      fun j => if j ∈ S then b j else a j
    have hmixed : ∀ S : Finset (Fin (n + 1)), mix S ∈ R := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa only [mix, Finset.notMem_empty, if_false] using ha
      | @insert j S hj ih =>
        have hE : Indistinguishable R (mix S j) (b j) := by
          simpa only [mix, if_neg hj] using hab j
        have hmem := hE.update_mem hrefl hsym hhomo ih j
        have heq : Function.update (mix S) j (b j) = mix (insert j S) := by
          funext q
          by_cases hqj : q = j
          · subst q
            simp only [Function.update_self, mix, Finset.mem_insert_self, if_pos]
          · simp only [Function.update_of_ne hqj, mix, Finset.mem_insert, hqj, false_or]
        exact heq ▸ hmem
    simpa only [mix, Finset.mem_univ, if_pos] using hmixed Finset.univ
  exact ⟨forward row row' hrel, forward row' row (fun j => (hrel j).symm)⟩

end ImpDichotomy.Algebra.OperationClone
