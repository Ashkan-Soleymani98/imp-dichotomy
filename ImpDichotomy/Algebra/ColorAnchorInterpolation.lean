import ImpDichotomy.Algebra.ColorExchange

/-!
# Two-anchor color interpolation

Finite iteration of the checked local exchange gives both directions of
Pinsker math/0211420, Lemmas 2.1.26 and 2.1.28. The two fixed anchor rows
agree outside the selected column. All other rows can then be changed
arbitrarily while keeping their value at that column.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [DecidableEq J] {n : ℕ}

theorem color_anchors_iff
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (rows : Fin (n + 1) → J → Fin (n + 1)) (g : J → Fin (n + 1)) (t : J)
    (p q : Fin (n + 1)) (hpq : p ≠ q)
    (haway : ∀ s, s ≠ t → rows p s = g s ∧ rows q s = g s) :
    (fun i => f (rows i)) ∈ R ↔
      (fun i => f (Function.update g t (rows i t))) ∈ R := by
  classical
  let line : Fin (n + 1) → J → Fin (n + 1) := fun i => Function.update g t (rows i t)
  let mix (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) := if i ∈ S then rows i else line i
  have hinterp : ∀ S : Finset (Fin (n + 1)), p ∉ S → q ∉ S →
      ((fun i => f (mix S i)) ∈ R ↔ (fun i => f (line i)) ∈ R) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      simp only [mix, Finset.notMem_empty, if_false]
    | @insert l S hl ih =>
      intro hp hq
      have hpS : p ∉ S := fun h => hp (Finset.mem_insert_of_mem h)
      have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
      have hpl : p ≠ l := fun heq => hp (heq.symm ▸ Finset.mem_insert_self l S)
      have hql : q ≠ l := fun heq => hq (heq.symm ▸ Finset.mem_insert_self l S)
      have hat : rows l t = mix S l t := by
        simp only [mix, if_neg hl, line, Function.update_self]
      have hanchors : ∀ s, s ≠ t →
          mix S p s = mix S l s ∧ mix S q s = mix S l s := by
        intro s hs
        simp only [mix, if_neg hpS, if_neg hqS, if_neg hl, line, Function.update_of_ne hs]
        exact ⟨trivial, trivial⟩
      have hexchange := color_exchange_iff hrefl hsym hhomo hf (mix S) t (rows l)
        p q l hpq hpl hql hat hanchors
      have heq : Function.update (mix S) l (rows l) = mix (insert l S) := by
        funext i
        by_cases hil : i = l
        · subst i
          simp only [Function.update_self, mix, Finset.mem_insert_self, if_pos]
        · simp only [Function.update_of_ne hil, mix, Finset.mem_insert, hil, false_or]
      rw [heq] at hexchange
      exact hexchange.trans (ih hpS hqS)
  let S := Finset.univ.filter (fun i : Fin (n + 1) => i ≠ p ∧ i ≠ q)
  have hpS : p ∉ S := by simp [S]
  have hqS : q ∉ S := by simp [S]
  have hlinep : line p = rows p := by
    funext s
    by_cases hs : s = t
    · subst s
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hs _ _).trans (haway s hs).1.symm
  have hlineq : line q = rows q := by
    funext s
    by_cases hs : s = t
    · subst s
      exact Function.update_self _ _ _
    · exact (Function.update_of_ne hs _ _).trans (haway s hs).2.symm
  have hfinal : mix S = rows := by
    funext i
    by_cases hip : i = p
    · subst i
      simp only [mix, if_neg hpS, hlinep]
    by_cases hiq : i = q
    · subst i
      simp only [mix, if_neg hqS, hlineq]
    have hiS : i ∈ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hip, hiq⟩
    simp only [mix, if_pos hiS]
  simpa only [hfinal, line] using hinterp S hpS hqS

end ImpDichotomy.Algebra.OperationClone
