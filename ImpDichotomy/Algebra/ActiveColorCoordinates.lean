import ImpDichotomy.Algebra.ColorLineDichotomy

/-!
# Active color coordinates determine the fibers

Pinsker math/0211420, Lemmas 2.1.30--2.1.31. Two anchors and total
reflexivity separate outputs at an active color coordinate. Conversely,
finite coordinate replacement shows agreement on all active coordinates
forces equal outputs.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [DecidableEq J] {n : ℕ}

def ActiveColorColumn (f : (J → Fin (n + 1)) → D) (t : J) : Prop :=
  ¬ ∀ g : J → Fin (n + 1), ∀ u v,
    f (Function.update g t u) = f (Function.update g t v)

theorem color_outputs_ne_of_line_outside
    {R : Set (Fin (n + 1) → D)} (hrefl : TotallyReflexive R) (hsym : TotallySymmetric R)
    (hhomo : commonExtension R (Fin (n + 1)) = R) (hh : 3 ≤ n + 1)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (a b : J → Fin (n + 1)) (t : J) (hab : a t ≠ b t)
    (hline : (fun c => f (Function.update a t c)) ∉ R) : f a ≠ f b := by
  classical
  let p := a t
  let q := b t
  obtain ⟨r, hrp, hrq⟩ := Fin.exists_ne_and_ne_of_two_lt p q (by omega)
  let rows : Fin (n + 1) → J → Fin (n + 1) :=
    Function.update (Function.update (fun i => Function.update b t i) p a) r (Function.update a t r)
  have haway : ∀ s, s ≠ t → rows p s = a s ∧ rows r s = a s := by
    intro s hs
    simp only [rows, Function.update_of_ne (Ne.symm hrp), Function.update_self,
      Function.update_of_ne hs]
    exact ⟨trivial, trivial⟩
  have hpattern (i : Fin (n + 1)) : rows i t = i := by
    by_cases hir : i = r
    · subst i
      simp only [rows, Function.update_self]
    by_cases hip : i = p
    · subst i
      simp only [rows, Function.update_of_ne (Ne.symm hrp), Function.update_self, p]
    · simp only [rows, Function.update_of_ne hir, Function.update_of_ne hip, Function.update_self]
  have hout : (fun i => f (rows i)) ∉ R := by
    intro hmem
    have hmem' := (color_anchors_iff hrefl hsym hhomo hf rows a t p r (Ne.symm hrp) haway).mp hmem
    exact hline (by simpa only [hpattern] using hmem')
  have hinj : Function.Injective (fun i => f (rows i)) := by
    by_contra hnot
    exact hout (hrefl _ hnot)
  have hp : rows p = a := by simp only [rows, Function.update_of_ne (Ne.symm hrp), Function.update_self]
  have hq : rows q = b := by
    have hqp : q ≠ p := Ne.symm hab
    change Function.update (Function.update (fun i => Function.update b t i) p a) r
      (Function.update a t r) q = b
    rw [Function.update_apply, if_neg (Ne.symm hrq), Function.update_apply, if_neg hqp]
    exact Function.update_eq_self t b
  intro heq
  apply hab
  apply hinj (a₁ := p) (a₂ := q)
  change f (rows p) = f (rows q)
  rw [hp, hq]
  exact heq

theorem eq_of_agree_on_active [Fintype J]
    (f : (J → Fin (n + 1)) → D) (a b : J → Fin (n + 1))
    (hab : ∀ t, ActiveColorColumn f t → a t = b t) : f a = f b := by
  classical
  let mix (S : Finset J) : J → Fin (n + 1) := fun t => if t ∈ S then b t else a t
  have hmixed : ∀ S : Finset J, f (mix S) = f a := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [mix, Finset.notMem_empty, if_false]
    | @insert t S ht ih =>
      have heq : mix (insert t S) = Function.update (mix S) t (b t) := by
        funext s
        by_cases hst : s = t
        · subst s
          simp only [mix, Finset.mem_insert_self, if_pos, Function.update_self]
        · simp only [mix, Finset.mem_insert, hst, false_or, Function.update_of_ne hst]
      rw [heq]
      by_cases hactive : ActiveColorColumn f t
      · have hval : b t = mix S t := by simpa only [mix, if_neg ht] using (hab t hactive).symm
        rw [hval, Function.update_eq_self]
        exact ih
      · have hinactive : ∀ g : J → Fin (n + 1), ∀ u v,
            f (Function.update g t u) = f (Function.update g t v) := Classical.not_not.mp hactive
        calc
          f (Function.update (mix S) t (b t)) = f (Function.update (mix S) t (mix S t)) :=
            hinactive (mix S) (b t) (mix S t)
          _ = f (mix S) := by rw [Function.update_eq_self]
          _ = f a := ih
  have hfinal := hmixed Finset.univ
  have heq : f b = f a := by simpa only [mix, Finset.mem_univ, if_pos] using hfinal
  exact heq.symm

end ImpDichotomy.Algebra.OperationClone
