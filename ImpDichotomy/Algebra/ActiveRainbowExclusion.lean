import ImpDichotomy.Algebra.ActiveColorCoding
import ImpDichotomy.Algebra.StrongHomogeneity

/-!
# A rainbow active column forces an excluded tuple

Pinsker math/0211420, Lemma 2.1.33. Strong homogeneity replaces each
coordinate of an excluded color line by a differently colored input.
Each single replacement has a repeated color in the selected column and
two unchanged equal entries in every other column.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {D J : Type} [DecidableEq J] {n : ℕ}

theorem color_rainbow_output_not_mem
    {R : Set (Fin (n + 1) → D)} (hsym : TotallySymmetric R)
    (hstrong : StronglyHomogeneous R) (hh : 3 ≤ n + 1)
    {f : (J → Fin (n + 1)) → D} (hf : PreservesNonRainbow f R)
    (t : J) (g : J → Fin (n + 1))
    (hline : (fun c => f (Function.update g t c)) ∉ R)
    (rows : Fin (n + 1) → J → Fin (n + 1))
    (hrainbow : Function.Injective (fun i => rows i t)) :
    (fun i => f (rows i)) ∉ R := by
  classical
  let colors : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective (fun i => rows i t)
    ⟨hrainbow, Finite.surjective_of_injective hrainbow⟩
  let board := fun i => rows (colors.symm i)
  have hcolors (i : Fin (n + 1)) : board i t = i := colors.apply_symm_apply i
  intro hmem
  have hboard : (fun i => f (board i)) ∈ R := hsym _ hmem colors.symm
  apply hline
  apply hstrong _ _ hboard
  intro i j hij
  let replacement := Function.update (fun c => Function.update g t c) i (board j)
  have hpres : (fun c => f (replacement c)) ∈ R := by
    apply hf
    intro s
    by_cases hs : s = t
    · subst s
      intro hinj
      apply hij
      apply hinj
      simp only [replacement, Function.update_self, Function.update_of_ne (Ne.symm hij)]
      exact hcolors j
    · obtain ⟨q, hqi, hqj⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by omega)
      intro hinj
      apply hqj
      apply hinj
      simp only [replacement, Function.update_of_ne hqi,
        Function.update_of_ne (Ne.symm hij), Function.update_of_ne hs]
  convert hpres using 1
  funext c
  by_cases hci : c = i <;> simp only [replacement, Function.update_apply, hci, if_true, if_false]

end ImpDichotomy.Algebra.OperationClone
