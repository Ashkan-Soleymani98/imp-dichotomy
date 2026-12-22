import ImpDichotomy.Algebra.LinearAbsorption

/-! A zero-preserving homomorphism of nonunary sum operations is additive. -/

namespace ImpDichotomy.Algebra

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B] {k : ℕ}

theorem additive_of_sumOperation_hom (hk : 2 ≤ k)
    (f : A → B) (hzero : f 0 = 0)
    (hsum : ∀ a : Fin k → A, f (sumOperation a) = sumOperation (fun i => f (a i))) :
    ∀ x y : A, f (x + y) = f x + f y := by
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [i, j] at hv
    omega
  intro x y
  let a : Fin k → A := fun q => (if q = i then x else 0) + (if q = j then y else 0)
  have ha : sumOperation a = x + y := by
    simp only [sumOperation, a, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hfa : (fun q => f (a q)) = fun q =>
      (if q = i then f x else 0) + (if q = j then f y else 0) := by
    funext q
    by_cases hqi : q = i
    · subst q
      simp only [a, if_neg hij, add_zero, if_true]
    by_cases hqj : q = j
    · subst q
      simp only [a, if_neg hqi, zero_add, if_true]
    · simp only [a, if_neg hqi, if_neg hqj, add_zero, hzero]
  have h := hsum a
  rw [ha, hfa] at h
  simpa only [sumOperation, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using h

def sumOperationAddHom (hk : 2 ≤ k) (f : A → B) (hzero : f 0 = 0)
    (hsum : ∀ a : Fin k → A, f (sumOperation a) = sumOperation (fun i => f (a i))) : A →+ B where
  toFun := f
  map_zero' := hzero
  map_add' := additive_of_sumOperation_hom hk f hzero hsum

end ImpDichotomy.Algebra
