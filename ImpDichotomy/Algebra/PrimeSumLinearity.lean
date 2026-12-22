import ImpDichotomy.Algebra.SimpleSumAlgebras

/-! A concrete prime-field sum is a one-dimensional linear witness. -/

namespace ImpDichotomy.Algebra

variable {D : Type} {k : ℕ}

theorem isLinear_of_prime_sum_equiv {w : (Fin k → D) → D} (hid : IsIdempotent w)
    {p : ℕ} (hp : p.Prime) (e : D ≃ ZMod p)
    (he : ∀ a : Fin k → D, e (w a) = ∑ i : Fin k, e (a i)) : IsLinear w := by
  refine ⟨hid, ⟨{
    dimension := 1
    prime := fun _ => p
    isPrime := fun _ => hp
    equiv := {
      toFun := fun d _ => e d
      invFun := fun values => e.symm (values 0)
      left_inv := fun d => e.symm_apply_apply d
      right_inv := ?_
    }
    map_operation := ?_
  }⟩⟩
  · intro values
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst j
    exact e.apply_symm_apply _
  · intro a
    funext j
    exact he a

end ImpDichotomy.Algebra
