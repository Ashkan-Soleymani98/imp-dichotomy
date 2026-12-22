import ImpDichotomy.Algebra.EdgeIdentities

/-! # Every edge operation is a Taylor operation -/

namespace ImpDichotomy.Algebra

open scoped Classical

variable {D : Type} {k : ℕ}

theorem IsEdgeOperation.isTaylor {t : (Fin (k+1) → D) → D}
    (ht : IsEdgeOperation t) : IsTaylor t := by
  refine ⟨ht.isIdempotent,?_⟩
  intro i
  by_cases hi : i.val≤1
  · refine ⟨fun _ => false,fun j => decide (j.val=0 ∨ j.val=1),rfl,?_,?_⟩
    · simp only [decide_eq_true_eq]
      omega
    · intro x y
      simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
      rw [ht.isIdempotent]
      exact (ht.first x y).symm
  · by_cases hi2 : i.val=2
    · refine ⟨fun _ => false,fun j => decide (j.val=0 ∨ j.val=2),rfl,?_,?_⟩
      · simp [hi2]
      · intro x y
        simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
        rw [ht.isIdempotent]
        exact (ht.second x y).symm
    · refine ⟨fun _ => false,fun j => decide (j=i),rfl,by simp,?_⟩
      intro x y
      simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
      rw [ht.isIdempotent]
      have heq : (fun j => if j=i then y else x)=Function.update (fun _ => x) i y := by
        funext j
        by_cases hj : j=i
        · subst j; simp
        · simp [hj]
      rw [heq,ht.later i (by omega)]

theorem hasTaylor_of_edge {Γ : Language D} {t : (Fin (k+1) → D) → D}
    (ht : IsEdgeOperation t) (hΓ : Preserves Γ t) : HasTaylor Γ :=
  ⟨k+1,by omega,t,hΓ,ht.isTaylor⟩

end ImpDichotomy.Algebra
