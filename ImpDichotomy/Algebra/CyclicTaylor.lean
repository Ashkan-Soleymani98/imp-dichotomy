import ImpDichotomy.Algebra.TaylorCyclic

/-!
# Cyclic idempotent operations are Taylor

The converse needed for finite preprocessing: a fixed prime arity suffices
to decide whether a finite language has a Taylor polymorphism.
-/

namespace ImpDichotomy.Algebra

open Reconstruction

variable {D : Type} {p : ℕ}

theorem finRotate_ne_self (hp : 1 < p) (i : Fin p) : finRotate p i ≠ i := by
  cases p with
  | zero => omega
  | succ n =>
    by_cases hi : i = Fin.last n
    · subst i
      intro h
      have hv := congrArg Fin.val h
      simp only [finRotate_last, Fin.val_zero, Fin.val_last] at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      rw [coe_finRotate_of_ne_last hi] at hv
      omega

theorem isTaylor_of_idempotent_finCyclic (hp : 1 < p)
    (s : (Fin p → D) → D) (hidem : IsIdempotent s) (hcyclic : IsFinCyclic s) :
    IsTaylor s := by
  classical
  refine ⟨hidem, ?_⟩
  intro i
  let u : Fin p → Bool := fun j => decide (finRotate p j = i)
  let v : Fin p → Bool := fun j => decide (j = i)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · simpa only [u, decide_eq_false_iff_not] using finRotate_ne_self hp i
  · simp only [v, decide_true]
  · intro x y
    simpa only [u, v, decide_eq_true_eq] using hcyclic (fun j => if j = i then y else x)

theorem hasTaylor_iff_prime_cyclic_polymorphism [Fintype D]
    (Γ : Language D) (hp : p.Prime) (hsize : Fintype.card D < p) :
    HasTaylor Γ ↔ ∃ s : (Fin p → D) → D, Preserves Γ s ∧ IsIdempotent s ∧ IsFinCyclic s := by
  constructor
  · intro h
    exact hasTaylor_exists_prime_cyclic_polymorphism Γ h hp hsize
  · rintro ⟨s, hs, hidem, hcyclic⟩
    exact ⟨p, hp.pos, s, hs, isTaylor_of_idempotent_finCyclic hp.one_lt s hidem hcyclic⟩

end ImpDichotomy.Algebra
