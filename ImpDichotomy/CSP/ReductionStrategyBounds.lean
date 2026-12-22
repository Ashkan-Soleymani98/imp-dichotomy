import ImpDichotomy.CSP.ReductionStrategy

/-!
# A finite bound for strategies on a fixed instance

Each proper step decreases the actual sum of domain cardinalities over
the fixed variable set. This bounds the length of an already constructed
strategy. It is not used as the distinct-domain measure for the separate
covering induction in Zhuk Section 9.2, where copies can increase the
number of variables.
-/

namespace ImpDichotomy.CSP.ScopedInstance.ReductionStrategy

variable {X D : Type} {r : ℕ} {P : ScopedInstance X D} {w : (Fin r → D) → D}

theorem mass_add_index_le (S : ReductionStrategy P w) (i : Fin (S.length + 1)) :
    S.mass i + i.val ≤ S.mass 0 := by
  induction i using Fin.induction with
  | zero => simp only [Fin.val_zero, Nat.add_zero, le_refl]
  | succ i ih =>
      have hlt := S.mass_step_lt i
      have hval : i.castSucc.val = i.val := rfl
      have hsucc : i.succ.val = i.val + 1 := rfl
      omega

/-- On a fixed finite variable set there can be at most this many proper
one-of-four reductions, with no hypothesis that an algorithm succeeds. -/
theorem length_le_initial_mass (S : ReductionStrategy P w) :
    S.length ≤ ∑ x ∈ P.vars, (P.domains x).card := by
  have h := S.mass_add_index_le (Fin.last S.length)
  have hlast : (Fin.last S.length).val = S.length := rfl
  have hzero : S.mass 0 = ∑ x ∈ P.vars, (P.domains x).card := by
    unfold mass
    rw [S.initial]
  omega

end ImpDichotomy.CSP.ScopedInstance.ReductionStrategy
