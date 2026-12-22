import ImpDichotomy.SpanCriterion

/-! # Finiteness of bounded-degree monomials -/

namespace ImpDichotomy

theorem boundedMonomial_apply_le {X : Type} [Fintype X] {d : ℕ}
    (α : BoundedMonomial X d) (x : X) : α.val x ≤ d := by
  classical
  have hsum : (∑ y : X, α.val y) ≤ d := by
    simpa [Finsupp.sum_fintype] using α.property
  exact (Finset.single_le_sum (fun y _ => Nat.zero_le (α.val y))
    (Finset.mem_univ x)).trans hsum

/-- Every exponent is bounded by the total degree, so a bounded monomial embeds
into the finite set of functions with values in `Fin (d + 1)`. -/
noncomputable instance boundedMonomialFintype (X : Type) [Fintype X] (d : ℕ) :
    Fintype (BoundedMonomial X d) := by
  classical
  let encode : BoundedMonomial X d → X → Fin (d + 1) :=
    fun α x => ⟨α.val x, Nat.lt_succ_of_le (boundedMonomial_apply_le α x)⟩
  apply Fintype.ofInjective encode
  intro α β h
  apply Subtype.ext
  apply Finsupp.ext
  intro x
  exact congrArg Fin.val (congrFun h x)

end ImpDichotomy
