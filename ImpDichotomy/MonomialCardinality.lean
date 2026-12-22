import ImpDichotomy.FiniteMonomials
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

/-! # The exact number of bounded-degree monomial coordinates -/

namespace ImpDichotomy

open scoped BigOperators

noncomputable def boundedMassEquivExactMass (X : Type) [Fintype X] (d : ℕ) :
    {a : X → ℕ // ∑ x, a x ≤ d} ≃
      {a : Option X → ℕ // ∑ x, a x = d} := by
  classical
  refine {
    toFun := fun a => ⟨fun o => match o with
      | none => d - ∑ x, a.val x
      | some x => a.val x, ?_⟩
    invFun := fun a => ⟨fun x => a.val (some x), ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · simp only [Fintype.sum_option]
    exact Nat.sub_add_cancel a.property
  · have h := a.property
    rw [Fintype.sum_option] at h
    change (∑ x, a.val (some x)) ≤ d
    omega
  · intro a
    rfl
  · intro a
    apply Subtype.ext
    funext o
    cases o with
    | none =>
      have h := a.property
      rw [Fintype.sum_option] at h
      change d - (∑ x, a.val (some x)) = a.val none
      omega
    | some x => rfl

/-- Add a dummy variable to make the total degree exactly `d`. -/
noncomputable def boundedMonomialEquivSym (X : Type) [Fintype X] (d : ℕ) :
    BoundedMonomial X d ≃ Sym (Option X) d := by
  classical
  let e : BoundedMonomial X d ≃ {a : X → ℕ // ∑ x, a x ≤ d} :=
    Finsupp.equivFunOnFinite.subtypeEquiv (by
      intro a
      simp [Finsupp.sum_fintype])
  exact e.trans ((boundedMassEquivExactMass X d).trans
    (Sym.equivNatSumOfFintype (Option X) d).symm)

theorem card_boundedMonomial (X : Type) [Fintype X] (d : ℕ) :
    Fintype.card (BoundedMonomial X d) = (Fintype.card X + d).choose d := by
  classical
  rw [Fintype.card_congr (boundedMonomialEquivSym X d), Sym.card_sym_eq_choose]
  congr 1
  simp only [Fintype.card_option]
  omega

end ImpDichotomy
