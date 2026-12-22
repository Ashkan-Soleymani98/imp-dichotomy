import ImpDichotomy.Algebra.RichCoordinateCoefficients

/-!
# Exact affine coordinates of a strongly rich sum-compatible relation

The head coordinate is translated by its zero-tail completion. Each other
coordinate is negated after its checked additive equivalence. Their sum
vanishes exactly on the original relation.
-/

namespace ImpDichotomy.Algebra.OperationClone

variable {G : Type} [AddCommGroup G] [Finite G] {n k : ℕ} {R : Set (Fin (n + 1) → G)}

noncomputable def richAffineCoordinates (hR : StronglyRich R) (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k)))
    (hclosed : IsSubuniverse (powerOperation (sumOperation (G := G) (k := k))) R) :
    Fin (n + 1) → Equiv.Perm G :=
  Fin.cons {
    toFun := fun x => x - richHeadCompletion hR 0
    invFun := fun x => x + richHeadCompletion hR 0
    left_inv := fun x => sub_add_cancel _ _
    right_inv := fun x => add_sub_cancel_right _ _
  } (fun i => {
    toFun := fun x => -richHeadCoefficientEquiv hR hk hid hclosed i x
    invFun := fun y => (richHeadCoefficientEquiv hR hk hid hclosed i).symm (-y)
    left_inv := by
      intro x
      dsimp only
      rw [neg_neg, AddEquiv.symm_apply_apply]
    right_inv := by
      intro y
      dsimp only
      rw [AddEquiv.apply_symm_apply, neg_neg]
  })

theorem richAffineCoordinates_sum (hR : StronglyRich R) (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k)))
    (hclosed : IsSubuniverse (powerOperation (sumOperation (G := G) (k := k))) R)
    (a : Fin (n + 1) → G) :
    (∑ i : Fin (n + 1), richAffineCoordinates hR hk hid hclosed i (a i)) =
      a 0 - richHeadCompletion hR (Fin.tail a) := by
  rw [Fin.sum_univ_succ]
  change (a 0 - richHeadCompletion hR 0) +
      (∑ i : Fin n, -richHeadCoefficientEquiv hR hk hid hclosed i (a i.succ)) = _
  rw [Finset.sum_neg_distrib]
  change (a 0 - richHeadCompletion hR 0) +
      -(∑ i : Fin n, richHeadCoefficientEquiv hR hk hid hclosed i (Fin.tail a i)) = _
  rw [← richHeadCompletion_coefficients hR hk hid hclosed (Fin.tail a)]
  abel

theorem richAffineCoordinates_mem_iff (hR : StronglyRich R) (hk : 2 ≤ k)
    (hid : IsIdempotent (sumOperation (G := G) (k := k)))
    (hclosed : IsSubuniverse (powerOperation (sumOperation (G := G) (k := k))) R)
    (a : Fin (n + 1) → G) :
    a ∈ R ↔ (∑ i : Fin (n + 1), richAffineCoordinates hR hk hid hclosed i (a i)) = 0 := by
  rw [richAffineCoordinates_sum hR hk hid hclosed a, sub_eq_zero]
  exact richHeadCompletion_mem_iff hR a

end ImpDichotomy.Algebra.OperationClone
