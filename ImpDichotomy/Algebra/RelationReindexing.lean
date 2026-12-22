import ImpDichotomy.Algebra.InvariantSymmetrization

/-! Coordinate permutations preserve invariance and exact cardinality. -/

namespace ImpDichotomy.Algebra.OperationClone

variable {D X : Type}

def reindexRelation (R : Set (X → D)) (e : Equiv.Perm X) : Set (X → D) :=
  {a | (fun i => a (e i)) ∈ R}

def reindexRelationEquiv (R : Set (X → D)) (e : Equiv.Perm X) : reindexRelation R e ≃ R where
  toFun := fun a => ⟨fun i => a.val (e i), a.property⟩
  invFun := fun a => ⟨fun i => a.val (e.symm i), by
    change (fun i => a.val (e.symm (e i))) ∈ R
    simpa only [e.symm_apply_apply] using a.property⟩
  left_inv := by intro a; apply Subtype.ext; funext i; exact congrArg a.val (e.apply_symm_apply i)
  right_inv := by intro a; apply Subtype.ext; funext i; exact congrArg a.val (e.symm_apply_apply i)

theorem reindexRelation_ncard (R : Set (X → D)) (e : Equiv.Perm X) :
    (reindexRelation R e).ncard = R.ncard := by
  simpa only [Nat.card_coe_set_eq] using Nat.card_congr (reindexRelationEquiv R e)

theorem Invariant.reindex {C : OperationClone D} {R : Set (X → D)}
    (hR : C.Invariant R) (e : Equiv.Perm X) : C.Invariant (reindexRelation R e) :=
  hR.coordinate_preimage e

theorem reindex_full_slice {R : Set (X → D)} {i j : X}
    (hfull : ∀ a : X → D, a i = a j → a ∈ R) (e : Equiv.Perm X) :
    ∀ a : X → D, a (e i) = a (e j) → a ∈ reindexRelation R e :=
  fun a ha => hfull (fun x => a (e x)) ha

theorem reindex_constant_slice {R : Set (X → D)} {i j : X}
    (hsmall : ∀ a ∈ R, a i = a j → ∀ p q : X, a p = a q) (e : Equiv.Perm X) :
    ∀ a ∈ reindexRelation R e, a (e i) = a (e j) → ∀ p q : X, a p = a q := by
  intro a ha hij p q
  have heq := hsmall (fun x => a (e x)) ha hij (e.symm p) (e.symm q)
  simpa only [e.apply_symm_apply] using heq

end ImpDichotomy.Algebra.OperationClone
