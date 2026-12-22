import ImpDichotomy.Algorithm.ExecutablePairEquations

/-! # Exact component coefficients under explicit assignment numberings

Relabeling local assignments by the supplied equivalences leaves the numbered
graph and its least representatives literally unchanged. The two standard
basis evaluations extract the corresponding signed component coefficient.
-/

namespace ImpDichotomy.Algorithm

open ImpDichotomy.Reconstruction
open scoped BigOperators

variable {A B : Type} {l r : ℕ}

def reindexedPairEdge (left : A ≃ Fin l) (right : B ≃ Fin r) (edge : A → B → Bool) :
    Fin l → Fin r → Bool := fun i j => edge (left.symm i) (right.symm j)

theorem finiteBoolGraph_ext {m : ℕ} {G H : FiniteBoolGraph m} (h:G.adj=H.adj) : G=H := by
  cases G
  cases H
  cases h
  rfl

theorem numberedBipartiteGraph_reindex (left : A ≃ Fin l) (right : B ≃ Fin r) (edge : A → B → Bool) :
    numberedBipartiteGraph left right edge =
      numberedBipartiteGraph (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) (reindexedPairEdge left right edge) := by
  apply finiteBoolGraph_ext
  funext u v
  change booleanBipartiteAdj edge ((pairVertexEquiv left right).symm u) ((pairVertexEquiv left right).symm v) = _
  cases hu : finSumFinEquiv.symm u <;> cases hv : finSumFinEquiv.symm v <;>
    simp [numberedBipartiteGraph,pairVertexEquiv,Equiv.symm_trans_apply,hu,hv,
      booleanBipartiteAdj,reindexedPairEdge]

theorem pairNegativeSide_reindex (left : A ≃ Fin l) (right : B ≃ Fin r) :
    pairNegativeSide left right = pairNegativeSide (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) := by
  funext v
  cases h : finSumFinEquiv.symm v <;>
    simp [pairNegativeSide,pairVertexEquiv,Equiv.symm_trans_apply,h]

theorem executableComponentCoefficient_reindex (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root v : Fin (l+r)) :
    executableComponentCoefficient left right edge root v =
      executableComponentCoefficient (Equiv.refl (Fin l)) (Equiv.refl (Fin r))
        (reindexedPairEdge left right edge) root v := by
  unfold executableComponentCoefficient
  rw [numberedBipartiteGraph_reindex,pairNegativeSide_reindex]

theorem executablePairRowCount_reindex (left : A ≃ Fin l) (right : B ≃ Fin r) (edge : A → B → Bool) :
    executablePairRowCount left right edge =
      executablePairRowCount (Equiv.refl (Fin l)) (Equiv.refl (Fin r)) (reindexedPairEdge left right edge) := by
  unfold executablePairRowCount
  rw [numberedBipartiteGraph_reindex]

section Basis

variable [Fintype A] [Fintype B]

/-- An individual left assignment contributes its exact numbered coefficient. -/
theorem executableComponentRow_left_single [DecidableEq A] (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root : Fin (l+r)) (a : A) :
    executableComponentRow left right edge root (Pi.single a 1,0) =
      executableComponentCoefficient left right edge root (pairVertexEquiv left right (.inl a)) := by
  classical
  simp only [executableComponentRow,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [← (pairVertexEquiv left right).sum_comp]
  rw [Fintype.sum_sum_type]
  simp [pairVertexCoordinate,Pi.single_apply]

/-- An individual right assignment contributes its exact numbered coefficient. -/
theorem executableComponentRow_right_single [DecidableEq B] (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root : Fin (l+r)) (b : B) :
    executableComponentRow left right edge root (0,Pi.single b 1) =
      executableComponentCoefficient left right edge root (pairVertexEquiv left right (.inr b)) := by
  classical
  simp only [executableComponentRow,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [← (pairVertexEquiv left right).sum_comp]
  rw [Fintype.sum_sum_type]
  simp [pairVertexCoordinate,Pi.single_apply]

omit [Fintype A] [Fintype B] in
theorem executableComponentRow_split (left : A ≃ Fin l) (right : B ≃ Fin r)
    (edge : A → B → Bool) (root : Fin (l+r)) (w : (A → ℚ) × (B → ℚ)) :
    executableComponentRow left right edge root w =
      executableComponentRow left right edge root (w.1,0)+
        executableComponentRow left right edge root (0,w.2) := by
  simpa using map_add (executableComponentRow left right edge root) (w.1,0) (0,w.2)

end Basis

end ImpDichotomy.Algorithm
