import ImpDichotomy.CSP.AuxiliaryDiagonalCorners

/-!
# Actual predicate stability at the second fresh bridge name

Original clauses use only old names and the fresh replacement name.
The bridge is stable at its last coordinate by its actual right
congruence, and its diagonal pair clause is stable by transitivity.
Every literal subset of the full gadget therefore inherits this
predicate stability, including the actual auxiliary body.
-/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X] [DecidableEq (Variable X)]
  (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)
  {w : ∀ x, (Fin k → A x) → A x}
  {c : OperationCongruence (w ((P.constraint selected).scope i))}
  {B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
    (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))}

omit [DecidableEq (Variable X)] in
theorem originalConstraint_avoids_u2 (j : Fin m) :
    ∀ q : (originalConstraint P selected i j).Index,
      (originalConstraint P selected i j).scope q ≠ .inr 2 := by
  by_cases hj : j=selected
  · rw [originalConstraint,if_pos hj]
    intro q
    change rename P selected i ((P.constraint selected).scope q) ≠ .inr 2
    unfold rename
    split_ifs <;> simp
  · rw [originalConstraint,if_neg hj]
    intro q
    exact Sum.inl_ne_inr

theorem originalConstraint_predicate_stable_u2 (j : Fin m) :
    StableAt (originalConstraint P selected i j).predicate (.inr 2) (congruencePairs c) := by
  intro a ha b _
  have heq : (fun q => Function.update a (.inr 2) b ((originalConstraint P selected i j).scope q)) =
      (fun q => a ((originalConstraint P selected i j).scope q)) := by
    funext q
    exact Function.update_of_ne (originalConstraint_avoids_u2 P selected i j q) _ _
  change (fun q => Function.update a (.inr 2) b ((originalConstraint P selected i j).scope q)) ∈
    (originalConstraint P selected i j).relation
  rw [heq]
  exact ha

omit [DecidableEq X] in
theorem bridgeConstraint_predicate_stable_u2 (hB : IsBridge c c B) :
    StableAt (bridgeConstraint P selected i B).predicate (.inr 2) (congruencePairs c) := by
  intro a ha b hab
  have h02 : (Sum.inr (0 : Fin 3) : Variable X) ≠ .inr 2 :=
    fun h => (by decide : (0 : Fin 3) ≠ 2) (Sum.inr.inj h)
  have h12 : (Sum.inr (1 : Fin 3) : Variable X) ≠ .inr 2 :=
    fun h => (by decide : (1 : Fin 3) ≠ 2) (Sum.inr.inj h)
  change ((Function.update a (.inr 2) b (.inl ((P.constraint selected).scope i)),
      Function.update a (.inr 2) b (.inr 0)),
    (Function.update a (.inr 2) b (.inr 1), Function.update a (.inr 2) b (.inr 2))) ∈ B
  simp only [Function.update_self, Function.update_of_ne Sum.inl_ne_inr,
    Function.update_of_ne h02, Function.update_of_ne h12]
  exact hB.right_stable _ _ _ _ _ _ (c.setoid.refl _) hab ha

omit [DecidableEq X] in
theorem diagonalConstraint_predicate_stable_u2 :
    StableAt (diagonalConstraint P selected i (congruencePairs c)).predicate (.inr 2) (congruencePairs c) := by
  intro a ha b hab
  have h12 : (Sum.inr (1 : Fin 3) : Variable X) ≠ .inr 2 :=
    fun h => (by decide : (1 : Fin 3) ≠ 2) (Sum.inr.inj h)
  change c.setoid.r (Function.update a (.inr 2) b (.inr 1)) (Function.update a (.inr 2) b (.inr 2))
  simp only [Function.update_self,
    Function.update_of_ne h12]
  exact c.setoid.trans ha hab

theorem full_clause_predicate_stable_u2 (hB : IsBridge c c B)
    (C : Constraint (Variable X) (fun z => A (parent P selected i z)))
    (hC : C ∈ fullConstraints P selected i B (congruencePairs c)) :
    StableAt C.predicate (.inr 2) (congruencePairs c) := by
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hC
      exact originalConstraint_predicate_stable_u2 P selected i j
    · rw [List.mem_singleton] at hC
      subst C
      exact bridgeConstraint_predicate_stable_u2 P selected i hB
  · rw [List.mem_singleton] at hC
    subst C
    exact diagonalConstraint_predicate_stable_u2 P selected i

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable instance gadgetVariableDecidableEq (root : Fin m) :
    DecidableEq (GadgetVariable F root) := Classical.decEq _

set_option maxHeartbeats 800000 in
theorem auxiliaryBody_solutions_stable_u2 (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) :
    StableAt (auxiliaryBody F root hk hcycle r i).Solutions (.inr 2)
      (congruencePairs (selectedFork F root hk hcycle r i)) := by
  intro a ha b hab j
  exact BridgeInsertion.full_clause_predicate_stable_u2
    (w := fun y => w (parent F root y)) (c := selectedFork F root hk hcycle r i)
    (B := selectedAlignedBridge F root hk hcycle r i) (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedAlignedBridge_optimal F root hk hcycle r i).bridge _
    (List.get_mem _ ((bodyIndices F root hk hcycle r i).get j)) a (ha j) b hab

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
