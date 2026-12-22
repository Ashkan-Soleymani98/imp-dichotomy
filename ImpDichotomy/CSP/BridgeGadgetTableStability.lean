import ImpDichotomy.CSP.BridgeGadgetStability
import ImpDichotomy.CSP.PredicateTableStability

/-! # Actual injective gadget scopes and literal u₂ table stability -/

namespace ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [DecidableEq X]
  (P : System X A m) (selected : Fin m) (i : (P.constraint selected).Index)

theorem originalConstraint_scope_injective (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (j : Fin m) : Function.Injective (originalConstraint P selected i j).scope := by
  by_cases hj : j=selected
  · rw [originalConstraint,if_pos hj]
    exact (Function.LeftInverse.injective (parent_rename P selected i)).comp (hinj selected)
  · rw [originalConstraint,if_neg hj]
    exact Sum.inl_injective.comp (hinj j)

omit [DecidableEq X] in
theorem bridgeConstraint_scope_injective
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))) :
    Function.Injective (bridgeConstraint P selected i B).scope := by
  intro q q' h
  change (![.inl ((P.constraint selected).scope i),.inr 0,.inr 1,.inr 2] q : Variable X) =
    ![.inl ((P.constraint selected).scope i),.inr 0,.inr 1,.inr 2] q' at h
  fin_cases q <;> fin_cases q' <;> simp_all

omit [DecidableEq X] in
theorem diagonalConstraint_scope_injective
    (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))) :
    Function.Injective (diagonalConstraint P selected i δ).scope := by
  intro q q' h
  change (![.inr 1,.inr 2] q : Variable X) = ![.inr 1,.inr 2] q' at h
  fin_cases q <;> fin_cases q' <;> simp_all

theorem full_clause_scope_injective (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (B : Set ((A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)) ×
      (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i))))
    (δ : Set (A ((P.constraint selected).scope i) × A ((P.constraint selected).scope i)))
    (C : Constraint (Variable X) (fun z => A (parent P selected i z)))
    (hC : C ∈ fullConstraints P selected i B δ) : Function.Injective C.scope := by
  rcases List.mem_append.mp hC with hC | hC
  · rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hC
      exact originalConstraint_scope_injective P selected i hinj j
    · rw [List.mem_singleton] at hC
      subst C
      exact bridgeConstraint_scope_injective P selected i B
  · rw [List.mem_singleton] at hC
    subst C
    exact diagonalConstraint_scope_injective P selected i δ

end ImpDichotomy.CSP.Heterogeneous.BridgeInsertion

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

noncomputable local instance bodyIndexDecidableEq (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (j : Fin (bodyIndices F root hk hcycle r i).length) :
    DecidableEq ((auxiliaryBody F root hk hcycle r i).constraint j).Index := Classical.decEq _

theorem auxiliaryBody_scope_injective (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope) :
    ∀ j, Function.Injective ((auxiliaryBody F root hk hcycle r i).constraint j).scope := by
  intro j
  exact BridgeInsertion.full_clause_scope_injective (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (system_scope_injective F root hk hcycle (prefixTables F root r.val) hinj)
    (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i))
    _ (List.get_mem _ ((bodyIndices F root hk hcycle r i).get j))

set_option maxHeartbeats 800000 in
theorem auxiliaryBody_table_stable_u2 (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j, Function.Injective (P.constraint j).scope)
    (seed : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (j : Fin (bodyIndices F root hk hcycle r i).length)
    (q : ((auxiliaryBody F root hk hcycle r i).constraint j).Index)
    (e : ((auxiliaryBody F root hk hcycle r i).constraint j).scope q = .inr 2) :
    StableAt ((auxiliaryBody F root hk hcycle r i).constraint j).relation q
      {p | (castValue (A := fun z => A (gadgetParent F root hk hcycle r i z)) e p.1,
        castValue (A := fun z => A (gadgetParent F root hk hcycle r i z)) e p.2) ∈
        congruencePairs (selectedFork F root hk hcycle r i)} := by
  apply Constraint.table_stableAt_of_predicate _
    (auxiliaryBody_scope_injective F root hk hcycle r i hinj j) seed (.inr 2)
    (congruencePairs (selectedFork F root hk hcycle r i)) ?_ q e
  exact BridgeInsertion.full_clause_predicate_stable_u2
    (w := fun y => w (parent F root y)) (c := selectedFork F root hk hcycle r i)
    (B := selectedAlignedBridge F root hk hcycle r i) (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedAlignedBridge_optimal F root hk hcycle r i).bridge _
    (List.get_mem _ ((bodyIndices F root hk hcycle r i).get j))

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
