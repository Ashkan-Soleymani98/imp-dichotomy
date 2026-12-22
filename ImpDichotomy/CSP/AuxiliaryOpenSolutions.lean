import ImpDichotomy.CSP.AuxiliaryKeyCoverFamilies
import ImpDichotomy.CSP.DoubleCopyBinaryBridgeSolution

/-!
# Actual open-gadget rows and the diagonal background row

An actual solution after deleting δ(u₁,u₂) satisfies Υ. Replacing only
the fresh value at u₂ by the value at u₁ satisfies the complementary
background: its old constraints are unchanged and its remaining fresh
constraint is the reflexive diagonal pair. This isolates the two actual
rows used for key-family selection without asserting an all-arity lift.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem auxiliaryBody_solution_of_open (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions) :
    a ∈ (auxiliaryBody F root hk hcycle r i).Solutions := by
  have hopen : ∀ c ∈ BridgeInsertion.openConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i), c.Satisfies a :=
    (ConstraintList.solutions_iff _ a).mp ha
  apply (auxiliaryBody_solutions_iff F root hk hcycle r i a).mpr
  intro j hj
  have hclause : ∀ c ∈ BridgeInsertion.fullConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i)),
      (∃ q : c.Index, InternalName F root (c.scope q)) → c.Satisfies a := by
    intro c hc htouch
    rcases List.mem_append.mp hc with hc | hc
    · exact hopen c hc
    · rw [List.mem_singleton] at hc
      subst c
      obtain ⟨q, hq⟩ := htouch
      change Fin 2 at q
      fin_cases q
      · exact (by decide : (1 : Fin 3) ≠ 0) hq |>.elim
      · exact (by decide : (2 : Fin 3) ≠ 0) hq |>.elim
  exact hclause _ (List.get_mem _ j) hj

noncomputable def diagonalizedGadgetAssignment (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z)) :
    ∀ z, A (gadgetParent F root hk hcycle r i z) :=
  BridgeInsertion.extend (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (BridgeInsertion.oldRead _ _ _ a) (a (.inr 0)) (a (.inr 1)) (a (.inr 1))

theorem diagonalizedGadgetAssignment_background (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (ha : a ∈ (selectedOpenBridgeGadget F root hk hcycle r i).Solutions) :
    diagonalizedGadgetAssignment F root hk hcycle r i a ∈
      (auxiliaryBackground F root hk hcycle r i).Solutions := by
  have hopen : ∀ c ∈ BridgeInsertion.openConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i), c.Satisfies a :=
    (ConstraintList.solutions_iff _ a).mp ha
  apply (auxiliaryBackground_solutions_iff F root hk hcycle r i _).mpr
  intro j hj
  have hclause : ∀ c ∈ BridgeInsertion.fullConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i)),
      (¬∃ q : c.Index, InternalName F root (c.scope q)) →
        c.Satisfies (diagonalizedGadgetAssignment F root hk hcycle r i a) := by
    intro c hc hno
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
        have hsa := hopen _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨s, rfl⟩))
        by_cases hs : s = copiedPosition F root hk hcycle (prefixTables F root r.val) r
        · subst s
          rw [BridgeInsertion.originalConstraint, if_pos rfl] at hno
          apply (hno ⟨i, ?_⟩).elim
          simp [Constraint.renameVariables, BridgeInsertion.rename, InternalName]
        · rw [BridgeInsertion.originalConstraint, if_neg hs] at hsa ⊢
          exact hsa
      · rw [List.mem_singleton] at hc
        subst c
        exact (hno ⟨(1 : Fin 4), rfl⟩).elim
    · rw [List.mem_singleton] at hc
      subst c
      change (selectedFork F root hk hcycle r i).setoid.r (a (.inr 1)) (a (.inr 1))
      exact (selectedFork F root hk hcycle r i).setoid.refl _
  exact hclause _ (List.get_mem _ j) hj

theorem diagonalizedGadgetAssignment_domains (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (a : ∀ z, A (gadgetParent F root hk hcycle r i z)) (D : ∀ x, Set (A x))
    (ha : ∀ z, a z ∈ D (gadgetParent F root hk hcycle r i z)) :
    ∀ z, diagonalizedGadgetAssignment F root hk hcycle r i a z ∈
      D (gadgetParent F root hk hcycle r i z) := by
  intro z
  cases z with
  | inl y => exact ha (.inl y)
  | inr q =>
      fin_cases q
      · exact ha (.inr 0)
      · exact ha (.inr 1)
      · exact ha (.inr 1)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
