import ImpDichotomy.CSP.SelectedAuxiliaryBodies
import ImpDichotomy.CSP.DoubleCopyReplacement

/-!
# The actual complementary background has a reduced solution

Use the first after-cover solution on all existing names and assign the
same reduced value to all three fresh names.  The selected renamed
constraint and the four-argument bridge both touch the fresh replacement
name and therefore belong to Υ.  Every other old constraint is unchanged;
the remaining diagonal constraint holds reflexively.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

set_option maxHeartbeats 800000 in
theorem auxiliaryBackground_restricted_nonempty (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index) (D : ∀ x, Set (A x))
    (hafter : ((prefixSystem F root hk hcycle (r.val + 1)).restrictedSolutions
      (fun y => D (parent F root y))).Nonempty) :
    ((auxiliaryBackground F root hk hcycle r i).restrictedSolutions
      (fun z => D (gadgetParent F root hk hcycle r i z))).Nonempty := by
  obtain ⟨a, ha, haD⟩ := hafter
  let b := a ((selectedConstraint F root hk hcycle r).scope i)
  let lift : ∀ z : GadgetVariable F root, A (gadgetParent F root hk hcycle r i z) :=
    BridgeInsertion.extend (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i a b b b
  refine ⟨lift, ?_, ?_⟩
  · apply (auxiliaryBackground_solutions_iff F root hk hcycle r i lift).mpr
    intro j hj
    have hclause : ∀ c ∈ BridgeInsertion.fullConstraints (prefixSystem F root hk hcycle r.val)
        (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
        (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i)),
        (¬∃ q : c.Index, InternalName F root (c.scope q)) → c.Satisfies lift := by
      intro c hc hno
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
          by_cases hs : s = copiedPosition F root hk hcycle (prefixTables F root r.val) r
          · subst s
            rw [BridgeInsertion.originalConstraint, if_pos rfl] at hno
            apply (hno ⟨i, ?_⟩).elim
            simp [Constraint.renameVariables, BridgeInsertion.rename, InternalName]
          · rw [BridgeInsertion.originalConstraint, if_neg hs]
            change ((prefixSystem F root hk hcycle r.val).constraint s).Satisfies a
            exact before_other_satisfied_of_after F root hk hcycle r a ha s hs
        · rw [List.mem_singleton] at hc
          subst c
          exact (hno ⟨(1 : Fin 4), rfl⟩).elim
      · rw [List.mem_singleton] at hc
        subst c
        change (selectedFork F root hk hcycle r i).setoid.r b b
        exact (selectedFork F root hk hcycle r i).setoid.refl b
    exact hclause _ (List.get_mem _ j) hj
  · intro z
    cases z with
    | inl y => exact haD y
    | inr q =>
        fin_cases q
        · exact haD ((selectedConstraint F root hk hcycle r).scope i)
        · exact haD ((selectedConstraint F root hk hcycle r).scope i)
        · exact haD ((selectedConstraint F root hk hcycle r).scope i)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
