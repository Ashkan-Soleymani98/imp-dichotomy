import ImpDichotomy.CSP.BridgeOldCoordinateStability
import ImpDichotomy.CSP.BridgeGadgetTableStability

/-!
# Actual auxiliary-name stability in the double-copy construction

Only the two coupling clauses can mention a selected auxiliary name.
Their right coordinate is stable by the actual recorded congruence.
All other literal clause factories avoid that name.  The bridge insertion
therefore retains this stability, including every actual Υ table.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q, DecidableEq (P.constraint q).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem rename_ne_auxiliary (root : Fin m) (side : Fin 2) (x : X)
    (j : Fin (F.outsideRecords root).length) : rename F root side x ≠ .inr (.inr j) := by
  classical
  unfold rename
  split_ifs <;> simp

theorem renameFor_ne_auxiliary (root : Fin m) (s : Fin m) (x : X)
    (j : Fin (F.outsideRecords root).length) : renameFor F root s x ≠ .inr (.inr j) := by
  classical
  unfold renameFor
  split_ifs
  · exact Sum.inl_ne_inr
  · exact rename_ne_auxiliary F root 1 x j

theorem coupling_predicate_stable_auxiliary (root : Fin m) (side : Fin 2)
    (s j : Fin (F.outsideRecords root).length) :
    StableAt (couplingConstraint F root side s).predicate (.inr (.inr j))
      (congruencePairs ((F.outsideRecords root).get j).2) := by
  classical
  by_cases hs : s=j
  · subst s
    intro a ha b hab
    change (castValue (parent_rename F root side _)
        (Function.update a (.inr (.inr j)) b (rename F root side _)),
      Function.update a (.inr (.inr j)) b (.inr (.inr j))) ∈
        congruencePairs ((F.outsideRecords root).get j).2
    simp only [Function.update_self,Function.update_of_ne (rename_ne_auxiliary F root side _ j)]
    exact ((F.outsideRecords root).get j).2.setoid.trans ha hab
  · apply Constraint.predicate_stableAt_of_avoids
    intro q
    change Fin 2 at q
    fin_cases q
    · exact rename_ne_auxiliary F root side _ j
    · change (Sum.inr (.inr s) : Variable F root) ≠ .inr (.inr j)
      simpa using hs

theorem prefix_clause_predicate_stable_auxiliary (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (j : Fin (F.outsideRecords root).length)
    (c : Constraint (Variable F root) (fun z => A (parent F root z)))
    (hc : c ∈ constraints F root hk hcycle tables) :
    StableAt c.predicate (.inr (.inr j)) (congruencePairs ((F.outsideRecords root).get j).2) := by
  classical
  simp only [constraints,List.mem_append,or_assoc] at hc
  rcases hc with hc | hc | hc | hc | hc | hc
  · obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hc
    apply Constraint.predicate_stableAt_of_avoids
    intro q
    exact renameFor_ne_auxiliary F root s _ j
  · obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hc
    apply Constraint.predicate_stableAt_of_avoids
    intro q
    exact rename_ne_auxiliary F root 0 _ j
  · obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hc
    exact coupling_predicate_stable_auxiliary F root 0 s j
  · obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hc
    exact coupling_predicate_stable_auxiliary F root 1 s j
  · obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hc
    apply Constraint.predicate_stableAt_of_avoids
    intro q
    change Fin 2 at q
    fin_cases q
    · exact Sum.inl_ne_inr
    · exact rename_ne_auxiliary F root 1 _ j
  · obtain ⟨entry,_,rfl⟩ := List.mem_map.mp hc
    apply Constraint.predicate_stableAt_of_avoids
    intro q
    change Fin 2 at q
    fin_cases q
    · exact Sum.inl_ne_inr
    · exact rename_ne_auxiliary F root 0 _ j

theorem selectedConstraint_scope_ne_auxiliary (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (j : Fin (F.outsideRecords root).length) :
    ∀ i : (selectedConstraint F root hk hcycle r).Index,
      (selectedConstraint F root hk hcycle r).scope i ≠ .inr (.inr j) := by
  rw [selectedConstraint_eq]
  intro i
  exact rename_ne_auxiliary F root 0 _ j

set_option maxHeartbeats 800000 in
theorem full_clause_predicate_stable_auxiliary (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (j : Fin (F.outsideRecords root).length)
    (c : Constraint (GadgetVariable F root) (fun z => A (gadgetParent F root hk hcycle r i z)))
    (hc : c ∈ BridgeInsertion.fullConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i))) :
    StableAt c.predicate (.inl (.inr (.inr j))) (congruencePairs ((F.outsideRecords root).get j).2) := by
  apply BridgeInsertion.full_clause_predicate_stable_old (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i (.inr (.inr j))
    (congruencePairs ((F.outsideRecords root).get j).2)
    (Ne.symm (selectedConstraint_scope_ne_auxiliary F root hk hcycle r j i)) ?_
    (selectedAlignedBridge F root hk hcycle r i) (congruencePairs (selectedFork F root hk hcycle r i)) c hc
  intro s
  exact prefix_clause_predicate_stable_auxiliary F root hk hcycle (prefixTables F root r.val) j _
    (List.get_mem _ s)

theorem auxiliaryBody_solutions_stable_auxiliary (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (j : Fin (F.outsideRecords root).length) :
    StableAt (auxiliaryBody F root hk hcycle r i).Solutions (.inl (.inr (.inr j)))
      (congruencePairs ((F.outsideRecords root).get j).2) := by
  intro a ha b hab s
  exact full_clause_predicate_stable_auxiliary F root hk hcycle r i j _
    (List.get_mem _ ((bodyIndices F root hk hcycle r i).get s)) a (ha s) b hab

noncomputable local instance bodyAuxIndexDecidableEq (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (s : Fin (bodyIndices F root hk hcycle r i).length) :
    DecidableEq ((auxiliaryBody F root hk hcycle r i).constraint s).Index := Classical.decEq _

set_option maxHeartbeats 800000 in
theorem auxiliaryBody_table_stable_auxiliary (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (j : Fin (F.outsideRecords root).length)
    (hinj : ∀ s, Function.Injective (P.constraint s).scope)
    (seed : ∀ z, A (gadgetParent F root hk hcycle r i z))
    (s : Fin (bodyIndices F root hk hcycle r i).length)
    (q : ((auxiliaryBody F root hk hcycle r i).constraint s).Index)
    (e : ((auxiliaryBody F root hk hcycle r i).constraint s).scope q = .inl (.inr (.inr j))) :
    StableAt ((auxiliaryBody F root hk hcycle r i).constraint s).relation q
      {p | (castValue (A := fun z => A (gadgetParent F root hk hcycle r i z)) e p.1,
        castValue (A := fun z => A (gadgetParent F root hk hcycle r i z)) e p.2) ∈
          congruencePairs ((F.outsideRecords root).get j).2} := by
  apply Constraint.table_stableAt_of_predicate _
    (auxiliaryBody_scope_injective F root hk hcycle r i hinj s) seed (.inl (.inr (.inr j)))
    (congruencePairs ((F.outsideRecords root).get j).2) ?_ q e
  exact full_clause_predicate_stable_auxiliary F root hk hcycle r i j _
    (List.get_mem _ ((bodyIndices F root hk hcycle r i).get s))

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
