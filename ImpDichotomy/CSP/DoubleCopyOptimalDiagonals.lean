import ImpDichotomy.CSP.DoubleCopyOptimalAnchors
import ImpDichotomy.CSP.SelectedForkOccurrences

/-!
# The actual selected optimal pair in source 9.13, lines 2322--25

The old and prime component solutions are obtained from the literal
after-cover certificate. The actual selected copied fork is identified
with a real original component occurrence. Source 8.22's fully covered
path bridges then transport either concrete intermediate anchor to that
selected optimal bridge. Its congruence transitivity composes this with
the actual open-gadget bridge row to reach the displayed fresh u1.

The Case 2 linked-fork defect and the source alternatives (a non-MinVar
occurrence, or an actual bad outside congruence record) remain literal
hypotheses of this Case 2 lemma. No arbitrary open assignment is asserted
to satisfy the selected cover.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

theorem read_at_rename_parent (root : Fin m) (side : Fin 2)
    (a : ∀ y,A (parent F root y)) (x : X) :
    read F root side a (parent F root (rename F root side x))=a (rename F root side x) := by
  let e := parent_rename F root side x
  have h : castValue e (read F root side a (parent F root (rename F root side x)))=
      castValue e (a (rename F root side x)) := by
    rw [castValue_assignment e (read F root side a)]
    rfl
  simpa only [castValue_symm_left] using congrArg (castValue e.symm) h

theorem read_at_selected_parent (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (a : ∀ y,A (parent F root y)) :
    ∀ i : (selectedConstraint F root hk hcycle r).Index,
      read F root 0 a (parent F root ((selectedConstraint F root hk hcycle r).scope i))=
        a ((selectedConstraint F root hk hcycle r).scope i) := by
  rw [selectedConstraint_eq,copied_selected_original]
  intro i
  exact read_at_rename_parent F root 0 a _

theorem selected_old_prime_optimal_pair_of_anchor (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : ∀ x,IsWeakNearUnanimity (w x)) (harity : 2≤k)
    (hcase : ∃ o : Occurrence (F.componentSystem root),
      congruencePairs ((F.componentForkData root).congruence o)≠
        (F.componentSystem root).LinkedPairs o.var o.var)
    (a : ∀ y,A (parent F root y))
    (ha : a∈(prefixSystem F root hk hcycle (r.val+1)).Solutions)
    (anchor : OptimalAnchor F root a) :
    ((oldRead F root a (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      oldRead F root a (parent F root ((selectedConstraint F root hk hcycle r).scope i))),
      (read F root 0 a (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
        read F root 0 a (parent F root ((selectedConstraint F root hk hcycle r).scope i))))∈
      selectedAlignedBridge F root hk hcycle r i := by
  classical
  letI : ∀ x,Nonempty (A x) := fun x => ⟨a (.inl x)⟩
  let G := F.componentForkData root
  obtain ⟨o,hne⟩ := hcase
  have hsub : congruencePairs (G.congruence o)⊆(F.componentSystem root).LinkedPairs o.var o.var :=
    G.coordinateFork_subset_linked o.constraint o.argument
      (fun row _ => Constraint.coherentTuple_of_scope_injective _ (hinj _) row)
  obtain ⟨⟨a₀,b₀⟩,hlink,hout⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
  let p₀ : OccurrenceAt (F.componentSystem root) o.var := ⟨o,rfl⟩
  obtain ⟨p,hp,hselected⟩ := selectedFork_exists_original_occurrence F root hk hcycle r i hinj
  obtain ⟨p',hp'⟩ := F.componentList_occurrence_preimage root p hp
  obtain ⟨q',hq'⟩ := F.componentList_occurrence_preimage root anchor.occurrence anchor.inside
  have hpe : G.congruenceAt p'=selectedFork F root hk hcycle r i := by
    change (F.selectConstraints (F.componentList root).get).congruenceAt p'=_
    rw [F.congruenceAt_includeSelection,hp',←hselected]
  have hqe : G.congruenceAt q'=F.congruenceAt anchor.occurrence := by
    change (F.selectConstraints (F.componentList root).get).congruenceAt q'=_
    rw [F.congruenceAt_includeSelection,hq']
  have hO : IsOptimalBridge (G.congruenceAt p') (selectedAlignedBridge F root hk hcycle r i) := by
    rw [hpe]
    exact selectedAlignedBridge_optimal F root hk hcycle r i
  have hU : IsOptimalBridge (G.congruenceAt q') anchor.bridge := by
    rw [hqe]
    exact anchor.optimal
  exact G.optimal_diagonal_of_covered_solutions (F.componentSystem_cycle root hcycle)
    (F.componentForkData_connected root) hw harity p₀ hlink hout p' q' hO hU
    (oldRead F root a) (read F root 0 a)
    (old_covered_component_solution_of_system F root hk hcycle _ a ha)
    (prefix_prime_covered_component_solution F root hk hcycle (r.val+1) a ha) anchor.pair

theorem open_old_fresh_optimal_pair_of_anchor (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : ∀ x,IsWeakNearUnanimity (w x)) (harity : 2≤k)
    (hcase : ∃ o : Occurrence (F.componentSystem root),
      congruencePairs ((F.componentForkData root).congruence o)≠
        (F.componentSystem root).LinkedPairs o.var o.var)
    (a : ∀ z,A (gadgetParent F root hk hcycle r i z))
    (ha : a∈(selectedOpenBridgeGadget F root hk hcycle r i).Solutions)
    (hafter : BridgeInsertion.oldRead _ _ _ a∈(prefixSystem F root hk hcycle (r.val+1)).Solutions)
    (anchor : OptimalAnchor F root (BridgeInsertion.oldRead _ _ _ a)) :
    ((oldRead F root (BridgeInsertion.oldRead _ _ _ a)
        (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      oldRead F root (BridgeInsertion.oldRead _ _ _ a)
        (parent F root ((selectedConstraint F root hk hcycle r).scope i))),
      (a (.inr 1),a (.inr 1)))∈selectedAlignedBridge F root hk hcycle r i := by
  let b : ∀ y,A (parent F root y) := BridgeInsertion.oldRead
    (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i a
  have hold := selected_old_prime_optimal_pair_of_anchor F root hk hcycle r i hinj hw harity hcase b hafter anchor
  have hopen : ∀ c∈BridgeInsertion.openConstraints (prefixSystem F root hk hcycle r.val)
      (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
      (selectedAlignedBridge F root hk hcycle r i),c.Satisfies a :=
    (ConstraintList.solutions_iff _ a).mp ha
  have hb := hopen (BridgeInsertion.bridgeConstraint (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i
    (selectedAlignedBridge F root hk hcycle r i))
      (List.mem_append_right _ (List.mem_singleton_self _))
  have hprime := selectedAlignedBridge_diagonal_pair F root hk hcycle r i hb
  change (b ((selectedConstraint F root hk hcycle r).scope i),a (.inr 1))∈
    bridgeDiagonal (selectedAlignedBridge F root hk hcycle r i) at hprime
  rw [←read_at_selected_parent F root hk hcycle r b i] at hprime
  exact (selectedAlignedBridge_optimal F root hk hcycle r i).diagonal_trans
    (selectedFork_irreducible F root hk hcycle r i) hold hprime

theorem open_old_fresh_optimal_pair_case2 (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (r : Fin (F.componentList root).length)
    (i : (selectedConstraint F root hk hcycle r).Index)
    (hinj : ∀ j,Function.Injective (P.constraint j).scope)
    (hw : ∀ x,IsWeakNearUnanimity (w x)) (harity : 2≤k)
    (hcase : ¬∀ j : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope q)
            (((F.componentSystem root).constraint j).scope q)=
          coordinateFork ((F.componentSystem root).constraint j).relation q)
    (hbranch : (∃ z,(F.componentSystem root).Occurs z ∧ z∉F.componentMinVariables root) ∨
      ∃ x : F.componentMinVariables root,∃ p : OccurrenceAt P x.val,
        p.val.constraint∉F.componentConstraints root ∧
        ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
          F.congruenceAt p)
    (a : ∀ z,A (gadgetParent F root hk hcycle r i z))
    (ha : a∈(selectedOpenBridgeGadget F root hk hcycle r i).Solutions)
    (hafter : BridgeInsertion.oldRead _ _ _ a∈(prefixSystem F root hk hcycle (r.val+1)).Solutions) :
    ((oldRead F root (BridgeInsertion.oldRead _ _ _ a)
        (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      oldRead F root (BridgeInsertion.oldRead _ _ _ a)
        (parent F root ((selectedConstraint F root hk hcycle r).scope i))),
      (a (.inr 1),a (.inr 1)))∈selectedAlignedBridge F root hk hcycle r i := by
  classical
  have hdefect : ∃ o : Occurrence (F.componentSystem root),
      congruencePairs ((F.componentForkData root).congruence o)≠
        (F.componentSystem root).LinkedPairs o.var o.var := by
    push_neg at hcase
    obtain ⟨j,q,hne⟩ := hcase
    exact ⟨⟨j,q⟩,fun h => hne h.symm⟩
  let b : ∀ y,A (parent F root y) := BridgeInsertion.oldRead
    (prefixSystem F root hk hcycle r.val)
    (copiedPosition F root hk hcycle (prefixTables F root r.val) r) i a
  have hanchor : Nonempty (OptimalAnchor F root b) := by
    rcases hbranch with ⟨z,hz,hnonmin⟩ | ⟨x,p,hp,hbad⟩
    · exact exists_optimalAnchor_of_nonMinVariable F root b z hz hnonmin
    · exact exists_optimalAnchor_of_bad_outside F root hk hcycle _ b hafter x p hp hbad
  obtain ⟨anchor⟩ := hanchor
  exact open_old_fresh_optimal_pair_of_anchor F root hk hcycle r i hinj hw harity hdefect a ha hafter anchor

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
