import ImpDichotomy.CSP.DoubleCopyOptimalDiagonals
import ImpDichotomy.CSP.LinkedComponentDomains

/-!
# The actual final Case 2 bridge contradiction, source 2334--35

The second bridge is constructed from the actual component defect by
the proved covered-bridge theorem. Actual component subdirectness makes
its composition with the auxiliary bridge reflexive. Adjacency would
put the literal outside occurrence back into the component.
Only the first bridge remains an input for the source 8.23 adapter.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ q,DecidableEq (P.constraint q).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

set_option maxHeartbeats 1000000 in
theorem false_of_case2_auxiliary_bridge (root : Fin m) (hk : 0<k)
    (hcycle : P.IsPathCycleConsistent) (hinj : ∀ s,Function.Injective (P.constraint s).scope)
    (hw : ∀ x,IsWeakNearUnanimity (w x)) (harity : 2≤k)
    (seed : ∀ x,A x) (hsub : IsSubdirectRelation (F.componentSystem root).Solutions)
    (hcase : ¬∀ s : Fin (F.componentList root).length,
      ∀ q : ((F.componentSystem root).constraint s).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint s).scope q)
          (((F.componentSystem root).constraint s).scope q)=
            coordinateFork ((F.componentSystem root).constraint s).relation q)
    (r : Fin (F.componentList root).length) (i : (selectedConstraint F root hk hcycle r).Index)
    (j : Fin (F.outsideRecords root).length)
    (B : Set ((A (parent F root ((selectedConstraint F root hk hcycle r).scope i)) ×
      A (parent F root ((selectedConstraint F root hk hcycle r).scope i))) ×
      (A ((F.outsideRecords root).get j).1.val × A ((F.outsideRecords root).get j).1.val)))
    (hB : IsBridge (selectedFork F root hk hcycle r i) ((F.outsideRecords root).get j).2 B)
    (hcontains : binaryProjection (F.componentSystem root).Solutions
      (parent F root ((selectedConstraint F root hk hcycle r).scope i))
      ((F.outsideRecords root).get j).1.val ⊆ bridgeDiagonal B) : False := by
  classical
  letI : ∀ x,Nonempty (A x) := fun x => ⟨seed x⟩
  let G := F.componentForkData root
  obtain ⟨p,hp,hselected⟩ := selectedFork_exists_original_occurrence F root hk hcycle r i hinj
  let q := F.minComponentOccurrence root ((F.outsideRecords root).get j).1
  have hqinside : q.val.constraint ∈ F.componentConstraints root := F.minComponentOccurrence_inside root _
  obtain ⟨p',hp'⟩ := F.componentList_occurrence_preimage root p hp
  obtain ⟨q',hq'⟩ := F.componentList_occurrence_preimage root q hqinside
  have hpe : G.congruenceAt p'=selectedFork F root hk hcycle r i := by
    change (F.selectConstraints (F.componentList root).get).congruenceAt p'=_
    rw [F.congruenceAt_includeSelection,hp',←hselected]
  have hqe : G.congruenceAt q'=F.congruenceAt q := by
    change (F.selectConstraints (F.componentList root).get).congruenceAt q'=_
    rw [F.congruenceAt_includeSelection,hq']
  have hdefect : ∃ o : Occurrence (F.componentSystem root),
      congruencePairs (G.congruence o) ≠ (F.componentSystem root).LinkedPairs o.var o.var := by
    push_neg at hcase
    obtain ⟨s,t,hne⟩ := hcase
    exact ⟨⟨s,t⟩,fun h => hne h.symm⟩
  obtain ⟨o,ho⟩ := hdefect
  obtain ⟨C,hC,hClinked⟩ := G.global_cover_bridge_of_injective_scope
    (F.componentSystem_cycle root hcycle) (F.componentForkData_connected root) hw harity o
    (hinj ((F.componentList root).get o.constraint)) ho q' p'
  rw [hqe,hpe] at hC
  have hCB := hC.compose hB (selectedFork_irreducible F root hk hcycle r i)
  obtain ⟨route⟩ := G.at_route_of_connected (F.componentForkData_connected root) q' p'
  have href : BridgeReflexive (relationCompose C B) := by
    intro a
    obtain ⟨row,hrow,hvalue⟩ := hsub ((F.outsideRecords root).get j).1.val a
    have hcovered : row ∈ G.coveredSystem.Solutions := fun s => (G.constraintCover_strict s).le (hrow s)
    have hlink : (row ((F.outsideRecords root).get j).1.val,
        row (parent F root ((selectedConstraint F root hk hcycle r).scope i))) ∈
        G.coveredSystem.LinkedPairs ((F.outsideRecords root).get j).1.val
          (parent F root ((selectedConstraint F root hk hcycle r).scope i)) :=
      ⟨route.path.withRelations G.constraintCover,
        (route.path.withRelations G.constraintCover).supports_solution hcovered⟩
    have hCpair := hClinked hlink
    have hproj : (row (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
        row ((F.outsideRecords root).get j).1.val) ∈
        binaryProjection (F.componentSystem root).Solutions
          (parent F root ((selectedConstraint F root hk hcycle r).scope i))
          ((F.outsideRecords root).get j).1.val := ⟨row,hrow,rfl,rfl⟩
    have hBpair := hcontains hproj
    rw [hvalue] at hCpair hBpair
    exact ⟨(row (parent F root ((selectedConstraint F root hk hcycle r).scope i)),
      row (parent F root ((selectedConstraint F root hk hcycle r).scope i))),hCpair,hBpair⟩
  have hadj : AreAdjacent (F.congruenceAt q) ((F.outsideRecords root).get j).2 := ⟨_,hCB,href⟩
  obtain ⟨qout,hqout,hqeq⟩ := F.outsideRecords_sound root (List.get_mem _ j)
  rw [←hqeq] at hadj
  exact hqout (F.adjacent_occurrence_in_component q qout hqinside hadj)

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
