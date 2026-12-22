import ImpDichotomy.CSP.DoubleCopyCoveredAssignments

/-!
# Actual intermediate optimal pairs in the two source-9.13 subcases

Case 2A has an occurring variable outside MinVar; its old and prime
readbacks are exactly equal. Case 2B has an actual outside congruence
record not containing the component linked congruence; the literal step-6
link enforces the common optimal congruence. In both cases an actual
component occurrence and optimal bridge carry the required intermediate
pair. The record below retains these concrete witnesses, rather than an
assumed optimal-pair transport principle.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ} [Fintype X] [DecidableEq X]
  {P : System X A m} [∀ j,DecidableEq (P.constraint j).Index]
  {w : ∀ x,(Fin k → A x) → A x} (F : ForkData P w) [∀ x,Finite (A x)]

structure OptimalAnchor (root : Fin m) (a : ∀ y,A (parent F root y)) where
  point : X
  occurrence : OccurrenceAt P point
  inside : occurrence.val.constraint∈F.componentConstraints root
  bridge : Set ((A point × A point) × (A point × A point))
  optimal : IsOptimalBridge (F.congruenceAt occurrence) bridge
  pair : ((oldRead F root a point,oldRead F root a point),
    (read F root 0 a point,read F root 0 a point))∈bridge

theorem exists_optimalAnchor_of_nonMinVariable (root : Fin m)
    (a : ∀ y,A (parent F root y)) (z : X) (hz : (F.componentSystem root).Occurs z)
    (hnonmin : z∉F.componentMinVariables root) : Nonempty (OptimalAnchor F root a) := by
  classical
  obtain ⟨q⟩ := hz
  let p := q.includeSelection (F.componentList root).get
  have hp : p.val.constraint∈F.componentConstraints root :=
    (F.mem_componentList root _).mp (List.get_mem _ q.val.constraint)
  obtain ⟨U,hU⟩ := exists_optimal_bridge (F.congruenceAt p) (F.irreducibleAt p).proper
  refine ⟨⟨z,p,hp,U,hU,?_⟩⟩
  rw [reads_agree_of_not_minVariable F root a hnonmin]
  exact hU.reflexive _

theorem system_optimal_pair_of_bad_outside (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (a : ∀ y,A (parent F root y)) (ha : a∈(system F root hk hcycle tables).Solutions)
    (x : F.componentMinVariables root) (p : OccurrenceAt P x.val)
    (hp : p.val.constraint∉F.componentConstraints root)
    (hbad : ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
      F.congruenceAt p) :
    (F.componentOptimalCongruence root x).setoid.r (oldRead F root a x.val) (read F root 0 a x.val) := by
  have hentry : (⟨x,congruencePairs (F.componentOptimalCongruence root x)⟩ :
      ComponentCopy.Link (A := A) (F.componentMinVariables root))∈F.componentOptimalLinks root hk hcycle := by
    apply List.mem_flatMap.mpr
    exact ⟨x,by simp,F.outsideOptimalEntries_contains root hk hcycle x p hp hbad⟩
  have hall := (ConstraintList.solutions_iff _ a).mp ha
  exact (optimal_satisfies_iff F root _ a).mp
    (hall _ (optimal_mem F root hk hcycle tables _ hentry))

theorem exists_optimalAnchor_of_bad_outside (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (tables : Tables F root)
    (a : ∀ y,A (parent F root y)) (ha : a∈(system F root hk hcycle tables).Solutions)
    (x : F.componentMinVariables root) (p : OccurrenceAt P x.val)
    (hp : p.val.constraint∉F.componentConstraints root)
    (hbad : ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val≤
      F.congruenceAt p) : Nonempty (OptimalAnchor F root a) := by
  refine ⟨⟨x.val,F.minComponentOccurrence root x,F.minComponentOccurrence_inside root x,
    F.componentOptimalBridge root x,F.componentOptimalBridge_optimal root x,?_⟩⟩
  exact system_optimal_pair_of_bad_outside F root hk hcycle tables a ha x p hp hbad

end ImpDichotomy.CSP.Heterogeneous.ForkData.DoubleCopy
