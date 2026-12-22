import ImpDichotomy.CSP.ComponentLinkedCongruences
import ImpDichotomy.CSP.OptimalDiagonalGrowth

/-!
# The actual common optimal congruence of a finite component

Choose a real minimal occurrence for each MinVar and an actual optimal
bridge there.  Native connectedness and cycle consistency prove adjacency
to every other occurrence in that component, so the resulting optimal
congruence is independent of both choices.  Its diagonal contains the
actual linked congruence.  These are the data used by T3's fifth step.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

theorem component_occurrences_adjacent (root : Fin m) (hcycle : P.IsPathCycleConsistent)
    {x : X} (p q : OccurrenceAt P x)
    (hp : p.val.constraint ∈ F.componentConstraints root)
    (hq : q.val.constraint ∈ F.componentConstraints root) :
    AreAdjacent (F.congruenceAt p) (F.congruenceAt q) := by
  obtain ⟨p', hp'⟩ := F.componentList_occurrence_preimage root p hp
  obtain ⟨q', hq'⟩ := F.componentList_occurrence_preimage root q hq
  obtain ⟨B, hB, href⟩ := (F.componentForkData root).common_variable_bridge
    (F.componentSystem_cycle root hcycle) (F.componentForkData_connected root) p' q'
  have hpe : (F.componentForkData root).congruenceAt p' = F.congruenceAt p := by
    change (F.selectConstraints (F.componentList root).get).congruenceAt p' = _
    rw [F.congruenceAt_includeSelection, hp']
  have hqe : (F.componentForkData root).congruenceAt q' = F.congruenceAt q := by
    change (F.selectConstraints (F.componentList root).get).congruenceAt q' = _
    rw [F.congruenceAt_includeSelection, hq']
  rw [hpe, hqe] at hB
  exact ⟨B, hB, href⟩

variable [Fintype X]

noncomputable def minComponentOccurrence (root : Fin m) (x : F.componentMinVariables root) :
    OccurrenceAt P x.val :=
  Classical.choose ((F.mem_componentMinVariables root x.val).mp x.property)

omit [∀ x, Finite (A x)] in
theorem minComponentOccurrence_inside (root : Fin m) (x : F.componentMinVariables root) :
    (F.minComponentOccurrence root x).val.constraint ∈ F.componentConstraints root :=
  (Classical.choose_spec ((F.mem_componentMinVariables root x.val).mp x.property)).1

omit [∀ x, Finite (A x)] in
theorem minComponentOccurrence_minimal (root : Fin m) (x : F.componentMinVariables root) :
    F.congruenceAt (F.minComponentOccurrence root x) ∈ F.firstCharacteristic x.val :=
  (Classical.choose_spec ((F.mem_componentMinVariables root x.val).mp x.property)).2

noncomputable def componentOptimalBridge (root : Fin m) (x : F.componentMinVariables root) :
    Set ((A x.val × A x.val) × (A x.val × A x.val)) :=
  Classical.choose (exists_optimal_bridge (F.congruenceAt (F.minComponentOccurrence root x))
    (F.irreducibleAt (F.minComponentOccurrence root x)).proper)

theorem componentOptimalBridge_optimal (root : Fin m) (x : F.componentMinVariables root) :
    IsOptimalBridge (F.congruenceAt (F.minComponentOccurrence root x)) (F.componentOptimalBridge root x) :=
  Classical.choose_spec (exists_optimal_bridge (F.congruenceAt (F.minComponentOccurrence root x))
    (F.irreducibleAt (F.minComponentOccurrence root x)).proper)

noncomputable def componentOptimalCongruence (root : Fin m) (x : F.componentMinVariables root) :
    OperationCongruence (w x.val) :=
  (F.componentOptimalBridge_optimal root x).diagonalCongruence
    (F.irreducibleAt (F.minComponentOccurrence root x))

theorem componentOptimalCongruence_eq_any_diagonal (root : Fin m)
    (hcycle : P.IsPathCycleConsistent) (x : F.componentMinVariables root)
    (q : OccurrenceAt P x.val) (hq : q.val.constraint ∈ F.componentConstraints root)
    {B : Set ((A x.val × A x.val) × (A x.val × A x.val))}
    (hB : IsOptimalBridge (F.congruenceAt q) B) :
    congruencePairs (F.componentOptimalCongruence root x) = bridgeDiagonal B :=
  optimal_diagonal_eq_of_adjacent (F.componentOptimalBridge_optimal root x) hB
    (F.irreducibleAt (F.minComponentOccurrence root x)) (F.irreducibleAt q)
    (F.component_occurrences_adjacent root hcycle _ q (F.minComponentOccurrence_inside root x) hq)

theorem componentOptimalCongruence_contains_linked (root : Fin m)
    (hcycle : P.IsPathCycleConsistent) (x : F.componentMinVariables root) :
    (F.componentSystem root).LinkedPairs x.val x.val ⊆
      congruencePairs (F.componentOptimalCongruence root x) := by
  let p := F.minComponentOccurrence root x
  obtain ⟨p', hp'⟩ := F.componentList_occurrence_preimage root p (F.minComponentOccurrence_inside root x)
  obtain ⟨route⟩ := (F.componentForkData root).at_route_of_connected
    (F.componentForkData_connected root) p' p'
  obtain ⟨path, hpath⟩ := ConstraintPath.exists_path_defining_linked
    (F.componentSystem_cycle root hcycle) route.path
  obtain ⟨S⟩ := (F.componentForkData root).bridge_for_path
    (F.componentSystem_cycle root hcycle) (F.componentForkData_connected root) path p' p'
  have hpe : (F.componentForkData root).congruenceAt p' = F.congruenceAt p := by
    change (F.selectConstraints (F.componentList root).get).congruenceAt p' = _
    rw [F.congruenceAt_includeSelection, hp']
  have hB := S.isBridge
  rw [hpe] at hB
  have hcontains : (F.componentSystem root).LinkedPairs x.val x.val ⊆ bridgeDiagonal S.bridge := by
    intro q hq
    exact S.contains ((Eq.to_iff (congrArg (fun R => q ∈ R) hpath)).mpr hq)
  have href : BridgeReflexive S.bridge :=
    fun a => hcontains ((F.componentSystem root).linkedPairs_refl x.val a)
  exact hcontains.trans ((F.componentOptimalBridge_optimal root x).contains_reflexive_diagonal
    (F.irreducibleAt p) hB href)

theorem componentLinked_le_optimalCongruence (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (x : F.componentMinVariables root) :
    (F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val ≤
      F.componentOptimalCongruence root x :=
  fun _ _ h => F.componentOptimalCongruence_contains_linked root hcycle x h

end ImpDichotomy.CSP.Heterogeneous.ForkData
