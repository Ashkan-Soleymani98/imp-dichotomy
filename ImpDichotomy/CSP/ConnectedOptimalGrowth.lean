import ImpDichotomy.CSP.OptimalDiagonalGrowth

/-!
# Strict optimal growth at every occurrence of a connected system

A strict self-optimal diagonal at one actual occurrence is transported by
actual profiled global bridges to every other occurrence.  Reflexivity of
the constructed detour uses an actual route and cycle consistency; it is
not a premise on the composed relation.  An actual linked pair outside an
endpoint congruence therefore forces strict self-optimal growth everywhere.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

namespace ForkData

/-- Insert the actual strict self-optimal bridge into a route to and from
its occurrence.  Strict forks reach both ends by the proved four-case
composition lemmas. -/
theorem expanded_reflexive_bridge_at_of_strict (hcycle : P.IsPathCycleConsistent)
    (hconnected : F.IsConnected) (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    {x₀ : X} (p₀ : OccurrenceAt P x₀)
    {O : Set ((A x₀ × A x₀) × (A x₀ × A x₀))}
    (hO : Relations.IsOptimalBridge (F.congruenceAt p₀) O)
    (hstrict : Relations.congruencePairs (F.congruenceAt p₀) ⊂ Relations.bridgeDiagonal O)
    {x : X} (p : OccurrenceAt P x) :
    ∃ B : Set ((A x × A x) × (A x × A x)),
      Relations.IsBridge (F.congruenceAt p) (F.congruenceAt p) B ∧
      Relations.BridgeReflexive B ∧
      Relations.BridgeForkExpanded (F.congruenceAt p) (F.congruenceAt p) B := by
  obtain ⟨R, hR, hRcontains, hRforks⟩ :=
    F.profiled_global_bridge_at hcycle hconnected hw hk p p₀
  obtain ⟨S, hS, hScontains, hSforks⟩ :=
    F.profiled_global_bridge_at hcycle hconnected hw hk p₀ p
  have hRO := hR.compose hO.bridge (F.irreducibleAt p₀)
  have hOforks := hO.fork_expanded_of_strict (F.irreducibleAt p₀) hstrict
  refine ⟨relationCompose (relationCompose R O) S,
    hRO.compose hS (F.irreducibleAt p₀), ?_,
    hRO.compose_fork_expanded_left hS
      (hR.compose_fork_expanded_right hO.bridge hRforks hOforks) hSforks⟩
  intro a
  obtain ⟨route⟩ := F.at_route_of_connected hconnected p p₀
  obtain ⟨b, hab, hba⟩ := hcycle x a (route.path.append route.path.reverse)
  exact ⟨(b, b), ⟨(b, b), hRcontains (show (a, b) ∈ P.LinkedPairs x x₀ from ⟨route.path, hab⟩), hO.reflexive b⟩,
    hScontains (show (b, a) ∈ P.LinkedPairs x₀ x from ⟨route.path.reverse, hba⟩)⟩

/-- An actual linked pair outside one coordinate congruence forces every
self-optimal diagonal in the connected instance to be strictly larger. -/
theorem optimal_diagonal_strict_everywhere_of_linked_witness
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    {x₀ : X} (p₀ : OccurrenceAt P x₀) {a b : A x₀}
    (hlinked : (a, b) ∈ P.LinkedPairs x₀ x₀)
    (hout : ¬(F.congruenceAt p₀).setoid.r a b)
    {x : X} (p : OccurrenceAt P x)
    {B : Set ((A x × A x) × (A x × A x))}
    (hB : Relations.IsOptimalBridge (F.congruenceAt p) B) :
    Relations.congruencePairs (F.congruenceAt p) ⊂ Relations.bridgeDiagonal B := by
  obtain ⟨C, hC, hCcontains, _⟩ :=
    F.profiled_global_bridge_at hcycle hconnected hw hk p₀ p₀
  have hrefC : Relations.BridgeReflexive C := by
    intro z
    exact hCcontains (show (z, z) ∈ P.LinkedPairs x₀ x₀ from ⟨.nil x₀, rfl⟩)
  obtain ⟨O, hO⟩ := Relations.exists_optimal_bridge (F.congruenceAt p₀) (F.irreducibleAt p₀).proper
  have hstrict := hO.diagonal_strict_of_reflexive_witness (F.irreducibleAt p₀)
    hC hrefC (hCcontains hlinked) hout
  obtain ⟨Y, hY, hrefY, hYforks⟩ :=
    F.expanded_reflexive_bridge_at_of_strict hcycle hconnected hw hk p₀ hO hstrict p
  exact hB.diagonal_strict_of_expanded_reflexive (F.irreducibleAt p) hY hrefY hYforks

end ForkData
end ImpDichotomy.CSP.Heterogeneous
