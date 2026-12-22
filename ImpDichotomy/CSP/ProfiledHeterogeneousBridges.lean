import ImpDichotomy.CSP.HeterogeneousGlobalBridges
import ImpDichotomy.CSP.EndpointForkDichotomy

/-!
# Global actual-path bridges with the proved two-sided fork alternative

Every common-variable crossing is an actual optimal-between bridge;
every within-constraint crossing is the actual endpoint bridge (or the
self-bridge for equal positions).  The proved local dichotomies and all
four proved composition cases construct the endpoint-fork alternative for
an arbitrary actual path and for the entire linked-pair relation.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

namespace ForkData

theorem common_variable_profiled_bridge (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k) {x : X} (p q : OccurrenceAt P x) :
    ∃ B : Set ((A x × A x) × (A x × A x)),
      Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) B ∧ Relations.BridgeReflexive B ∧
      (Relations.BridgeForkExact (F.congruenceAt p) (F.congruenceAt q) B ∨
        Relations.BridgeForkExpanded (F.congruenceAt p) (F.congruenceAt q) B) := by
  obtain ⟨B₀, hB₀, href₀⟩ := F.common_variable_bridge hcycle hconnected p q
  obtain ⟨B, hB⟩ := Relations.exists_optimal_bridge_between ⟨B₀, hB₀, href₀⟩
  exact ⟨B, hB.bridge, hB.reflexive, hB.fork_dichotomy (hw x) hk (F.irreducibleAt p) (F.irreducibleAt q)⟩

theorem within_profiled_bridge (j : Fin m) (i i' : (P.constraint j).Index) :
    ∃ B : Set ((A ((P.constraint j).scope i) × A ((P.constraint j).scope i)) ×
      (A ((P.constraint j).scope i') × A ((P.constraint j).scope i'))),
      Relations.IsBridge (F.congruence ⟨j, i⟩) (F.congruence ⟨j, i'⟩) B ∧
      (ConstraintPath.step j i i').relation ⊆ Relations.bridgeDiagonal B ∧
      (Relations.BridgeForkExact (F.congruence ⟨j, i⟩) (F.congruence ⟨j, i'⟩) B ∨
        Relations.BridgeForkExpanded (F.congruence ⟨j, i⟩) (F.congruence ⟨j, i'⟩) B) := by
  classical
  by_cases hii' : i = i'
  · subst i'
    let c := F.congruence ⟨j, i⟩
    have hdiag : Relations.bridgeDiagonal (Relations.selfBridge c) = Relations.congruencePairs c := by
      ext p
      exact and_self_iff
    refine ⟨Relations.selfBridge c, Relations.selfBridge_isBridge c (F.irreducible ⟨j, i⟩).proper,
      ?_, Or.inl ⟨?_, ?_⟩⟩
    · rintro ⟨a, b⟩ ⟨t, ht, _, hta, htb⟩
      have hab : a = b := hta.symm.trans htb
      subst b
      exact Relations.selfBridge_reflexive c a
    · rw [hdiag, Relations.binaryLeftFork_congruence]
    · rw [hdiag, Relations.binaryRightFork_congruence]
  · refine ⟨Relations.endpointBridge (P.constraint j).relation i i',
      (F.critical j).endpointBridge_isBridge (F.subdirect j) hii'
        (F.rectangular j i) (F.rectangular j i'), ?_,
      (F.critical j).endpointBridge_fork_dichotomy (F.subdirect j) hii'
        (F.rectangular j i) (F.rectangular j i')⟩
    rw [Relations.endpointBridge_diagonal]
    rintro ⟨a, b⟩ ⟨t, ht, _, hta, htb⟩
    exact ⟨t, ht, hta, htb⟩

structure ProfiledPathBridge {x y : X} (p : OccurrenceAt P x) (q : OccurrenceAt P y)
    (path : ConstraintPath P x y) extends F.PathBridge p q path where
  forks : Relations.BridgeForkExact (F.congruenceAt p) (F.congruenceAt q) bridge ∨
    Relations.BridgeForkExpanded (F.congruenceAt p) (F.congruenceAt q) bridge

variable {F}

def ProfiledPathBridge.append {x y z : X} {p : OccurrenceAt P x} {q : OccurrenceAt P y}
    {r : OccurrenceAt P z} {path : ConstraintPath P x y} {rest : ConstraintPath P y z}
    (R : F.ProfiledPathBridge p q path) (S : F.ProfiledPathBridge q r rest) :
    F.ProfiledPathBridge p r (path.append rest) where
  toPathBridge := R.toPathBridge.append S.toPathBridge
  forks := R.isBridge.compose_fork_dichotomy S.isBridge R.forks S.forks

variable (F)

theorem profiled_bridge_for_path (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    {x y : X} (path : ConstraintPath P x y) :
    ∀ p : OccurrenceAt P x, ∀ q : OccurrenceAt P y, Nonempty (F.ProfiledPathBridge p q path) := by
  induction path with
  | nil x =>
      intro p q
      obtain ⟨B, hB, href, hforks⟩ := F.common_variable_profiled_bridge hcycle hconnected hw hk p q
      refine ⟨{bridge := B, isBridge := hB, contains := ?_, forks := hforks}⟩
      rintro ⟨a, b⟩ hab
      change a = b at hab
      subst b
      exact href a
  | transport e =>
      cases e
      intro p q
      obtain ⟨B, hB, href, hforks⟩ := F.common_variable_profiled_bridge hcycle hconnected hw hk p q
      refine ⟨{bridge := B, isBridge := hB, contains := ?_, forks := hforks}⟩
      rintro ⟨a, b⟩ hab
      change a = b at hab
      subst b
      exact href a
  | step j i i' =>
      intro p q
      let first := OccurrenceAt.argument P j i
      let last := OccurrenceAt.argument P j i'
      obtain ⟨B₁, hB₁, href₁, hforks₁⟩ := F.common_variable_profiled_bridge hcycle hconnected hw hk p first
      obtain ⟨B₂, hB₂, hcontains₂, hforks₂⟩ := F.within_profiled_bridge j i i'
      obtain ⟨B₃, hB₃, href₃, hforks₃⟩ := F.common_variable_profiled_bridge hcycle hconnected hw hk last q
      have hB₁₂ := hB₁.compose hB₂ (F.irreducibleAt first)
      refine ⟨{
        bridge := relationCompose (relationCompose B₁ B₂) B₃
        isBridge := hB₁₂.compose hB₃ (F.irreducibleAt last)
        contains := ?_
        forks := hB₁₂.compose_fork_dichotomy hB₃
          (hB₁.compose_fork_dichotomy hB₂ hforks₁ hforks₂) hforks₃
      }⟩
      rintro ⟨a, b⟩ hab
      exact ⟨(b, b), ⟨(a, a), href₁ a,
        hcontains₂ (show (a, b) ∈ (ConstraintPath.step j i i').relation from hab)⟩, href₃ b⟩
  | append path rest ihpath ihrest =>
      intro p q
      let middle := path.endingOccurrence p
      obtain ⟨R⟩ := ihpath p middle
      obtain ⟨S⟩ := ihrest middle q
      exact ⟨R.append S⟩

theorem profiled_global_bridge_at (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    {x y : X} (p : OccurrenceAt P x) (q : OccurrenceAt P y) :
    ∃ B : Set ((A x × A x) × (A y × A y)),
      Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) B ∧
      P.LinkedPairs x y ⊆ Relations.bridgeDiagonal B ∧
      (Relations.BridgeForkExact (F.congruenceAt p) (F.congruenceAt q) B ∨
        Relations.BridgeForkExpanded (F.congruenceAt p) (F.congruenceAt q) B) := by
  obtain ⟨R⟩ := F.at_route_of_connected hconnected p q
  obtain ⟨path, heq⟩ := ConstraintPath.exists_path_defining_linked hcycle R.path
  obtain ⟨S⟩ := F.profiled_bridge_for_path hcycle hconnected hw hk path p q
  refine ⟨S.bridge, S.isBridge, ?_, S.forks⟩
  intro u hu
  exact S.contains ((Eq.to_iff (congrArg (fun T => u ∈ T) heq)).mpr hu)

end ForkData
end ImpDichotomy.CSP.Heterogeneous
