import ImpDichotomy.CSP.CoveredConstraintPaths
import ImpDichotomy.CSP.CoverProjectionBridges

/-!
# Global bridges for the actual canonical covered system

If one actual linked pair is outside its coordinate congruence, the
proved propagation theorem forces every self-optimal diagonal to grow.
The proved cover-projection theorem then supplies each within-constraint
step of a bridge for the actual system whose tables are their canonical
compatible covers.  A finite maximal-support path in that weakened
system gives one bridge containing all of its linked pairs.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

namespace ForkData

noncomputable def coveredSystem : System X A m := P.withRelations F.constraintCover

theorem coveredSystem_cycle (hcycle : P.IsPathCycleConsistent) :
    F.coveredSystem.IsPathCycleConsistent :=
  P.pathCycleConsistent_withRelations hcycle F.constraintCover (fun j => (F.constraintCover_strict j).le)

/-- This local bridge covers the actual covered table.  Its strict
self-optimal diagonal is derived from the original system, not supplied. -/
theorem within_cover_bridge_of_linked_witness
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    {x₀ : X} (p₀ : OccurrenceAt P x₀) {a₀ b₀ : A x₀}
    (hlinked : (a₀, b₀) ∈ P.LinkedPairs x₀ x₀)
    (hout : ¬(F.congruenceAt p₀).setoid.r a₀ b₀)
    (j : Fin m) (i i' : (P.constraint j).Index) :
    ∃ B : Set ((A ((P.constraint j).scope i) × A ((P.constraint j).scope i)) ×
      (A ((P.constraint j).scope i') × A ((P.constraint j).scope i'))),
      Relations.IsBridge (F.congruence ⟨j, i⟩) (F.congruence ⟨j, i'⟩) B ∧
      (ConstraintPath.step (P := F.coveredSystem) j i i').relation ⊆ Relations.bridgeDiagonal B := by
  classical
  by_cases hii' : i = i'
  · subst i'
    refine ⟨Relations.selfBridge (F.congruence ⟨j, i⟩),
      Relations.selfBridge_isBridge _ (F.irreducible ⟨j, i⟩).proper, ?_⟩
    rintro ⟨a, b⟩ ⟨t, ht, _, hta, htb⟩
    have hab : a = b := hta.symm.trans htb
    subst b
    exact Relations.selfBridge_reflexive _ a
  · let last := OccurrenceAt.argument P j i'
    obtain ⟨O, hO⟩ := Relations.exists_optimal_bridge (F.congruenceAt last) (F.irreducibleAt last).proper
    have hstrict := F.optimal_diagonal_strict_everywhere_of_linked_witness
      hcycle hconnected hw hk p₀ hlinked hout last hO
    obtain ⟨hB, hcontains⟩ := (F.critical j).bridge_contains_cover_projection (F.subdirect j) hii'
      (F.rectangular j i) (F.rectangular j i') (F.constraintCover_least j) hO
      (fun heq => hstrict.ne heq.symm)
    refine ⟨_, hB, ?_⟩
    rintro ⟨a, b⟩ ⟨t, ht, _, hta, htb⟩
    exact hcontains (show (a, b) ∈ Relations.binaryProjection (F.constraintCover j) i i' from
      ⟨t, ht, hta, htb⟩)

structure CoveredPathBridge {x y : X} (p : OccurrenceAt P x) (q : OccurrenceAt P y)
    (path : ConstraintPath F.coveredSystem x y) where
  bridge : Set ((A x × A x) × (A y × A y))
  isBridge : Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) bridge
  contains : path.relation ⊆ Relations.bridgeDiagonal bridge

variable {F}

def CoveredPathBridge.append {x y z : X} {p : OccurrenceAt P x} {q : OccurrenceAt P y}
    {r : OccurrenceAt P z} {path : ConstraintPath F.coveredSystem x y}
    {rest : ConstraintPath F.coveredSystem y z}
    (R : F.CoveredPathBridge p q path) (S : F.CoveredPathBridge q r rest) :
    F.CoveredPathBridge p r (path.append rest) where
  bridge := relationCompose R.bridge S.bridge
  isBridge := R.isBridge.compose S.isBridge (F.irreducibleAt q)
  contains := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact ⟨(b, b), R.contains (show (a, b) ∈ path.relation from hab),
      S.contains (show (b, c) ∈ rest.relation from hbc)⟩

variable (F)

/-- Every actual path in the fully covered system has a bridge between
the original endpoint coordinate congruences. -/
theorem bridge_for_covered_path_of_linked_witness
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    {x₀ : X} (p₀ : OccurrenceAt P x₀) {a₀ b₀ : A x₀}
    (hlinked : (a₀, b₀) ∈ P.LinkedPairs x₀ x₀)
    (hout : ¬(F.congruenceAt p₀).setoid.r a₀ b₀)
    {x y : X} (path : ConstraintPath F.coveredSystem x y) :
    ∀ p : OccurrenceAt P x, ∀ q : OccurrenceAt P y, Nonempty (F.CoveredPathBridge p q path) := by
  induction path with
  | nil x =>
      intro p q
      obtain ⟨B, hB, href⟩ := F.common_variable_bridge hcycle hconnected p q
      refine ⟨⟨B, hB, ?_⟩⟩
      rintro ⟨a, b⟩ hab
      change a = b at hab
      subst b
      exact href a
  | transport e =>
      cases e
      intro p q
      obtain ⟨B, hB, href⟩ := F.common_variable_bridge hcycle hconnected p q
      refine ⟨⟨B, hB, ?_⟩⟩
      rintro ⟨a, b⟩ hab
      change a = b at hab
      subst b
      exact href a
  | step j i i' =>
      intro p q
      let first := OccurrenceAt.argument P j i
      let last := OccurrenceAt.argument P j i'
      obtain ⟨B₁, hB₁, href₁⟩ := F.common_variable_bridge hcycle hconnected p first
      obtain ⟨B₂, hB₂, hcontains₂⟩ :=
        F.within_cover_bridge_of_linked_witness hcycle hconnected hw hk p₀ hlinked hout j i i'
      obtain ⟨B₃, hB₃, href₃⟩ := F.common_variable_bridge hcycle hconnected last q
      refine ⟨⟨relationCompose (relationCompose B₁ B₂) B₃,
        (hB₁.compose hB₂ (F.irreducibleAt first)).compose hB₃ (F.irreducibleAt last), ?_⟩⟩
      rintro ⟨a, b⟩ hab
      exact ⟨(b, b), ⟨(a, a), href₁ a,
        hcontains₂ (show (a, b) ∈ (ConstraintPath.step (P := F.coveredSystem) j i i').relation from hab)⟩,
        href₃ b⟩
  | append path rest ihpath ihrest =>
      intro p q
      let p' : OccurrenceAt F.coveredSystem _ := p.withRelations F.constraintCover
      let middle := (path.endingOccurrence p').ofWithRelations F.constraintCover
      obtain ⟨R⟩ := ihpath p middle
      obtain ⟨S⟩ := ihrest middle q
      exact ⟨R.append S⟩

/-- Source 8.22, second assertion in its direct witness form.  A bridge
containing all linked pairs of the actual canonical covered system is
constructed from the original connected cycle-consistent critical system. -/
theorem global_cover_bridge_of_linked_witness
    (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (hw : ∀ x, IsWeakNearUnanimity (w x)) (hk : 2 ≤ k)
    {x₀ : X} (p₀ : OccurrenceAt P x₀) {a₀ b₀ : A x₀}
    (hlinked : (a₀, b₀) ∈ P.LinkedPairs x₀ x₀)
    (hout : ¬(F.congruenceAt p₀).setoid.r a₀ b₀)
    {x y : X} (p : OccurrenceAt P x) (q : OccurrenceAt P y) :
    ∃ B : Set ((A x × A x) × (A y × A y)),
      Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) B ∧
      F.coveredSystem.LinkedPairs x y ⊆ Relations.bridgeDiagonal B := by
  obtain ⟨route⟩ := F.at_route_of_connected hconnected p q
  obtain ⟨path, heq⟩ := ConstraintPath.exists_path_defining_linked (F.coveredSystem_cycle hcycle)
    (route.path.withRelations F.constraintCover)
  obtain ⟨B⟩ := F.bridge_for_covered_path_of_linked_witness hcycle hconnected hw hk p₀ hlinked hout path p q
  refine ⟨B.bridge, B.isBridge, ?_⟩
  intro u hu
  exact B.contains ((Eq.to_iff (congrArg (fun R => u ∈ R) heq)).mpr hu)

end ForkData
end ImpDichotomy.CSP.Heterogeneous
