import ImpDichotomy.CSP.HeterogeneousBridgeTransport

/-!
# Global bridges containing all actual linked pairs

This proves the first part of Zhuk Theorem 8.22 for actual finite
heterogeneous systems.  Connected-graph routes and cycle consistency first
prove adjacency at every common variable.  Every actual constraint path
then yields a bridge.  The proved finite maximal-support path realizes
all linked pairs, so no global bridge or path-lifting principle is an
assumption of the theorem.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ} {P : System X A m}

namespace ConstraintPath

theorem supports_cast_of_cycle (hcycle : P.IsPathCycleConsistent)
    {x y : X} (p : ConstraintPath P x y) (e : x = y) (a : A x) :
    p.Supports a (castValue e a) := by
  obtain ⟨b, hp, hb⟩ := hcycle x a (p.append (.transport e.symm))
  change castValue e.symm b = a at hb
  have hcast := congrArg (castValue e) hb
  rw [castValue_symm_right] at hcast
  exact hcast ▸ hp

end ConstraintPath

variable [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

namespace ForkData

theorem common_variable_bridge (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    {x : X} (p q : OccurrenceAt P x) :
    ∃ B : Set ((A x × A x) × (A x × A x)),
      Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) B ∧ Relations.BridgeReflexive B := by
  obtain ⟨R⟩ := F.at_route_of_connected hconnected p q
  exact ⟨R.bridge, R.isBridge, fun a =>
    R.contains (show (a, a) ∈ R.path.relation from hcycle x a R.path)⟩

structure PathBridge {x y : X} (p : OccurrenceAt P x) (q : OccurrenceAt P y)
    (path : ConstraintPath P x y) where
  bridge : Set ((A x × A x) × (A y × A y))
  isBridge : Relations.IsBridge (F.congruenceAt p) (F.congruenceAt q) bridge
  contains : path.relation ⊆ Relations.bridgeDiagonal bridge

variable {F}

def PathBridge.append {x y z : X} {p : OccurrenceAt P x} {q : OccurrenceAt P y} {r : OccurrenceAt P z}
    {path : ConstraintPath P x y} {rest : ConstraintPath P y z}
    (R : F.PathBridge p q path) (S : F.PathBridge q r rest) : F.PathBridge p r (path.append rest) where
  bridge := relationCompose R.bridge S.bridge
  isBridge := R.isBridge.compose S.isBridge (F.irreducibleAt q)
  contains := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact ⟨(b, b), R.contains (show (a, b) ∈ path.relation from hab),
      S.contains (show (b, c) ∈ rest.relation from hbc)⟩

variable (F)

theorem bridge_for_path (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    {x y : X} (path : ConstraintPath P x y) :
    ∀ p : OccurrenceAt P x, ∀ q : OccurrenceAt P y, Nonempty (F.PathBridge p q path) := by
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
      intro p q
      obtain ⟨R⟩ := F.at_route_of_connected hconnected p q
      refine ⟨⟨R.bridge, R.isBridge, ?_⟩⟩
      rintro ⟨a, b⟩ hab
      have hs := ConstraintPath.supports_cast_of_cycle hcycle R.path e a
      change castValue e a = b at hab
      rw [hab] at hs
      exact R.contains (show (a, b) ∈ R.path.relation from hs)
  | step j i i' =>
      intro p q
      let first := OccurrenceAt.argument P j i
      let last := OccurrenceAt.argument P j i'
      obtain ⟨B₁, hB₁, href₁⟩ := F.common_variable_bridge hcycle hconnected p first
      obtain ⟨B₂, hB₂, hcontains₂⟩ := F.within_constraint_bridge j i i'
      obtain ⟨B₃, hB₃, href₃⟩ := F.common_variable_bridge hcycle hconnected last q
      refine ⟨⟨relationCompose (relationCompose B₁ B₂) B₃,
        (hB₁.compose hB₂ (F.irreducibleAt first)).compose hB₃ (F.irreducibleAt last), ?_⟩⟩
      rintro ⟨a, b⟩ hab
      exact ⟨(b, b), ⟨(a, a), href₁ a,
        hcontains₂ (show (a, b) ∈ (ConstraintPath.step j i i').relation from hab)⟩, href₃ b⟩
  | append path rest ihpath ihrest =>
      intro p q
      let middle := path.endingOccurrence p
      obtain ⟨R⟩ := ihpath p middle
      obtain ⟨S⟩ := ihrest middle q
      exact ⟨R.append S⟩

/-- Source 8.22, first assertion: the bridge is constructed from the actual
connected system and contains its entire actual linked-pair relation. -/
theorem global_bridge (hcycle : P.IsPathCycleConsistent) (hconnected : F.IsConnected)
    (p q : Occurrence P) :
    ∃ B : Set ((A p.var × A p.var) × (A q.var × A q.var)),
      Relations.IsBridge (F.congruence p) (F.congruence q) B ∧
      P.LinkedPairs p.var q.var ⊆ Relations.bridgeDiagonal B := by
  let p' : OccurrenceAt P p.var := ⟨p, rfl⟩
  let q' : OccurrenceAt P q.var := ⟨q, rfl⟩
  obtain ⟨R⟩ := F.at_route_of_connected hconnected p' q'
  obtain ⟨path, heq⟩ := ConstraintPath.exists_path_defining_linked hcycle R.path
  obtain ⟨S⟩ := F.bridge_for_path hcycle hconnected path p' q'
  refine ⟨S.bridge, S.isBridge, ?_⟩
  intro u hu
  exact S.contains ((Eq.to_iff (congrArg (fun T => u ∈ T) heq)).mpr hu)

end ForkData
end ImpDichotomy.CSP.Heterogeneous
