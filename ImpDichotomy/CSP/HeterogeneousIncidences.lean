import ImpDichotomy.CSP.HeterogeneousPaths
import ImpDichotomy.CSP.EndpointBridges

/-!
# Actual constraint occurrences and their coordinate-fork algebras

Every occurrence records an original indexed constraint and an original
argument.  Its carrier and operation are those of its actual scope
variable.  Critical rectangular constraints give the actual irreducible
coordinate congruences.  Path cycle consistency supplies subdirectness;
it is not added as an independent hypothesis of the global theorem.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X : Type} {A : X → Type} {m k : ℕ}

structure Occurrence (P : System X A m) where
  constraint : Fin m
  argument : (P.constraint constraint).Index

def Occurrence.var {P : System X A m} (o : Occurrence P) : X :=
  (P.constraint o.constraint).scope o.argument

theorem System.subdirect_of_pathCycle {P : System X A m} (hcycle : P.IsPathCycleConsistent)
    (j : Fin m) : Relations.IsSubdirectRelation (P.constraint j).relation := by
  intro i a
  obtain ⟨t, ht, _, hti, _⟩ := hcycle _ a (.step j i i)
  exact ⟨t, ht, hti⟩

variable (P : System X A m) [∀ j : Fin m, DecidableEq (P.constraint j).Index]

structure ForkData (w : ∀ x, (Fin k → A x) → A x) : Prop where
  critical : ∀ j, Relations.IsCritical (fun i => w ((P.constraint j).scope i)) (P.constraint j).relation
  subdirect : ∀ j, Relations.IsSubdirectRelation (P.constraint j).relation
  rectangular : ∀ j, Relations.IsRectangular (P.constraint j).relation

namespace ForkData

variable {P} {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

def congruence (o : Occurrence P) : OperationCongruence (w o.var) :=
  Relations.coordinateCongruence (fun i => w ((P.constraint o.constraint).scope i))
    (F.critical o.constraint).meet_irreducible.closed (F.subdirect o.constraint) o.argument
    (F.rectangular o.constraint o.argument)

theorem irreducible (o : Occurrence P) : Relations.IsIrreducibleCongruence (F.congruence o) :=
  (F.critical o.constraint).coordinateCongruence_irreducible (F.subdirect o.constraint)
    o.argument (F.rectangular o.constraint o.argument)

/-- Every within-constraint step has an actual bridge containing its exact
endpoint relation.  Equal argument positions use the actual self-bridge. -/
theorem within_constraint_bridge [∀ x, Finite (A x)]
    (j : Fin m) (i i' : (P.constraint j).Index) :
    ∃ B : Set ((A ((P.constraint j).scope i) × A ((P.constraint j).scope i)) ×
      (A ((P.constraint j).scope i') × A ((P.constraint j).scope i'))),
      Relations.IsBridge (F.congruence ⟨j, i⟩) (F.congruence ⟨j, i'⟩) B ∧
      (ConstraintPath.step j i i').relation ⊆ Relations.bridgeDiagonal B := by
  classical
  by_cases hii' : i = i'
  · subst i'
    refine ⟨Relations.selfBridge (F.congruence ⟨j, i⟩),
      Relations.selfBridge_isBridge _ (F.irreducible ⟨j, i⟩).proper, ?_⟩
    rintro ⟨a, b⟩ ⟨t, ht, _, hta, htb⟩
    have hab : a = b := hta.symm.trans htb
    subst b
    exact Relations.selfBridge_reflexive _ a
  · refine ⟨Relations.endpointBridge (P.constraint j).relation i i',
      (F.critical j).endpointBridge_isBridge (F.subdirect j) hii'
        (F.rectangular j i) (F.rectangular j i'), ?_⟩
    rw [Relations.endpointBridge_diagonal]
    rintro ⟨a, b⟩ ⟨t, ht, _, hta, htb⟩
    exact ⟨t, ht, hta, htb⟩

end ForkData
end ImpDichotomy.CSP.Heterogeneous
