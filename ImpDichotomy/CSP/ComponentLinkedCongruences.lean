import ImpDichotomy.CSP.NativeComponentConnectivity
import ImpDichotomy.CSP.LinkedSuccessorPaths

/-!
# Case 1 endpoint comparisons for the actual selected component

The common congruence is the actual native linked congruence.  Occurrence
inclusion and the complete component list prove equality for every
original occurrence in the component.  Hence the outside comparison
needs no separate single-congruence or successor-containment premise.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

noncomputable def componentSystem (root : Fin m) : System X A (F.componentList root).length :=
  P.selectConstraints (F.componentList root).get

noncomputable instance componentSystem_indexDecidableEq (root : Fin m) (j : Fin (F.componentList root).length) :
    DecidableEq ((F.componentSystem root).constraint j).Index :=
  inferInstanceAs (DecidableEq (P.constraint ((F.componentList root).get j)).Index)

def componentForkData (root : Fin m) : ForkData (F.componentSystem root) w :=
  F.selectConstraints (F.componentList root).get

theorem componentSystem_cycle (root : Fin m) (hcycle : P.IsPathCycleConsistent) :
    (F.componentSystem root).IsPathCycleConsistent :=
  System.selectConstraints_cycle (F.componentList root).get hcycle

theorem componentForkData_connected (root : Fin m) : (F.componentForkData root).IsConnected :=
  F.componentSelection_connected root

variable [∀ x, Finite (A x)]

theorem component_congruenceAt_eq_linked (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    {x : X} (p : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root) :
    F.congruenceAt p = (F.componentForkData root).linkedCongruence hk
      (F.componentSystem_cycle root hcycle) x := by
  obtain ⟨q, hq⟩ := F.componentList_occurrence_preimage root p hp
  rw [← hq, ← F.congruenceAt_includeSelection]
  change (F.componentForkData root).congruenceAt q = _
  rcases q with ⟨⟨j, i⟩, hvar⟩
  cases hvar
  exact (F.componentForkData root).congruence_eq_linkedCongruence hk
    (F.componentSystem_cycle root hcycle) hlinked j i

theorem outside_congruence_strict_of_linked_forks (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    {x : X} (p q : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root)
    (hminp : F.congruenceAt p ∈ F.firstCharacteristic x)
    (hadj : ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d)
    (hq : q.val.constraint ∉ F.componentConstraints root) : F.congruenceAt p < F.congruenceAt q := by
  apply F.outside_congruence_strict_of_single_component p q hp hminp hadj ?_ hq
  intro r hr
  exact (F.component_congruenceAt_eq_linked root hk hcycle hlinked r hr).trans
    (F.component_congruenceAt_eq_linked root hk hcycle hlinked p hp).symm

theorem successor_le_outside_of_linked_forks (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent)
    (hlinked : ∀ j : Fin (F.componentList root).length,
      ∀ i : ((F.componentSystem root).constraint j).Index,
        (F.componentSystem root).LinkedPairs (((F.componentSystem root).constraint j).scope i)
            (((F.componentSystem root).constraint j).scope i) =
          coordinateFork ((F.componentSystem root).constraint j).relation i)
    {x : X} (p q : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root)
    (hminp : F.congruenceAt p ∈ F.firstCharacteristic x)
    (hadj : ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d)
    (hq : q.val.constraint ∉ F.componentConstraints root) :
    congruenceSuccessor (F.congruenceAt p) ≤ F.congruenceAt q :=
  congruenceSuccessor_le (F.outside_congruence_strict_of_linked_forks root hk hcycle hlinked
    p q hp hminp hadj hq)

end ImpDichotomy.CSP.Heterogeneous.ForkData
