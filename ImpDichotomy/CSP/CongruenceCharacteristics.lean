import ImpDichotomy.CSP.CharacteristicOrder
import Mathlib.Order.WellFoundedSet

/-!
# Actual finite congruence characteristics of native CSP occurrences

The first family consists of the minimal actual coordinate congruences.
The second consists of the minimal actual coordinate congruences adjacent
to none of the first family.  The optimal upward region is defined by
actual optimal bridges whose finite existence is already proved.  All
antichain, irreducibility, minimum-existence and comparison-transitivity
claims are derived for this data, with no supplied characteristic list.
-/

namespace ImpDichotomy.CSP.CharacteristicOrder

variable {α : Type} [PartialOrder α]

def minimalMembers (S : Set α) : Set α := {a | a ∈ S ∧ ∀ b ∈ S, b ≤ a → a ≤ b}

theorem minimalMembers_antichain (S : Set α) : InclusionAntichain (minimalMembers S) := by
  rintro a ⟨ha, hmin⟩ b ⟨hb, hminb⟩ hab
  exact le_antisymm hab (hminb a ha hab)

theorem exists_minimalMember_below [Finite α] {S : Set α} {a : α} (ha : a ∈ S) :
    ∃ b ∈ minimalMembers S, b ≤ a := by
  obtain ⟨b, hba, hmin⟩ := (Set.toFinite S).isPWO.exists_le_minimal ha
  exact ⟨b, hmin, hba⟩

end ImpDichotomy.CSP.CharacteristicOrder

namespace ImpDichotomy.CSP.Relations

open Algebra CharacteristicOrder

variable {D : Type} {k : ℕ} {w : (Fin k → D) → D} [Finite D]

/-- The source's upward closure of Opt, retaining actual optimal-bridge
witnesses rather than a supplied optimal-congruence function. -/
def optimalUpward (S : Set (OperationCongruence w)) : Set (OperationCongruence w) :=
  {c | ∃ d ∈ S, ∃ hd : IsIrreducibleCongruence d,
    ∃ B : Set ((D × D) × (D × D)), ∃ hB : IsOptimalBridge d B, hB.diagonalCongruence hd ≤ c}

theorem optimalUpward_closed (S : Set (OperationCongruence w)) : UpwardClosed (optimalUpward S) := by
  rintro a ⟨d, hdS, hd, B, hB, hBa⟩ b hab
  exact ⟨d, hdS, hd, B, hB, hBa.trans hab⟩

/-- Source 9.10 for the actual optimal-congruence region of the original
finite algebra; no upward-closure or order-transitivity premise remains. -/
theorem characteristic_comparison_trans
    {p q r : Characteristic (OperationCongruence w)}
    (hpq : Step optimalUpward p q) (hqr : Step optimalUpward q r) : Step optimalUpward p r :=
  hpq.trans optimalUpward_closed hqr

end ImpDichotomy.CSP.Relations

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ}
    {P : System X A m} [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

def coordinateCongruences (x : X) : Set (OperationCongruence (w x)) :=
  {c | ∃ p : OccurrenceAt P x, F.congruenceAt p = c}

def firstCharacteristic (x : X) : Set (OperationCongruence (w x)) :=
  minimalMembers (F.coordinateCongruences x)

def nonAdjacentCandidates (x : X) : Set (OperationCongruence (w x)) :=
  {c | c ∈ F.coordinateCongruences x ∧ ∀ d ∈ F.firstCharacteristic x, ¬AreAdjacent c d}

def secondCharacteristic (x : X) : Set (OperationCongruence (w x)) :=
  minimalMembers (F.nonAdjacentCandidates x)

def characteristic (x : X) : Characteristic (OperationCongruence (w x)) :=
  (F.firstCharacteristic x, F.secondCharacteristic x)

theorem firstCharacteristic_antichain (x : X) : InclusionAntichain (F.firstCharacteristic x) :=
  minimalMembers_antichain _

theorem secondCharacteristic_antichain (x : X) : InclusionAntichain (F.secondCharacteristic x) :=
  minimalMembers_antichain _

theorem firstCharacteristic_irreducible (x : X) {c : OperationCongruence (w x)}
    (hc : c ∈ F.firstCharacteristic x) : IsIrreducibleCongruence c := by
  obtain ⟨p, hp⟩ := hc.1
  exact hp ▸ F.irreducibleAt p

theorem secondCharacteristic_irreducible (x : X) {c : OperationCongruence (w x)}
    (hc : c ∈ F.secondCharacteristic x) : IsIrreducibleCongruence c := by
  obtain ⟨p, hp⟩ := hc.1.1
  exact hp ▸ F.irreducibleAt p

theorem exists_firstCharacteristic_below [∀ x, Finite (A x)] {x : X} (p : OccurrenceAt P x) :
    ∃ c ∈ F.firstCharacteristic x, c ≤ F.congruenceAt p :=
  exists_minimalMember_below (show F.congruenceAt p ∈ F.coordinateCongruences x from ⟨p, rfl⟩)

theorem secondCharacteristic_not_adjacent_first (x : X) {c d : OperationCongruence (w x)}
    (hc : c ∈ F.secondCharacteristic x) (hd : d ∈ F.firstCharacteristic x) : ¬AreAdjacent c d :=
  hc.1.2 d hd

end ImpDichotomy.CSP.Heterogeneous.ForkData
