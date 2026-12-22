import ImpDichotomy.CSP.CongruenceCharacteristics
import ImpDichotomy.CSP.ParentBridgeTransport
import ImpDichotomy.CSP.CongruenceSuccessors

/-!
# Minimal congruences at an actual connected constraint component

Components are defined by the reflexive transitive closure of the actual
adjacency graph.  If the minimal endpoint congruences are pairwise
adjacent, one minimal congruence in a component puts every minimal
congruence there.  In the single-congruence case, every outside occurrence
therefore has a strictly larger congruence and contains the actual least
strict successor.  This proves the comparison used in Zhuk 9.13 Case 1.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

def componentConstraints (root : Fin m) : Set (Fin m) :=
  {j | Relation.ReflTransGen F.ConstraintAdjacent root j}

omit [∀ x, Finite (A x)] in
theorem componentConstraints_root (root : Fin m) : root ∈ F.componentConstraints root := .refl

omit [∀ x, Finite (A x)] in
theorem adjacent_occurrence_in_component {root : Fin m} {x : X}
    (p q : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root)
    (hpq : AreAdjacent (F.congruenceAt p) (F.congruenceAt q)) :
    q.val.constraint ∈ F.componentConstraints root := by
  obtain ⟨B, hB, href⟩ := hpq
  exact hp.tail ⟨p.val.argument, q.val.argument, F.adjacent_of_common_bridge p q hB href⟩

omit [∀ x, Finite (A x)] in
theorem firstCharacteristic_occurrence_in_component {root : Fin m} {x : X}
    (p q : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root)
    (hminp : F.congruenceAt p ∈ F.firstCharacteristic x)
    (hminq : F.congruenceAt q ∈ F.firstCharacteristic x)
    (hadj : ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d) :
    q.val.constraint ∈ F.componentConstraints root :=
  F.adjacent_occurrence_in_component p q hp (hadj _ hminp _ hminq)

theorem outside_congruence_strict_of_single_component {root : Fin m} {x : X}
    (p q : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root)
    (hminp : F.congruenceAt p ∈ F.firstCharacteristic x)
    (hadj : ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d)
    (hsingle : ∀ r : OccurrenceAt P x, r.val.constraint ∈ F.componentConstraints root →
      F.congruenceAt r = F.congruenceAt p)
    (hq : q.val.constraint ∉ F.componentConstraints root) : F.congruenceAt p < F.congruenceAt q := by
  obtain ⟨c, hc, hcq⟩ := F.exists_firstCharacteristic_below q
  obtain ⟨r, hr⟩ := hc.1
  have hrmin : F.congruenceAt r ∈ F.firstCharacteristic x := hr.symm ▸ hc
  have hrcomp := F.firstCharacteristic_occurrence_in_component p r hp hminp hrmin hadj
  have hcp : c = F.congruenceAt p := hr.symm.trans (hsingle r hrcomp)
  have hpq : F.congruenceAt p ≤ F.congruenceAt q := hcp ▸ hcq
  apply lt_iff_le_and_ne.mpr
  refine ⟨hpq, ?_⟩
  intro heq
  have hminq : F.congruenceAt q ∈ F.firstCharacteristic x := heq ▸ hminp
  exact hq (F.firstCharacteristic_occurrence_in_component p q hp hminp hminq hadj)

theorem successor_le_outside_of_single_component {root : Fin m} {x : X}
    (p q : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root)
    (hminp : F.congruenceAt p ∈ F.firstCharacteristic x)
    (hadj : ∀ c ∈ F.firstCharacteristic x, ∀ d ∈ F.firstCharacteristic x, AreAdjacent c d)
    (hsingle : ∀ r : OccurrenceAt P x, r.val.constraint ∈ F.componentConstraints root →
      F.congruenceAt r = F.congruenceAt p)
    (hq : q.val.constraint ∉ F.componentConstraints root) :
    congruenceSuccessor (F.congruenceAt p) ≤ F.congruenceAt q :=
  congruenceSuccessor_le (F.outside_congruence_strict_of_single_component p q hp hminp hadj hsingle hq)

end ImpDichotomy.CSP.Heterogeneous.ForkData
