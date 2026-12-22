import ImpDichotomy.CSP.ComponentOptimalCongruences
import ImpDichotomy.CSP.ComponentCoverSystems

/-!
# The actual finite link tables in T3

Enumerate every actual outside occurrence congruence.  Step 4 adds its
proved least stable cover.  Step 5 adds the actual common optimal
congruence exactly when the actual linked congruence is not contained in
that outside congruence.  Membership completeness, reflexivity, and
operation preservation are proved for the literal assembled lists.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w) [∀ x, Finite (A x)]

def outsideCongruences (root : Fin m) (x : X) : Set (OperationCongruence (w x)) :=
  {c | ∃ p : OccurrenceAt P x, p.val.constraint ∉ F.componentConstraints root ∧ F.congruenceAt p = c}

noncomputable def outsideCongruenceList (root : Fin m) (x : X) : List (OperationCongruence (w x)) :=
  (Set.toFinite (F.outsideCongruences root x)).toFinset.toList

theorem mem_outsideCongruenceList (root : Fin m) (x : X) (c : OperationCongruence (w x)) :
    c ∈ F.outsideCongruenceList root x ↔ c ∈ F.outsideCongruences root x := by
  simp only [outsideCongruenceList, Finset.mem_toList, Set.Finite.mem_toFinset]

theorem outsideCongruenceList_nodup (root : Fin m) (x : X) :
    (F.outsideCongruenceList root x).Nodup := Finset.nodup_toList _

theorem outsideCongruenceList_length_le (root : Fin m) (x : X) :
    (F.outsideCongruenceList root x).length ≤ Nat.card (OperationCongruence (w x)) := by
  classical
  letI := Fintype.ofFinite (OperationCongruence (w x))
  simpa only [outsideCongruenceList, Finset.length_toList, Nat.card_eq_fintype_card] using
    (Finset.card_le_univ (Set.toFinite (F.outsideCongruences root x)).toFinset)

omit [∀ x, Finite (A x)] in
theorem outsideCongruence_irreducible (root : Fin m) {x : X} {c : OperationCongruence (w x)}
    (hc : c ∈ F.outsideCongruences root x) : IsIrreducibleCongruence c := by
  obtain ⟨p, _, hp⟩ := hc
  exact hp ▸ F.irreducibleAt p

variable [Fintype X]

noncomputable def outsideCoverEntries (root : Fin m) (x : F.componentMinVariables root) :
    List (ComponentCopy.Link (A := A) (F.componentMinVariables root)) :=
  (F.outsideCongruenceList root x.val).attach.map (fun c =>
    ⟨x, chosenStableCover (F.outsideCongruence_irreducible root
      ((F.mem_outsideCongruenceList root x.val c.val).mp c.property))⟩)

theorem outsideCoverEntries_valid (root : Fin m) (x : F.componentMinVariables root)
    (entry : ComponentCopy.Link (A := A) (F.componentMinVariables root))
    (he : entry ∈ F.outsideCoverEntries root x) :
    (∀ a : A entry.1.val, (a, a) ∈ entry.2) ∧
      CompatibleRelation (w entry.1.val) (w entry.1.val) entry.2 := by
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
  have hc := F.outsideCongruence_irreducible root ((F.mem_outsideCongruenceList root x.val c.val).mp c.property)
  exact ⟨chosenStableCover_reflexive hc, chosenStableCover_compatible hc⟩

theorem outsideCoverEntries_contains (root : Fin m) (x : F.componentMinVariables root)
    (p : OccurrenceAt P x.val) (hp : p.val.constraint ∉ F.componentConstraints root) :
    (⟨x, chosenStableCover (F.irreducibleAt p)⟩ : ComponentCopy.Link (A := A) (F.componentMinVariables root)) ∈
      F.outsideCoverEntries root x := by
  have hmem : F.congruenceAt p ∈ F.outsideCongruenceList root x.val :=
    (F.mem_outsideCongruenceList root x.val _).mpr ⟨p, hp, rfl⟩
  apply List.mem_map.mpr
  exact ⟨⟨F.congruenceAt p, hmem⟩, List.mem_attach _ _, rfl⟩

noncomputable def outsideOptimalEntries (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (x : F.componentMinVariables root) :
    List (ComponentCopy.Link (A := A) (F.componentMinVariables root)) := by
  classical
  exact ((F.outsideCongruenceList root x.val).filter (fun c =>
    ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val ≤ c)).map
      (fun _ => ⟨x, congruencePairs (F.componentOptimalCongruence root x)⟩)

theorem outsideOptimalEntries_valid (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (x : F.componentMinVariables root)
    (entry : ComponentCopy.Link (A := A) (F.componentMinVariables root))
    (he : entry ∈ F.outsideOptimalEntries root hk hcycle x) :
    (∀ a : A entry.1.val, (a, a) ∈ entry.2) ∧
      CompatibleRelation (w entry.1.val) (w entry.1.val) entry.2 := by
  classical
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  exact ⟨fun a => (F.componentOptimalCongruence root x).setoid.refl a,
    congruencePairs_compatible (F.componentOptimalCongruence root x)⟩

theorem outsideOptimalEntries_contains (root : Fin m) (hk : 0 < k)
    (hcycle : P.IsPathCycleConsistent) (x : F.componentMinVariables root)
    (p : OccurrenceAt P x.val) (hp : p.val.constraint ∉ F.componentConstraints root)
    (hbad : ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val ≤
      F.congruenceAt p) :
    (⟨x, congruencePairs (F.componentOptimalCongruence root x)⟩ :
      ComponentCopy.Link (A := A) (F.componentMinVariables root)) ∈ F.outsideOptimalEntries root hk hcycle x := by
  classical
  apply List.mem_map.mpr
  refine ⟨F.congruenceAt p, ?_, rfl⟩
  exact List.mem_filter.mpr ⟨(F.mem_outsideCongruenceList root x.val _).mpr ⟨p, hp, rfl⟩,
    by simpa only [decide_eq_true_eq] using hbad⟩

noncomputable def componentCoverLinks (root : Fin m) :
    List (ComponentCopy.Link (A := A) (F.componentMinVariables root)) :=
  (F.componentMinVariables root).attach.toList.flatMap (F.outsideCoverEntries root)

noncomputable def componentOptimalLinks (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) :
    List (ComponentCopy.Link (A := A) (F.componentMinVariables root)) :=
  (F.componentMinVariables root).attach.toList.flatMap (F.outsideOptimalEntries root hk hcycle)

noncomputable def componentLinks (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent) :
    List (ComponentCopy.Link (A := A) (F.componentMinVariables root)) :=
  F.componentCoverLinks root ++ F.componentOptimalLinks root hk hcycle

theorem componentLinks_valid (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (entry : ComponentCopy.Link (A := A) (F.componentMinVariables root))
    (he : entry ∈ F.componentLinks root hk hcycle) :
    (∀ a : A entry.1.val, (a, a) ∈ entry.2) ∧
      CompatibleRelation (w entry.1.val) (w entry.1.val) entry.2 := by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp he
    exact F.outsideCoverEntries_valid root x entry hx
  · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp he
    exact F.outsideOptimalEntries_valid root hk hcycle x entry hx

theorem componentLinks_contains_cover (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (x : F.componentMinVariables root) (p : OccurrenceAt P x.val)
    (hp : p.val.constraint ∉ F.componentConstraints root) :
    (⟨x, chosenStableCover (F.irreducibleAt p)⟩ : ComponentCopy.Link (A := A) (F.componentMinVariables root)) ∈
      F.componentLinks root hk hcycle := by
  apply List.mem_append.mpr
  apply Or.inl
  apply List.mem_flatMap.mpr
  exact ⟨x, by simp, F.outsideCoverEntries_contains root x p hp⟩

theorem componentLinks_contains_optimal (root : Fin m) (hk : 0 < k) (hcycle : P.IsPathCycleConsistent)
    (x : F.componentMinVariables root) (p : OccurrenceAt P x.val)
    (hp : p.val.constraint ∉ F.componentConstraints root)
    (hbad : ¬(F.componentForkData root).linkedCongruence hk (F.componentSystem_cycle root hcycle) x.val ≤
      F.congruenceAt p) :
    (⟨x, congruencePairs (F.componentOptimalCongruence root x)⟩ :
      ComponentCopy.Link (A := A) (F.componentMinVariables root)) ∈ F.componentLinks root hk hcycle := by
  apply List.mem_append.mpr
  apply Or.inr
  apply List.mem_flatMap.mpr
  exact ⟨x, by simp, F.outsideOptimalEntries_contains root hk hcycle x p hp hbad⟩

end ImpDichotomy.CSP.Heterogeneous.ForkData
