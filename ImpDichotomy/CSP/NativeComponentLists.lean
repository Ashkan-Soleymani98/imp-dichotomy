import ImpDichotomy.CSP.SelectedOccurrences
import ImpDichotomy.CSP.ComponentMinimalCongruences

/-!
# Actual finite component and MinVar lists

Enumerate the actual adjacency component, and define MinVar by the
existence of an occurrence in that component whose congruence is minimal
among all original occurrences.  Exact membership, no duplicates, and the
finite constraint bound are proved.  These finite choices are used for
the semantic T3 construction; no bit-time implementation is asserted.
-/

namespace ImpDichotomy.CSP.Heterogeneous.ForkData

open Algebra Relations CharacteristicOrder

variable {X : Type} {A : X → Type} {m k : ℕ}
  {P : System X A m} [∀ j, DecidableEq (P.constraint j).Index]
  {w : ∀ x, (Fin k → A x) → A x} (F : ForkData P w)

noncomputable def componentList (root : Fin m) : List (Fin m) :=
  (Set.toFinite (F.componentConstraints root)).toFinset.toList

theorem mem_componentList (root j : Fin m) :
    j ∈ F.componentList root ↔ j ∈ F.componentConstraints root := by
  simp only [componentList, Finset.mem_toList, Set.Finite.mem_toFinset]

theorem componentList_nodup (root : Fin m) : (F.componentList root).Nodup :=
  Finset.nodup_toList _

theorem componentList_length_le (root : Fin m) : (F.componentList root).length ≤ m := by
  rw [componentList, Finset.length_toList]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

theorem componentList_root (root : Fin m) : root ∈ F.componentList root :=
  (F.mem_componentList root root).mpr (F.componentConstraints_root root)

theorem componentList_occurrence_preimage (root : Fin m) {x : X}
    (p : OccurrenceAt P x) (hp : p.val.constraint ∈ F.componentConstraints root) :
    ∃ q : OccurrenceAt (P.selectConstraints (F.componentList root).get) x,
      q.includeSelection (F.componentList root).get = p := by
  apply p.exists_selected_preimage
  obtain ⟨r, hr⟩ := List.mem_iff_get.mp ((F.mem_componentList root _).mpr hp)
  exact ⟨r, hr⟩

noncomputable def componentMinVariables [Fintype X] (root : Fin m) : Finset X := by
  classical
  exact Finset.univ.filter (fun x => ∃ p : OccurrenceAt P x,
    p.val.constraint ∈ F.componentConstraints root ∧ F.congruenceAt p ∈ F.firstCharacteristic x)

theorem mem_componentMinVariables [Fintype X] (root : Fin m) (x : X) :
    x ∈ F.componentMinVariables root ↔ ∃ p : OccurrenceAt P x,
      p.val.constraint ∈ F.componentConstraints root ∧ F.congruenceAt p ∈ F.firstCharacteristic x := by
  classical
  simp only [componentMinVariables, Finset.mem_filter, Finset.mem_univ, true_and]

end ImpDichotomy.CSP.Heterogeneous.ForkData
