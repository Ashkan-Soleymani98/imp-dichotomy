import ImpDichotomy.CSP.CrucialRelationFamilies

/-!
# Finite maximal weakening with a fixed coverage target

Only a minimal enabled predicate in the supplied weakening preorder may
be removed. All indices in its mutual-equivalence class are removed together. This preserves the
literal upward family. Acceptance is failure of full coverage; a particular
omitted target is allowed to change from one step to the next.
-/

namespace ImpDichotomy.CSP.Relations.CoverageDeletion

variable {I : Type} [DecidableEq I]

def Upward (available current : Finset I) (le : I→I→Prop) : Prop :=
  current⊆available ∧ ∀i∈current,∀j∈available,le i j → j∈current

def Minimal (current : Finset I) (le : I→I→Prop) (i : I) : Prop :=
  i∈current ∧ ∀j∈current,le j i → le i j

noncomputable def remove (current : Finset I) (le : I→I→Prop) (i : I) : Finset I := by
  classical
  exact current.filter (fun j => ¬(le j i ∧ le i j))

theorem mem_remove (current : Finset I) (le : I→I→Prop) (i j : I) :
    j∈remove current le i ↔ j∈current ∧ ¬(le j i ∧ le i j) := by
  classical
  exact Finset.mem_filter

theorem remove_card_lt (current : Finset I) (le : I→I→Prop) (i : I) (hi : i∈current) (hrefl : Reflexive le) :
    (remove current le i).card<current.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨fun j hj => ((mem_remove current le i j).mp hj).1,?_⟩
  intro heq
  have hm : i∈remove current le i := heq.symm ▸ hi
  exact ((mem_remove current le i i).mp hm).2 ⟨hrefl i,hrefl i⟩

theorem Upward.remove {available current : Finset I} {le : I→I→Prop}
    (h : Upward available current le) (htrans : Transitive le) {i : I} (hi : Minimal current le i) :
    Upward available (remove current le i) le := by
  refine ⟨fun j hj => h.1 ((mem_remove current le i j).mp hj).1,?_⟩
  intro j hj k hk hjk
  obtain ⟨hjold,hjne⟩ := (mem_remove current le i j).mp hj
  apply (mem_remove current le i k).mpr
  refine ⟨h.2 j hjold k hk hjk,?_⟩
  intro hki
  have hji : le j i := htrans hjk hki.1
  exact hjne ⟨hji,hi.2 j hjold hji⟩

noncomputable def choose (order : List I) (le : I→I→Prop)
    (full : Finset I→Prop) (current : Finset I) : Option I := by
  classical
  exact order.find? (fun i => decide (Minimal current le i ∧ ¬full (remove current le i)))

theorem choose_some (order : List I) (le : I→I→Prop) (full : Finset I→Prop)
    (current : Finset I) (i : I) (h : choose order le full current=some i) :
    Minimal current le i ∧ ¬full (remove current le i) := by
  classical
  exact of_decide_eq_true (List.find?_some
    (p := fun j => decide (Minimal current le j ∧ ¬full (remove current le j))) h)

theorem choose_none (available : Finset I) (order : List I) (le : I→I→Prop)
    (full : Finset I→Prop) (current : Finset I) (hcurrent : current⊆available)
    (horder : ∀i∈available,i∈order) (h : choose order le full current=none) :
    ∀i,Minimal current le i → full (remove current le i) := by
  classical
  intro i hi
  by_contra hn
  have hf := List.find?_eq_none.mp h i (horder i (hcurrent hi.1))
  exact hf (by simp only [decide_eq_true_eq]; exact ⟨hi,hn⟩)

noncomputable def run (order : List I) (le : I→I→Prop) (full : Finset I→Prop) :
    List Unit→Finset I→Finset I
  | [],current => current
  | _::fuel,current => match choose order le full current with
    | none => current
    | some i => run order le full fuel (remove current le i)

theorem run_spec (available : Finset I) (order : List I) (le : I→I→Prop)
    (full : Finset I→Prop) (hrefl : Reflexive le) (htrans : Transitive le) (horder : ∀i∈available,i∈order)
    (fuel : List Unit) (current : Finset I) (hup : Upward available current le)
    (hnfull : ¬full current) (hbudget : current.card<fuel.length) :
    Upward available (run order le full fuel current) le ∧
      ¬full (run order le full fuel current) ∧
      ∀i,Minimal (run order le full fuel current) le i →
        full (remove (run order le full fuel current) le i) := by
  induction fuel generalizing current with
  | nil => simp only [List.length_nil] at hbudget; omega
  | cons marker fuel ih =>
    rw [run]
    cases hc : choose order le full current with
    | none =>
      exact ⟨hup,hnfull,choose_none available order le full current hup.1 horder hc⟩
    | some i =>
      obtain ⟨hminimal,hnfull'⟩ := choose_some order le full current i hc
      have hlt := remove_card_lt current le i hminimal.1 hrefl
      exact ih (remove current le i) (hup.remove htrans hminimal) hnfull' (by
        simp only [List.length_cons] at hbudget
        omega)

end ImpDichotomy.CSP.Relations.CoverageDeletion
