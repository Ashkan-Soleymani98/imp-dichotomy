import ImpDichotomy.CSP.CrucialOccurrences

/-!
# A crucial instance cannot split into independent constraint components

Two deletion witnesses are glued on the actual scope variables of an
incidence component.  If two constraints were in distinct components, the
result would be an actual solution in the forbidden domains.  Nullary
constraints remain vertices; unused variables keep their restricted
values from the witnesses.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X : Type} {A : X → Type} {m k : ℕ}

/-- The ordinary constraint incidence relation, distinct from bridge
adjacency.  A common variable is an explicit equality of actual scopes. -/
def System.SharesVariable (P : System X A m) (j r : Fin m) : Prop :=
  ∃ i : (P.constraint j).Index, ∃ i' : (P.constraint r).Index,
    (P.constraint j).scope i = (P.constraint r).scope i'

theorem System.SharesVariable.symm {P : System X A m} {j r : Fin m}
    (h : P.SharesVariable j r) : P.SharesVariable r j := by
  obtain ⟨i, i', h⟩ := h
  exact ⟨i', i, h.symm⟩

/-- This is a consequence of actual cruciality, not an independent
nonfragmentation hypothesis. -/
theorem System.IsCrucial.incidence_connected {P : System X A m}
    [∀ j : Fin m, DecidableEq (P.constraint j).Index]
    {w : ∀ x, (Fin k → A x) → A x} {D : ∀ x, Set (A x)}
    (hcr : P.IsCrucial w D) (j r : Fin m) :
    Relation.ReflTransGen P.SharesVariable j r := by
  classical
  by_contra hnot
  let component : Set (Fin m) := {s | Relation.ReflTransGen P.SharesVariable j s}
  let region : Set X := {x | ∃ s ∈ component, x ∈ (P.constraint s).scopeVariables}
  obtain ⟨a, ha, haD⟩ := (hcr.constraint r).weakened_solution
  obtain ⟨b, hb, hbD⟩ := (hcr.constraint j).weakened_solution
  let g : ∀ x, A x := fun x => if x ∈ region then a x else b x
  have hmember : ∀ s ∈ component, ∀ i : (P.constraint s).Index,
      (P.constraint s).scope i ∈ region := by
    intro s hs i
    exact ⟨s, hs, i, rfl⟩
  have hnonmember : ∀ s ∉ component, ∀ i : (P.constraint s).Index,
      (P.constraint s).scope i ∉ region := by
    rintro s hs i ⟨t, ht, i', heq⟩
    exact hs (ht.tail ⟨i', i, heq⟩)
  have hg : g ∈ P.restrictedSolutions D := by
    constructor
    · intro s
      by_cases hs : s ∈ component
      · have hsr : s ≠ r := by intro heq; exact hnot (heq ▸ hs)
        apply ((P.constraint s).satisfies_congr_on_scope (a := a) (b := g) ?_).mp (ha.1 s hsr)
        intro i
        change a ((P.constraint s).scope i) = if (P.constraint s).scope i ∈ region then _ else _
        rw [if_pos (hmember s hs i)]
      · have hsj : s ≠ j := by
          intro heq
          apply hs
          exact heq.symm ▸ (Relation.ReflTransGen.refl : Relation.ReflTransGen P.SharesVariable j j)
        apply ((P.constraint s).satisfies_congr_on_scope (a := b) (b := g) ?_).mp (hb.1 s hsj)
        intro i
        change b ((P.constraint s).scope i) = if (P.constraint s).scope i ∈ region then _ else _
        rw [if_neg (hnonmember s hs i)]
    · intro x
      change (if x ∈ region then a x else b x) ∈ D x
      split_ifs
      · exact haD x
      · exact hbD x
  exact (Eq.to_iff (congrArg (fun S => g ∈ S) (hcr.constraint j).unsatisfiable)).mp hg

end ImpDichotomy.CSP.Heterogeneous
