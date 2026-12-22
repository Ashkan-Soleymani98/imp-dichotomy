import ImpDichotomy.CSP.NativeScopedSystems
import ImpDichotomy.CSP.ScopedFibers

/-!
# Exact smaller-domain semantics of the native-to-scoped adapter

Actual restricted solutions and actual one-consistency transfer to the
same finite smaller domains on the physical scoped instance. The subset
condition is explicit, so values outside the original native carrier are
never introduced by the adapter.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X → Finset D} {m : ℕ}

theorem System.toScoped_withDomains_solutions_nonempty_iff
    (P : System X (fun x => (A x : Set D)) m) (B : X → Finset D)
    (hBA : ∀ x, B x ⊆ A x) :
    (P.toScoped.withDomains B).Solutions.Nonempty ↔
      (P.restrictedSolutions (fun x => {a : (A x : Set D) | a.val ∈ B x})).Nonempty := by
  constructor
  · rintro ⟨φ, hφ⟩
    let a : ∀ x, (A x : Set D) := fun x => ⟨φ ⟨x, Finset.mem_univ _⟩,
      hBA x (hφ.1 ⟨x, Finset.mem_univ _⟩)⟩
    have heq : P.toScopedAssignment a = φ := by funext x; rfl
    have hfull : P.toScopedAssignment a ∈ P.toScoped.Solutions := by
      refine ⟨fun x => (a x.val).property, ?_⟩
      exact heq.symm ▸ hφ.2
    exact ⟨a, (P.toScoped_solution_iff a).mp hfull, fun x => hφ.1 ⟨x, Finset.mem_univ _⟩⟩
  · rintro ⟨a, ha, haB⟩
    have hfull := (P.toScoped_solution_iff a).mpr ha
    exact ⟨P.toScopedAssignment a, ⟨fun x => haB x.val, hfull.2⟩⟩

theorem Constraint.physicalRow_admissible
    (c : Constraint X (fun x => (A x : Set D))) (B : X → Finset D)
    (t : ∀ i, (A (c.scope i) : Set D))
    (htB : ∀ i, (t i).val ∈ B (c.scope i)) : c.toScoped.Admissible B (c.physicalRow t) := by
  intro q
  have h := htB (c.physicalArgument q)
  simpa only [Constraint.physicalRow, c.physicalArgument_scope q] using h

theorem System.toScoped_withDomains_oneConsistent
    (P : System X (fun x => (A x : Set D)) m) (B : X → Finset D)
    (hBA : ∀ x, B x ⊆ A x)
    (hP : P.IsOneConsistentOn (fun x => {a : (A x : Set D) | a.val ∈ B x})) :
    (P.toScoped.withDomains B).IsOneConsistent := by
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
  rintro ⟨x, hx⟩ a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t, ht, hcoh, htB, hti⟩ := hP j i ⟨a, hBA _ ha⟩ ha
  let row := (P.constraint j).physicalRow t
  have hrow := (P.constraint j).physicalRow_mem_toScoped ht hcoh
  exact ⟨row, hrow, (P.constraint j).physicalRow_admissible B t htB,
    ((P.constraint j).physicalRow_variable t hcoh i).trans (congrArg Subtype.val hti)⟩

end ImpDichotomy.CSP.Heterogeneous
