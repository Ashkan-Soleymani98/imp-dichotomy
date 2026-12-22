import ImpDichotomy.CSP.NativeScopedConstraints
import ImpDichotomy.CSP.Irreducibility

/-!
# Actual native systems as scoped systems over the same finite carrier

The variable set is the whole given finite variable type, so unused
variables are retained. Constraint scopes and relation tables are the
actual physical constructions in NativeScopedConstraints. Solution
existence, compatibility, and one-consistency are proved directly.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X → Finset D} {m r : ℕ}

noncomputable def System.toScoped (P : System X (fun x => (A x : Set D)) m) : ScopedInstance X D where
  vars := Finset.univ
  domains := A
  constraints := List.ofFn (fun j => (P.constraint j).toScoped)
  scopes_subset := fun _ _ => Finset.subset_univ _

def System.toScopedAssignment (P : System X (fun x => (A x : Set D)) m)
    (a : ∀ x, (A x : Set D)) : P.toScoped.vars → D := fun x => (a x.val).val

theorem System.toScoped_solution_iff (P : System X (fun x => (A x : Set D)) m)
    (a : ∀ x, (A x : Set D)) : P.toScopedAssignment a ∈ P.toScoped.Solutions ↔ a ∈ P.Solutions := by
  constructor
  · intro ha j
    have hmem : (P.constraint j).toScoped ∈ P.toScoped.constraints := List.mem_ofFn.mpr ⟨j, rfl⟩
    exact ((P.constraint j).toScoped_satisfies_assignment_iff a).mp (ha.2 _ hmem)
  · intro ha
    refine ⟨fun x => (a x.val).property, ?_⟩
    intro c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact ((P.constraint j).toScoped_satisfies_assignment_iff a).mpr (ha j)

theorem System.toScoped_solutions_nonempty_iff (P : System X (fun x => (A x : Set D)) m) :
    P.toScoped.Solutions.Nonempty ↔ P.Solutions.Nonempty := by
  constructor
  · rintro ⟨φ, hφ⟩
    let a : ∀ x, (A x : Set D) := fun x => ⟨φ ⟨x, Finset.mem_univ _⟩,
      hφ.1 ⟨x, Finset.mem_univ _⟩⟩
    have heq : P.toScopedAssignment a = φ := by funext x; rfl
    exact ⟨a, (P.toScoped_solution_iff a).mp (heq.symm ▸ hφ)⟩
  · rintro ⟨a, ha⟩
    exact ⟨P.toScopedAssignment a, (P.toScoped_solution_iff a).mpr ha⟩

theorem System.toScoped_constraints_closed (P : System X (fun x => (A x : Set D)) m)
    {w : (Fin r → D) → D} (hA : ∀ x, IsSubuniverse w (A x : Set D))
    (hP : P.PreservedBy (fun x => restrictedOperation (hA x))) :
    ∀ c ∈ P.toScoped.constraints, IsSubuniverse (powerOperation w) (c.table : Set (c.scope → D)) := by
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
  exact (P.constraint j).toScoped_closed hA (hP j)

theorem System.toScoped_oneConsistent (P : System X (fun x => (A x : Set D)) m)
    (hP : P.IsOneConsistentOn (fun _ => Set.univ)) : P.toScoped.IsOneConsistent := by
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
  rintro ⟨x, hx⟩ a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t, ht, hcoh, _, hti⟩ := hP j i ⟨a, ha⟩ trivial
  let row := (P.constraint j).physicalRow t
  have hrow := (P.constraint j).physicalRow_mem_toScoped ht hcoh
  refine ⟨row, hrow, (P.constraint j).toScoped_table_admissible hrow, ?_⟩
  exact ((P.constraint j).physicalRow_variable t hcoh i).trans (congrArg Subtype.val hti)

end ImpDichotomy.CSP.Heterogeneous
