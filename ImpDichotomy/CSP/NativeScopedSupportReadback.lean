import ImpDichotomy.CSP.NativeScopedRestrictions
import ImpDichotomy.CSP.NativeEmbeddedConstraints
import ImpDichotomy.CSP.TreeDuality

/-!
# Reading actual native support rows back from physical scoped tables

Every physical table row has its literal native witness. Equal native
scope positions therefore have equal underlying values, which supplies
the required dependent coherence. Distinct-variable scopes are not needed.
-/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X → Finset D} {m : ℕ}

theorem Constraint.hasDomainRow_of_physicalRow
    (c : Constraint X (fun x => (A x : Set D))) (B : X → Finset D)
    (row : c.toScoped.scope → D) (hrow : row∈c.toScoped.table)
    (hrowB : c.toScoped.Admissible B row) :
    c.HasDomainRow (fun x => {a : (A x : Set D) | a.val∈B x}) := by
  obtain ⟨t,ht,htrow⟩ := (c.mem_toScoped_table row).mp hrow
  refine ⟨t,ht,?_,?_⟩
  · intro q q' heq
    apply Subtype.ext
    rw [castValue_subtype_val,htrow q,htrow q']
    exact congrArg row (Subtype.ext heq)
  · intro q
    change (t q).val∈B (c.scope q)
    rw [htrow q]
    exact hrowB (c.physicalVariable q)

theorem System.oneConsistentOn_of_toScoped_withDomains
    (P : System X (fun x => (A x : Set D)) m) (B : X → Finset D)
    (hone : (P.toScoped.withDomains B).IsOneConsistent) :
    P.IsOneConsistentOn (fun x => {a : (A x : Set D) | a.val∈B x}) := by
  intro j i a ha
  obtain ⟨row,hrow,hrowB,hrowi⟩ := hone (P.constraint j).toScoped
    (List.mem_ofFn.mpr ⟨j,rfl⟩) ((P.constraint j).physicalVariable i) a.val ha
  obtain ⟨t,ht,htrow⟩ := ((P.constraint j).mem_toScoped_table row).mp hrow
  refine ⟨t,ht,?_,?_,?_⟩
  · intro q q' heq
    apply Subtype.ext
    rw [castValue_subtype_val,htrow q,htrow q']
    exact congrArg row (Subtype.ext heq)
  · intro q
    change (t q).val∈B ((P.constraint j).scope q)
    rw [htrow q]
    exact hrowB ((P.constraint j).physicalVariable q)
  · exact Subtype.ext ((htrow i).trans hrowi)

theorem System.toScoped_withDomains_oneConsistent_iff
    (P : System X (fun x => (A x : Set D)) m) (B : X → Finset D)
    (hBA : ∀ x,B x⊆A x) :
    (P.toScoped.withDomains B).IsOneConsistent ↔
      P.IsOneConsistentOn (fun x => {a : (A x : Set D) | a.val∈B x}) :=
  ⟨P.oneConsistentOn_of_toScoped_withDomains B,P.toScoped_withDomains_oneConsistent B hBA⟩

theorem System.rows_of_toScoped_consistency
    (P : System X (fun x => (A x : Set D)) m) (B : X → Finset D)
    (hone : (P.toScoped.withDomains B).IsOneConsistent)
    (hne : (P.toScoped.withDomains B).NonemptyDomains) (hnull : P.toScoped.NullaryFeasible) :
    ∀ j,(P.constraint j).HasDomainRow (fun x => {a : (A x : Set D) | a.val∈B x}) := by
  intro j
  obtain ⟨row,hrow⟩ := ScopedInstance.admissibleTable_nonempty_of_oneConsistent
    hone hne hnull (P.constraint j).toScoped (List.mem_ofFn.mpr ⟨j,rfl⟩)
  obtain ⟨ht,hB⟩ := ((P.constraint j).toScoped.mem_admissibleTable B row).mp hrow
  exact (P.constraint j).hasDomainRow_of_physicalRow B row ht hB

end ImpDichotomy.CSP.Heterogeneous
