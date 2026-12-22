import ImpDichotomy.CSP.NativeDomainRestrictions
import ImpDichotomy.CSP.ScopedInstance

/-!
# Actual native constraints on finite subsets as physical scoped tables

The scope is the literal finite image of the native scope. A physical row
is retained precisely when some actual native relation row has exactly
those underlying values. This handles repeated scope positions through
actual coherence and retains false nullary constraints.
-/

namespace ImpDichotomy.CSP.Heterogeneous

open Algebra

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X → Finset D} {r : ℕ}

theorem castValue_subtype_val {x y : X} (h : x = y) (a : (A x : Set D)) :
    (castValue (A := fun x => (A x : Set D)) h a).val = a.val := by cases h; rfl

namespace Constraint

def physicalScope (c : Constraint X (fun x => (A x : Set D))) : Finset X :=
  Finset.univ.image c.scope

def physicalVariable (c : Constraint X (fun x => (A x : Set D))) (i : c.Index) : c.physicalScope :=
  ⟨c.scope i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

noncomputable def physicalArgument (c : Constraint X (fun x => (A x : Set D)))
    (q : c.physicalScope) : c.Index := Classical.choose (Finset.mem_image.mp q.property)

theorem physicalArgument_scope (c : Constraint X (fun x => (A x : Set D))) (q : c.physicalScope) :
    c.scope (c.physicalArgument q) = q.val :=
  (Classical.choose_spec (Finset.mem_image.mp q.property)).2

noncomputable def physicalRow (c : Constraint X (fun x => (A x : Set D)))
    (t : ∀ i, (A (c.scope i) : Set D)) : c.physicalScope → D :=
  fun q => (t (c.physicalArgument q)).val

theorem physicalRow_variable (c : Constraint X (fun x => (A x : Set D)))
    (t : ∀ i, (A (c.scope i) : Set D)) (hcoh : c.CoherentTuple t) (i : c.Index) :
    c.physicalRow t (c.physicalVariable i) = (t i).val := by
  have h := congrArg Subtype.val (hcoh (c.physicalArgument (c.physicalVariable i)) i
    (c.physicalArgument_scope (c.physicalVariable i)))
  simpa only [castValue_subtype_val] using h

noncomputable def toScoped (c : Constraint X (fun x => (A x : Set D))) : ScopedConstraint X D := by
  classical
  exact {
    scope := c.physicalScope
    table := {f | ∃ t ∈ c.relation, ∀ i, (t i).val = f (c.physicalVariable i)}.toFinset
  }

theorem mem_toScoped_table (c : Constraint X (fun x => (A x : Set D)))
    (f : c.toScoped.scope → D) :
    f ∈ c.toScoped.table ↔ ∃ t ∈ c.relation, ∀ i, (t i).val = f (c.physicalVariable i) := by
  classical
  exact Set.mem_toFinset

theorem physicalRow_mem_toScoped (c : Constraint X (fun x => (A x : Set D)))
    {t : ∀ i, (A (c.scope i) : Set D)} (ht : t ∈ c.relation) (hcoh : c.CoherentTuple t) :
    c.physicalRow t ∈ c.toScoped.table :=
  (c.mem_toScoped_table _).mpr ⟨t, ht, fun i => (c.physicalRow_variable t hcoh i).symm⟩

theorem toScoped_table_admissible (c : Constraint X (fun x => (A x : Set D)))
    {f : c.toScoped.scope → D} (hf : f ∈ c.toScoped.table) : c.toScoped.Admissible A f := by
  obtain ⟨t, _, htf⟩ := (c.mem_toScoped_table f).mp hf
  intro q
  let i := c.physicalArgument q
  have hvar : c.physicalVariable i = q := Subtype.ext (c.physicalArgument_scope q)
  have hval : (t i).val = f q := (htf i).trans (congrArg f hvar)
  have hdom : f q ∈ A (c.scope i) := hval ▸ (t i).property
  simpa only [i, c.physicalArgument_scope q] using hdom

theorem toScoped_satisfies_assignment_iff (c : Constraint X (fun x => (A x : Set D)))
    (a : ∀ x, (A x : Set D)) :
    (fun q : c.toScoped.scope => (a q.val).val) ∈ c.toScoped.table ↔ c.Satisfies a := by
  constructor
  · intro h
    obtain ⟨t, ht, heq⟩ := (c.mem_toScoped_table _).mp h
    have heq' : t = fun i => a (c.scope i) := funext fun i => Subtype.ext (heq i)
    change (fun i => a (c.scope i)) ∈ c.relation
    rw [← heq']
    exact ht
  · intro ha
    exact (c.mem_toScoped_table _).mpr ⟨_, ha, fun _ => rfl⟩

theorem toScoped_closed (c : Constraint X (fun x => (A x : Set D)))
    {w : (Fin r → D) → D} (hA : ∀ x, IsSubuniverse w (A x : Set D))
    (hc : c.Compatible (fun x => restrictedOperation (hA x))) :
    IsSubuniverse (powerOperation w) (c.toScoped.table : Set (c.toScoped.scope → D)) := by
  classical
  intro a ha
  choose t ht heq using fun q => (c.mem_toScoped_table _).mp (ha q)
  apply (c.mem_toScoped_table _).mpr
  refine ⟨Relations.productOperation (fun i => restrictedOperation (hA (c.scope i))) t,
    hc t ht, ?_⟩
  intro i
  exact congrArg w (funext fun q => heq q i)

end Constraint
end ImpDichotomy.CSP.Heterogeneous
