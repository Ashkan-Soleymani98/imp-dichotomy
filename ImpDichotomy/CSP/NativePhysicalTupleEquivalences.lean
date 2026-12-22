import ImpDichotomy.CSP.NativeScopedConstraints
import ImpDichotomy.CSP.RelationCoordinateInvariance

/-! # Exact tuple equivalences for injective native physical scopes

The physical coordinate of a native argument is its actual scope name.
Injectivity gives a genuine coordinate equivalence. Its dependent tuple
equivalence has image exactly the typed scoped table, with the original
domain at every physical name. Parallelogram and no-dummy transport
therefore concern these actual typed relations.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

open Relations

variable {X D : Type} [DecidableEq X] [Fintype D] [DecidableEq D]
    {A : X → Finset D}

noncomputable def physicalCoordinateEquiv
    (c : Constraint X (fun x => (A x : Set D))) (hinj : Function.Injective c.scope) :
    c.Index≃c.physicalScope where
  toFun := c.physicalVariable
  invFun := c.physicalArgument
  left_inv i := hinj (c.physicalArgument_scope (c.physicalVariable i))
  right_inv q := Subtype.ext (c.physicalArgument_scope q)

noncomputable def physicalTupleEquiv
    (c : Constraint X (fun x => (A x : Set D))) (hinj : Function.Injective c.scope) :
    (∀ i, (A (c.scope i) : Set D))≃(∀ q : c.physicalScope, (A q.val : Set D)) :=
  (c.physicalCoordinateEquiv hinj).piCongr (fun _ => Equiv.refl _)

theorem physicalTupleEquiv_apply_variable
    (c : Constraint X (fun x => (A x : Set D))) (hinj : Function.Injective c.scope)
    (t : ∀ i, (A (c.scope i) : Set D)) (i : c.Index) :
    c.physicalTupleEquiv hinj t (c.physicalVariable i)=t i :=
  Equiv.piCongr_apply_apply _ _ _ _

def typedPhysicalRelation (c : Constraint X (fun x => (A x : Set D))) :
    Set (∀ q : c.physicalScope, (A q.val : Set D)) :=
  {row | (fun q => (row q).val)∈c.toScoped.table}

theorem physicalTupleEquiv_image_relation
    (c : Constraint X (fun x => (A x : Set D))) (hinj : Function.Injective c.scope) :
    (c.physicalTupleEquiv hinj) '' c.relation=c.typedPhysicalRelation := by
  ext row
  constructor
  · rintro ⟨t,ht,rfl⟩
    apply (c.mem_toScoped_table _).mpr
    exact ⟨t,ht,fun i => congrArg Subtype.val (c.physicalTupleEquiv_apply_variable hinj t i).symm⟩
  · intro hrow
    obtain ⟨t,ht,hvalues⟩ := (c.mem_toScoped_table _).mp hrow
    refine ⟨t,ht,?_⟩
    funext q
    obtain ⟨i,rfl⟩ := (c.physicalCoordinateEquiv hinj).surjective q
    apply Subtype.ext
    change (c.physicalTupleEquiv hinj t (c.physicalVariable i)).val=
      (row (c.physicalVariable i)).val
    rw [c.physicalTupleEquiv_apply_variable hinj]
    exact hvalues i

theorem parallelogram_iff_typedPhysicalRelation
    (c : Constraint X (fun x => (A x : Set D))) (hinj : Function.Injective c.scope) :
    HasParallelogramProperty c.relation ↔ HasParallelogramProperty c.typedPhysicalRelation := by
  have himage := c.physicalTupleEquiv_image_relation hinj
  constructor
  · intro h
    rw [← himage]
    exact h.image_piCongr (c.physicalCoordinateEquiv hinj) (fun _ => Equiv.refl _)
  · intro h
    apply HasParallelogramProperty.of_image_piCongr
      (A := fun i => (A (c.scope i) : Set D))
      (B := fun q : c.physicalScope => (A q.val : Set D))
      (c.physicalCoordinateEquiv hinj) (fun i => Equiv.refl (A (c.scope i) : Set D))
      (R := c.relation)
    change HasParallelogramProperty ((c.physicalTupleEquiv hinj) '' c.relation)
    rw [himage]
    exact h

theorem NoDummy_typedPhysicalRelation
    (c : Constraint X (fun x => (A x : Set D))) [DecidableEq c.Index]
    (hinj : Function.Injective c.scope) (hno : NoDummy c.relation) : NoDummy c.typedPhysicalRelation := by
  rw [← c.physicalTupleEquiv_image_relation hinj]
  exact hno.image_piCongr (c.physicalCoordinateEquiv hinj) (fun _ => Equiv.refl _)

end ImpDichotomy.CSP.Heterogeneous.Constraint
