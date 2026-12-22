import ImpDichotomy.CSP.PathJunctionImages
import ImpDichotomy.CSP.ParentConstraintSupport
import ImpDichotomy.CSP.NativeScopedConstraints
import ImpDichotomy.CSP.ParentBridgeTransport

/-! # Literal typed constraints for fresh path copies -/

namespace ImpDichotomy.CSP.PathNative

open Algebra ScopedInstance Relations Heterogeneous

variable {X I D : Type} [Fintype D] {r : ℕ} {w : (Fin r → D) → D} {Γ : Language D}

def copiedConstraint (A : ClosedDomains (X := X) w) (parent : I → X)
    (c : ImpDichotomy.Constraint Γ X) (scope : Fin (Γ.arity c.symbol) → I) :
    Heterogeneous.Constraint I (fun i => (A.domains (parent i) : Set D)) where
  Index := Fin (Γ.arity c.symbol)
  enumeration := inferInstance
  scope := scope
  relation := {t | (fun j => (t j).val)∈Γ.table c.symbol ∧
    TupleAdmissible c A.domains (fun j => (t j).val)}

theorem copiedConstraint_compatible (A : ClosedDomains (X := X) w) (hw : Preserves Γ w)
    (parent : I → X) (c : ImpDichotomy.Constraint Γ X) (scope : Fin (Γ.arity c.symbol) → I) :
    (copiedConstraint A parent c scope).Compatible (fun i => A.operation (parent i)) := by
  intro args hargs
  exact ⟨hw _ (fun j i => (args j i).val) (fun j => (hargs j).1),
    tupleAdmissible_operation A.closed c (fun j i => (args j i).val) (fun j => (hargs j).2)⟩

theorem copiedConstraint_coherent (A : ClosedDomains (X := X) w) (parent : I → X)
    (c : ImpDichotomy.Constraint Γ X) (scope : Fin (Γ.arity c.symbol) → I)
    (hs : ∀ j,parent (scope j)=c.scope j)
    (t : ∀ j,(A.domains (parent (scope j)) : Set D))
    (ht : t∈(copiedConstraint A parent c scope).relation) :
    (copiedConstraint A parent c scope).CoherentTuple t := by
  classical
  intro i j hij
  apply Subtype.ext
  rw [castValue_subtype_val (A := fun i => A.domains (parent i)) hij (t i)]
  exact ht.2.2 i j ((hs i).symm.trans ((congrArg parent hij).trans (hs j)))

theorem copiedConstraint_subdirect (A : ClosedDomains (X := X) w) (parent : I → X)
    (c : ImpDichotomy.Constraint Γ X) (scope : Fin (Γ.arity c.symbol) → I)
    (hs : ∀ j,parent (scope j)=c.scope j)
    (hone : ∀ i,∀ a∈A.domains (c.scope i),∃ t∈Γ.table c.symbol,
      TupleAdmissible c A.domains t ∧ t i=a) :
    IsSubdirectRelation (copiedConstraint A parent c scope).relation := by
  intro i a
  obtain ⟨t,ht,hadm,hti⟩ := hone i a.val ((hs i) ▸ a.property)
  refine ⟨(fun j => ⟨t j,(hs j).symm ▸ hadm.1 j⟩),⟨ht,hadm⟩,Subtype.ext hti⟩

def equalityConstraint (A : ClosedDomains (X := X) w) (parent : I → X)
    (x : X) (u v : I) (hu : parent u=x) (hv : parent v=x) :
    Heterogeneous.Constraint I (fun i => (A.domains (parent i) : Set D)) :=
  parentPairConstraint (A := fun x => (A.domains x : Set D)) parent x u v hu hv {p | p.1=p.2}

theorem equalityConstraint_satisfies_iff (A : ClosedDomains (X := X) w) (parent : I → X)
    (x : X) (u v : I) (hu : parent u=x) (hv : parent v=x)
    (a : ∀ i,(A.domains (parent i) : Set D)) :
    (equalityConstraint A parent x u v hu hv).Satisfies a ↔ (a u).val=(a v).val := by
  classical
  change castValue (A := fun x => (A.domains x : Set D)) hu (a u)=
    castValue (A := fun x => (A.domains x : Set D)) hv (a v) ↔ _
  constructor
  · intro h
    simpa only [castValue_subtype_val] using congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    simpa only [castValue_subtype_val] using h

theorem equalityConstraint_compatible (A : ClosedDomains (X := X) w) (parent : I → X)
    (x : X) (u v : I) (hu : parent u=x) (hv : parent v=x) :
    (equalityConstraint A parent x u v hu hv).Compatible (fun i => A.operation (parent i)) :=
  parentPairConstraint_compatible parent x u v hu hv (fun x => A.operation x)
    (fun a b hab => congrArg (A.operation x) (funext hab))

theorem equalityConstraint_coherent (A : ClosedDomains (X := X) w) (parent : I → X)
    (x : X) (u v : I) (hu : parent u=x) (hv : parent v=x)
    (t : ∀ j,(A.domains (parent (![u,v] j)) : Set D))
    (ht : t∈(equalityConstraint A parent x u v hu hv).relation) :
    (equalityConstraint A parent x u v hu hv).CoherentTuple t := by
  classical
  have h : (t 0).val=(t 1).val := by
    change castValue (A := fun x => (A.domains x : Set D)) hu (t 0)=
      castValue (A := fun x => (A.domains x : Set D)) hv (t 1) at ht
    simpa only [castValue_subtype_val] using congrArg Subtype.val ht
  intro i j hij
  apply Subtype.ext
  rw [castValue_subtype_val (A := fun i => A.domains (parent i)) hij (t i)]
  change (t i).val=(t j).val
  fin_cases i <;> fin_cases j
  · rfl
  · exact h
  · exact h.symm
  · rfl

theorem equalityConstraint_subdirect (A : ClosedDomains (X := X) w) (parent : I → X)
    (x : X) (u v : I) (hu : parent u=x) (hv : parent v=x) :
    IsSubdirectRelation (equalityConstraint A parent x u v hu hv).relation := by
  intro i a
  obtain ⟨t,ht,_,hti⟩ := parentPairConstraint_domain_support (A := fun x => (A.domains x : Set D))
    parent x u v hu hv (R := {p | p.1=p.2})
    (fun _ => rfl) (fun _ => Set.univ) i a (Set.mem_univ _)
  exact ⟨t,ht,hti⟩

end ImpDichotomy.CSP.PathNative

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

variable {X Y : Type} {A : X → Type}

theorem pushForward_coherent_of_injective (f : Y → X) (hf : Function.Injective f)
    (c : Constraint Y (fun y => A (f y)))
    (hcoh : ∀ t∈c.relation,c.CoherentTuple t) :
    ∀ t∈(c.pushForward f).relation,(c.pushForward f).CoherentTuple t := by
  intro t ht i j hij
  have h := hcoh t ht i j (hf hij)
  rw [← castValue_comp (A := A) f (hf hij) (t i)] at h
  exact h

end ImpDichotomy.CSP.Heterogeneous.Constraint
