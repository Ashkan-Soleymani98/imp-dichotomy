import ImpDichotomy.CSP.NativeDomainRestrictions
import ImpDichotomy.CSP.ConstraintListSystems
import ImpDichotomy.CSP.CrucialOccurrences

/-! # Actual native constraint embeddings and current-domain support rows -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {X Y : Type} {A : X → Type} {B : Y → Type}

namespace Constraint

def HasDomainSupports (c : Constraint X A) (D : ∀ x,Set (A x)) : Prop :=
  ∀ i : c.Index,∀ a∈D (c.scope i),
    ∃ t∈c.relation,c.CoherentTuple t ∧ (∀ q,t q∈D (c.scope q)) ∧ t i=a

def HasDomainRow (c : Constraint X A) (D : ∀ x,Set (A x)) : Prop :=
  ∃ t∈c.relation,c.CoherentTuple t ∧ ∀ q,t q∈D (c.scope q)

theorem HasDomainRow.of_assignment (c : Constraint X A) (D : ∀ x,Set (A x))
    (a : ∀ x,A x) (ha : c.Satisfies a) (hD : ∀ x,a x∈D x) : c.HasDomainRow D := by
  exact ⟨fun i => a (c.scope i),ha,fun _ _ h => castValue_assignment h a,fun i => hD _⟩

def mapVariables (c : Constraint X A) (f : X → Y) (e : ∀ x,A x ≃ B (f x)) : Constraint Y B where
  Index := c.Index
  enumeration := c.enumeration
  scope := fun i => f (c.scope i)
  relation := {t | (fun i => (e (c.scope i)).symm (t i))∈c.relation}

theorem mapVariables_satisfies (c : Constraint X A) (f : X → Y) (e : ∀ x,A x ≃ B (f x))
    (a : ∀ y,B y) :
    (c.mapVariables f e).Satisfies a ↔ c.Satisfies (fun x => (e x).symm (a (f x))) := Iff.rfl

theorem mapVariables_scope_injective (c : Constraint X A) (f : X → Y) (e : ∀ x,A x ≃ B (f x))
    (hf : Function.Injective f) (hc : Function.Injective c.scope) :
    Function.Injective (c.mapVariables f e).scope := hf.comp hc

private theorem mapVariables_cast (f : X → Y) (e : ∀ x,A x ≃ B (f x)) {x x' : X}
    (h : x=x') (a : A x) : castValue (congrArg f h) (e x a)=e x' (castValue h a) := by
  cases h
  rfl

theorem mapVariables_coherent (c : Constraint X A) (f : X → Y) (e : ∀ x,A x ≃ B (f x))
    (hf : Function.Injective f) (t : ∀ i,A (c.scope i)) (ht : c.CoherentTuple t) :
    (c.mapVariables f e).CoherentTuple (fun i => e (c.scope i) (t i)) := by
  intro i j hij
  have hscope : c.scope i=c.scope j := hf hij
  change castValue (congrArg f hscope) (e (c.scope i) (t i))=e (c.scope j) (t j)
  rw [mapVariables_cast,ht i j hscope]
  exact hscope

theorem HasDomainSupports.mapVariables {c : Constraint X A} (f : X → Y)
    (e : ∀ x,A x ≃ B (f x)) (hf : Function.Injective f) (D : ∀ y,Set (B y))
    (h : c.HasDomainSupports (fun x => (e x) ⁻¹' D (f x))) :
    (c.mapVariables f e).HasDomainSupports D := by
  intro i a ha
  have ha' : (e (c.scope i)).symm a∈(e (c.scope i)) ⁻¹' D (f (c.scope i)) := by
    simpa only [Set.mem_preimage,Equiv.apply_symm_apply] using ha
  obtain ⟨t,ht,hcoh,htD,hti⟩ := h i ((e (c.scope i)).symm a) ha'
  refine ⟨fun q => e (c.scope q) (t q),?_,c.mapVariables_coherent f e hf t hcoh,htD,?_⟩
  · change (fun q => (e (c.scope q)).symm (e (c.scope q) (t q)))∈c.relation
    simpa only [Equiv.symm_apply_apply] using ht
  · change e (c.scope i) (t i)=a
    rw [hti,Equiv.apply_symm_apply]

theorem HasDomainRow.mapVariables {c : Constraint X A} (f : X → Y)
    (e : ∀ x,A x ≃ B (f x)) (hf : Function.Injective f) (D : ∀ y,Set (B y))
    (h : c.HasDomainRow (fun x => (e x) ⁻¹' D (f x))) :
    (c.mapVariables f e).HasDomainRow D := by
  obtain ⟨t,ht,hcoh,htD⟩ := h
  refine ⟨fun q => e (c.scope q) (t q),?_,c.mapVariables_coherent f e hf t hcoh,htD⟩
  change (fun q => (e (c.scope q)).symm (e (c.scope q) (t q)))∈c.relation
  simpa only [Equiv.symm_apply_apply] using ht

end Constraint

theorem System.oneConsistentOn_of_restricted_subdirect {m : ℕ} (P : System X A m)
    (D : ∀ x,Set (A x))
    (hsub : ∀ x,∀ a∈D x,∃ u∈P.restrictedSolutions D,u x=a) : P.IsOneConsistentOn D := by
  intro j i a ha
  obtain ⟨u,hu,hui⟩ := hsub ((P.constraint j).scope i) a ha
  exact ⟨fun q => u ((P.constraint j).scope q),hu.1 j,
    fun _ _ h => castValue_assignment h u,fun q => hu.2 _,hui⟩

theorem ConstraintList.oneConsistentOn_iff (constraints : List (Constraint X A))
    (D : ∀ x,Set (A x)) :
    (ConstraintList.system constraints).IsOneConsistentOn D ↔
      ∀ c∈constraints,c.HasDomainSupports D := by
  constructor
  · intro h c hc
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hc
    exact h j
  · intro h j
    exact h _ (List.get_mem constraints j)

end ImpDichotomy.CSP.Heterogeneous
