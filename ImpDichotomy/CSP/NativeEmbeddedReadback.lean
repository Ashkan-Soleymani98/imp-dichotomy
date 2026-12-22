import ImpDichotomy.CSP.NativeEmbeddedConstraints

/-! # Reading literal support rows back through native variable maps

The inverse direction retains dependent coherence, including repeated scope
positions. It requires no injectivity assumption on the variable map.
-/

namespace ImpDichotomy.CSP.Heterogeneous.Constraint

variable {X Y : Type} {A : X → Type} {B : Y → Type}

private theorem inverse_cast (f : X → Y) (e : ∀ x,A x ≃ B (f x))
    {x x' : X} (h : x=x') (a : B (f x)) :
    castValue h ((e x).symm a)=(e x').symm (castValue (congrArg f h) a) := by
  cases h
  rfl

theorem mapVariables_inverse_coherent (c : Constraint X A) (f : X → Y)
    (e : ∀ x,A x ≃ B (f x)) (t : ∀ i,B (f (c.scope i)))
    (ht : (c.mapVariables f e).CoherentTuple t) :
    c.CoherentTuple (fun i => (e (c.scope i)).symm (t i)) := by
  intro i j hij
  rw [inverse_cast f e hij]
  exact congrArg (e (c.scope j)).symm (ht i j (congrArg f hij))

theorem HasDomainSupports.of_mapVariables {c : Constraint X A} (f : X → Y)
    (e : ∀ x,A x ≃ B (f x)) (D : ∀ y,Set (B y))
    (h : (c.mapVariables f e).HasDomainSupports D) :
    c.HasDomainSupports (fun x => (e x) ⁻¹' D (f x)) := by
  intro i a ha
  obtain ⟨t,ht,hcoh,htD,hti⟩ := h i (e (c.scope i) a) ha
  refine ⟨fun q => (e (c.scope q)).symm (t q),ht,
    c.mapVariables_inverse_coherent f e t hcoh,?_,?_⟩
  · intro q
    simpa only [Set.mem_preimage,Equiv.apply_symm_apply] using htD q
  · change (e (c.scope i)).symm (t i)=a
    rw [hti,Equiv.symm_apply_apply]

theorem HasDomainRow.of_mapVariables {c : Constraint X A} (f : X → Y)
    (e : ∀ x,A x ≃ B (f x)) (D : ∀ y,Set (B y))
    (h : (c.mapVariables f e).HasDomainRow D) :
    c.HasDomainRow (fun x => (e x) ⁻¹' D (f x)) := by
  obtain ⟨t,ht,hcoh,htD⟩ := h
  refine ⟨fun q => (e (c.scope q)).symm (t q),ht,
    c.mapVariables_inverse_coherent f e t hcoh,?_⟩
  intro q
  simpa only [Set.mem_preimage,Equiv.apply_symm_apply] using htD q

end ImpDichotomy.CSP.Heterogeneous.Constraint
