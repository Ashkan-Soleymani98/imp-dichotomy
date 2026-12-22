import ImpDichotomy.CSP.ParentedGluedAlgebras

/-! # Exact parent-domain readback for every copied body coordinate -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

variable {X Z I J : Type} {A : X → Type} {p : Z → X} {boundary : I → Z}
    (C : J → Body A p boundary)

private theorem equiv_mem_iff_of_symm_cast (D : ∀ x,Set (A x)) {x y : X}
    (h : y=x) (e : A x≃A y) (he : ∀ b,e.symm b=castValue h b) (a : A x) :
    e a∈D y ↔ a∈D x := by
  cases h
  have hval : e a=a := by
    have h := he (e a)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  rw [hval]

theorem copyParentEquiv_mem_iff (D : ∀ x,Set (A x)) (j : J) (x : (C j).Variables)
    (a : A ((C j).parent x)) :
    copyParentEquiv C j x a∈D (parent C
      (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x)) ↔
      a∈D ((C j).parent x) :=
  equiv_mem_iff_of_symm_cast D (parent_copyName C j x) (copyParentEquiv C j x)
    (copyParentEquiv_symm_eq_cast C j x) a

theorem copied_row_domains_iff (D : ∀ x,Set (A x)) (j : J)
    (u : ∀ x,A ((C j).parent x)) :
    (∀ x,copyEquiv (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x (u x)∈
      carrierEquiv C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x) ⁻¹'
        D (parent C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x))) ↔
      ∀ x,u x∈D ((C j).parent x) := by
  constructor
  · intro h x
    exact (copyParentEquiv_mem_iff C D j x (u x)).mp (h x)
  · intro h x
    exact (copyParentEquiv_mem_iff C D j x (u x)).mpr (h x)

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented
