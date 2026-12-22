import ImpDichotomy.CSP.ParentedFiniteDomains

/-! # Finite-domain subset membership through the canonical gluing casts -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

variable {X Z I J D : Type} {E : X → Finset D} {p : Z → X} {boundary : I → Z}
    (C : J → Body (fun x => (E x : Set D)) p boundary)

private theorem castValue_val {x y : X} (h : x=y) (a : (E x : Set D)) :
    (castValue (A := fun x => (E x : Set D)) h a).val=a.val := by cases h; rfl

theorem copyParentEquiv_symm_value (j : J) (x : (C j).Variables)
    (a : (E (parent C (copyName (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j x)) : Set D)) :
    ((copyParentEquiv C j x).symm a).val=a.val := by
  rw [copyParentEquiv_symm_eq_cast]
  exact castValue_val _ _

theorem copyParentEquiv_value (j : J) (x : (C j).Variables)
    (a : (E ((C j).parent x) : Set D)) :
    (copyParentEquiv C j x a).val=a.val := by
  have h := copyParentEquiv_symm_value C j x (copyParentEquiv C j x a)
  simpa only [Equiv.symm_apply_apply] using h.symm

theorem boundaryEquiv_value (j : J) (i : I)
    (a : (E ((C j).parent ((C j).free i)) : Set D)) :
    ((C j).bundle.boundaryEquiv i a).val=a.val := by
  change (castValue (A := fun x => (E x : Set D)) ((C j).parent_free i) a).val=a.val
  exact castValue_val _ _

theorem copyEquiv_respects (B : X → Finset D) (j : J)
    (row : ∀ x,(E ((C j).parent x) : Set D)) (hrow : ∀ x,(row x).val∈B ((C j).parent x)) :
    ∀ x,copyEquiv (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j x (row x)∈
      carrierEquiv C (copyName (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j x) ⁻¹'
        {a | a.val∈B (parent C (copyName (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j x))} := by
  intro x
  change (copyParentEquiv C j x (row x)).val∈B (parent C _)
  rw [copyParentEquiv_value]
  exact (congrArg (fun y => (row x).val∈B y) (parent_copyName C j x).symm).mp (hrow x)

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented
