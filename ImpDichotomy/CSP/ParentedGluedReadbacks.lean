import ImpDichotomy.CSP.ParentedGluedDomains
import ImpDichotomy.CSP.NativeFreeSystemAssignments

/-! # Actual restricted assignments read back from the parent-coded conjunction -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

variable {X Z I J : Type} {A : X → Type} {p : Z → X} {boundary : I → Z}
    (C : J → Body A p boundary)

theorem readBody_respects (D : ∀ x,Set (A x)) (t : ∀ z,Carrier (A := fun z => A (p z)) boundary
      (fun j => (C j).bundle) z)
    (ht : ∀ z,carrierEquiv C z (t z)∈D (parent C z)) (j : J) :
    ∀ x,readBody (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j t x∈D ((C j).parent x) := by
  apply (copied_row_domains_iff C D j _).mp
  intro x
  change carrierEquiv C _ (copyEquiv (A := fun z => A (p z)) boundary
    (fun j => (C j).bundle) j x
    ((copyEquiv (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x).symm
      (t (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x))))∈
      D (parent C (copyName (A := fun z => A (p z)) boundary (fun j => (C j).bundle) j x))
  rw [Equiv.apply_symm_apply]
  exact ht _

theorem readBackground_respects (D : ∀ x,Set (A x)) (t : ∀ z,Carrier (A := fun z => A (p z)) boundary
      (fun j => (C j).bundle) z)
    (ht : ∀ z,carrierEquiv C z (t z)∈D (parent C z)) :
    ∀ z,readBackground (A := fun z => A (p z)) boundary (fun j => (C j).bundle) t z∈D (p z) :=
  fun z => ht (.inl z)

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented
