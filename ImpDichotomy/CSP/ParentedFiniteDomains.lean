import ImpDichotomy.CSP.ParentedGluedAlgebras

/-! # Exact value and solution readback for glued finite domains -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

variable {X Z I J D : Type} {E : X → Finset D} {p : Z → X} {boundary : I → Z}
    (C : J → Body (fun x => (E x : Set D)) p boundary)

private theorem castValue_finset_val {x y : X} (h : x=y) (a : (E x : Set D)) :
    (castValue (A := fun x => (E x : Set D)) h a).val=a.val := by cases h; rfl

theorem coded_readBody_value (j : J) (x : (C j).Variables)
    (t : ∀ z,(E (parent C z) : Set D)) :
    (readBody (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j
      (fun z => (carrierEquiv C z).symm (t z)) x).val=
      (t (copyName (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j x)).val := by
  change ((copyParentEquiv C j x).symm (t _)).val=_
  rw [copyParentEquiv_symm_eq_cast]
  exact castValue_finset_val _ _

theorem coded_readBody_respects (B : X → Finset D)
    (t : ∀ z,(E (parent C z) : Set D)) (ht : ∀ z,(t z).val∈B (parent C z))
    (j : J) (x : (C j).Variables) :
    (readBody (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j
      (fun z => (carrierEquiv C z).symm (t z)) x).val∈B ((C j).parent x) := by
  rw [coded_readBody_value C j x t]
  have h := ht (copyName (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j x)
  exact (congrArg (fun z =>
    (t (copyName (A := fun z => (E (p z) : Set D)) boundary (fun j => (C j).bundle) j x)).val∈B z)
      (parent_copyName C j x)).mp h

variable {A : X → Type} (C' : J → Body A p boundary)

theorem codedWhole_solution_iff [Fintype J] (j : J) {l : ℕ}
    (Q : System Z (fun z => A (p z)) l) (t : ∀ z,A (parent C' z)) :
    t∈(NativeParallelogram.whole (body C' j) (background C' j Q)).Solutions ↔
      (fun z => (carrierEquiv C' z).symm (t z))∈
        (selectedWhole (A := fun z => A (p z)) boundary (fun j => (C' j).bundle) j Q).Solutions := by
  simp only [body,background,selectedWhole,NativeParallelogram.whole_solutions_iff,codeSystem_solution_iff]

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented
