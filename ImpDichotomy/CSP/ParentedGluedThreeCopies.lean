import ImpDichotomy.CSP.ParentedGluedCovers
import ImpDichotomy.CSP.NativeSelectedBodyRelations
import ImpDichotomy.CSP.NativeCarrierThreeCopies

/-! # Literal three-copy semantics in original-parent carriers -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented

open Relations NativeParallelogram

variable {X Z I J : Type} {A : X → Type} {p : Z → X} {boundary : I → Z}
    (C : J → Body A p boundary) [Fintype Z] [Fintype J]
    [DecidableEq (Variables C)]

noncomputable instance parented_sharedCorners_decidable (r : J) (S : Set I) :
    DecidablePred (fun i => i∈sharedCorners (A := fun z => A (p z)) boundary
      (fun j => (C j).bundle) r S) := Classical.decPred _

theorem selected_threeCopy_satisfiable_of_relations
    (hb : Function.Injective boundary) (r : J) {l : ℕ}
    (Q : System Z (fun z => A (p z)) l)
    (D : ∀ z,Set (A (parent C z)))
    (S : Set I) [DecidablePred (fun i => i∈S)]
    (hne : (backgroundRowRelation (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r Q
        (fun z => carrierEquiv C z ⁻¹' D z) ∩
      parallelogramExtension (bodyRowRelation (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r
        (fun z => carrierEquiv C z ⁻¹' D z)) S).Nonempty) :
    ((replacement (X := Variables C) (A := fun z => A (parent C z)) (body C r) (background C r Q)
        (selectedFree (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r)
        (sharedCorners (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r S)).restrictedSolutions
      (fun z => D (NativeParallelogram.parent
        (selectedFree (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r) z))).Nonempty := by
  have hraw := FreeSystemGluing.selected_threeCopy_satisfiable_of_relations boundary
    (fun j => (C j).bundle) hb r Q (fun z => carrierEquiv C z ⁻¹' D z) S hne
  exact CarrierCoordinates.replacement_satisfiable_of_equivalences (carrierEquiv C)
    (selectedBody (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r)
    (selectedBackground (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r Q) D
    (selectedFree (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r)
    (selectedBackground_scopes_free (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r Q)
    (sharedCorners (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r S) hraw

theorem selected_boundary_disjoint_of_threeCopy_unsat
    (hb : Function.Injective boundary) (r : J) {l : ℕ}
    (Q : System Z (fun z => A (p z)) l)
    (D : ∀ z,Set (A (parent C z)))
    (S : Set I) [DecidablePred (fun i => i∈S)]
    (hunsat : (replacement (X := Variables C) (A := fun z => A (parent C z)) (body C r) (background C r Q)
        (selectedFree (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r)
        (sharedCorners (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r S)).restrictedSolutions
      (fun z => D (NativeParallelogram.parent
        (selectedFree (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r) z))=∅) :
    Disjoint (backgroundRowRelation (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r Q
        (fun z => carrierEquiv C z ⁻¹' D z))
      (parallelogramExtension (bodyRowRelation (A := fun z => A (p z)) boundary (fun j => (C j).bundle) r
        (fun z => carrierEquiv C z ⁻¹' D z)) S) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨t,ht⟩ := selected_threeCopy_satisfiable_of_relations C hb r Q D S ⟨a,ha⟩
  rw [hunsat] at ht
  exact ht

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing.Parented
