import ImpDichotomy.CSP.NativeSelectedBodyFreeNames
import ImpDichotomy.CSP.NativeFreeSystemCoordinates
import ImpDichotomy.CSP.NativeBoundaryAssignments

/-! # Actual selected-body rows inside a fixed background assignment -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))

noncomputable def overwriteBody (r : J) (background : ∀ z,Carrier boundary C z)
    (row : ∀ x,(C r).Carrier x) : ∀ z,Carrier boundary C z :=
  updateBoundary (copyName boundary C r) background (fun x => copyEquiv boundary C r x (row x))

theorem readBody_overwriteBody (hb : Function.Injective boundary) (r : J)
    (background : ∀ z,Carrier boundary C z) (row : ∀ x,(C r).Carrier x) :
    readBody boundary C r (overwriteBody boundary C r background row)=row := by
  funext x
  unfold readBody overwriteBody
  rw [updateBoundary_at _ (copyName_injective boundary C hb r),Equiv.symm_apply_apply]

theorem overwriteBody_respects (r : J) (D : ∀ z,Set (Carrier boundary C z))
    (background : ∀ z,Carrier boundary C z) (hbackground : ∀ z,background z∈D z)
    (row : ∀ x,(C r).Carrier x)
    (hrow : ∀ x,copyEquiv boundary C r x (row x)∈D (copyName boundary C r x)) :
    ∀ z,overwriteBody boundary C r background row z∈D z :=
  updateBoundary_respects _ D background hbackground _ hrow

theorem copyName_free_value (t : ∀ z,Carrier boundary C z) (r : J) (i : I)
    (row : ∀ x,(C r).Carrier x)
    (hrow : ∀ x,t (copyName boundary C r x)=copyEquiv boundary C r x (row x)) :
    t (.inl (boundary i))=(C r).boundaryEquiv i (row ((C r).free i)) := by
  have h := hrow ((C r).free i)
  unfold copyName copyEquiv at h
  rw [copyCoordinate_free] at h
  exact h

variable [Fintype Z] [Fintype J]

def sharedFreeName (r : J) (i : I) : selectedFree boundary C r :=
  ⟨.inl (boundary i),inl_mem_selectedFree boundary C r _⟩

theorem sharedFreeName_injective (hb : Function.Injective boundary) (r : J) :
    Function.Injective (sharedFreeName boundary C r) := by
  intro i i' hii
  exact hb (Sum.inl.inj (congrArg Subtype.val hii))

theorem selected_copy_range_on_free (r : J) (z : selectedFree boundary C r)
    (hz : z.val∈Set.range (copyName boundary C r)) :
    z∈Set.range (sharedFreeName boundary C r) := by
  classical
  obtain ⟨x,hx⟩ := hz
  by_cases hfree : ∃ i,(C r).free i=x
  · refine ⟨Classical.choose hfree,?_⟩
    apply Subtype.ext
    have hname : copyName boundary C r x=.inl (boundary (Classical.choose hfree)) := by
      simp only [copyName,copyCoordinate,dif_pos hfree]
    exact hname.symm.trans hx
  · have hname : copyName boundary C r x=.inr ⟨r,⟨x,hfree⟩⟩ := by
      simp only [copyName,copyCoordinate,dif_neg hfree]
    have hmem := z.property
    rw [←hx,hname] at hmem
    exact False.elim ((internal_mem_selectedFree boundary C r r ⟨x,hfree⟩).mp hmem rfl)

theorem overwriteBody_off_shared (r : J) (background : ∀ z,Carrier boundary C z)
    (row : ∀ x,(C r).Carrier x) (z : selectedFree boundary C r)
    (hz : z∉Set.range (sharedFreeName boundary C r)) :
    overwriteBody boundary C r background row z.val=background z.val := by
  apply updateBoundary_off
  exact fun h => hz (selected_copy_range_on_free boundary C r z h)

theorem overwriteBody_at_shared (hb : Function.Injective boundary) (r : J)
    (background : ∀ z,Carrier boundary C z) (row : ∀ x,(C r).Carrier x) (i : I) :
    overwriteBody boundary C r background row (.inl (boundary i))=
      (C r).boundaryEquiv i (row ((C r).free i)) := by
  apply copyName_free_value boundary C _ r i row
  intro x
  exact updateBoundary_at _ (copyName_injective boundary C hb r) _ _ x

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
