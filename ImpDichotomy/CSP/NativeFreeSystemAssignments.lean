import ImpDichotomy.CSP.NativeFreeSystemCoordinates

/-! # Actual assignments assembled from agreeing native rows -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))

def assemble (background : ∀ z,A z) (rows : ∀ j x,(C j).Carrier x) :
    ∀ z,Carrier boundary C z
  | .inl z => background z
  | .inr ⟨j,x⟩ => rows j x.val

theorem readBackground_assemble (background : ∀ z,A z) (rows : ∀ j x,(C j).Carrier x) :
    readBackground boundary C (assemble boundary C background rows)=background := rfl

theorem readBody_assemble (background : ∀ z,A z) (rows : ∀ j x,(C j).Carrier x)
    (hboundary : ∀ j i,(C j).boundaryEquiv i (rows j ((C j).free i))=background (boundary i))
    (j : J) : readBody boundary C j (assemble boundary C background rows)=rows j := by
  classical
  funext x
  apply (copyEquiv boundary C j x).injective
  dsimp only [readBody]
  rw [Equiv.apply_symm_apply]
  unfold copyName copyEquiv
  by_cases hx : ∃ i,(C j).free i=x
  · rw [copyCoordinate_of_mem boundary C j x hx]
    have hrow : castValue (A := (C j).Carrier) (Classical.choose_spec hx).symm (rows j x)=
        rows j ((C j).free (Classical.choose hx)) :=
      castValue_assignment (Classical.choose_spec hx).symm (rows j)
    change background (boundary (Classical.choose hx))=
      (C j).boundaryEquiv (Classical.choose hx)
        (castValue (A := (C j).Carrier) (Classical.choose_spec hx).symm (rows j x))
    rw [hrow]
    exact (hboundary j (Classical.choose hx)).symm
  · rw [copyCoordinate_of_not_mem boundary C j x hx]
    rfl

theorem boundary_readBody (t : ∀ z,Carrier boundary C z) (j : J) (i : I) :
    (C j).boundaryEquiv i (readBody boundary C j t ((C j).free i))=t (.inl (boundary i)) := by
  unfold readBody copyName copyEquiv
  rw [copyCoordinate_free]
  exact ((C j).boundaryEquiv i).apply_symm_apply _

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
