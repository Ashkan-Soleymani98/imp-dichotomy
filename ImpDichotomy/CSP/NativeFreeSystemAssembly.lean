import ImpDichotomy.CSP.NativeFreeSystemAssignments

/-! # Assembly witnesses for one selected body and all current domains -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))

theorem readBody_assemble_at (background : ∀ z,A z) (rows : ∀ j x,(C j).Carrier x)
    (j : J) (hboundary : ∀ i,(C j).boundaryEquiv i (rows j ((C j).free i))=background (boundary i)) :
    readBody boundary C j (assemble boundary C background rows)=rows j := by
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
    exact (hboundary (Classical.choose hx)).symm
  · rw [copyCoordinate_of_not_mem boundary C j x hx]
    rfl

theorem assemble_respects (D : ∀ z,Set (Carrier boundary C z))
    (background : ∀ z,A z) (hbackground : ∀ z,background z∈D (.inl z))
    (rows : ∀ j x,(C j).Carrier x)
    (hrows : ∀ j x,copyEquiv boundary C j x (rows j x)∈D (copyName boundary C j x)) :
    ∀ z,assemble boundary C background rows z∈D z := by
  intro z
  rcases z with z | ⟨j,x⟩
  · exact hbackground z
  · have h := hrows j x.val
    unfold copyEquiv copyName at h
    rw [copyCoordinate_of_not_mem boundary C j x.val x.property] at h
    exact h

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
