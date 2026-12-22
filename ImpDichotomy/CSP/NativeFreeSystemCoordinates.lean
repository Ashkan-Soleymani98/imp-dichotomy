import ImpDichotomy.CSP.NativeFreeSystemGluing

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))

theorem copyCoordinate_of_mem (j : J) (x : (C j).Variables)
    (hx : ∃ i,(C j).free i=x) :
    copyCoordinate boundary C j x=
      ⟨.inl (boundary (Classical.choose hx)),
        (Equiv.cast (congrArg (C j).Carrier (Classical.choose_spec hx).symm)).trans
          ((C j).boundaryEquiv (Classical.choose hx))⟩ := by
  classical
  rw [copyCoordinate,dif_pos hx]

theorem copyCoordinate_of_not_mem (j : J) (x : (C j).Variables)
    (hx : ¬∃ i,(C j).free i=x) :
    copyCoordinate boundary C j x=⟨.inr ⟨j,⟨x,hx⟩⟩,Equiv.refl _⟩ := by
  classical
  rw [copyCoordinate,dif_neg hx]

theorem copyCoordinate_free (j : J) (i : I) :
    copyCoordinate boundary C j ((C j).free i)=⟨.inl (boundary i),(C j).boundaryEquiv i⟩ := by
  classical
  have hx : ∃ q,(C j).free q=(C j).free i := ⟨i,rfl⟩
  rw [copyCoordinate_of_mem boundary C j _ hx]
  have hchoose : Classical.choose hx=i := (C j).free_injective (Classical.choose_spec hx)
  have general (q : I) (hq : q=i) :
      (⟨.inl (boundary q),
        (Equiv.cast (congrArg (C j).Carrier (congrArg (C j).free hq).symm)).trans
          ((C j).boundaryEquiv q)⟩ :
          Σ z : Variables boundary C,(C j).Carrier ((C j).free i)≃Carrier boundary C z)=
        ⟨.inl (boundary i),(C j).boundaryEquiv i⟩ := by
    cases hq
    rfl
  exact general (Classical.choose hx) hchoose

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
