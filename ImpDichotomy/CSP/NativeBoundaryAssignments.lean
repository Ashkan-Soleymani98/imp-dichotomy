import ImpDichotomy.CSP.HeterogeneousPaths

/-! # Actual dependent assignments updated only on an injective boundary -/

namespace ImpDichotomy.CSP.Heterogeneous

variable {I Z : Type} {A : Z → Type}

noncomputable def updateBoundary (boundary : I → Z) (background : ∀ z,A z)
    (values : ∀ i,A (boundary i)) : ∀ z,A z := by
  classical
  exact fun z => if hz : ∃ i,boundary i=z then
    castValue (A := A) (Classical.choose_spec hz) (values (Classical.choose hz)) else background z

theorem updateBoundary_at (boundary : I → Z) (hb : Function.Injective boundary)
    (background : ∀ z,A z) (values : ∀ i,A (boundary i)) (i : I) :
    updateBoundary boundary background values (boundary i)=values i := by
  classical
  have hx : ∃ q,boundary q=boundary i := ⟨i,rfl⟩
  rw [updateBoundary,dif_pos hx]
  have hchoose : Classical.choose hx=i := hb (Classical.choose_spec hx)
  have general (q : I) (hq : q=i) : castValue (A := A) (congrArg boundary hq) (values q)=values i := by
    cases hq
    rfl
  exact general (Classical.choose hx) hchoose

theorem updateBoundary_off (boundary : I → Z) (background : ∀ z,A z)
    (values : ∀ i,A (boundary i)) (z : Z) (hz : z∉Set.range boundary) :
    updateBoundary boundary background values z=background z := by
  classical
  have hz' : ¬∃ i,boundary i=z := hz
  rw [updateBoundary,dif_neg hz']

private theorem castValue_mem_family (D : ∀ z,Set (A z)) {z z' : Z} (h : z=z')
    (a : A z) (ha : a∈D z) : castValue (A := A) h a∈D z' := by
  cases h
  exact ha

theorem updateBoundary_respects (boundary : I → Z) (D : ∀ z,Set (A z))
    (background : ∀ z,A z) (hbackground : ∀ z,background z∈D z)
    (values : ∀ i,A (boundary i)) (hvalues : ∀ i,values i∈D (boundary i)) :
    ∀ z,updateBoundary boundary background values z∈D z := by
  classical
  intro z
  by_cases hz : ∃ i,boundary i=z
  · rw [updateBoundary,dif_pos hz]
    exact castValue_mem_family D (Classical.choose_spec hz) _ (hvalues _)
  · rw [updateBoundary,dif_neg hz]
    exact hbackground z

end ImpDichotomy.CSP.Heterogeneous
