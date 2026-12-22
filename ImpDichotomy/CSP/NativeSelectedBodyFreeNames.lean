import ImpDichotomy.CSP.NativeSelectedBodySystems

/-! # Literal free names of a selected body in a finite conjunction

All background variables and all other bodies' internal names are free
for the selected body. Only the selected body's own internal names are
copied three times by the source-9.9 construction.
-/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))
    [Fintype Z] [Fintype J]

noncomputable def selectedFree (r : J) : Finset (Variables boundary C) := by
  classical
  exact Finset.univ.filter (fun z => match z with
    | .inl _ => True
    | .inr ⟨j,_⟩ => j≠r)

@[simp] theorem inl_mem_selectedFree (r : J) (z : Z) :
    (Sum.inl z : Variables boundary C)∈selectedFree boundary C r := by
  classical
  simp [selectedFree]

@[simp] theorem internal_mem_selectedFree (r j : J) (x : Internal boundary C j) :
    (Sum.inr ⟨j,x⟩ : Variables boundary C)∈selectedFree boundary C r ↔ j≠r := by
  classical
  simp [selectedFree]

theorem other_copy_mem_selectedFree (r j : J) (hj : j≠r) (x : (C j).Variables) :
    copyName boundary C j x∈selectedFree boundary C r := by
  classical
  by_cases hx : ∃ i,(C j).free i=x
  · simp only [copyName,copyCoordinate,dif_pos hx]
    exact inl_mem_selectedFree boundary C r _
  · simp only [copyName,copyCoordinate,dif_neg hx]
    exact (internal_mem_selectedFree boundary C r j ⟨x,hx⟩).mpr hj

theorem selectedBackground_scopes_free (r : J) {l : ℕ} (Q : System Z A l) :
    ∀ q i,((selectedBackground boundary C r Q).constraint q).scope i∈selectedFree boundary C r := by
  classical
  have all (c) (hc : c∈otherConstraints boundary C r++backgroundConstraints boundary C Q) :
      ∀ i,c.scope i∈selectedFree boundary C r := by
    rcases List.mem_append.mp hc with hc | hc
    · change c∈(Finset.univ : Finset J).toList.flatMap (fun q => if q=r then [] else bodyConstraints boundary C q) at hc
      obtain ⟨j,_,hc⟩ := List.mem_flatMap.mp hc
      by_cases hj : j=r
      · simp only [if_pos hj,List.not_mem_nil] at hc
      · rw [if_neg hj] at hc
        obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hc
        exact fun i => other_copy_mem_selectedFree boundary C r j hj _
    · obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hc
      exact fun i => inl_mem_selectedFree boundary C r _
  intro q
  exact all _ (List.get_mem _ q)

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
