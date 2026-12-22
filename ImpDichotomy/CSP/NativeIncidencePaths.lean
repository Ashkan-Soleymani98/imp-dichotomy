import ImpDichotomy.CSP.NonlinkedComponentInputs

/-! # Actual native variable paths from nonfragmented physical scopes -/

namespace ImpDichotomy.CSP.Heterogeneous

open ScopedInstance

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    {B : X→Finset D} {m : ℕ}

theorem System.native_path_of_toScoped_not_fragmented
    (P : System X (fun x => (B x : Set D)) m) (hnf : ¬P.toScoped.IsFragmented)
    {x y : X} (hx : P.Occurs x) (hy : P.Occurs y) : Nonempty (ConstraintPath P x y) := by
  classical
  by_contra hpath
  let region : Finset X := Finset.univ.filter (fun z => Nonempty (ConstraintPath P x z))
  have hxR : x∈region := Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨.nil x⟩⟩
  have hyR : y∉region := fun h => hpath (Finset.mem_filter.mp h).2
  apply hnf
  refine ⟨region,Finset.subset_univ _,⟨x,hxR,(P.toScoped_occurs_iff x).mpr hx⟩,
    ⟨y,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hyR⟩,(P.toScoped_occurs_iff y).mpr hy⟩,?_⟩
  intro c hc
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  by_cases hsome : ∃ i : (P.constraint j).Index,(P.constraint j).scope i∈region
  · left
    obtain ⟨i,hi⟩ := hsome
    obtain ⟨path⟩ := (Finset.mem_filter.mp hi).2
    intro z hz
    obtain ⟨i',_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨path.append (.step j i i')⟩⟩
  · right
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => hsome ⟨i,h⟩⟩

end ImpDichotomy.CSP.Heterogeneous
