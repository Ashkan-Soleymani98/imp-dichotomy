import ImpDichotomy.CSP.LeadingKernelBasis

/-! # List output form of the leading-coordinate kernel basis theorem -/

namespace ImpDichotomy.CSP.LeadingKernelBasis

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

theorem list_spec (K : Submodule F (Fin n → F)) (selected : Finset (Fin n))
    (directions : Fin n → Fin n → F) (indices : List (Fin n)) (hn : indices.Nodup)
    (hindices : ∀ j,j∈indices ↔ j∈selected)
    (hmem : ∀ j∈selected,directions j∈K) (hpivot : ∀ j∈selected,directions j j=1)
    (hbefore : ∀ j∈selected,∀ i,i<j → directions j i=0)
    (hcover : ∀ (j : Fin n) (v : Fin n → F),v∈K → (∀ i,i<j → v i=0) → v j≠0 → j∈selected) :
    LinearIndependent F (fun i : Fin indices.length => directions (indices.get i)) ∧
      Submodule.span F (Set.range (fun i : Fin indices.length => directions (indices.get i)))=K ∧
      indices.length≤n := by
  classical
  let d : selected → Fin n → F := fun j => directions j.val
  let code : Fin indices.length → selected := fun i => ⟨indices.get i,(hindices _).mp (List.get_mem indices i)⟩
  have hinj : Function.Injective code := by
    intro i j h
    exact (List.nodup_iff_injective_get.mp hn) (congrArg Subtype.val h)
  have hli:=independent selected d (fun j => hpivot j.val j.property) (fun j => hbefore j.val j.property)
  have hli' : LinearIndependent F (fun i : Fin indices.length => directions (indices.get i)) := hli.comp code hinj
  have hrange : Set.range (fun i : Fin indices.length => directions (indices.get i))=Set.range d := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨code i,rfl⟩
    · rintro ⟨j,rfl⟩
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp ((hindices j.val).mpr j.property)
      exact ⟨i,congrArg directions hi⟩
  refine ⟨hli',?_,?_⟩
  · rw [hrange]
    exact span_eq K selected d (fun j => hmem j.val j.property) (fun j => hpivot j.val j.property)
      (fun j => hbefore j.val j.property) hcover
  · simpa using hli'.fintype_card_le_finrank

end ImpDichotomy.CSP.LeadingKernelBasis
