import ImpDichotomy.PartialAdditionEmbedding

/-! # Covered maps in an injectively encoded partial-addition language

The covering subgroup can properly contain the endomorphism image. This
criterion therefore preserves the larger-cover distinction in Supplement D.
-/

namespace ImpDichotomy.PartialAddition

open scoped Classical

variable {D H : Type} [Fintype D] [AddCommGroup H] [Fintype H]

theorem endomorphism_fixes_zero (embed : D → H) (hinj : Function.Injective embed)
    (z : D) (hz : embed z=0) (e : endomorphisms (embeddingLanguage embed)) : e.val z=z := by
  have htuple : (fun _ : Fin 3 => z)∈embeddingTable embed := by simp [embeddingTable,hz]
  have hout := e.property (0 : Fin 1) (fun _ => z) htuple
  have heq : embed (e.val z)+embed (e.val z)=embed (e.val z) := by
    simpa only [embeddingLanguage,ternaryLanguage,embeddingTable,Finset.mem_filter,Finset.mem_univ,
      true_and,Function.comp_def] using hout
  have hzero : embed (e.val z)=0 := by
    apply add_left_cancel (a := embed (e.val z))
    simpa using heq
  exact hinj (hzero.trans hz.symm)

theorem covered_iff_subgroup_range (embed : D → H) (hinj : Function.Injective embed)
    (z : D) (hz : embed z=0) (e : endomorphisms (embeddingLanguage embed)) :
    Covered (embeddingLanguage embed) e ↔
      ∃ G : AddSubgroup H, (G : Set H)⊆(↑(image embed) : Set H) ∧ ∀ a,embed (e.val a)∈G := by
  constructor
  · rintro ⟨A,hA,hrange⟩
    have hzA : z∈A := (endomorphism_fixes_zero embed hinj z hz e) ▸ hrange z
    have hzero : (0 : H)∈image (fun a : A => embed a.val) :=
      (mem_image _ _).mpr ⟨⟨z,hzA⟩,hz⟩
    obtain ⟨G,hG⟩ := (hasTaylor_induced_embedding_iff_subgroup embed hinj A hzero).mp hA.2
    refine ⟨G,?_,?_⟩
    · intro x hx
      change x∈(G : Set H) at hx
      rw [← hG] at hx
      obtain ⟨a,ha⟩ := (mem_image _ _).mp hx
      exact (mem_image _ _).mpr ⟨a.val,ha⟩
    · intro a
      change embed (e.val a)∈(G : Set H)
      rw [← hG]
      exact (mem_image _ _).mpr ⟨⟨e.val a,hrange a⟩,rfl⟩
  · rintro ⟨G,hsubset,hrange⟩
    let A : Finset D := Finset.univ.filter (fun a => embed a∈G)
    have hzA : z∈A := by simp [A,hz]
    have hzero : (0 : H)∈image (fun a : A => embed a.val) :=
      (mem_image _ _).mpr ⟨⟨z,hzA⟩,hz⟩
    have hG : (↑(image (fun a : A => embed a.val)) : Set H)=(G : Set H) := by
      ext x
      constructor
      · intro hx
        obtain ⟨a,ha⟩ := (mem_image _ _).mp hx
        have hmem : embed a.val∈G := (Finset.mem_filter.mp a.property).2
        exact ha ▸ hmem
      · intro hx
        obtain ⟨a,ha⟩ := (mem_image embed x).mp (hsubset hx)
        have haA : a∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ha]; exact hx⟩
        exact (mem_image _ _).mpr ⟨⟨a,haA⟩,ha⟩
    refine ⟨A,⟨⟨z,hzA⟩,?_⟩,?_⟩
    · exact (hasTaylor_induced_embedding_iff_subgroup embed hinj A hzero).mpr ⟨G,hG⟩
    · intro a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrange a⟩

end ImpDichotomy.PartialAddition
