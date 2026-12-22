import ImpDichotomy.CSP.NativeParallelogramReplacement

/-!
# Literal copied-name equivalences under finite variable renaming

Two free copies and all three internal copies retain their actual tags.
The transported corner set is the image under the explicit free-name
bijection. Parent, pattern, body-copy and background names commute with
that same bijection; no system-equivalence hypothesis is assumed.
-/

namespace ImpDichotomy.CSP.Heterogeneous.NativeParallelogram

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]

def freeNameEquiv (e : X≃Y) (free : Finset X) : free≃free.map e.toEmbedding where
  toFun := fun x => ⟨e x.val,Finset.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
  invFun := fun y => ⟨e.symm y.val,Finset.mem_map_equiv.mp y.property⟩
  left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
  right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)

def internalNameEquiv (e : X≃Y) (free : Finset X) : Internal free≃Internal (free.map e.toEmbedding) where
  toFun := fun x => ⟨e x.val,by
    intro h
    have hm := Finset.mem_map_equiv.mp h
    exact x.property (by simpa only [e.symm_apply_apply] using hm)⟩
  invFun := fun y => ⟨e.symm y.val,by
    intro h
    exact y.property (Finset.mem_map.mpr ⟨e.symm y.val,h,e.apply_symm_apply y.val⟩)⟩
  left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
  right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)

def copiedNameEquiv (e : X≃Y) (free : Finset X) : Variable free≃Variable (free.map e.toEmbedding) :=
  Equiv.sumCongr (freeNameEquiv e free)
    (Equiv.sumCongr (freeNameEquiv e free)
      (Equiv.prodCongr (Equiv.refl (Fin 3)) (internalNameEquiv e free)))

def transportedCorners (e : X≃Y) (free : Finset X) (S : Set free) : Set (free.map e.toEmbedding) :=
  (freeNameEquiv e free) '' S

theorem mem_transportedCorners (e : X≃Y) (free : Finset X) (S : Set free)
    (y : free.map e.toEmbedding) :
    y∈transportedCorners e free S ↔ (freeNameEquiv e free).symm y∈S := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa only [Equiv.symm_apply_apply] using hx
  · intro hy
    exact ⟨(freeNameEquiv e free).symm y,hy,(freeNameEquiv e free).apply_symm_apply y⟩

instance transportedCorners_decidable (e : X≃Y) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i∈S)] : DecidablePred (fun i => i∈transportedCorners e free S) :=
  fun i => decidable_of_iff ((freeNameEquiv e free).symm i∈S) (mem_transportedCorners e free S i).symm

@[simp] theorem freeNameEquiv_mem_transportedCorners (e : X≃Y) (free : Finset X)
    (S : Set free) (x : free) :
    freeNameEquiv e free x∈transportedCorners e free S ↔ x∈S := by
  rw [mem_transportedCorners,Equiv.symm_apply_apply]

@[simp] theorem parent_copiedNameEquiv (e : X≃Y) (free : Finset X) (z : Variable free) :
    parent (free.map e.toEmbedding) (copiedNameEquiv e free z)=e (parent free z) := by
  rcases z with x | (x | ⟨r,x⟩) <;> rfl

@[simp] theorem parent_copiedNameEquiv_symm (e : X≃Y) (free : Finset X)
    (z : Variable (free.map e.toEmbedding)) :
    e.symm (parent (free.map e.toEmbedding) z)=parent free ((copiedNameEquiv e free).symm z) := by
  have h := parent_copiedNameEquiv e free ((copiedNameEquiv e free).symm z)
  rw [Equiv.apply_symm_apply] at h
  exact (congrArg e.symm h).trans (e.symm_apply_apply _)

theorem pattern_copiedNameEquiv (e : X≃Y) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i∈S)] (r : Fin 3) (i : free) :
    copiedNameEquiv e free (pattern free S r i)=
      pattern (free.map e.toEmbedding) (transportedCorners e free S) r (freeNameEquiv e free i) := by
  unfold pattern
  simp only [freeNameEquiv_mem_transportedCorners]
  split_ifs <;> rfl

theorem copyName_copiedNameEquiv (e : X≃Y) (free : Finset X) (S : Set free)
    [DecidablePred (fun i => i∈S)] (r : Fin 3) (x : X) :
    copiedNameEquiv e free (copyName free S r x)=
      copyName (free.map e.toEmbedding) (transportedCorners e free S) r (e x) := by
  have hmap : e x∈free.map e.toEmbedding ↔ x∈free := by
    rw [Finset.mem_map_equiv,e.symm_apply_apply]
  by_cases hx : x∈free
  · have hy := hmap.mpr hx
    simp only [copyName,dif_pos hx,dif_pos hy]
    exact pattern_copiedNameEquiv e free S r ⟨x,hx⟩
  · have hy : e x∉free.map e.toEmbedding := fun h => hx (hmap.mp h)
    simp only [copyName,dif_neg hx,dif_neg hy]
    rfl

theorem backgroundName_copiedNameEquiv (e : X≃Y) (free : Finset X) (x : X) :
    copiedNameEquiv e free (backgroundName free x)=backgroundName (free.map e.toEmbedding) (e x) := by
  have hmap : e x∈free.map e.toEmbedding ↔ x∈free := by
    rw [Finset.mem_map_equiv,e.symm_apply_apply]
  by_cases hx : x∈free
  · have hy := hmap.mpr hx
    simp only [backgroundName,dif_pos hx,dif_pos hy]
    rfl
  · have hy : e x∉free.map e.toEmbedding := fun h => hx (hmap.mp h)
    simp only [backgroundName,dif_neg hx,dif_neg hy]
    rfl

end ImpDichotomy.CSP.Heterogeneous.NativeParallelogram
