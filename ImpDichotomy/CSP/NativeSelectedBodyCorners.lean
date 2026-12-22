import ImpDichotomy.CSP.NativeSelectedBodyRows
import ImpDichotomy.CSP.NativeParallelogramSemantics

/-! # Three actual selected-body rows with all other free names fixed -/

namespace ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing

open Relations

variable {I Z J : Type} {A : Z → Type}
    (boundary : I → Z) (C : J → Body I (fun i => A (boundary i)))
    [Fintype Z] [Fintype J]

noncomputable def sharedCorners (r : J) (S : Set I) : Set (selectedFree boundary C r) :=
  sharedFreeName boundary C r '' S

noncomputable instance sharedCorners_decidable (r : J) (S : Set I) :
    DecidablePred (fun z => z∈sharedCorners boundary C r S) := Classical.decPred _

def primaryFreeValues (r : J) (t : ∀ z,Carrier boundary C z) :
    ∀ z : selectedFree boundary C r,Carrier boundary C z.val := fun z => t z.val

noncomputable def secondaryFreeValues (r : J) (t : ∀ z,Carrier boundary C z)
    (b : ∀ i,A (boundary i)) : ∀ z : selectedFree boundary C r,Carrier boundary C z.val :=
  updateBoundary (sharedFreeName boundary C r) (primaryFreeValues boundary C r t) b

def boundaryCorner (S : Set I) [DecidablePred (fun i => i∈S)]
    (a b : ∀ i,A (boundary i)) (k : Fin 3) : ∀ i,A (boundary i) :=
  if k=0 then splice S a b else if k=1 then splice S b a else b

theorem full_corner_at_shared (hb : Function.Injective boundary) (r : J)
    (S : Set I) [DecidablePred (fun i => i∈S)]
    (t : ∀ z,Carrier boundary C z) (b : ∀ i,A (boundary i)) (k : Fin 3) (i : I) :
    NativeParallelogram.corner (selectedFree boundary C r) (sharedCorners boundary C r S)
      (primaryFreeValues boundary C r t) (secondaryFreeValues boundary C r t b) k
        (sharedFreeName boundary C r i)=
      boundaryCorner boundary S (fun i => t (.inl (boundary i))) b k i := by
  classical
  have hmember : sharedFreeName boundary C r i∈sharedCorners boundary C r S ↔ i∈S := by
    constructor
    · rintro ⟨q,hq,heq⟩
      exact (sharedFreeName_injective boundary C hb r heq) ▸ hq
    · intro hi
      exact ⟨i,hi,rfl⟩
  have hbvalue : secondaryFreeValues boundary C r t b (sharedFreeName boundary C r i)=b i :=
    updateBoundary_at _ (sharedFreeName_injective boundary C hb r) _ _ i
  have hs₀ : splice (sharedCorners boundary C r S)
      (primaryFreeValues boundary C r t) (secondaryFreeValues boundary C r t b)
      (sharedFreeName boundary C r i)=splice S (fun i => t (.inl (boundary i))) b i := by
    change (if sharedFreeName boundary C r i∈sharedCorners boundary C r S then
      t (.inl (boundary i)) else secondaryFreeValues boundary C r t b (sharedFreeName boundary C r i))=_
    simp only [hmember,hbvalue,splice]
  have hs₁ : splice (sharedCorners boundary C r S)
      (secondaryFreeValues boundary C r t b) (primaryFreeValues boundary C r t)
      (sharedFreeName boundary C r i)=splice S b (fun i => t (.inl (boundary i))) i := by
    change (if sharedFreeName boundary C r i∈sharedCorners boundary C r S then
      secondaryFreeValues boundary C r t b (sharedFreeName boundary C r i) else t (.inl (boundary i)))=_
    simp only [hmember,hbvalue,splice]
  fin_cases k
  · exact hs₀
  · exact hs₁
  · exact hbvalue

theorem full_corner_off_shared (r : J) (S : Set I) [DecidablePred (fun i => i∈S)]
    (t : ∀ z,Carrier boundary C z) (b : ∀ i,A (boundary i)) (k : Fin 3)
    (z : selectedFree boundary C r) (hz : z∉Set.range (sharedFreeName boundary C r)) :
    NativeParallelogram.corner (selectedFree boundary C r) (sharedCorners boundary C r S)
      (primaryFreeValues boundary C r t) (secondaryFreeValues boundary C r t b) k z=t z.val := by
  have hmember : z∉sharedCorners boundary C r S := by
    rintro ⟨i,_,hi⟩
    exact hz ⟨i,hi⟩
  have hbvalue : secondaryFreeValues boundary C r t b z=t z.val :=
    updateBoundary_off _ _ _ z hz
  have hs₀ : splice (sharedCorners boundary C r S)
      (primaryFreeValues boundary C r t) (secondaryFreeValues boundary C r t b) z=t z.val := by
    change (if z∈sharedCorners boundary C r S then t z.val else secondaryFreeValues boundary C r t b z)=_
    rw [if_neg hmember]
    exact hbvalue
  have hs₁ : splice (sharedCorners boundary C r S)
      (secondaryFreeValues boundary C r t b) (primaryFreeValues boundary C r t) z=t z.val := by
    change (if z∈sharedCorners boundary C r S then secondaryFreeValues boundary C r t b z else t z.val)=_
    rw [if_neg hmember]
  fin_cases k
  · exact hs₀
  · exact hs₁
  · exact hbvalue

theorem overwriteBody_free_corner (hb : Function.Injective boundary) (r : J)
    (S : Set I) [DecidablePred (fun i => i∈S)]
    (t : ∀ z,Carrier boundary C z) (b : ∀ i,A (boundary i))
    (rows : Fin 3 → ∀ x,(C r).Carrier x)
    (hrows : ∀ k i,(C r).boundaryEquiv i (rows k ((C r).free i))=
      boundaryCorner boundary S (fun i => t (.inl (boundary i))) b k i)
    (k : Fin 3) (z : selectedFree boundary C r) :
    overwriteBody boundary C r t (rows k) z.val=
      NativeParallelogram.corner (selectedFree boundary C r) (sharedCorners boundary C r S)
        (primaryFreeValues boundary C r t) (secondaryFreeValues boundary C r t b) k z := by
  classical
  by_cases hz : z∈Set.range (sharedFreeName boundary C r)
  · obtain ⟨i,rfl⟩ := hz
    exact (overwriteBody_at_shared boundary C hb r t (rows k) i).trans
      ((hrows k i).trans (full_corner_at_shared boundary C hb r S t b k i).symm)
  · exact (overwriteBody_off_shared boundary C r t (rows k) z hz).trans
      (full_corner_off_shared boundary C r S t b k z hz).symm

end ImpDichotomy.CSP.Heterogeneous.FreeSystemGluing
