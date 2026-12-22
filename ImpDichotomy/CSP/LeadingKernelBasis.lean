import Mathlib

/-!
# Kernel bases from one normalized witness at every feasible leading coordinate

The hypotheses are exactly those supplied by finite-field pinning queries.
The spanning proof cancels coordinates from left to right. Independence is
the determinant-one triangular restriction to the selected pivot columns.
-/

namespace ImpDichotomy.CSP.LeadingKernelBasis

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}

theorem independent (selected : Finset (Fin n)) (directions : selected → Fin n → F)
    (hpivot : ∀ j,directions j j.val=1)
    (hbefore : ∀ j i,i<j.val → directions j i=0) : LinearIndependent F directions := by
  classical
  let f : (Fin n → F) →ₗ[F] (selected → F) := LinearMap.pi (fun j => LinearMap.proj j.val)
  let M : Matrix selected selected F := fun i j => directions i j.val
  have htri : M.BlockTriangular id := by
    intro i j hij
    exact hbefore i j.val hij
  have hdet : M.det=1 := by
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_eq_one (fun i hi => hpivot i)
  have hind : LinearIndependent F (fun i => M i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (hdet ▸ one_ne_zero)
  exact LinearIndependent.of_comp f hind

theorem span_eq (K : Submodule F (Fin n → F)) (selected : Finset (Fin n))
    (directions : selected → Fin n → F)
    (hmem : ∀ j,directions j∈K) (hpivot : ∀ j,directions j j.val=1)
    (hbefore : ∀ j i,i<j.val → directions j i=0)
    (hcover : ∀ (j : Fin n) (v : Fin n → F),v∈K → (∀ i,i<j → v i=0) → v j≠0 → j∈selected) :
    Submodule.span F (Set.range directions)=K := by
  classical
  let L:=Submodule.span F (Set.range directions)
  have hd (j : selected) : directions j∈L := Submodule.subset_span ⟨j,rfl⟩
  have haux (k : ℕ) (hk : k≤n) : ∀ v : Fin n → F,v∈K → (∀ i : Fin n,i.val<k → v i=0) → v∈L := by
    apply Nat.decreasingInduction (motive := fun k _ => ∀ v : Fin n → F,v∈K →
      (∀ i : Fin n,i.val<k → v i=0) → v∈L) ?_ ?_ hk
    · intro k hk ih v hv hzero
      let j : Fin n:=⟨k,hk⟩
      by_cases hz : v j=0
      · apply ih v hv
        intro i hi
        by_cases hik : i.val<k
        · exact hzero i hik
        · have hij : i=j := Fin.ext (by dsimp [j];omega)
          exact hij ▸ hz
      · have hselected : j∈selected := hcover j v hv (fun i hi => hzero i hi) hz
        let d:=directions ⟨j,hselected⟩
        let residue:=v-v j • d
        have hrK : residue∈K := K.sub_mem hv (K.smul_mem _ (hmem ⟨j,hselected⟩))
        have hrzero : ∀ i : Fin n,i.val<k+1 → residue i=0 := by
          intro i hi
          by_cases hik : i.val<k
          · change v i-v j*directions ⟨j,hselected⟩ i=0
            rw [hzero i hik,hbefore ⟨j,hselected⟩ i hik,mul_zero,sub_self]
          · have hij : i=j := Fin.ext (by dsimp [j];omega)
            subst i
            change v j-v j*directions ⟨j,hselected⟩ j=0
            rw [hpivot,mul_one,sub_self]
        have hrL:=ih residue hrK hrzero
        have hs:=L.add_mem hrL (L.smul_mem (v j) (hd ⟨j,hselected⟩))
        simpa only [residue,d,sub_add_cancel] using hs
    · intro v hv hzero
      have hz : v=0 := by
        funext i
        exact hzero i i.isLt
      exact hz ▸ L.zero_mem
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j,rfl⟩
    exact hmem j
  · intro v hv
    exact haux 0 (Nat.zero_le _) v hv (by intro i hi;omega)

theorem count_le (selected : Finset (Fin n)) : selected.card≤n := by
  simpa using Finset.card_le_card (Finset.subset_univ selected)

end ImpDichotomy.CSP.LeadingKernelBasis
