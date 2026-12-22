import ImpDichotomy.Algebra.EdgeSupportExtension

/-! # Edge representations generate their relation

Matching every projection on fewer than `k` coordinates and witnessing
every prefix fork suffices to generate a relation preserved by a `k`-edge
operation.  The auxiliary operations in this file are required to be
actual terms of the displayed basic operation.
-/

namespace ImpDichotomy.Algebra

open Reconstruction
open scoped Classical

variable {D : Type} {k n : ℕ}

theorem generated_eq_of_edge_representation_auxiliary_terms
    (hk : 2≤k) (t : (Fin (k+1) → D) → D) (ht : IsEdgeOperation t)
    (d : (Fin 2 → D) → D) (p : (Fin 3 → D) → D) (s : (Fin k → D) → D)
    (haux : EdgeAuxiliaryIdentities d p s)
    (hd : IsTermOperation t d) (hp : IsTermOperation t p) (hs : IsTermOperation t s)
    (R G : Set (Fin n → D)) (hR : IsSubuniverse (coordinatewise t) R) (hG : G⊆R)
    (hproj : Semilattice.CoversProjections (k-1) R G)
    (hforks : CoversPrefixForks R G) :
    generated (coordinatewise t) G=R := by
  apply Set.Subset.antisymm (generated_le hR hG)
  intro φ hφ
  let C := generated (coordinatewise t) G
  have hCR : C⊆R := generated_le hR hG
  have hGC : G⊆C := subset_generated _ _
  have hCt : IsSubuniverse (coordinatewise t) C := isSubuniverse_generated _ _
  have hRd : IsSubuniverse (coordinatewise d) R := by
    obtain ⟨term,rfl⟩ := hd
    exact isSubuniverse_coordinatewise_term hR term
  have hCp : IsSubuniverse (coordinatewise p) C := by
    obtain ⟨term,rfl⟩ := hp
    exact isSubuniverse_coordinatewise_term hCt term
  have hCs : IsSubuniverse (coordinatewise s) C := by
    obtain ⟨term,rfl⟩ := hs
    exact isSubuniverse_coordinatewise_term hCt term
  obtain ⟨initial,hinitial,_⟩ := hproj ∅ (by simp) φ hφ
  have hbuild (r : ℕ) (hr : r≤n) : ∃ f∈C,
      ∀ x : Fin n,x.val < r → f x=φ x := by
    induction r with
    | zero => exact ⟨initial,hGC hinitial,by intro x hx; omega⟩
    | succ r ih =>
      obtain ⟨base,hbase,hbefore⟩ := ih (by omega)
      let i : Fin n := ⟨r,by omega⟩
      obtain ⟨f,hf,hfBefore,hfi⟩ := edge_prefix_extension hk t ht d p s haux R G C
        hCR hGC hRd hCt hCp hCs hproj hforks φ hφ base hbase i hbefore
      refine ⟨f,hf,?_⟩
      intro x hx
      by_cases hxr : x.val < r
      · exact hfBefore x hxr
      · have hxi : x=i := Fin.ext (by dsimp [i]; omega)
        subst x
        exact hfi
  obtain ⟨f,hf,hfull⟩ := hbuild n le_rfl
  have heq : f=φ := funext (fun x => hfull x x.isLt)
  exact heq ▸ hf

end ImpDichotomy.Algebra
